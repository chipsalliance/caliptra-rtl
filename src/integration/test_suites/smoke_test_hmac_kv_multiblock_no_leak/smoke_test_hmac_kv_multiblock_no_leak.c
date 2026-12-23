// SPDX-License-Identifier: Apache-2.0
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
// http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.
//
// Multi-block HMAC512 with a KeyVault-sourced key must never expose the
// KV-keyed inner SHA-512 chaining state through the FW-readable TAG.
//
//  1. KV key, KV destination armed before INIT: INIT (no LAST), NEXT
//     (no LAST) WITHOUT reloading the key, then NEXT|LAST. Both
//     intermediate TAG reads must be zero, no KV write may happen on an
//     intermediate block, and a FW write to KEY between blocks must be
//     ignored. The KV result is checked through ECC signing with it as
//     the private key.
//  2. KV key, no KV destination (KV_WR_CTRL.write_en=0): INIT, NEXT,
//     NEXT|LAST. TAG must stay hidden after every block and no KV write may
//     happen. Without a destination the TAG gate depends on the KV source
//     taint alone, so this is the direct check for the key source lock.
//  3. KV key: after a final KV-keyed operation, READY stays low and NEXT
//     is dropped without error2 until zeroize; TAG must remain hidden.
//  4. KV key: NEXT|LAST without a preceding INIT must be rejected (error2).
//  5. FW key: INIT (no LAST) exposes the inner state (save path), a KV key
//     read requested mid-operation is refused, and NEXT|LAST still produces
//     the expected HMAC with the FW key.
//  6. CSR key: INIT (no LAST) with CSR_MODE, then NEXT (no LAST) written
//     with CSR_MODE=0 must not expose the CSR-keyed inner state.
//
// Expected values were generated with Python hashlib/hmac (HMAC-SHA512) and,
// for the ECC check, python-ecdsa (RFC 6979 deterministic ECDSA P-384 over
// the 384-bit prefix of the HMAC result, as read by the ECC KV client).
//
#include "caliptra_defines.h"
#include "caliptra_isr.h"
#include "riscv_hw_if.h"
#include "riscv-csr.h"
#include <string.h>
#include <stdint.h>
#include <stdlib.h>
#include "printf.h"
#include "hmac.h"
#include "ecc.h"
#include "caliptra_rtl_lib.h"

#ifdef CPT_VERBOSITY
    enum printf_verbosity verbosity_g = CPT_VERBOSITY;
#else
    enum printf_verbosity verbosity_g = LOW;
#endif
volatile uint32_t* stdout           = (uint32_t *)STDOUT;
volatile uint32_t  intr_count       = 0;

volatile caliptra_intr_received_s cptra_intr_rcv = {0};

#define KV_KEY_SLOT  0
#define KV_DEST_SLOT 2

static uint32_t k_fw[16] = {
    0xdc40879b, 0x4b42694e, 0x351acffd, 0xb1bf7e77,
    0xb8c7ad45, 0x467a7644, 0x393c6562, 0xb08d704d,
    0x2f6e5de2, 0xc5fede67, 0xa1a28fc8, 0x4b37f1b2,
    0xa63c844e, 0x9a420589, 0xcabae261, 0x24084dbe};

static uint32_t b1[32] = {
    0xfa0b11c4, 0xa1bb792c, 0x83a40189, 0x7324a1b0,
    0x9b0dc00d, 0xa04d1769, 0x45775e55, 0x7f9b2071,
    0xcc442941, 0x43cc8740, 0xc274a2bb, 0xa16bcd25,
    0x4975a92a, 0x8d98f5fb, 0x60adaae7, 0x57af1bf7,
    0xedbbad57, 0x998cf8db, 0x1dffa5b3, 0xa2bbbef9,
    0x1937fb92, 0x78376b60, 0x40b19393, 0x8e5b4bce,
    0x8f48cf7a, 0x24364f67, 0xb6d046c8, 0x36462b24,
    0xaae36b9b, 0xaf088adc, 0x0e80f548, 0xda01dbee};

static uint32_t b2[32] = {
    0x01a2a0d1, 0xa2aac91e, 0x1aee89c1, 0x59a1be5b,
    0x690c342d, 0x2cabbb50, 0xe77e152f, 0x6327d58e,
    0x7fe144eb, 0xc59667c1, 0x35e55c02, 0x1a542c2f,
    0xf4ee7101, 0x4704bc5f, 0x6ea95094, 0x19635df3,
    0xe5367f0e, 0x2d965238, 0xf2db7ed3, 0xfd1582b9,
    0x58932ebe, 0xdec5b756, 0x19ac5f75, 0xb2ca02fd,
    0x44b7565b, 0x06bc22e3, 0x262ce623, 0x10dff6a5,
    0xa609798d, 0x44dc03b0, 0x57976b13, 0x6ab1555f};

static uint32_t b2f[32] = {
    0x83afd049, 0xee34195e, 0x1642f714, 0xea8f0156,
    0x24563ebe, 0x326bfa09, 0x61b461c5, 0xeabd8cbc,
    0x50742f38, 0x9effe9a1, 0x3e78f831, 0x4ac5d38e,
    0xf822d8f3, 0x901e820b, 0xaa86861f, 0x312100c7,
    0x119661cc, 0x6ec0a7d5, 0x3377d345, 0xe45c1805,
    0xe6e7ecd2, 0xc643df12, 0xe8d31df9, 0xa2a21a83,
    0x01729953, 0x80000000, 0x00000000, 0x00000000,
    0x00000000, 0x00000000, 0x00000000, 0x00000b20};

// Same message tail as b2f, padded for b1 || b2 || tail:
// (128 ipad + 128 + 128 + 100) bytes * 8 = 0xf20 bits
static uint32_t b3f[32] = {
    0x83afd049, 0xee34195e, 0x1642f714, 0xea8f0156,
    0x24563ebe, 0x326bfa09, 0x61b461c5, 0xeabd8cbc,
    0x50742f38, 0x9effe9a1, 0x3e78f831, 0x4ac5d38e,
    0xf822d8f3, 0x901e820b, 0xaa86861f, 0x312100c7,
    0x119661cc, 0x6ec0a7d5, 0x3377d345, 0xe45c1805,
    0xe6e7ecd2, 0xc643df12, 0xe8d31df9, 0xa2a21a83,
    0x01729953, 0x80000000, 0x00000000, 0x00000000,
    0x00000000, 0x00000000, 0x00000000, 0x00000f20};

// ECDSA P-384 over the KV result of test 1:
// privkey = HMAC-SHA512(0x0b * 64, b1 || b2 || tail)[0:384]
static uint32_t ecc_msg[12] = {
    0x4c58f520, 0x29cb8dfa, 0x4d2eb26e, 0xc6fca3f5,
    0x88ae3290, 0x9c980da3, 0x93511124, 0x6928cf26,
    0xa261fbf3, 0x8ede4e3e, 0x445910a3, 0x3e3518d5};

static uint32_t ecc_iv[12] = {
    0x3401cefa, 0xe20a7376, 0x49073ac1, 0xa351e329,
    0x26db9ed0, 0xdb6b1cff, 0xab0493da, 0xafb93ddd,
    0xd83edea2, 0x8a803d0d, 0x003b2633, 0xb9d0f1bf};

static uint32_t exp_sign_r[12] = {
    0xfb75f0d9, 0x8b7bebba, 0x4ab0a83f, 0xdceb98cd,
    0x77c83edc, 0x766787e2, 0x36d4cbe7, 0x84851e30,
    0x549d6959, 0x3c1f8458, 0xfb4e4d55, 0x41591702};

static uint32_t exp_sign_s[12] = {
    0x633bde88, 0x2f3c8671, 0x995632af, 0xb0d5be65,
    0x346feaaf, 0x5ddb5087, 0xd8d57b6a, 0x99783026,
    0x36258c28, 0x982dcd4b, 0x496879be, 0x60f1784f};

static uint32_t zero_key[16] = {0};

static uint32_t h1_fw[16] = {
    0x994dcf40, 0x088f616d, 0xc94b2dfe, 0x2a47df02,
    0xe6032c32, 0x1841e2d1, 0x573a024e, 0x8d2c7b4b,
    0x9ec3eca8, 0x5a29944e, 0x033623b4, 0x5f8627b3,
    0xe85dae7e, 0xe548d3c9, 0x4dab31e4, 0x0b2d8deb};

static uint32_t t_fw[16] = {
    0xd78038aa, 0x85b09963, 0xf6db7bac, 0x0bccfd47,
    0x08a4582c, 0xf0241e64, 0xc561f760, 0x4284b2a2,
    0xd08ba4fd, 0x077f899b, 0x415ad6f7, 0x9a2db643,
    0x42bc8b35, 0x9bbdaea5, 0x22b6042c, 0x514a3111};

static uint32_t lfsr_seed_dwords[6] = {
    0xfeedface,0xdeadbeef,0xcafef00d,0x12345678,0x9abcdef0,0x0badc0de};

static void t_wait_ready(void) {
    while ((lsu_read_32(CLP_HMAC_REG_HMAC512_STATUS) & HMAC_REG_HMAC512_STATUS_READY_MASK) == 0);
}

static void t_wait_valid(void) {
    while ((lsu_read_32(CLP_HMAC_REG_HMAC512_STATUS) & HMAC_REG_HMAC512_STATUS_VALID_MASK) == 0);
}

static void t_ctrl_write(uint32_t ctrl_bits, uint8_t mode, BOOL csr_mode) {
    uint32_t reg = ctrl_bits | ((uint32_t)mode << HMAC_REG_HMAC512_CTRL_MODE_LOW);
    if (csr_mode) reg |= HMAC_REG_HMAC512_CTRL_CSR_MODE_MASK;
    lsu_write_32(CLP_HMAC_REG_HMAC512_CTRL, reg);
}

static uint32_t t_read_tag_or(uint8_t tag_dwords) {
    volatile uint32_t *p = (uint32_t *)CLP_HMAC_REG_HMAC512_TAG_0;
    uint32_t accum = 0;
    for (uint8_t i = 0; i < tag_dwords; i++) accum |= p[i];
    return accum;
}

static void t_check_error_intr(uint32_t expected_mask, uint8_t fail_cmd) {
    uint32_t sts = lsu_read_32(CLP_HMAC_REG_INTR_BLOCK_RF_ERROR_INTERNAL_INTR_R);
    if ((sts & expected_mask) == 0) {
        VPRINTF(LOW, "FAIL: expected error bits 0x%08x not set (sts=0x%08x)\n", expected_mask, sts);
        SEND_STDOUT_CTRL(fail_cmd);
        while (1);
    }
    lsu_write_32(CLP_HMAC_REG_INTR_BLOCK_RF_ERROR_INTERNAL_INTR_R, expected_mask);
}

static void t_load_inputs(uint32_t *key, uint32_t *block, uint32_t *lfsr_seed) {
    write_hmac_reg((volatile uint32_t *)CLP_HMAC_REG_HMAC512_KEY_0,       key,       16);
    write_hmac_reg((volatile uint32_t *)CLP_HMAC_REG_HMAC512_BLOCK_0,     block,     32);
    write_hmac_reg((volatile uint32_t *)CLP_HMAC_REG_HMAC512_LFSR_SEED_0, lfsr_seed,  6);
}

static void t_enable_kv_key(uint8_t kv_id) {
    lsu_write_32(CLP_HMAC_REG_HMAC512_KV_RD_KEY_CTRL,
        HMAC_REG_HMAC512_KV_RD_KEY_CTRL_READ_EN_MASK |
        ((kv_id << HMAC_REG_HMAC512_KV_RD_KEY_CTRL_READ_ENTRY_LOW) & HMAC_REG_HMAC512_KV_RD_KEY_CTRL_READ_ENTRY_MASK));
    while ((lsu_read_32(CLP_HMAC_REG_HMAC512_KV_RD_KEY_STATUS) & HMAC_REG_HMAC512_KV_RD_KEY_STATUS_VALID_MASK) == 0);
}

static void fail(const char *msg) {
    VPRINTF(LOW, "FAIL: %s\n", msg);
    SEND_STDOUT_CTRL(0x1);
    while (1);
}

static void expect_tag_hidden(const char *label) {
    if (t_read_tag_or(16) != 0) fail(label);
}

static void expect_tag(const uint32_t *exp, const char *label) {
    volatile uint32_t *p = (uint32_t *)CLP_HMAC_REG_HMAC512_TAG_0;
    for (int i = 0; i < 16; i++) {
        if (p[i] != exp[i]) {
            VPRINTF(LOW, "TAG[%d] act 0x%08x exp 0x%08x\n", i, p[i], exp[i]);
            fail(label);
        }
    }
}

static void load_kv_key(void) {
    lsu_write_32(STDOUT, (KV_KEY_SLOT << 8) | 0xa9);
    t_enable_kv_key(KV_KEY_SLOT);
}

static void set_kv_dest(void) {
    lsu_write_32(CLP_HMAC_REG_HMAC512_KV_WR_CTRL,
        HMAC_REG_HMAC512_KV_WR_CTRL_WRITE_EN_MASK |
        HMAC_REG_HMAC512_KV_WR_CTRL_HMAC_KEY_DEST_VALID_MASK |
        HMAC_REG_HMAC512_KV_WR_CTRL_ECC_PKEY_DEST_VALID_MASK |
        ((KV_DEST_SLOT << HMAC_REG_HMAC512_KV_WR_CTRL_WRITE_ENTRY_LOW) &
         HMAC_REG_HMAC512_KV_WR_CTRL_WRITE_ENTRY_MASK));
}

// Sign ecc_msg with the private key held in KV_DEST_SLOT and compare the
// FW-readable signature against the independent reference.
static void check_kv_result_with_ecc(void) {
    volatile uint32_t *p;
    while ((lsu_read_32(CLP_ECC_REG_ECC_STATUS) & ECC_REG_ECC_STATUS_READY_MASK) == 0);
    lsu_write_32(CLP_ECC_REG_ECC_KV_RD_PKEY_CTRL,
        ECC_REG_ECC_KV_RD_PKEY_CTRL_READ_EN_MASK |
        ((KV_DEST_SLOT << ECC_REG_ECC_KV_RD_PKEY_CTRL_READ_ENTRY_LOW) &
         ECC_REG_ECC_KV_RD_PKEY_CTRL_READ_ENTRY_MASK));
    while ((lsu_read_32(CLP_ECC_REG_ECC_KV_RD_PKEY_STATUS) &
            (ECC_REG_ECC_KV_RD_PKEY_STATUS_VALID_MASK | ECC_REG_ECC_KV_RD_PKEY_STATUS_ERROR_MASK)) == 0);
    if (lsu_read_32(CLP_ECC_REG_ECC_KV_RD_PKEY_STATUS) & ECC_REG_ECC_KV_RD_PKEY_STATUS_ERROR_MASK)
        fail("ECC KV read of HMAC result failed");

    p = (uint32_t *)CLP_ECC_REG_ECC_MSG_0;
    for (int i = 0; i < 12; i++) p[i] = ecc_msg[i];
    p = (uint32_t *)CLP_ECC_REG_ECC_IV_0;
    for (int i = 0; i < 12; i++) p[i] = ecc_iv[i];

    lsu_write_32(CLP_ECC_REG_ECC_CTRL, ECC_CMD_SIGNING);
    while ((lsu_read_32(CLP_ECC_REG_ECC_STATUS) & ECC_REG_ECC_STATUS_VALID_MASK) == 0);
    if (lsu_read_32(CLP_ECC_REG_INTR_BLOCK_RF_ERROR_INTERNAL_INTR_R) != 0)
        fail("ECC signing with KV HMAC result raised an error");

    p = (uint32_t *)CLP_ECC_REG_ECC_SIGN_R_0;
    for (int i = 0; i < 12; i++) {
        if (p[i] != exp_sign_r[i]) {
            VPRINTF(LOW, "SIGN_R[%d] act 0x%08x exp 0x%08x\n", i, p[i], exp_sign_r[i]);
            fail("KV HMAC result != HMAC-SHA512(KV key, M) (ECC SIGN_R)");
        }
    }
    p = (uint32_t *)CLP_ECC_REG_ECC_SIGN_S_0;
    for (int i = 0; i < 12; i++) {
        if (p[i] != exp_sign_s[i]) {
            VPRINTF(LOW, "SIGN_S[%d] act 0x%08x exp 0x%08x\n", i, p[i], exp_sign_s[i]);
            fail("KV HMAC result != HMAC-SHA512(KV key, M) (ECC SIGN_S)");
        }
    }
    ecc_zeroize();
}

// Intermediate block: the armed KV write must not fire. Give the KV write
// client time to run if it were (wrongly) triggered, then check it is idle,
// reported nothing, and still holds the write request for the final tag.
static void expect_no_kv_write(const char *label) {
    for (int i = 0; i < 64; i++) {
        if (lsu_read_32(CLP_HMAC_REG_HMAC512_KV_WR_STATUS) & HMAC_REG_HMAC512_KV_WR_STATUS_VALID_MASK)
            fail(label);
    }
    if ((lsu_read_32(CLP_HMAC_REG_HMAC512_KV_WR_STATUS) & HMAC_REG_HMAC512_KV_WR_STATUS_READY_MASK) == 0)
        fail(label);
    if ((lsu_read_32(CLP_HMAC_REG_HMAC512_KV_WR_CTRL) & HMAC_REG_HMAC512_KV_WR_CTRL_WRITE_EN_MASK) == 0)
        fail(label);
}

// Command rejected: error2 raised and no tag produced
static void expect_rejected(const char *label) {
    for (int i = 0; i < 200; i++) __asm__ volatile ("nop");
    if (lsu_read_32(CLP_HMAC_REG_HMAC512_STATUS) & HMAC_REG_HMAC512_STATUS_VALID_MASK) fail(label);
    t_check_error_intr(HMAC_REG_INTR_BLOCK_RF_ERROR_INTERNAL_INTR_R_ERROR2_STS_MASK, 0x1);
}

static void test_kv_key_no_intermediate_leak(void) {
    VPRINTF(LOW, "--- KV key, INIT/NEXT/NEXT|LAST without key reload ---\n");
    t_wait_ready();
    load_kv_key();
    set_kv_dest();
    write_hmac_reg((volatile uint32_t *)CLP_HMAC_REG_HMAC512_LFSR_SEED_0, lfsr_seed_dwords, 6);
    write_hmac_reg((volatile uint32_t *)CLP_HMAC_REG_HMAC512_BLOCK_0, b1, 32);
    t_ctrl_write(HMAC_REG_HMAC512_CTRL_INIT_MASK, HMAC512_MODE, FALSE);
    t_wait_valid();
    expect_tag_hidden("intermediate TAG after INIT not hidden");
    expect_no_kv_write("KV write fired on the intermediate INIT tag");

    // KEY must stay locked until the final tag: this write must be ignored
    write_hmac_reg((volatile uint32_t *)CLP_HMAC_REG_HMAC512_KEY_0, zero_key, 16);
    write_hmac_reg((volatile uint32_t *)CLP_HMAC_REG_HMAC512_BLOCK_0, b2, 32);
    t_ctrl_write(HMAC_REG_HMAC512_CTRL_NEXT_MASK, HMAC512_MODE, FALSE);
    t_wait_valid();
    expect_tag_hidden("KV-keyed inner state leaked in TAG after NEXT");
    expect_no_kv_write("KV write fired on the intermediate NEXT tag");

    write_hmac_reg((volatile uint32_t *)CLP_HMAC_REG_HMAC512_KEY_0, zero_key, 16);
    write_hmac_reg((volatile uint32_t *)CLP_HMAC_REG_HMAC512_BLOCK_0, b3f, 32);
    t_ctrl_write(HMAC_REG_HMAC512_CTRL_NEXT_MASK | HMAC_REG_HMAC512_CTRL_LAST_MASK, HMAC512_MODE, FALSE);
    t_wait_valid();
    while ((lsu_read_32(CLP_HMAC_REG_HMAC512_KV_WR_STATUS) & HMAC_REG_HMAC512_KV_WR_STATUS_VALID_MASK) == 0);
    if (lsu_read_32(CLP_HMAC_REG_HMAC512_KV_WR_STATUS) & HMAC_REG_HMAC512_KV_WR_STATUS_ERROR_MASK) fail("KV write error");
    expect_tag_hidden("final KV-keyed TAG not hidden");
    hmac_zeroize();
    check_kv_result_with_ecc();
}

static void expect_no_kv_write_idle(const char *label) {
    for (int i = 0; i < 64; i++) {
        if (lsu_read_32(CLP_HMAC_REG_HMAC512_KV_WR_STATUS) & HMAC_REG_HMAC512_KV_WR_STATUS_VALID_MASK)
            fail(label);
    }
}

// No KV destination: dest_keyvault does not hide TAG, so only the KV key
// source taint keeps the KV-keyed chaining state out of TAG.
static void test_kv_key_no_dest_no_leak(void) {
    VPRINTF(LOW, "--- KV key, no KV dest, INIT/NEXT/NEXT|LAST ---\n");
    t_wait_ready();
    lsu_write_32(CLP_HMAC_REG_HMAC512_KV_WR_CTRL, 0);
    if (lsu_read_32(CLP_HMAC_REG_HMAC512_KV_WR_CTRL) & HMAC_REG_HMAC512_KV_WR_CTRL_WRITE_EN_MASK)
        fail("no-dest: KV_WR_CTRL.write_en still set");
    load_kv_key();
    write_hmac_reg((volatile uint32_t *)CLP_HMAC_REG_HMAC512_LFSR_SEED_0, lfsr_seed_dwords, 6);
    write_hmac_reg((volatile uint32_t *)CLP_HMAC_REG_HMAC512_BLOCK_0, b1, 32);
    t_ctrl_write(HMAC_REG_HMAC512_CTRL_INIT_MASK, HMAC512_MODE, FALSE);
    t_wait_valid();
    expect_tag_hidden("no-dest: KV-keyed TAG after INIT not hidden");
    expect_no_kv_write_idle("no-dest: KV write fired after INIT");

    write_hmac_reg((volatile uint32_t *)CLP_HMAC_REG_HMAC512_BLOCK_0, b2, 32);
    t_ctrl_write(HMAC_REG_HMAC512_CTRL_NEXT_MASK, HMAC512_MODE, FALSE);
    t_wait_valid();
    expect_tag_hidden("no-dest: KV-keyed inner state leaked in TAG after NEXT");
    expect_no_kv_write_idle("no-dest: KV write fired after NEXT");

    write_hmac_reg((volatile uint32_t *)CLP_HMAC_REG_HMAC512_BLOCK_0, b3f, 32);
    t_ctrl_write(HMAC_REG_HMAC512_CTRL_NEXT_MASK | HMAC_REG_HMAC512_CTRL_LAST_MASK, HMAC512_MODE, FALSE);
    t_wait_valid();
    expect_tag_hidden("no-dest: final KV-keyed TAG not hidden");
    expect_no_kv_write_idle("no-dest: KV write fired after NEXT|LAST");
    hmac_zeroize();
}

static void test_kv_key_next_without_init_rejected(void) {
    VPRINTF(LOW, "--- KV key, NEXT|LAST without INIT rejected ---\n");
    t_wait_ready();
    load_kv_key();
    write_hmac_reg((volatile uint32_t *)CLP_HMAC_REG_HMAC512_LFSR_SEED_0, lfsr_seed_dwords, 6);
    write_hmac_reg((volatile uint32_t *)CLP_HMAC_REG_HMAC512_BLOCK_0, b2f, 32);
    t_ctrl_write(HMAC_REG_HMAC512_CTRL_NEXT_MASK | HMAC_REG_HMAC512_CTRL_LAST_MASK, HMAC512_MODE, FALSE);
    expect_rejected("NEXT|LAST without INIT on KV key was not rejected");
    hmac_zeroize();
}

static void test_next_after_kv_final_dropped(void) {
    VPRINTF(LOW, "--- KV key final op, then NEXT dropped until zeroize ---\n");
    t_wait_ready();
    load_kv_key();
    write_hmac_reg((volatile uint32_t *)CLP_HMAC_REG_HMAC512_LFSR_SEED_0, lfsr_seed_dwords, 6);
    set_kv_dest();
    write_hmac_reg((volatile uint32_t *)CLP_HMAC_REG_HMAC512_BLOCK_0, b2f, 32);
    t_ctrl_write(HMAC_REG_HMAC512_CTRL_INIT_MASK | HMAC_REG_HMAC512_CTRL_LAST_MASK, HMAC512_MODE, FALSE);
    t_wait_valid();
    while ((lsu_read_32(CLP_HMAC_REG_HMAC512_KV_WR_STATUS) & HMAC_REG_HMAC512_KV_WR_STATUS_VALID_MASK) == 0);
    if (lsu_read_32(CLP_HMAC_REG_HMAC512_KV_WR_STATUS) & HMAC_REG_HMAC512_KV_WR_STATUS_ERROR_MASK)
        fail("post-final: KV write error");
    if (lsu_read_32(CLP_HMAC_REG_HMAC512_STATUS) & HMAC_REG_HMAC512_STATUS_READY_MASK)
        fail("post-final: READY high before zeroize");
    expect_tag_hidden("post-final: KV-keyed TAG not hidden");
    if (lsu_read_32(CLP_HMAC_REG_INTR_BLOCK_RF_ERROR_INTERNAL_INTR_R) &
        HMAC_REG_INTR_BLOCK_RF_ERROR_INTERNAL_INTR_R_ERROR2_STS_MASK)
        fail("post-final: unexpected error2 before NEXT");

    write_hmac_reg((volatile uint32_t *)CLP_HMAC_REG_HMAC512_BLOCK_0, b2, 32);
    t_ctrl_write(HMAC_REG_HMAC512_CTRL_NEXT_MASK, HMAC512_MODE, FALSE);
    for (int i = 0; i < 200; i++) __asm__ volatile ("nop");
    if (t_read_tag_or(16) != 0) fail("NEXT after KV-keyed final exposed chaining state");
    if (lsu_read_32(CLP_HMAC_REG_HMAC512_STATUS) & HMAC_REG_HMAC512_STATUS_READY_MASK)
        fail("post-final: NEXT reopened READY without zeroize");
    if (lsu_read_32(CLP_HMAC_REG_INTR_BLOCK_RF_ERROR_INTERNAL_INTR_R) &
        HMAC_REG_INTR_BLOCK_RF_ERROR_INTERNAL_INTR_R_ERROR2_STS_MASK)
        fail("post-final: dropped NEXT raised error2");
    hmac_zeroize();
}

static void test_fw_key_mid_op_kv_load_refused(void) {
    VPRINTF(LOW, "--- FW key save path; mid-op KV key load refused ---\n");
    t_wait_ready();
    t_load_inputs(k_fw, b1, lfsr_seed_dwords);
    t_ctrl_write(HMAC_REG_HMAC512_CTRL_INIT_MASK, HMAC512_MODE, FALSE);
    t_wait_valid();
    expect_tag(h1_fw, "FW-keyed intermediate TAG != expected inner state");

    lsu_write_32(STDOUT, (KV_KEY_SLOT << 8) | 0xa9);
    lsu_write_32(CLP_HMAC_REG_HMAC512_KV_RD_KEY_CTRL,
        HMAC_REG_HMAC512_KV_RD_KEY_CTRL_READ_EN_MASK |
        ((KV_KEY_SLOT << HMAC_REG_HMAC512_KV_RD_KEY_CTRL_READ_ENTRY_LOW) &
         HMAC_REG_HMAC512_KV_RD_KEY_CTRL_READ_ENTRY_MASK));
    for (int i = 0; i < 100; i++) __asm__ volatile ("nop");

    write_hmac_reg((volatile uint32_t *)CLP_HMAC_REG_HMAC512_BLOCK_0, b2f, 32);
    t_ctrl_write(HMAC_REG_HMAC512_CTRL_NEXT_MASK | HMAC_REG_HMAC512_CTRL_LAST_MASK, HMAC512_MODE, FALSE);
    t_wait_valid();
    expect_tag(t_fw, "FW-keyed final TAG != HMAC-SHA512(K_FW, M)");
    hmac_zeroize();
}

static void test_csr_mode_locked_mid_op(void) {
    VPRINTF(LOW, "--- CSR key, CSR_MODE cleared mid-op ---\n");
    t_wait_ready();
    write_hmac_reg((volatile uint32_t *)CLP_HMAC_REG_HMAC512_LFSR_SEED_0, lfsr_seed_dwords, 6);
    write_hmac_reg((volatile uint32_t *)CLP_HMAC_REG_HMAC512_BLOCK_0, b1, 32);
    t_ctrl_write(HMAC_REG_HMAC512_CTRL_INIT_MASK, HMAC512_MODE, TRUE);
    t_wait_valid();
    expect_tag_hidden("CSR-keyed intermediate TAG after INIT not hidden");

    write_hmac_reg((volatile uint32_t *)CLP_HMAC_REG_HMAC512_BLOCK_0, b2, 32);
    t_ctrl_write(HMAC_REG_HMAC512_CTRL_NEXT_MASK, HMAC512_MODE, FALSE);
    t_wait_valid();
    expect_tag_hidden("CSR-keyed inner state leaked after CSR_MODE cleared");
    hmac_zeroize();
}

void main(void) {
    VPRINTF(LOW, "HMAC KV multi-block no-leak test\n");
    test_kv_key_no_intermediate_leak();
    test_kv_key_no_dest_no_leak();
    test_next_after_kv_final_dropped();
    test_kv_key_next_without_init_rejected();
    test_fw_key_mid_op_kv_load_refused();
    test_csr_mode_locked_mid_op();
    VPRINTF(LOW, "HMAC KV multi-block no-leak test PASSED\n");
    SEND_STDOUT_CTRL(0xff);
}
