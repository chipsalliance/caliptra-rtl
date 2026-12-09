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
#include "caliptra_defines.h"
#include "caliptra_isr.h"
#include "riscv_hw_if.h"
#include "printf.h"
#include <stdint.h>

volatile uint32_t *stdout = (uint32_t *)STDOUT;
volatile uint32_t intr_count;
volatile caliptra_intr_received_s cptra_intr_rcv = {0};
enum printf_verbosity verbosity_g = LOW;

typedef enum { WRITE_ONLY, READ_WRITE, READ_ONLY, READ_PROBE } access_t;
typedef struct {
    uintptr_t base;
    uint32_t words;
    access_t access;
} reg_range_t;

// Pattern writes target only data, identity and status; controls are read-probed.
static const reg_range_t ranges[] = {
    {CLP_ABR_REG_ABR_ENTROPY_0, 16, WRITE_ONLY},
    {CLP_ABR_REG_MLDSA_SEED_0, 8, WRITE_ONLY},
    {CLP_ABR_REG_MLDSA_SIGN_RND_0, 8, WRITE_ONLY},
    {CLP_ABR_REG_MLDSA_MSG_0, 16, WRITE_ONLY},
    {CLP_ABR_REG_MLDSA_EXTERNAL_MU_0, 16, WRITE_ONLY},
    {CLP_ABR_REG_MLDSA_CTX_0, 64, WRITE_ONLY},
    {CLP_ABR_REG_MLKEM_SEED_D_0, 8, WRITE_ONLY},
    {CLP_ABR_REG_MLKEM_SEED_Z_0, 8, WRITE_ONLY},
    {CLP_ABR_REG_MLDSA_NAME_0, 2, READ_ONLY},
    {CLP_ABR_REG_MLDSA_VERSION_0, 2, READ_ONLY},
    {CLP_ABR_REG_MLDSA_STATUS, 1, READ_ONLY},
    {CLP_ABR_REG_MLDSA_VERIFY_RES_0, 16, READ_ONLY},
    {CLP_ABR_REG_MLKEM_NAME_0, 2, READ_ONLY},
    {CLP_ABR_REG_MLKEM_VERSION_0, 2, READ_ONLY},
    {CLP_ABR_REG_MLKEM_STATUS, 1, READ_ONLY},
    {CLP_ABR_REG_KV_MLDSA_SEED_RD_STATUS, 1, READ_ONLY},
    {CLP_ABR_REG_KV_MLKEM_SEED_RD_STATUS, 1, READ_ONLY},
    {CLP_ABR_REG_KV_MLKEM_SHAREDKEY_WR_STATUS, 1, READ_ONLY},
    {CLP_ABR_REG_KV_MLDSA_SEED_RD_CTRL, 1, READ_PROBE},
    {CLP_ABR_REG_KV_MLKEM_SEED_RD_CTRL, 1, READ_PROBE},
    {CLP_ABR_REG_MLDSA_CTRL, 1, READ_PROBE},
    {CLP_ABR_REG_MLDSA_MSG_STROBE, 1, READ_PROBE},
    {CLP_ABR_REG_MLDSA_CTX_CONFIG, 1, READ_PROBE},
    {CLP_ABR_REG_MLKEM_CTRL, 1, READ_PROBE},
    {CLP_ECC_REG_ECC_SEED_0, 12, WRITE_ONLY},
    {CLP_ECC_REG_ECC_MSG_0, 12, WRITE_ONLY},
    {CLP_ECC_REG_ECC_IV_0, 12, WRITE_ONLY},
    {CLP_ECC_REG_ECC_NONCE_0, 12, WRITE_ONLY},
    {CLP_ECC_REG_ECC_PRIVKEY_IN_0, 12, WRITE_ONLY},
    {CLP_ECC_REG_ECC_PUBKEY_X_0, 12, READ_WRITE},
    {CLP_ECC_REG_ECC_PUBKEY_Y_0, 12, READ_WRITE},
    {CLP_ECC_REG_ECC_SIGN_R_0, 12, READ_WRITE},
    {CLP_ECC_REG_ECC_SIGN_S_0, 12, READ_WRITE},
    {CLP_ECC_REG_ECC_NAME_0, 2, READ_ONLY},
    {CLP_ECC_REG_ECC_VERSION_0, 2, READ_ONLY},
    {CLP_ECC_REG_ECC_STATUS, 1, READ_ONLY},
    {CLP_ECC_REG_ECC_PRIVKEY_OUT_0, 12, READ_ONLY},
    {CLP_ECC_REG_ECC_VERIFY_R_0, 12, READ_ONLY},
    {CLP_ECC_REG_ECC_DH_SHARED_KEY_0, 12, READ_ONLY},
    {CLP_ECC_REG_ECC_KV_RD_PKEY_STATUS, 1, READ_ONLY},
    {CLP_ECC_REG_ECC_KV_RD_SEED_STATUS, 1, READ_ONLY},
    {CLP_ECC_REG_ECC_KV_WR_PKEY_STATUS, 1, READ_ONLY},
    {CLP_ECC_REG_ECC_CTRL, 1, READ_PROBE},
    {CLP_ECC_REG_ECC_KV_RD_PKEY_CTRL, 1, READ_PROBE},
    {CLP_HMAC_REG_HMAC512_KEY_0, 16, WRITE_ONLY},
    {CLP_HMAC_REG_HMAC512_BLOCK_0, 32, WRITE_ONLY},
    {CLP_HMAC_REG_HMAC512_LFSR_SEED_0, 6, WRITE_ONLY},
    {CLP_HMAC_REG_HMAC512_NAME_0, 2, READ_ONLY},
    {CLP_HMAC_REG_HMAC512_VERSION_0, 2, READ_ONLY},
    {CLP_HMAC_REG_HMAC512_STATUS, 1, READ_ONLY},
    {CLP_HMAC_REG_HMAC512_TAG_0, 16, READ_ONLY},
    {CLP_HMAC_REG_HMAC512_KV_RD_KEY_STATUS, 1, READ_ONLY},
    {CLP_HMAC_REG_HMAC512_KV_RD_BLOCK_STATUS, 1, READ_ONLY},
    {CLP_HMAC_REG_HMAC512_KV_WR_STATUS, 1, READ_ONLY},
    {CLP_SHA512_REG_SHA512_BLOCK_0, 32, WRITE_ONLY},
    {CLP_SHA512_REG_SHA512_GEN_PCR_HASH_NONCE_0, 8, WRITE_ONLY},
    {CLP_SHA512_REG_SHA512_DIGEST_0, 16, READ_WRITE},
    {CLP_SHA512_REG_SHA512_NAME_0, 2, READ_ONLY},
    {CLP_SHA512_REG_SHA512_VERSION_0, 2, READ_ONLY},
    {CLP_SHA512_REG_SHA512_STATUS, 1, READ_ONLY},
    {CLP_SHA512_REG_SHA512_GEN_PCR_HASH_STATUS, 1, READ_ONLY},
    {CLP_SHA512_REG_SHA512_GEN_PCR_HASH_DIGEST_0, 16, READ_ONLY},
    {CLP_SHA512_REG_SHA512_VAULT_RD_STATUS, 1, READ_ONLY},
    {CLP_SHA512_REG_SHA512_KV_WR_STATUS, 1, READ_ONLY},
    {CLP_SHA512_REG_SHA512_KV_WR_CTRL, 1, READ_PROBE},
    {CLP_SHA256_REG_SHA256_BLOCK_0, 16, WRITE_ONLY},
    {CLP_SHA256_REG_SHA256_NAME_0, 2, READ_ONLY},
    {CLP_SHA256_REG_SHA256_VERSION_0, 2, READ_ONLY},
    {CLP_SHA256_REG_SHA256_STATUS, 1, READ_ONLY},
    {CLP_SHA256_REG_SHA256_DIGEST_0, 8, READ_ONLY},
    {CLP_DOE_REG_DOE_STATUS, 1, READ_ONLY},
    {CLP_AES_CLP_REG_AES_NAME_0, 2, READ_ONLY},
    {CLP_AES_CLP_REG_AES_VERSION_0, 2, READ_ONLY},
    {CLP_AES_CLP_REG_AES_KV_RD_KEY_STATUS, 1, READ_ONLY},
    {CLP_AES_CLP_REG_AES_KV_WR_STATUS, 1, READ_ONLY},
    {CLP_AES_CLP_REG_AES_KV_WR_CTRL, 1, READ_PROBE},
    {CLP_SHA3_SHA3_NAME_0, 2, READ_ONLY},
    {CLP_SHA3_SHA3_VERSION_0, 2, READ_ONLY},
    {CLP_SHA3_STATUS, 1, READ_ONLY},
    {CLP_SHA3_ERR_CODE, 1, READ_ONLY},
    {CLP_SHA3_CFG_REGWEN, 1, READ_ONLY},
    {CLP_SHA3_CMD, 1, READ_PROBE},
    {CLP_SHA3_SHA3_CTRL, 1, READ_PROBE},
    {CLP_AXI_DMA_REG_ID, 1, READ_ONLY},
    {CLP_AXI_DMA_REG_CAP, 1, READ_ONLY},
    {CLP_AXI_DMA_REG_STATUS0, 1, READ_ONLY},
    {CLP_AXI_DMA_REG_STATUS1, 1, READ_ONLY},
    {CLP_AXI_DMA_REG_CTRL, 1, READ_PROBE},
    {CLP_AXI_DMA_REG_BLOCK_SIZE, 1, READ_PROBE},
    {CLP_AXI_DMA_REG_SRC_ADDR_L, 1, READ_PROBE},
    {CLP_AXI_DMA_REG_SRC_ADDR_H, 1, READ_PROBE},
    {CLP_AXI_DMA_REG_DST_ADDR_L, 1, READ_PROBE},
    {CLP_AXI_DMA_REG_DST_ADDR_H, 1, READ_PROBE},
    {CLP_AXI_DMA_REG_BYTE_COUNT, 1, READ_PROBE},
    {CLP_SHA512_ACC_CSR_USER, 1, READ_ONLY},
    {CLP_SHA512_ACC_CSR_STATUS, 1, READ_ONLY},
    {CLP_SHA512_ACC_CSR_DIGEST_0, 16, READ_ONLY},
    {CLP_SHA512_ACC_CSR_MODE, 1, READ_PROBE},
    {CLP_SHA512_ACC_CSR_CONTROL, 1, READ_PROBE},
    {CLP_SHA512_ACC_CSR_START_ADDRESS, 1, READ_PROBE},
    {CLP_SHA512_ACC_CSR_DLEN, 1, READ_PROBE},
    {CLP_SHA512_ACC_CSR_EXECUTE, 1, READ_PROBE},
    {CLP_SOC_IFC_REG_STASH_BANK_STATUS, 1, READ_ONLY},
    {CLP_SOC_IFC_REG_CPTRA_TRNG_STATUS, 1, READ_PROBE},
    {CLP_SOC_IFC_REG_INTERNAL_TRACE_CTRL, 1, READ_PROBE},
};

static void check(uintptr_t addr, uint32_t expected) {
    uint32_t actual = lsu_read_32(addr);
    if (actual != expected) {
        VPRINTF(ERROR, "Register sweep addr=%x got=%x expected=%x\n", addr, actual, expected);
        SEND_STDOUT_CTRL(0x01);
        while (1);
    }
}

static void wait_ready(uintptr_t addr, uint32_t mask) {
    for (uint32_t poll = 0; poll < 100000; poll++)
        if ((lsu_read_32(addr) & mask) == mask)
            return;
    VPRINTF(ERROR, "Register sweep timed out waiting for READY at %x\n", addr);
    SEND_STDOUT_CTRL(0x01);
    while (1);
}

static void sweep(const reg_range_t *range) {
    static const uint32_t patterns[] = {0xffffffff, 0, 0xaaaaaaaa, 0x55555555, 0};
    for (uint32_t word = 0; word < range->words; word++) {
        uintptr_t addr = range->base + 4 * word;
        if (range->access == READ_PROBE) {
            (void) lsu_read_32(addr);
            continue;
        }
        uint32_t saved = lsu_read_32(addr);
        for (uint32_t pattern = 0; pattern < sizeof(patterns) / sizeof(patterns[0]); pattern++) {
            lsu_write_32(addr, patterns[pattern]);
            check(addr, range->access == READ_ONLY ? saved :
                        range->access == WRITE_ONLY ? 0 : patterns[pattern]);
        }
        lsu_write_32(addr, range->access == READ_ONLY ? 0 : saved);
        check(addr, range->access == WRITE_ONLY ? 0 : saved);
    }
}

void main(void) {
    wait_ready(CLP_ABR_REG_MLDSA_STATUS, ABR_REG_MLDSA_STATUS_READY_MASK);
    wait_ready(CLP_ECC_REG_ECC_STATUS, ECC_REG_ECC_STATUS_READY_MASK);
    wait_ready(CLP_HMAC_REG_HMAC512_STATUS, HMAC_REG_HMAC512_STATUS_READY_MASK);
    wait_ready(CLP_SHA512_REG_SHA512_STATUS, SHA512_REG_SHA512_STATUS_READY_MASK);
    wait_ready(CLP_SHA256_REG_SHA256_STATUS, SHA256_REG_SHA256_STATUS_READY_MASK);
    for (uint32_t range = 0; range < sizeof(ranges) / sizeof(ranges[0]); range++) {
        VPRINTF(LOW, "Register data/access sweep at %x (%u words)\n",
                ranges[range].base, ranges[range].words);
        sweep(&ranges[range]);
    }
    // Firmware cannot write stash data, including the unimplemented SS slots.
    const reg_range_t stash = {CLP_SOC_IFC_REG_STASH_BANK_SLOT_DATA_0, 208, READ_ONLY};
    sweep(&stash);
    if (lsu_read_32(CLP_SOC_IFC_REG_CPTRA_HW_CONFIG) & SOC_IFC_REG_CPTRA_HW_CONFIG_ITRNG_EN_MASK) {
        static const reg_range_t kat[] = {
            {CLP_ENTROPY_COMBINER_REG_KAT_MSG_0, 24, READ_PROBE},
            {CLP_ENTROPY_COMBINER_REG_COMBINER_NAME_0, 2, READ_ONLY},
            {CLP_ENTROPY_COMBINER_REG_COMBINER_VERSION_0, 2, READ_ONLY},
            {CLP_ENTROPY_COMBINER_REG_KAT_STATUS, 1, READ_ONLY},
            {CLP_ENTROPY_COMBINER_REG_KAT_DIGEST_0, 12, READ_ONLY},
            {CLP_ENTROPY_COMBINER_REG_KAT_MSG_LEN, 1, READ_PROBE},
        };
        for (uint32_t range = 0; range < sizeof(kat) / sizeof(kat[0]); range++)
            sweep(&kat[range]);
    }
    check(CLP_ABR_REG_MLDSA_STATUS, ABR_REG_MLDSA_STATUS_READY_MASK);
    check(CLP_ECC_REG_ECC_STATUS, ECC_REG_ECC_STATUS_READY_MASK);
    VPRINTF(LOW, "Register data/access sweep complete\n");
}
