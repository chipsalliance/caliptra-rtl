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
//----------------------------------------------------------------------
// smoke_test_entropy_combiner_kat
//
// Exercises the entropy_combiner's purpose-built SHA3-384 single-block KAT and
// its MuBi4 AHB_LOCK enforcement over the Caliptra internal AHB. This is
// independent of the ES/CSRNG datapath: the KAT hashes KAT_MSG directly through
// the same ot_sha3 core used for operational entropy combine, so it needs no
// entropy_src/CSRNG programming, no +CLP_ITRNG1_EN, and no combine_en strap. It
// therefore runs in the default caliptra_top_tb build (CALIPTRA_INTERNAL_TRNG,
// which instantiates the combiner).
//
// Part 1 - KAT: for each vector, program KAT_MSG[0..23] (ES0 low words then ES1
//   low words), set KAT_MSG_LEN=96, pulse KAT_CTRL.START, poll KAT_STATUS.VALID,
//   and compare KAT_DIGEST[0..11] against the golden SHA3-384(ES0||ES1). Golden
//   vectors are taken verbatim from tb/entropy_combiner_test_vectors.hex (the
//   same vectors checked behaviorally in entropy_combiner_tb.sv). Word 0 is the
//   least-significant 32 bits of each 384-bit field.
//
// Additional KATs check 8/48/88-byte prefixes of the byte-ramp vector and
// complementary patterns in all 24 write-only message words. Full-width RW
// KAT_MSG_LEN storage is swept without START, then restored to a valid length.
// Explicit zeroize is checked through status/length/digest scrub, a KAT over
// the cleared message window, and a successful nonzero recovery KAT.
//
// Part 2 - AHB_LOCK: after the KATs, set the W1S MuBi4 AHB_LOCK and verify
//   post-lock enforcement: KAT digest/status scrubbed to 0, KAT cannot run,
//   COMBINER_CTRL FIPS policy frozen, and the lock is sticky (cleared only by
//   reset). AHB_LOCK is not clearable in-sim, so this runs last.
//----------------------------------------------------------------------

#include <stdint.h>
#include <string.h>

#include "caliptra_defines.h"
#include "caliptra_isr.h"
#include "printf.h"
#include "riscv-csr.h"
#include "riscv_hw_if.h"

volatile uint32_t* stdout           = (uint32_t *)STDOUT;
volatile uint32_t  intr_count = 0;
volatile uint32_t  rst_count __attribute__((section(".dccm.persistent"))) = 0;
#ifdef CPT_VERBOSITY
enum printf_verbosity verbosity_g = CPT_VERBOSITY;
#else
enum printf_verbosity verbosity_g = LOW;
#endif

volatile caliptra_intr_received_s cptra_intr_rcv = {0};

// KAT window is a full 768-bit single block: 96 bytes = 12 x 64-bit beats.
#define KAT_MSG_LEN_BYTES     0x60
// MuBi4 AHB_LOCK codes: MuBi4False=unlocked (reset), MuBi4True=locked.
#define AHB_LOCK_UNLOCKED     0x9
#define AHB_LOCK_LOCKED       0x6
// COMBINER_CTRL.es_fips_policy values used for the freeze check (mask 0x3).
#define ES_FIPS_POLICY_ES0    0x1  // PRIMARY_ES0_ONLY (programmed before lock)
#define ES_FIPS_POLICY_ALT    0x2  // CONFIG_VALUE     (rejected after lock)

// entropy_combiner identity register reset values (from entropy_combiner_pkg.sv:
// ENTROPY_COMBINER_CORE_NAME="sha3comb"=64'h6d62636f_61337368,
// ENTROPY_COMBINER_CORE_VERSION="2.20"=64'h00000000_3032322e).
#define COMBINER_NAME_0_EXP    0x61337368
#define COMBINER_NAME_1_EXP    0x6d62636f
#define COMBINER_VERSION_0_EXP 0x3032322e
#define COMBINER_VERSION_1_EXP 0x00000000

#define NUM_KAT_VECTORS 5

// Golden KAT vectors from tb/entropy_combiner_test_vectors.hex, split into
// 32-bit words with word 0 = least-significant 32 bits of the 384-bit field.
//   A: ES0=0, ES1=0                      (baseline, full 768-bit block)
//   B: ES0 word0=1, ES1=0               (ES0-half ordering guard)
//   C: ES0=0, ES1 word0=1               (ES1-half ordering guard)
//   D: fully asymmetric byte-ramp       (intra-half word/byte ordering guard)
//   E: empty message (KAT_MSG_LEN=0)    (SHA3-384("") -> no beats fed)
// Per-vector KAT_MSG_LEN in bytes: 96 for A-D (full block), 0 for E (empty).
static const uint32_t kat_msg_len_bytes[NUM_KAT_VECTORS] = {
  KAT_MSG_LEN_BYTES, KAT_MSG_LEN_BYTES, KAT_MSG_LEN_BYTES, KAT_MSG_LEN_BYTES, 0x0
};
static const uint32_t kat_es0[NUM_KAT_VECTORS][12] = {
  { 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000,
    0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000 },
  { 0x00000001, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000,
    0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000 },
  { 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000,
    0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000 },
  { 0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c, 0x13121110, 0x17161514,
    0x1b1a1918, 0x1f1e1d1c, 0x23222120, 0x27262524, 0x2b2a2928, 0x2f2e2d2c },
  { 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000,
    0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000 },
};
static const uint32_t kat_es1[NUM_KAT_VECTORS][12] = {
  { 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000,
    0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000 },
  { 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000,
    0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000 },
  { 0x00000001, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000,
    0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000 },
  { 0x33323130, 0x37363534, 0x3b3a3938, 0x3f3e3d3c, 0x43424140, 0x47464544,
    0x4b4a4948, 0x4f4e4d4c, 0x53525150, 0x57565554, 0x5b5a5958, 0x5f5e5d5c },
  { 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000,
    0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000 },
};
static const uint32_t kat_digest[NUM_KAT_VECTORS][12] = {
  { 0x3f9645f1, 0x50f31c99, 0xe2980056, 0x63800b09, 0x0ea1501b, 0xc0a6226f,
    0x366425e0, 0x34c27ca8, 0xa014c0b4, 0x1d93b4b3, 0xb164bc4e, 0x5f83c342 },
  { 0x5178ea39, 0x35d4cab0, 0xfcc8815e, 0x279c4b82, 0xd2534c13, 0x14dba5b6,
    0x5f25544f, 0xef27d4e3, 0x261d6135, 0x159026b4, 0xc4b4ffdc, 0xc8498f63 },
  { 0x9aa7d72f, 0x9d30da3b, 0x7d91f1c8, 0xd1daff51, 0xa66d8268, 0xa32290b7,
    0x77eec90d, 0x8a9bb77e, 0x668dd7aa, 0xc4d2d741, 0xaf6f1897, 0x75bb7a63 },
  { 0x9766e2d6, 0xd4dc3f0a, 0x86da33a8, 0x9a179915, 0x69570b06, 0xb493e959,
    0x30298569, 0x238ce34e, 0x702a10c7, 0x68d5c484, 0x2355d9b1, 0xe77740d1 },
  // SHA3-384("") -- empty message, LSW-first (from hashlib.sha3_384(b'')).
  { 0x5ba7630c, 0x7d4f5e84, 0x857d1001, 0x85244c2e, 0xaa501ac5, 0x61fc94aa,
    0xbb715e99, 0x2a3a98ee, 0x313871c3, 0x47db4a26, 0xe0d16bfb, 0x04f0d558 },
};

// Independent offline goldens: hashlib.sha3_384(message).digest(), checked
// against OpenSSL dgst -sha3-384. Each group of four digest bytes is packed
// little-endian into one KAT_DIGEST word, as in the original vectors above.
// The partial messages are bytes 0..(length-1) from original vector D.
static const uint32_t kat_partial_len_bytes[] = { 8, 48, 88 };
static const uint32_t kat_partial_digest[3][12] = {
  { 0x25d33f4e, 0xe299a384, 0xb7175a63, 0xddd33a4b, 0xb07f825b, 0x882233d6,
    0x3d1009be, 0xbcee91c6, 0x7c3c08cf, 0xe1feeb6f, 0x6750290f, 0xc5a18db8 },
  { 0x955e86eb, 0x5fbd4735, 0x53158bc6, 0x3f1dcecb, 0x1161c746, 0xea81e86e,
    0x09e9621a, 0xb3ca3ba7, 0xc98e892a, 0x8e12d13f, 0x4103c68f, 0x5f2d2d9c },
  { 0xa6e9cbd4, 0x9fac7e0c, 0x13acb9bd, 0x8d0f2a44, 0x111b1449, 0x9e23f9d3,
    0x4a021823, 0xd2721c50, 0x54ca9edd, 0x7af9e701, 0x05f96975, 0xf0a814f4 },
};
// 96 bytes of 0xaa, then 96 bytes of 0x55: every bit in every message word
// toggles both ways across these KATs and the subsequent explicit zeroize.
static const uint32_t kat_msg_patterns[] = { 0xaaaaaaaa, 0x55555555 };
static const uint32_t kat_pattern_digest[2][12] = {
  { 0x4a067054, 0x9d5026e9, 0xc580c489, 0x6f96f608, 0xd65a9b04, 0x3952f451,
    0xed04e69e, 0x729b8816, 0xa0511ac5, 0x0e99397e, 0xe1e2666f, 0x60d1c837 },
  { 0x1a8c5e4f, 0xcc5e2adc, 0x87aa5cb5, 0x625b8d56, 0x62b47c7b, 0x59cb6154,
    0x0f6fffd7, 0xfd006c1c, 0x7ff61312, 0x0150a07f, 0xa9609af2, 0x55005834 },
};

// read data and compare against expected value. If there is no error, return 0
int read_and_compare(uint32_t addr, uint32_t exp_data) {
  uint32_t act_data;
  act_data = lsu_read_32(addr);
  if (act_data != exp_data) {
    VPRINTF(ERROR, "Got:%x Want:%x @%x\n", act_data, exp_data, addr);
    return 1;
  }
  return 0;
}

// poll a register until value read back matches expected value
void poll_reg(uint32_t addr, uint32_t expected_data) {
  uint32_t read_data;

  VPRINTF(LOW, "  - Polling addr=%x until it reads back %x...\n", addr,
         expected_data);
  do {
    read_data = lsu_read_32(addr);
  } while (read_data != expected_data);
}

// The entropy_combiner (and its AHB slave window) only exists in an
// internal-TRNG build (CALIPTRA_INTERNAL_TRNG). Without it caliptra_top ties the
// COMBINER responder's hreadyout low, so the very first combiner register access
// would never complete and this test would hang until the global simulation
// timeout instead of failing or skipping cleanly. CPTRA_HW_CONFIG.iTRNG_en is a
// direct proxy for that define and lives in the soc_ifc window, so it is
// readable even when the combiner is absent. Skip gracefully when it is clear,
// which lets this test sit in the generic L0 list that also runs against the
// non-internal-TRNG caliptra_top_tb build.
void end_sim_if_itrng_disabled() {
  uint32_t hw_cfg;
  hw_cfg = lsu_read_32(CLP_SOC_IFC_REG_CPTRA_HW_CONFIG);
  if (hw_cfg & SOC_IFC_REG_CPTRA_HW_CONFIG_ITRNG_EN_MASK) {
    VPRINTF(LOW, "Internal TRNG is enabled, running entropy combiner KAT\n");
  } else {
    VPRINTF(FATAL, "Internal TRNG is not enabled, skipping entropy combiner KAT\n");
    SEND_STDOUT_CTRL(0xFF);
    while (1)
      ;
  }
}

// Exercise all 32 storage bits, not just the controller's captured bits [6:0].
// Run only while IDLE, before the first KAT. These are storage tests, not
// supported hash lengths: never issue START until a legal length is restored.
int run_kat_msg_len_storage_test() {
  int error = 0;
  int i;
  static const uint32_t vals[] = {
    0xffffffff, 0x00000000, 0xaaaaaaaa, 0x55555555
  };

  VPRINTF(LOW, "\nSweeping full-width KAT_MSG_LEN storage without START\n");
  if (read_and_compare(CLP_ENTROPY_COMBINER_REG_KAT_STATUS, 0x0)) {
    return 1;
  }
  for (i = 0; i < (int)(sizeof(vals) / sizeof(vals[0])); i++) {
    lsu_write_32(CLP_ENTROPY_COMBINER_REG_KAT_MSG_LEN, vals[i]);
    error += read_and_compare(CLP_ENTROPY_COMBINER_REG_KAT_MSG_LEN, vals[i]);
    error += read_and_compare(CLP_ENTROPY_COMBINER_REG_KAT_STATUS, 0x0);
  }
  lsu_write_32(CLP_ENTROPY_COMBINER_REG_KAT_MSG_LEN, KAT_MSG_LEN_BYTES);
  error += read_and_compare(CLP_ENTROPY_COMBINER_REG_KAT_MSG_LEN,
                            KAT_MSG_LEN_BYTES);
  error += read_and_compare(CLP_ENTROPY_COMBINER_REG_KAT_STATUS, 0x0);
  return error;
}

// Hash the already-programmed write-only message window. msg_len must be a
// multiple of eight in 0..96. Also used to check the window after zeroize
// without overwriting it first. Returns error count.
int start_kat_and_check(const uint32_t exp_digest[12], uint32_t msg_len) {
  int error = 0;
  int i;

  lsu_write_32(CLP_ENTROPY_COMBINER_REG_KAT_MSG_LEN, msg_len);
  // KAT_MSG_LEN is SW-readable (sw=rw): confirm the (differing) length took.
  error += read_and_compare(CLP_ENTROPY_COMBINER_REG_KAT_MSG_LEN, msg_len);

  // START is a W1 single-pulse; it also clears any previous KAT_STATUS.VALID.
  lsu_write_32(CLP_ENTROPY_COMBINER_REG_KAT_CTRL,
               ENTROPY_COMBINER_REG_KAT_CTRL_START_MASK);

  // Completion: BUSY clears (0) and VALID sets (1) => status == VALID_MASK.
  poll_reg(CLP_ENTROPY_COMBINER_REG_KAT_STATUS,
           ENTROPY_COMBINER_REG_KAT_STATUS_VALID_MASK);

  for (i = 0; i < 12; i++) {
    error += read_and_compare(
        CLP_ENTROPY_COMBINER_REG_KAT_DIGEST_0 + (uint32_t)(4 * i),
        exp_digest[i]);
  }

  return error;
}

// Program one KAT vector, run it, and check the digest. KAT_MSG is write-only:
// validate its contents through the real SHA3 digest, never message readback.
int run_kat(const uint32_t es0[12], const uint32_t es1[12],
            const uint32_t exp_digest[12], uint32_t msg_len) {
  int i;

  // KAT_MSG[0..11] = ES0 low-word-first, KAT_MSG[12..23] = ES1 low-word-first,
  // matching the operational ES0||ES1 SHA3 feed.
  for (i = 0; i < 12; i++) {
    lsu_write_32(CLP_ENTROPY_COMBINER_REG_KAT_MSG_0 + (uint32_t)(4 * i), es0[i]);
  }
  for (i = 0; i < 12; i++) {
    lsu_write_32(CLP_ENTROPY_COMBINER_REG_KAT_MSG_0 + (uint32_t)(4 * (12 + i)),
                 es1[i]);
  }
  return start_kat_and_check(exp_digest, msg_len);
}

int run_kat_tests() {
  int error = 0;
  int v, i;
  uint32_t pattern_msg[12];

  VPRINTF(LOW, "\nEntropy Combiner SHA3-384 KAT\n");
  for (v = 0; v < NUM_KAT_VECTORS; v++) {
    VPRINTF(LOW, "  - KAT vector %d (msg_len=%d)\n", v, kat_msg_len_bytes[v]);
    error += run_kat(kat_es0[v], kat_es1[v], kat_digest[v], kat_msg_len_bytes[v]);
  }
  for (v = 0; v < (int)(sizeof(kat_partial_len_bytes) /
                         sizeof(kat_partial_len_bytes[0])); v++) {
    VPRINTF(LOW, "  - Byte-ramp KAT (msg_len=%d)\n", kat_partial_len_bytes[v]);
    error += run_kat(kat_es0[3], kat_es1[3], kat_partial_digest[v],
                     kat_partial_len_bytes[v]);
  }
  for (v = 0; v < (int)(sizeof(kat_msg_patterns) /
                         sizeof(kat_msg_patterns[0])); v++) {
    VPRINTF(LOW, "  - Full-window KAT pattern %x\n", kat_msg_patterns[v]);
    for (i = 0; i < 12; i++) {
      pattern_msg[i] = kat_msg_patterns[v];
    }
    error += run_kat(pattern_msg, pattern_msg, kat_pattern_digest[v],
                     KAT_MSG_LEN_BYTES);
  }
  return error;
}

int run_kat_zeroize_test() {
  int error = 0;
  int i;
  uint32_t ctrl;

  VPRINTF(LOW, "\nZeroizing KAT state and checking recovery\n");
  error += read_and_compare(CLP_ENTROPY_COMBINER_REG_KAT_STATUS,
                            ENTROPY_COMBINER_REG_KAT_STATUS_VALID_MASK);
  ctrl = lsu_read_32(CLP_ENTROPY_COMBINER_REG_COMBINER_CTRL);
  lsu_write_32(CLP_ENTROPY_COMBINER_REG_COMBINER_CTRL,
               ctrl | ENTROPY_COMBINER_REG_COMBINER_CTRL_ZEROIZE_MASK);
  poll_reg(CLP_ENTROPY_COMBINER_REG_KAT_STATUS, 0x0);
  error += read_and_compare(CLP_ENTROPY_COMBINER_REG_KAT_MSG_LEN, 0x0);
  for (i = 0; i < 12; i++) {
    error += read_and_compare(
        CLP_ENTROPY_COMBINER_REG_KAT_DIGEST_0 + (uint32_t)(4 * i), 0x0);
  }
  // ZEROIZE is a single pulse; the policy and unlocked state must survive it.
  error += read_and_compare(CLP_ENTROPY_COMBINER_REG_COMBINER_CTRL, ctrl);
  error += read_and_compare(CLP_ENTROPY_COMBINER_REG_AHB_LOCK, AHB_LOCK_UNLOCKED);

  // Do not rewrite KAT_MSG: a full-window zero-message digest proves all 24
  // write-only words were scrubbed, not just the internal digest/status.
  error += start_kat_and_check(kat_digest[0], KAT_MSG_LEN_BYTES);
  // Then prove a freshly programmed nonzero message still hashes correctly.
  error += run_kat(kat_es0[3], kat_es1[3], kat_digest[3], KAT_MSG_LEN_BYTES);
  return error;
}

// Read the entropy_combiner identity (NAME/VERSION) and FIPS-flag config
// (COMBINER_CTRL) registers and verify they read back their expected values.
// Note: the entropy_src blocks have no NAME/VERSION registers; the combiner does,
// and this is the combiner KAT test, so these are the combiner's identity regs.
int check_combiner_identity_and_fips() {
  int error = 0;
  uint32_t ctrl, pol, flag;

  VPRINTF(LOW, "\nReading entropy_combiner identity and FIPS-flag registers\n");
  error += read_and_compare(CLP_ENTROPY_COMBINER_REG_COMBINER_NAME_0,
                            COMBINER_NAME_0_EXP);
  error += read_and_compare(CLP_ENTROPY_COMBINER_REG_COMBINER_NAME_1,
                            COMBINER_NAME_1_EXP);
  error += read_and_compare(CLP_ENTROPY_COMBINER_REG_COMBINER_VERSION_0,
                            COMBINER_VERSION_0_EXP);
  error += read_and_compare(CLP_ENTROPY_COMBINER_REG_COMBINER_VERSION_1,
                            COMBINER_VERSION_1_EXP);

  // FIPS flag: COMBINER_CTRL.es_fips_policy[1:0] selects how the ES0/ES1 FIPS
  // flags combine; es_fips_cfg[8] is the FIPS flag value in CONFIG_VALUE policy.
  // At reset both are 0 (AND_OF_BOTH_ES policy, flag 0).
  ctrl = lsu_read_32(CLP_ENTROPY_COMBINER_REG_COMBINER_CTRL);
  pol  = ctrl & ENTROPY_COMBINER_REG_COMBINER_CTRL_ES_FIPS_POLICY_MASK;
  flag = (ctrl & ENTROPY_COMBINER_REG_COMBINER_CTRL_ES_FIPS_CFG_MASK) ? 1 : 0;
  VPRINTF(LOW, "  COMBINER_CTRL=%x (es_fips_policy=%x es_fips_flag=%x)\n", ctrl,
          pol, flag);
  if (ctrl != 0x0) {
    VPRINTF(ERROR, "  COMBINER_CTRL reset FIPS flag not 0: %x\n", ctrl);
    error += 1;
  }
  return error;
}

// Exercise COMBINER_CTRL.es_fips_policy / es_fips_cfg with several values while
// UNLOCKED, verifying each reads back. This proves the combine-policy config
// register is writable with different values. es_fips_policy selects how the two
// ES FIPS bits merge: 0=AND_OF_BOTH_ES (reset), 1=PRIMARY_ES0_ONLY,
// 2=CONFIG_VALUE (uses es_fips_cfg), 3=reserved (RTL treats as AND_OF_BOTH_ES but
// the register still stores 3). es_fips_cfg[8] is the FIPS flag used under
// CONFIG_VALUE. Leaves COMBINER_CTRL at the reset default so the lock test starts
// from a known state.
int run_combiner_ctrl_policy_test() {
  int error = 0;
  int i;
  static const uint32_t vals[] = {
    0x000,  // es_fips_policy=AND_OF_BOTH_ES, es_fips_cfg=0
    0x001,  // es_fips_policy=PRIMARY_ES0_ONLY
    0x002,  // es_fips_policy=CONFIG_VALUE, es_fips_cfg=0
    0x003,  // es_fips_policy=reserved
    0x100,  // es_fips_policy=AND_OF_BOTH_ES, es_fips_cfg=1 (FIPS flag)
    0x102,  // es_fips_policy=CONFIG_VALUE, es_fips_cfg=1
  };

  VPRINTF(LOW, "\nSweeping COMBINER_CTRL es_fips_policy/es_fips_cfg (unlocked)\n");
  for (i = 0; i < (int)(sizeof(vals) / sizeof(vals[0])); i++) {
    lsu_write_32(CLP_ENTROPY_COMBINER_REG_COMBINER_CTRL, vals[i]);
    error += read_and_compare(CLP_ENTROPY_COMBINER_REG_COMBINER_CTRL, vals[i]);
  }

  // Restore reset default (AND_OF_BOTH_ES, flag 0).
  lsu_write_32(CLP_ENTROPY_COMBINER_REG_COMBINER_CTRL, 0x0);
  error += read_and_compare(CLP_ENTROPY_COMBINER_REG_COMBINER_CTRL, 0x0);
  return error;
}

int run_ahb_lock_test() {
  int error = 0;
  int i;
  uint32_t status;

  VPRINTF(LOW, "\nEntropy Combiner AHB_LOCK Enforcement Test\n");

  // 1. Pre-lock sanity: AHB_LOCK reads unlocked (MuBi4False).
  error += read_and_compare(CLP_ENTROPY_COMBINER_REG_AHB_LOCK, AHB_LOCK_UNLOCKED);

  // 2. Program a FIPS policy while unlocked; it must take (swwe = !lock).
  lsu_write_32(CLP_ENTROPY_COMBINER_REG_COMBINER_CTRL, ES_FIPS_POLICY_ES0);
  error += read_and_compare(CLP_ENTROPY_COMBINER_REG_COMBINER_CTRL,
                            ES_FIPS_POLICY_ES0);

  // 3. Lock: write MuBi4True.
  lsu_write_32(CLP_ENTROPY_COMBINER_REG_AHB_LOCK, AHB_LOCK_LOCKED);

  // 4. Confirm locked.
  error += read_and_compare(CLP_ENTROPY_COMBINER_REG_AHB_LOCK, AHB_LOCK_LOCKED);

  // 5a. KAT state scrubbed: every KAT_DIGEST word and KAT_STATUS read 0.
  for (i = 0; i < 12; i++) {
    error += read_and_compare(
        CLP_ENTROPY_COMBINER_REG_KAT_DIGEST_0 + (uint32_t)(4 * i), 0x0);
  }
  error += read_and_compare(CLP_ENTROPY_COMBINER_REG_KAT_STATUS, 0x0);

  // 5b. KAT cannot run while locked: program a fresh message and pulse START;
  //     KAT_STATUS must never go busy/valid and KAT_DIGEST must stay 0.
  for (i = 0; i < 24; i++) {
    lsu_write_32(CLP_ENTROPY_COMBINER_REG_KAT_MSG_0 + (uint32_t)(4 * i),
                 0xA5A5A5A5);
  }
  lsu_write_32(CLP_ENTROPY_COMBINER_REG_KAT_MSG_LEN, KAT_MSG_LEN_BYTES);
  lsu_write_32(CLP_ENTROPY_COMBINER_REG_KAT_CTRL,
               ENTROPY_COMBINER_REG_KAT_CTRL_START_MASK);
  for (i = 0; i < 32; i++) {
    status = lsu_read_32(CLP_ENTROPY_COMBINER_REG_KAT_STATUS);
    if (status != 0x0) {
      VPRINTF(ERROR, "KAT ran while locked: KAT_STATUS=%x\n", status);
      error += 1;
      break;
    }
  }
  for (i = 0; i < 12; i++) {
    error += read_and_compare(
        CLP_ENTROPY_COMBINER_REG_KAT_DIGEST_0 + (uint32_t)(4 * i), 0x0);
  }

  // 5c. FIPS policy frozen: a write to a different value must be rejected.
  lsu_write_32(CLP_ENTROPY_COMBINER_REG_COMBINER_CTRL, ES_FIPS_POLICY_ALT);
  error += read_and_compare(CLP_ENTROPY_COMBINER_REG_COMBINER_CTRL,
                            ES_FIPS_POLICY_ES0);

  // 5d. Lock sticky: an unlock attempt must be ignored (W1S, clears on reset).
  lsu_write_32(CLP_ENTROPY_COMBINER_REG_AHB_LOCK, AHB_LOCK_UNLOCKED);
  error += read_and_compare(CLP_ENTROPY_COMBINER_REG_AHB_LOCK, AHB_LOCK_LOCKED);

  // 6. COMBINER_STATUS is a read-only strap mirror, still readable after lock.
  status = lsu_read_32(CLP_ENTROPY_COMBINER_REG_COMBINER_STATUS);
  VPRINTF(LOW, "COMBINER_STATUS=%x (combine_en=%x)\n", status,
          status & ENTROPY_COMBINER_REG_COMBINER_STATUS_COMBINE_EN_MASK);

  return error;
}

void main() {
  int error = 0;

  VPRINTF(LOW, "----------------------------------------\n");
  VPRINTF(LOW, " Entropy Combiner KAT + AHB_LOCK Test \n");
  VPRINTF(LOW, "----------------------------------------\n");

  // Read the combiner identity + FIPS-flag registers first (before the KAT
  // programs COMBINER_CTRL in the lock test), then sweep length storage without
  // START, run the KATs and zeroize/recovery, and sweep COMBINER_CTRL policy
  // values (all while unlocked). The AHB lock is sticky until reset, so the
  // lock enforcement test must run last.
  //
  // Must run before any combiner register access: in a non-internal-TRNG build
  // the combiner is absent and its AHB window never completes a transfer.
  end_sim_if_itrng_disabled();

  error += check_combiner_identity_and_fips();
  error += run_kat_msg_len_storage_test();
  error += run_kat_tests();
  error += run_kat_zeroize_test();
  error += run_combiner_ctrl_policy_test();
  error += run_ahb_lock_test();

  if (error > 0) {
    VPRINTF(ERROR, "Error: %d\n", error);
    SEND_STDOUT_CTRL(0x1);
  } else {
    VPRINTF(LOW, "Entropy combiner KAT and AHB_LOCK checks passed\n");
    SEND_STDOUT_CTRL(0xff);
  }
}
