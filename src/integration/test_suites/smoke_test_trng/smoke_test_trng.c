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

static const uint32_t csrng_seed[] = {
  0x73BEC010, 0x9262474c, 0x16a30f76, 0x531b51de,
  0x2ee494e5, 0xdfec9db3, 0xcb7a879d, 0x5600419c,
  0xca79b0b0, 0xdda33b5c, 0xa468649e, 0xdf5d73fa,
};
static const uint32_t csrng_first_block[] = {
  0x378FCA1E, 0xcf763d08, 0x17166e90, 0x0b165308,
};
#define CSRNG_CTRL_ENABLED 0x9666u
#define CSRNG_CTRL_DISABLED 0x9999u
#define CSRNG_CMD_DONE (CSRNG_REG_SW_CMD_STS_CMD_RDY_MASK | CSRNG_REG_SW_CMD_STS_CMD_ACK_MASK)

static uint32_t read_reg(uint32_t addr) {
  // Volatile alone allows consecutive nonblocking loads, violating rePulse.
  __asm__ volatile ("fence iorw,iorw" ::: "memory");
  uint32_t data = lsu_read_32(addr);
  __asm__ volatile ("fence iorw,iorw" ::: "memory");
  return data;
}

// read data and compare against expected value. If there is no error, return 0
int read_and_compare(uint32_t addr, uint32_t exp_data) {
  uint32_t act_data;
  act_data = read_reg(addr);
  if (act_data != exp_data) {
    VPRINTF(ERROR, "Got:%x Want: %x", act_data, exp_data);
    return 1;
  }
  return 0;
}

// poll a register until value read back matches expected value
void poll_reg(uint32_t addr, uint32_t expected_data) {
  uint32_t read_data;

  VPRINTF(LOW, "  - Polling addr=%x until it reads back %x...\n", addr,
         expected_data);
  for (uint32_t attempt = 0; attempt < 100000; attempt++) {
    read_data = read_reg(addr);
    if (read_data == expected_data)
      return;
  }
  VPRINTF(FATAL, "Timeout addr=%x got=%x expected=%x\n", addr, read_data, expected_data);
  SEND_STDOUT_CTRL(0x1);
  while (1);
}

void end_sim_if_itrng_disabled() {
  uint32_t hw_cfg;
  hw_cfg = read_reg(CLP_SOC_IFC_REG_CPTRA_HW_CONFIG);
  if (hw_cfg & SOC_IFC_REG_CPTRA_HW_CONFIG_ITRNG_EN_MASK) {
    VPRINTF(LOW, "Internal TRNG is enabled, running TRNG smoke test\n");
  } else {
    VPRINTF(FATAL, "Internal TRNG is not enabled, skipping TRNG smoke test\n");
    SEND_STDOUT_CTRL(0xFF);
    while (1)
      ;
  }
}

void enable_csrng() {
  uint32_t read_data;
  VPRINTF(LOW, "Enabling entropy_src\n");
  lsu_write_32(CLP_ENTROPY_SRC_REG_CONF, 0x0999999);
  lsu_write_32(CLP_ENTROPY_SRC_REG_MODULE_ENABLE, 0x6);

  VPRINTF(LOW, "Enabling csrng\n");
  lsu_write_32(CLP_CSRNG_REG_CTRL, CSRNG_CTRL_ENABLED);
  lsu_write_32(CLP_CSRNG_REG_CMD_REQ, 0x901);

  VPRINTF(LOW, "  - Waiting for boot done...\n");

  poll_reg(CLP_ENTROPY_SRC_REG_DEBUG_STATUS,
           ENTROPY_SRC_REG_DEBUG_STATUS_MAIN_SM_BOOT_DONE_MASK);
}

int run_entropy_source_seed_test() {
  uint32_t read_data;
  int error = 0;

  VPRINTF(LOW, "\nEntropy Source Seed Test\n");

  VPRINTF(LOW, "Instantiate Command\n");
  lsu_write_32(CLP_CSRNG_REG_CMD_REQ, 0x1003);

  VPRINTF(LOW, "  - Waiting for csrng to generate bits ...\n");
  poll_reg(CLP_CSRNG_REG_GENBITS_VLD, CSRNG_REG_GENBITS_VLD_GENBITS_VLD_MASK);

  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0x15eb2a44);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0x310851dd);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0xba1365ab);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0x4c7322f4);

  return error;
}

int run_smoke_test() {
  int error = 0;

  VPRINTF(LOW, "\nTRNG Smoke Test\n");

  VPRINTF(LOW, "Uninitiate Command\n");
  lsu_write_32(CLP_CSRNG_REG_CMD_REQ, 0x905);

  poll_reg(CLP_CSRNG_REG_SW_CMD_STS, CSRNG_REG_SW_CMD_STS_CMD_RDY_MASK | CSRNG_REG_SW_CMD_STS_CMD_ACK_MASK);

  VPRINTF(LOW, "Initiate Command - Writing 48B of seed\n");
  lsu_write_32(CLP_CSRNG_REG_CMD_REQ, 0x06C1);
  for (uint32_t index = 0; index < sizeof(csrng_seed) / sizeof(csrng_seed[0]); index++)
    lsu_write_32(CLP_CSRNG_REG_CMD_REQ, csrng_seed[index]);

  poll_reg(CLP_CSRNG_REG_SW_CMD_STS, CSRNG_REG_SW_CMD_STS_CMD_RDY_MASK | CSRNG_REG_SW_CMD_STS_CMD_ACK_MASK);

  VPRINTF(LOW, "Generate Command - 512b\n");
  lsu_write_32(CLP_CSRNG_REG_CMD_REQ, 0x4903);
  poll_reg(CLP_CSRNG_REG_GENBITS_VLD, CSRNG_REG_GENBITS_VLD_GENBITS_VLD_MASK);

  for (uint32_t index = 0; index < 4; index++)
    error += read_and_compare(CLP_CSRNG_REG_GENBITS, csrng_first_block[index]);

  poll_reg(CLP_CSRNG_REG_GENBITS_VLD, CSRNG_REG_GENBITS_VLD_GENBITS_VLD_MASK);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0x359fbe3e);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0xa69B1Bf1);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0x14117211);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0xc01a0839);

  poll_reg(CLP_CSRNG_REG_GENBITS_VLD, CSRNG_REG_GENBITS_VLD_GENBITS_VLD_MASK);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0x58d7e45d);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0xc5e00eb8);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0xce7ab38f);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0x6e48e546);

  poll_reg(CLP_CSRNG_REG_GENBITS_VLD, CSRNG_REG_GENBITS_VLD_GENBITS_VLD_MASK);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0x49de93f9);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0x88A65Ec7);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0xc58a553e);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0x5d6e1012);

  poll_reg(CLP_CSRNG_REG_SW_CMD_STS, CSRNG_REG_SW_CMD_STS_CMD_RDY_MASK | CSRNG_REG_SW_CMD_STS_CMD_ACK_MASK);

  VPRINTF(LOW, "Generate Command - 512b\n");
  lsu_write_32(CLP_CSRNG_REG_CMD_REQ, 0x4903);
  poll_reg(CLP_CSRNG_REG_GENBITS_VLD, CSRNG_REG_GENBITS_VLD_GENBITS_VLD_MASK);

  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0xe48bb8cb);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0x1012c84c);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0x5af8a7f1);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0xd1c07cd9);

  poll_reg(CLP_CSRNG_REG_GENBITS_VLD, CSRNG_REG_GENBITS_VLD_GENBITS_VLD_MASK);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0xdf82ab22);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0x771c619b);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0xd40fccb1);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0x87189e99);

  poll_reg(CLP_CSRNG_REG_GENBITS_VLD, CSRNG_REG_GENBITS_VLD_GENBITS_VLD_MASK);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0x510494b3);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0x64f7ac0c);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0x2581f391);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0x80b1dc2f);

  poll_reg(CLP_CSRNG_REG_GENBITS_VLD, CSRNG_REG_GENBITS_VLD_GENBITS_VLD_MASK);

  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0x793e01c5);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0x87b107ae);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0xdb17514c);
  error += read_and_compare(CLP_CSRNG_REG_GENBITS, 0xa43c41b7);

  poll_reg(CLP_CSRNG_REG_SW_CMD_STS, CSRNG_REG_SW_CMD_STS_CMD_RDY_MASK | CSRNG_REG_SW_CMD_STS_CMD_ACK_MASK);

  return error;
}

static void csrng_command(uint32_t command, const uint32_t *data, uint32_t words) {
  lsu_write_32(CLP_CSRNG_REG_CMD_REQ, command);
  for (uint32_t index = 0; index < words; index++)
    lsu_write_32(CLP_CSRNG_REG_CMD_REQ, data[index]);
}

static int run_additional_input_test(void) {
  // AES-256 CTR_DRBG reference outputs, in GENBITS least-significant-word order.
  static const uint32_t expected[4][16] = {
    {0x3fb6efa3, 0xd3370cf5, 0x62b273f1, 0xc1ad4a2d,
     0x2f89d418, 0xa1da1764, 0xd6bda4a6, 0xe2cdf367,
     0xb6661291, 0xa9b2322f, 0x885894d3, 0x6dadd416,
     0xb2f55927, 0x0f056c2e, 0xef2bdaec, 0x4600cd1f},
    {0x19cd993c, 0x7b9ca178, 0x313272d2, 0x2004af69,
     0x856cf32e, 0xd19695af, 0x69caea05, 0xe1b82fee,
     0x53dd0cca, 0x98f9a2ec, 0xea2a2282, 0xe936aac6,
     0x1befd9ff, 0x5d9d3a7f, 0x6fcfc181, 0xee6b1bd4},
    {0xe5d3f3bc, 0x3567970c, 0xad13dce2, 0x46e2a4aa,
     0x7cc0f3ae, 0xad2f4886, 0x847a91c4, 0x43ae3aad,
     0x8d53527e, 0xa103d19b, 0xbb937dfe, 0xe4b10e31,
     0x2e218f4f, 0x8dd83ff3, 0x15a4fb04, 0x49183898},
    {0xf9cb8354, 0x6f9d26cb, 0x1a600a5b, 0x7f83642c,
     0x10fd1a4b, 0x3a376046, 0x8f5acf37, 0xf3231c85,
     0xce20b230, 0xa6b2d755, 0xf59dc680, 0x89b2607b,
     0x0f5a6336, 0x2ab0a857, 0x59d7103f, 0xa2bc11e9}
  };
  static const uint32_t patterns[] = {UINT32_MAX, 0xaaaaaaaa, 0x55555555, 0};
  uint32_t data[12];
  int error = 0;
  VPRINTF(LOW, "CSRNG additional input, update and software reseed\n");
  csrng_command(0x905, 0, 0);
  poll_reg(CLP_CSRNG_REG_SW_CMD_STS, CSRNG_CMD_DONE);
  csrng_command(0x6c1, csrng_seed, 12);
  poll_reg(CLP_CSRNG_REG_SW_CMD_STS, CSRNG_CMD_DONE);
  for (uint32_t phase = 0; phase < 4; phase++) {
    for (uint32_t index = 0; index < 12; index++)
      data[index] = patterns[phase];
    if (phase == 1 || phase == 2) {
      // flag0=MuBi4True bypasses entropy only for the reseed command.
      csrng_command(phase == 1 ? 0x9c4 : 0x6c2, data, 12);
      poll_reg(CLP_CSRNG_REG_SW_CMD_STS, CSRNG_CMD_DONE);
      if (phase == 2)
        error += read_and_compare(CLP_CSRNG_REG_RESEED_COUNTER_2, 0);
      csrng_command(0x4903, 0, 0);
    } else {
      csrng_command(0x49c3, data, 12);
    }
    for (uint32_t block = 0; block < 4; block++) {
      poll_reg(CLP_CSRNG_REG_GENBITS_VLD, CSRNG_REG_GENBITS_VLD_GENBITS_VLD_MASK);
      for (uint32_t word = 0; word < 4; word++)
        error += read_and_compare(CLP_CSRNG_REG_GENBITS, expected[phase][4 * block + word]);
    }
    poll_reg(CLP_CSRNG_REG_SW_CMD_STS, CSRNG_CMD_DONE);
  }
  return error;
}

static int select_state(uint32_t instance) {
  lsu_write_32(CLP_CSRNG_REG_INT_STATE_NUM, instance);
  return read_and_compare(CLP_CSRNG_REG_INT_STATE_NUM, instance);
}

static int check_internal_state(uint32_t expected_flags) {
  uint32_t snapshot[14];
  uint32_t read_enable = read_reg(CLP_CSRNG_REG_INT_STATE_READ_ENABLE);
  int error = select_state(2);
  for (uint32_t index = 0; index < 14; index++)
    snapshot[index] = read_reg(CLP_CSRNG_REG_INT_STATE_VAL);
  error += read_and_compare(CLP_CSRNG_REG_RESEED_COUNTER_2, snapshot[0]);
  if (snapshot[0] == 0 || snapshot[13] != expected_flags) {
    VPRINTF(ERROR, "Invalid CSRNG software state counter=%x flags=%x\n",
            snapshot[0], snapshot[13]);
    error++;
  }
  error += select_state(2);
  for (uint32_t index = 0; index < 14; index++)
    error += read_and_compare(CLP_CSRNG_REG_INT_STATE_VAL, snapshot[index]);
  lsu_write_32(CLP_CSRNG_REG_INT_STATE_READ_ENABLE, 0);
  error += read_and_compare(CLP_CSRNG_REG_INT_STATE_READ_ENABLE, 0);
  error += select_state(2);
  for (uint32_t index = 0; index < 14; index++)
    error += read_and_compare(CLP_CSRNG_REG_INT_STATE_VAL, 0);
  lsu_write_32(CLP_CSRNG_REG_INT_STATE_READ_ENABLE, read_enable);
  error += read_and_compare(CLP_CSRNG_REG_INT_STATE_READ_ENABLE, read_enable);
  error += select_state(2);
  for (uint32_t index = 0; index < 14; index++)
    error += read_and_compare(CLP_CSRNG_REG_INT_STATE_VAL, snapshot[index]);
  error += select_state(15);
  for (uint32_t index = 0; index < 14; index++)
    error += read_and_compare(CLP_CSRNG_REG_INT_STATE_VAL, 0);
  return error;
}

static int run_register_contract_test(void) {
  uint32_t ctrl = read_reg(CLP_CSRNG_REG_CTRL);
  uint32_t interval = read_reg(CLP_CSRNG_REG_RESEED_INTERVAL);
  uint32_t intr_enable = read_reg(CLP_CSRNG_REG_INTERRUPT_ENABLE);
  uint32_t selector = read_reg(CLP_CSRNG_REG_INT_STATE_NUM);
  uint32_t fips_force = read_reg(CLP_CSRNG_REG_FIPS_FORCE);
  int error = 0;

  VPRINTF(LOW, "CSRNG register, state-read and FIPS contracts\n");
  lsu_write_32(CLP_CSRNG_REG_RESEED_INTERVAL, 0xa55a3cc3);
  error += read_and_compare(CLP_CSRNG_REG_RESEED_INTERVAL, 0xa55a3cc3);
  lsu_write_32(CLP_CSRNG_REG_RESEED_INTERVAL, 0x5aa5c33c);
  error += read_and_compare(CLP_CSRNG_REG_RESEED_INTERVAL, 0x5aa5c33c);
  lsu_write_32(CLP_CSRNG_REG_RESEED_INTERVAL, interval);
  error += read_and_compare(CLP_CSRNG_REG_RESEED_INTERVAL, interval);
  error += check_internal_state(1);

  lsu_write_32(CLP_CSRNG_REG_INTERRUPT_ENABLE, 0x5);
  error += read_and_compare(CLP_CSRNG_REG_INTERRUPT_ENABLE, 0x5);
  lsu_write_32(CLP_CSRNG_REG_INTERRUPT_ENABLE, 0xa);
  error += read_and_compare(CLP_CSRNG_REG_INTERRUPT_ENABLE, 0xa);
  lsu_write_32(CLP_CSRNG_REG_INTERRUPT_STATE, 0xf);
  poll_reg(CLP_CSRNG_REG_INTERRUPT_STATE, 0);
  for (uint32_t mask = 1; mask <= 8; mask <<= 1) {
    lsu_write_32(CLP_CSRNG_REG_INTERRUPT_TEST, mask);
    poll_reg(CLP_CSRNG_REG_INTERRUPT_STATE, mask);
    lsu_write_32(CLP_CSRNG_REG_INTERRUPT_STATE, mask);
    poll_reg(CLP_CSRNG_REG_INTERRUPT_STATE, 0);
  }

  lsu_write_32(CLP_CSRNG_REG_CMD_REQ, 0x905);
  poll_reg(CLP_CSRNG_REG_SW_CMD_STS, CSRNG_CMD_DONE);
  error += read_and_compare(CLP_CSRNG_REG_RESEED_COUNTER_2, 0);
  lsu_write_32(CLP_CSRNG_REG_CTRL, CSRNG_CTRL_DISABLED);
  poll_reg(CLP_CSRNG_REG_GENBITS_VLD, 0);
  lsu_write_32(CLP_CSRNG_REG_FIPS_FORCE, 0x4);
  error += read_and_compare(CLP_CSRNG_REG_FIPS_FORCE, 0x4);
  lsu_write_32(CLP_CSRNG_REG_CTRL, 0x6666);
  error += read_and_compare(CLP_CSRNG_REG_CTRL, 0x6666);
  lsu_write_32(CLP_CSRNG_REG_CMD_REQ, 0x6c1);
  for (uint32_t index = 0; index < sizeof(csrng_seed) / sizeof(csrng_seed[0]); index++)
    lsu_write_32(CLP_CSRNG_REG_CMD_REQ, csrng_seed[index]);
  poll_reg(CLP_CSRNG_REG_SW_CMD_STS, CSRNG_CMD_DONE);
  lsu_write_32(CLP_CSRNG_REG_CMD_REQ, 0x1903);
  poll_reg(CLP_CSRNG_REG_GENBITS_VLD,
           CSRNG_REG_GENBITS_VLD_GENBITS_VLD_MASK | CSRNG_REG_GENBITS_VLD_GENBITS_FIPS_MASK);
  for (uint32_t index = 0; index < 4; index++)
    error += read_and_compare(CLP_CSRNG_REG_GENBITS, csrng_first_block[index]);
  poll_reg(CLP_CSRNG_REG_SW_CMD_STS, CSRNG_CMD_DONE);
  poll_reg(CLP_CSRNG_REG_GENBITS_VLD, CSRNG_REG_GENBITS_VLD_GENBITS_FIPS_MASK);
  error += check_internal_state(3);
  lsu_write_32(CLP_CSRNG_REG_CMD_REQ, 0x905);
  poll_reg(CLP_CSRNG_REG_SW_CMD_STS, CSRNG_CMD_DONE);
  lsu_write_32(CLP_CSRNG_REG_CTRL, CSRNG_CTRL_DISABLED);
  poll_reg(CLP_CSRNG_REG_GENBITS_VLD, 0);
  lsu_write_32(CLP_CSRNG_REG_FIPS_FORCE, fips_force);
  error += read_and_compare(CLP_CSRNG_REG_FIPS_FORCE, fips_force);
  error += select_state(selector);
  lsu_write_32(CLP_CSRNG_REG_INTERRUPT_ENABLE, intr_enable);
  error += read_and_compare(CLP_CSRNG_REG_INTERRUPT_ENABLE, intr_enable);
  lsu_write_32(CLP_CSRNG_REG_CTRL, ctrl);
  error += read_and_compare(CLP_CSRNG_REG_CTRL, ctrl);
  return error;
}

static int run_error_notification_test(void) {
  static const uint32_t selectors[] = {
    2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 28, 29, 30, 2,
  };
  uint32_t expected = 0;
  int error = read_and_compare(CLP_CSRNG_REG_ERR_CODE, 0);
  VPRINTF(LOW, "CSRNG FIFO notification checks (after all crypto)\n");
  lsu_write_32(CLP_CSRNG_REG_INTERRUPT_STATE, 0xf);
  poll_reg(CLP_CSRNG_REG_INTERRUPT_STATE, 0);
  // These public FIFO error pulses do not assert the local FSM escalation input.
  for (uint32_t index = 0; index < sizeof(selectors) / sizeof(selectors[0]); index++) {
    uint32_t selector = selectors[index];
    lsu_write_32(CLP_CSRNG_REG_ERR_CODE_TEST, selector);
    error += read_and_compare(CLP_CSRNG_REG_ERR_CODE_TEST, selector);
    expected |= 1u << selector;
    poll_reg(CLP_CSRNG_REG_ERR_CODE, expected);
    poll_reg(CLP_CSRNG_REG_INTERRUPT_STATE,
             CSRNG_REG_INTERRUPT_STATE_CS_FATAL_ERR_MASK);
    lsu_write_32(CLP_CSRNG_REG_INTERRUPT_STATE,
                 CSRNG_REG_INTERRUPT_STATE_CS_FATAL_ERR_MASK);
    poll_reg(CLP_CSRNG_REG_INTERRUPT_STATE, 0);
  }
  return error;
}

void main() {
  int error = 0;

  VPRINTF(LOW, "---------------------------\n");
  VPRINTF(LOW, " TRNG Smoke Test \n");
  VPRINTF(LOW, "---------------------------\n");

  end_sim_if_itrng_disabled();
  enable_csrng();
  error += run_entropy_source_seed_test();
  if (error > 0) VPRINTF(ERROR, "Error: %d\n", error);
  error += run_smoke_test();
  if (error > 0) VPRINTF(ERROR, "Error: %d\n", error);
  error += run_additional_input_test();
  error += run_register_contract_test();
  error += run_error_notification_test();

  // End the sim in failure
  if (error > 0) SEND_STDOUT_CTRL(0x1);
}
