// Copyright lowRISC contributors (OpenTitan project).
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

#include "caliptra_isr.h"
#include "printf.h"
#include "sha3.h"
#include <string.h>

#ifdef CPT_VERBOSITY
  enum printf_verbosity verbosity_g = CPT_VERBOSITY;
#else
  enum printf_verbosity verbosity_g = LOW;
#endif
volatile uint32_t* stdout           = (uint32_t *)STDOUT;
volatile uint32_t  intr_count       = 0;

volatile caliptra_intr_received_s cptra_intr_rcv = {0};

// Essentially a retry count to check whether the interrupt is fired.
#define INTERRUPT_TIMEOUT (100)

static void check_value(uint32_t actual, uint32_t expected) {
    if (actual != expected) {
        VPRINTF(ERROR, "SHA3 interrupt check: got 0x%x want 0x%x\n", actual, expected);
        SEND_STDOUT_CTRL(0x1);
        while (1);
    }
}

static void check_error_and_ack(uint32_t expected) {
    for (unsigned i = 0; i < INTERRUPT_TIMEOUT; ++i) {
        if (cptra_intr_rcv.sha3_error & KMAC_INTR_STATE_KMAC_ERR_MASK) {
            break;
        }
    }
    check_value(cptra_intr_rcv.sha3_error & KMAC_INTR_STATE_KMAC_ERR_MASK,
                KMAC_INTR_STATE_KMAC_ERR_MASK);
    // ERR_CODE is latched until the next error, not cleared by ERR_PROCESSED.
    check_value(lsu_read_32(CLP_KMAC_ERR_CODE), expected);
    check_value(lsu_read_32(CLP_KMAC_STATUS),
                KMAC_STATUS_SHA3_IDLE_MASK | KMAC_STATUS_FIFO_EMPTY_MASK);
    check_value(lsu_read_32(CLP_KMAC_CFG_REGWEN), 1);
    // The existing ISR must have acknowledged BOTH KMAC and wrapper status.
    check_value(lsu_read_32(CLP_KMAC_INTR_STATE) & KMAC_INTR_STATE_KMAC_ERR_MASK, 0);
    check_value(lsu_read_32(CLP_SHA3_INTR_BLOCK_RF_ERROR_INTERNAL_INTR_R) &
                SHA3_INTR_BLOCK_RF_ERROR_INTERNAL_INTR_R_SHA3_ERROR_STS_MASK, 0);
    lsu_write_32(CLP_KMAC_CMD, KMAC_CMD_ERR_PROCESSED_MASK);
    check_value(lsu_read_32(CLP_KMAC_CMD), 0);
    cptra_intr_rcv.sha3_error = 0;
}

static void run_recovery_hash(void) {
    // Require a fresh DONE IRQ and a complete known digest after every rejection.
    // Aligned "abcd" keeps all driver FIFO stores within the word-only contract.
    const uint8_t message[4] __attribute__((aligned(4))) = {'a', 'b', 'c', 'd'};
    const uint32_t expected[DIGEST_LEN_SHA3_256] = {
        0x94126f6f, 0x2c0d5971, 0x814c8091, 0xcd50572b,
        0xb7dfcb44, 0xc4418523, 0x2beae151, 0x773119c0
    };
    uint32_t digest[DIGEST_LEN_SHA3_256];
    dif_kmac_operation_state_t operation_state;
    cptra_intr_rcv.sha3_notif = 0;
    lsu_write_32(CLP_KMAC_INTR_STATE, KMAC_INTR_STATE_KMAC_DONE_MASK);
    lsu_write_32(CLP_KMAC_INTR_ENABLE,
                 KMAC_INTR_ENABLE_KMAC_DONE_MASK | KMAC_INTR_ENABLE_KMAC_ERR_MASK);
    dif_kmac_mode_sha3_start(CLP_KMAC_BASE_ADDR, &operation_state,
                            kDifKmacModeSha3Len256, kDifKmacMsgEndiannessLittle);
    dif_kmac_absorb(CLP_KMAC_BASE_ADDR, &operation_state, message, sizeof(message), NULL);
    dif_kmac_squeeze(CLP_KMAC_BASE_ADDR, &operation_state, digest,
                    DIGEST_LEN_SHA3_256, NULL, NULL);
    dif_kmac_end(CLP_KMAC_BASE_ADDR, &operation_state);
    dif_kmac_poll_status(CLP_KMAC_BASE_ADDR, KMAC_STATUS_SHA3_IDLE_LOW);
    for (unsigned i = 0; i < DIGEST_LEN_SHA3_256; ++i) {
        check_value(digest[i], expected[i]);
    }
    for (unsigned i = 0; i < INTERRUPT_TIMEOUT; ++i) {
        if (cptra_intr_rcv.sha3_notif & KMAC_INTR_STATE_KMAC_DONE_MASK) {
            break;
        }
    }
    check_value(cptra_intr_rcv.sha3_notif & KMAC_INTR_STATE_KMAC_DONE_MASK,
                KMAC_INTR_STATE_KMAC_DONE_MASK);
    check_value(cptra_intr_rcv.sha3_error, 0);
    check_value(lsu_read_32(CLP_KMAC_STATUS),
                KMAC_STATUS_SHA3_IDLE_MASK | KMAC_STATUS_FIFO_EMPTY_MASK);
    check_value(lsu_read_32(CLP_KMAC_CFG_REGWEN), 1);
}

static void run_modestrength_errors(void) {
    // Legal MMIO encodings, intentionally invalid pairs for START. KMAC,
    // sideload, entropy modes and the unsupported-mode override remain off.
    const uint32_t modes[] = {KMAC_CFG_SHADOWED_MODE_VALUE_SHA3,
                              KMAC_CFG_SHADOWED_MODE_VALUE_SHAKE,
                              KMAC_CFG_SHADOWED_MODE_VALUE_CSHAKE};
    const uint32_t strengths[] = {KMAC_CFG_SHADOWED_KSTRENGTH_VALUE_L128,
                                  KMAC_CFG_SHADOWED_KSTRENGTH_VALUE_L224,
                                  KMAC_CFG_SHADOWED_KSTRENGTH_VALUE_L512};
    for (unsigned i = 0; i < 3; ++i) {
        lsu_write_32(CLP_KMAC_INTR_ENABLE, KMAC_INTR_ENABLE_KMAC_ERR_MASK);
        cptra_intr_rcv.sha3_error = 0;
        check_value(lsu_read_32(CLP_KMAC_CFG_REGWEN), 1);
        uint32_t cfg = (modes[i] << KMAC_CFG_SHADOWED_MODE_LOW) |
                       (strengths[i] << KMAC_CFG_SHADOWED_KSTRENGTH_LOW);
        lsu_write_32(CLP_KMAC_CFG_SHADOWED, cfg);
        lsu_write_32(CLP_KMAC_CFG_SHADOWED, cfg);
        check_value(lsu_read_32(CLP_KMAC_CFG_SHADOWED), cfg);
        lsu_write_32(CLP_KMAC_CMD, KMAC_CMD_CMD_VALUE_START << KMAC_CMD_CMD_LOW);
        // kmac_errchk: code=06, flags[18:16]=010, mode[7:4], strength[3:0].
        check_error_and_ack(0x06020000u | (modes[i] << 4) | strengths[i]);
        run_recovery_hash();
    }
}

void main() {
    dif_kmac_operation_state_t operation_state;
    uint32_t digest;

    // Entry message
    VPRINTF(LOW, "----------------------------------\n");
    VPRINTF(LOW, " SHA3 smoke test for interrupts!\n"   );
    VPRINTF(LOW, "----------------------------------\n");

    // Call interrupt init.
    init_interrupts();

    ////////////////////////////////////
    // Enable command done interrupt. //
    ////////////////////////////////////
    lsu_write_32(CLP_KMAC_INTR_ENABLE, KMAC_INTR_ENABLE_KMAC_DONE_MASK);

    // Get the SHA3 block to finish the absorbing state.
    dif_kmac_mode_sha3_start(CLP_KMAC_BASE_ADDR, &operation_state, kDifKmacModeSha3Len224, kDifKmacMsgEndiannessLittle);
    dif_kmac_absorb(CLP_KMAC_BASE_ADDR, &operation_state, "OpenTitan", 9, NULL);
    dif_kmac_squeeze(CLP_KMAC_BASE_ADDR, &operation_state, &digest, sizeof(uint32_t), /*processed=*/NULL, /*capacity=*/NULL);
    dif_kmac_end(CLP_KMAC_BASE_ADDR, &operation_state);

    if (cptra_intr_rcv.sha3_notif & KMAC_INTR_STATE_KMAC_DONE_MASK) {
        VPRINTF(LOW, "Successfully received command done interrupt.\n");
    } else {
        VPRINTF(LOW, "ERROR: expected KMAC DONE interrupt.\n");
        // Write 0x1 to STDOUT for TB to fail test.
        SEND_STDOUT_CTRL(0x1);
        while (1);
    }

    //////////////////////////////////
    // Enable FIFO empty interrupt. //
    //////////////////////////////////
    // Currently we cannot fill the FIFO using just 32-bit writes, so test the empty interrupt using the interrupt test register.
    lsu_write_32(CLP_KMAC_INTR_ENABLE, KMAC_INTR_ENABLE_FIFO_EMPTY_MASK);
    lsu_write_32(CLP_KMAC_INTR_TEST, KMAC_INTR_TEST_FIFO_EMPTY_MASK);
    // Check that the FIFO empty interrupt has been triggered.
    for (int i = 0; i < INTERRUPT_TIMEOUT; ++i) {
        if (cptra_intr_rcv.sha3_notif & KMAC_INTR_STATE_FIFO_EMPTY_MASK) {
            VPRINTF(LOW, "Successfully received message FIFO empty interrupt.\n");
            break;
        }
    }
    if (!(cptra_intr_rcv.sha3_notif & KMAC_INTR_STATE_FIFO_EMPTY_MASK)) {
        VPRINTF(LOW, "ERROR: expected KMAC empty interrupt.\n");
        // Write 0x1 to STDOUT for TB to fail test.
        SEND_STDOUT_CTRL(0x1);
        while (1);
    }

    /////////////////////////////
    // Enable error interrupt. //
    /////////////////////////////
    lsu_write_32(CLP_KMAC_INTR_ENABLE, KMAC_INTR_ENABLE_KMAC_ERR_MASK);

    // Send process command before start, which should cause an error.
    lsu_write_32(CLP_KMAC_CMD, KMAC_CMD_CMD_VALUE_PROCESS << KMAC_CMD_CMD_LOW);

    for (int i = 0; i < INTERRUPT_TIMEOUT; ++i) {
        if (cptra_intr_rcv.sha3_error & KMAC_INTR_ENABLE_KMAC_ERR_MASK) {
            VPRINTF(LOW, "Successfully received expected interrupt for KMAC which is not a notification.\n");
            break;
        }
    }
    if (!(cptra_intr_rcv.sha3_error & KMAC_INTR_ENABLE_KMAC_ERR_MASK)) {
        VPRINTF(LOW, "ERROR: expected KMAC error interrupt.\n");
        // Write 0x1 to STDOUT for TB to fail test.
        SEND_STDOUT_CTRL(0x1);
        while (1);
    }

    // Existing PROCESS-before-START: code=08, sequence flag, Idle, PROCESS.
    check_error_and_ack(0x08040000u | KMAC_CMD_CMD_VALUE_PROCESS);
    run_recovery_hash();
    run_modestrength_errors();

    // Write 0xff to STDOUT for TB to terminate test.
    SEND_STDOUT_CTRL(0xff);
    while (1);
}
