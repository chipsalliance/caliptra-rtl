// SPDX-License-Identifier: Apache-2.0
// Copyright 2019 Western Digital Corporation or its affiliates.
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
#include "riscv-csr.h"
#include <stdint.h>
#include "printf.h"
#include "soc_ifc.h"

volatile uint32_t* stdout           = (uint32_t *)STDOUT;
volatile uint32_t  intr_count = 0;
volatile uint32_t  rst_count __attribute__((section(".dccm.persistent"))) = 0;
#ifdef CPT_VERBOSITY
    enum printf_verbosity verbosity_g = CPT_VERBOSITY;
#else
    enum printf_verbosity verbosity_g = LOW;
#endif

volatile caliptra_intr_received_s cptra_intr_rcv = {0};

// CPTRA_DBG_MANUF_SERVICE_REG is a FW-defined RW service register, DMI 0x60
// (soc_ifc_external_reg.rdl). Use only reserved [15:2], not fake-ROM modes.
// Ready=0x1000+4*phase, go=0x9000+4*phase, response=0x2000+4*phase,
// released=0xa000+4*phase. Keep in step with Tcl.
#define SYNC_REG CLP_SOC_IFC_REG_CPTRA_DBG_MANUF_SERVICE_REG
#define POLL_LIMIT 2000000u
#define TAP_STATE 5u
#define TAP_OWNER (1u << 26)
#define STATUS_CHECK_MASK (TAP_OWNER | (1u << 9) | 0x1ffu)
#define AVAILABLE SOC_IFC_REG_SS_DBG_SERVICE_REG_RSP_TAP_MAILBOX_AVAILABLE_MASK

static void check(const char *what, uint32_t actual, uint32_t expected) {
    if (actual != expected) {
        VPRINTF(ERROR, "ERROR: %s actual=0x%x expected=0x%x\n", what, actual, expected);
        SEND_STDOUT_CTRL(0x1);
        while (1) {}
    }
}

static void poll(uint32_t addr, uint32_t mask, uint32_t expected) {
    uint32_t actual = 0;
    for (uint32_t n = 0; n < POLL_LIMIT; ++n) {
        actual = lsu_read_32(addr);
        if ((actual & mask) == expected) return;
    }
    VPRINTF(ERROR, "ERROR: poll timeout addr=0x%x\n", addr);
    check("poll", actual & mask, expected);
}

static void sync_write(uint32_t value) { lsu_write_32(SYNC_REG, value); }
static void ready(uint32_t phase) { sync_write(0x1000u + 4u * phase); }
static void host_go(uint32_t phase) { poll(SYNC_REG, 0xffffffffu, 0x9000u + 4u * phase); }

static void status_check(uint32_t state, uint32_t status, uint32_t owner) {
    check("state/status/owner/ECC",
          lsu_read_32(CLP_MBOX_CSR_MBOX_STATUS) & STATUS_CHECK_MASK,
          (state << 6) | status | owner);
}

static void idle_check(void) {
    poll(CLP_MBOX_CSR_MBOX_STATUS, STATUS_CHECK_MASK, 0);
    check("execute cleared", lsu_read_32(CLP_MBOX_CSR_MBOX_EXECUTE), 0);
}

static void acquire(void) {
    poll(CLP_MBOX_CSR_MBOX_LOCK, 1, 0);
    status_check(MBOX_RDY_FOR_CMD, CMD_BUSY, 0);
}

// Modes 0/1 retain the legacy exchanges. Modes 2/3 are all-bit complements.
// Even partial-word DLEN always uses aligned 32-bit accesses.
static uint32_t pattern(uint32_t mode, uint32_t word) {
    static const uint32_t all_bits[] = {
        0xffffffffu, 0x88888888u, 0x00000000u, 0x77777777u,
        0xaaaaaaaau, 0x55555555u, 0x80000001u, 0x7ffffffeu, 0xfedcba98u
    };
    if (mode == 0) return word * 0x11111111u;
    if (mode == 1) return (7u - word) * 0x11111111u;
    return all_bits[word] ^ (mode == 3 ? 0xffffffffu : 0);
}

static void write_payload(uint32_t words, uint32_t mode) {
    for (uint32_t i = 0; i < words; ++i)
        lsu_write_32(CLP_MBOX_CSR_MBOX_DATAIN, pattern(mode, i));
}

static void read_payload(uint32_t bytes, uint32_t written, uint32_t mode) {
    uint32_t words = (bytes + 3u) / 4u;
    // mbox.sv:294-310 clips ceil(DLEN/4) to the number actually written.
    // The full last word is returned, not a byte-masked last word.
    for (uint32_t i = 0; i < words + 2u; ++i)
        check("payload/extra read", lsu_read_32(CLP_MBOX_CSR_MBOX_DATAOUT),
              (i < words && i < written) ? pattern(mode, i) : 0);
}

static void header_check(uint32_t cmd, uint32_t bytes) {
    check("command", lsu_read_32(CLP_MBOX_CSR_MBOX_CMD), cmd);
    check("DLEN", lsu_read_32(CLP_MBOX_CSR_MBOX_DLEN), bytes);
}

static void transfer(uint32_t phase, uint32_t from_fw,
                     uint32_t req_bytes, uint32_t rsp_bytes,
                     uint32_t req_words, uint32_t rsp_words,
                     uint32_t req_mode, uint32_t rsp_mode,
                     uint32_t cmd, uint32_t rsp_cmd, uint32_t completion) {
    idle_check();
    if (from_fw) {
        acquire();
        lsu_write_32(CLP_MBOX_CSR_TAP_MODE, 1);
        lsu_write_32(CLP_MBOX_CSR_MBOX_CMD, cmd);
        status_check(MBOX_RDY_FOR_DLEN, CMD_BUSY, 0);
        lsu_write_32(CLP_MBOX_CSR_MBOX_DLEN, req_bytes);
        status_check(MBOX_RDY_FOR_DATA, CMD_BUSY, 0);
        write_payload(req_words, req_mode);
        lsu_write_32(CLP_MBOX_CSR_MBOX_EXECUTE, 1);
        poll(CLP_MBOX_CSR_MBOX_STATUS, STATUS_CHECK_MASK, TAP_STATE << 6);
        ready(phase);
        host_go(phase);
        poll(CLP_MBOX_CSR_MBOX_STATUS, STATUS_CHECK_MASK,
             (MBOX_EXECUTE_UC << 6) | completion);
        header_check(rsp_cmd, rsp_bytes);
        read_payload(rsp_bytes, rsp_words, rsp_mode);
        lsu_write_32(CLP_MBOX_CSR_TAP_MODE, 0);
        lsu_write_32(CLP_MBOX_CSR_MBOX_EXECUTE, 0);
        idle_check();
    } else {
        ready(phase);
        host_go(phase); // No response until host has checked BUSY/state/owner.
        status_check(MBOX_EXECUTE_UC, CMD_BUSY, TAP_OWNER);
        check("execute set", lsu_read_32(CLP_MBOX_CSR_MBOX_EXECUTE), 1);
        header_check(cmd, req_bytes);
        read_payload(req_bytes, req_words, req_mode);
        lsu_write_32(CLP_MBOX_CSR_MBOX_CMD, rsp_cmd);
        lsu_write_32(CLP_MBOX_CSR_MBOX_DLEN, rsp_bytes);
        write_payload(rsp_words, rsp_mode);
        lsu_write_32(CLP_MBOX_CSR_MBOX_STATUS, completion);
        poll(CLP_MBOX_CSR_MBOX_STATUS, STATUS_CHECK_MASK,
             TAP_OWNER | (TAP_STATE << 6) | completion);
        sync_write(0x2000u + 4u * phase);
        // Do not race the host's IDLE check or its payload reads.
        poll(SYNC_REG, 0xffffffffu, 0xa000u + 4u * phase);
        idle_check();
    }
}

void main(void) {
    init_interrupts();
    // Unavailable and available-but-not-owner CSR probes. No FIFO access:
    // DOUT/DIN gates differ from the CSR gates.
    lsu_write_32(CLP_SOC_IFC_REG_SS_DBG_SERVICE_REG_RSP, 0);
    acquire();
    lsu_write_32(CLP_MBOX_CSR_MBOX_CMD, 0x13579bdf);
    ready(0);
    VPRINTF(LOW, "ROM to TAP Mailbox flow test\n"); // runner readiness, unchanged
    host_go(0);
    header_check(0x13579bdf, 0);
    status_check(MBOX_RDY_FOR_DLEN, CMD_BUSY, 0);
    check("denied execute", lsu_read_32(CLP_MBOX_CSR_MBOX_EXECUTE), 0);
    lsu_write_32(CLP_SOC_IFC_REG_SS_DBG_SERVICE_REG_RSP, AVAILABLE);
    ready(1);
    host_go(1);
    header_check(0x13579bdf, 0);
    status_check(MBOX_RDY_FOR_DLEN, CMD_BUSY, 0);
    check("denied execute", lsu_read_32(CLP_MBOX_CSR_MBOX_EXECUTE), 0);
    lsu_write_32(CLP_MBOX_CSR_MBOX_UNLOCK, 1);
    idle_check();

    transfer(2, 1, 32, 32, 8, 8, 0, 1, 0xaface0ff, 0x4e110df7, DATA_READY);
    transfer(3, 0, 32, 32, 8, 8, 0, 1, 0xaface0ff, 0x4e110df7, DATA_READY);
    transfer(4, 0, 32, 32, 8, 8, 1, 0, 0x4e110df7, 0xaface0ff, DATA_READY);

    // Force-unlock from EXECUTE_TAP, then run fresh transfers.
    acquire();
    lsu_write_32(CLP_MBOX_CSR_TAP_MODE, 1);
    lsu_write_32(CLP_MBOX_CSR_MBOX_CMD, 0xabc00005);
    lsu_write_32(CLP_MBOX_CSR_MBOX_DLEN, 0);
    lsu_write_32(CLP_MBOX_CSR_MBOX_EXECUTE, 1);
    poll(CLP_MBOX_CSR_MBOX_STATUS, STATUS_CHECK_MASK, TAP_STATE << 6);
    ready(5);
    host_go(5);
    status_check(TAP_STATE, CMD_BUSY, 0);
    lsu_write_32(CLP_MBOX_CSR_MBOX_UNLOCK, 1);
    idle_check();
    lsu_write_32(CLP_MBOX_CSR_TAP_MODE, 0);

    // Independent lengths; last two rows are no-data terminal responses.
    // Row 8 deliberately underfills BOTH request and response by one word.
    static const uint32_t req[] = {0, 1, 2, 3, 4, 5, 31, 32, 33, 5, 3};
    static const uint32_t rsp[] = {5, 0, 3, 2, 33, 1, 32, 4, 31, 0, 0};
    for (uint32_t row = 0; row < 11; ++row) {
        uint32_t req_words = (req[row] + 3) / 4 - (row == 8);
        uint32_t rsp_words = (rsp[row] + 3) / 4 - (row == 8);
        uint32_t completion = row < 9 ? DATA_READY :
                              row == 9 ? CMD_COMPLETE : CMD_FAILURE;
        for (uint32_t direction = 0; direction < 2; ++direction) {
            uint32_t phase = 6 + 2 * row + direction;
            transfer(phase, direction == 0, req[row], rsp[row],
                     req_words, rsp_words, 2, 3,
                     0xc0010000u + phase, 0xface0000u + phase, completion);
        }
    }
    // Publish success only after every response, final unlock/IDLE/execute.
    acquire();
    lsu_write_32(CLP_MBOX_CSR_MBOX_UNLOCK, 1);
    idle_check();
    lsu_write_32(CLP_SOC_IFC_REG_SS_DBG_SERVICE_REG_RSP, 0);
    sync_write(0x7ffc);
    VPRINTF(LOW, "FW: enhanced TAP mailbox checks complete\n");
    while (1) {} // Tcl or the host supervisor owns successful completion.
}
