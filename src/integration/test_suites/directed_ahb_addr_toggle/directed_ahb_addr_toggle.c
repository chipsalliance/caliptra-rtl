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
// ---------------------------------------------------------------------
// Test: directed_ahb_addr_toggle
// Description:
//     Directed test to improve shared AHB address-bit toggle coverage.
//     The original probes cover bits 26, 23 and 19. Add the remaining
//     unhit fabric bits 20-22, 24-25, 27 and 31 from the merged report.
//     These external addresses are outside every mapped AHB responder, so
//     they must reach the default error response. The decoder broadcasts
//     HADDR to peripherals before their local address slicing; already-covered
//     local offsets and physically truncated bits are not new targets.
//
//     IMPORTANT (why this uses the NMI vector, not mtvec):
//     In VeeR EL2 *every* external (bus) load is issued through the
//     non-blocking load CAM (el2_lsu_bus_buffer.sv: lsu_nonblock_load_valid_m
//     has no side-effect exclusion). A bus-error response therefore comes back
//     after the load has retired and is reported as an *imprecise* error -> a
//     D-bus-load NMI (mcause = 0xF0000001), NOT a synchronous, mtvec-caught
//     load-access-fault. The NMI redirects to SOC_IFC INTERNAL_NMI_VECTOR.
//     In addition, the first imprecise error latches mdseac and suppresses
//     further error capture until mdeau is written, so the handler MUST clear
//     mdeau to re-arm error detection for the next faulting load.
//
//     Flow: main() installs an NMI handler and enters run_targets(). Each
//     target load produces an imprecise D-bus NMI with the expected MDSEAC
//     address; a core-local synchronous access fault is not accepted. The handler
//     counts it, clears mcause/mdeau, advances the target index, and resumes execution
//     back at run_targets() (via mepc). A checked mapped read between targets
//     and after the final target drives the asserted haddr bits back 1->0.
//     When internal TRNG is enabled, also probe even/odd CSR holes in both
//     entropy sources and CSRNG, then check a valid read of that same endpoint.
// ---------------------------------------------------------------------

#include "caliptra_defines.h"
#include "caliptra_isr.h"
#include "riscv-csr.h"
#include "veer-csr.h"
#include "riscv-interrupts.h"
#include "riscv_hw_if.h"
#include <string.h>
#include <stdint.h>
#include "printf.h"


volatile uint32_t* stdout           = (uint32_t *)STDOUT;
volatile uint32_t  intr_count;
#ifdef CPT_VERBOSITY
    enum printf_verbosity verbosity_g = CPT_VERBOSITY;
#else
    enum printf_verbosity verbosity_g = LOW;
#endif

volatile caliptra_intr_received_s cptra_intr_rcv = {0};

// External, unmapped targets: preserve the original probes, then walk each
// remaining missing bit. The bit-31 target is also outside the core's local
// memory/PIC regions; no PMP or memory-attribute settings are relaxed.
static const uint32_t AHB_TARGETS[] = {
    0x14000000UL, // bit 26
    0x10800000UL, // bit 23
    0x10080000UL, // bit 19
    0x14880000UL, // bits 26, 23, 19
    0x10100000UL, // bit 20
    0x10200000UL, // bit 21
    0x10400000UL, // bit 22
    0x11000000UL, // bit 24
    0x12000000UL, // bit 25
    0x18000000UL, // bit 27
    0x90000000UL, // bit 31
};
#define NUM_FABRIC_TARGETS (sizeof(AHB_TARGETS) / sizeof(AHB_TARGETS[0]))

static const struct {
    uint32_t base;
    uint32_t recovery_addr;
    uint32_t fault_offset;
} CSR_ENDPOINTS[] = {
    {CLP_ENTROPY_SRC_REG_BASE_ADDR, CLP_ENTROPY_SRC_REG_ME_REGWEN, 0xF0UL},
    {CLP_ENTROPY_SRC1_REG_BASE_ADDR, CLP_ENTROPY_SRC1_REG_ME_REGWEN, 0xF0UL},
    {CLP_CSRNG_REG_BASE_ADDR, CLP_CSRNG_REG_INT_STATE_READ_ENABLE, 0x60UL},
};
#define NUM_CSR_ENDPOINTS (sizeof(CSR_ENDPOINTS) / sizeof(CSR_ENDPOINTS[0]))

// Index of the next target to exercise, and count of NMIs observed. These are
// advanced by the NMI handler and read back in run_targets(); execution
// resumes in-place (no reset) so plain volatiles suffice.
volatile uint32_t g_target_idx  = 0;
volatile uint32_t g_fault_count = 0;
volatile uint32_t g_target_pending = 0;
volatile uint32_t g_hw_rev_id = 0;
volatile uint32_t g_num_targets = NUM_FABRIC_TARGETS;
static uint32_t csr_recovery_value[NUM_CSR_ENDPOINTS];

void run_targets(void);

static uint32_t target_addr(uint32_t index) {
    if (index < NUM_FABRIC_TARGETS)
        return AHB_TARGETS[index];
    index -= NUM_FABRIC_TARGETS;
    return CSR_ENDPOINTS[index / 2].base + CSR_ENDPOINTS[index / 2].fault_offset +
           4 * (index % 2);
}

// Keep an explicit non-compressed word-load instruction at the probe boundary.
static inline uint32_t fault_lw(uintptr_t a) {
    uint32_t v;
    __asm__ volatile(".option push\n.option norvc\nlw %0,0(%1)\n.option pop"
                     : "=r"(v) : "r"(a) : "memory");
    return v;
}

static inline uint32_t read_mdseac(void) {
    uint32_t value;
    // The shared CSR header exposes MDEAU, but not the read-only MDSEAC.
    __asm__ volatile("csrr %0, 0xfc0" : "=r"(value));
    return value;
}

// NMI handler installed at SOC_IFC INTERNAL_NMI_VECTOR. Only the expected
// imprecise D-bus-load NMI is tolerated: count it, clear the error state
// (mcause + mdeau to re-arm mdseac capture), advance to the next target, and
// redirect mepc so the (implicit) mret resumes at run_targets(). Because the
// error is imprecise, mepc need not identify the faulting load, so we restart
// from a known point rather than retrying an instruction inferred from mepc.
void __attribute__((interrupt("machine"), aligned(4))) nmi_handler(void) {
    uint_xlen_t cause = csr_read_mcause();
    uint32_t address = read_mdseac();
    uint32_t target = g_target_idx;
    if (g_target_pending && target < g_num_targets &&
        cause == MCAUSE_NMI_CODE_DBUS_LOAD_VALUE && address == target_addr(target)) {
        g_target_pending = 0;
        g_fault_count++;
        g_target_idx++;
        csr_write_mcause(0x0);
        csr_write_mdeau(0x0);
        csr_write_mepc((uintptr_t)run_targets);
    } else {
        VPRINTF(FATAL, "Unexpected NMI in ahb_addr_toggle: mcause=%x mepc=%x mdseac=%x target=%u pending=%u\n",
                (uint32_t)cause, (uint32_t)csr_read_mepc(), address,
                target, (uint32_t)g_target_pending);
        SEND_STDOUT_CTRL(0x1);
        while (1);
    }
}

// Walk the remaining targets. For each: drive haddr low with a benign mapped
// read (1->0 edge), then issue the faulting load (0->1 edge). The faulting
// load raises an imprecise D-bus NMI; the handler advances g_target_idx and
// resumes here, so the loop below re-reads the updated index and continues.
void run_targets(void) {
    if (g_target_idx > NUM_FABRIC_TARGETS) {
        uint32_t endpoint = (g_target_idx - NUM_FABRIC_TARGETS - 1) / 2;
        uint32_t actual = lsu_read_32(CSR_ENDPOINTS[endpoint].recovery_addr);
        if (actual != csr_recovery_value[endpoint]) {
            VPRINTF(FATAL, "[FAIL] CSR recovery readback endpoint=%u got=%x expected=%x\n",
                    endpoint, actual, csr_recovery_value[endpoint]);
            SEND_STDOUT_CTRL(0x1);
            while (1);
        }
    }
    uint32_t actual = lsu_read_32(CLP_SOC_IFC_REG_CPTRA_HW_REV_ID);
    if (actual != g_hw_rev_id) {
        VPRINTF(FATAL, "[FAIL] mapped readback mismatch: got=0x%x expected=0x%x\n",
                actual, (uint32_t)g_hw_rev_id);
        SEND_STDOUT_CTRL(0x1);
        while (1);
    }

    while (g_target_idx < g_num_targets) {
        uint32_t idx = g_target_idx;
        VPRINTF(LOW, "AHB toggle addr=0x%08x\n", target_addr(idx));
        g_target_pending = 1;
        (void)fault_lw(target_addr(idx)); // 0->1 edge + checked NMI

        // The imprecise error normally raises an NMI within a few cycles, and
        // the handler restarts run_targets() with g_target_idx advanced, so we
        // do not fall through. Give the error time to drain; if no NMI arrives
        // the target failed to fault and the test must fail.
        for (volatile uint32_t k = 0; k < 4000; k++) { }
        g_target_pending = 0;
        VPRINTF(FATAL, "[FAIL] no NMI for target idx=%u addr=0x%08x (count=%u)\n",
                idx, target_addr(idx), (uint32_t)g_fault_count);
        SEND_STDOUT_CTRL(0x1);
        while (1);
    }

    if (g_fault_count != g_num_targets) {
        VPRINTF(FATAL, "[FAIL] fault count mismatch: got=%u expected=%u\n",
                (uint32_t)g_fault_count, (uint32_t)g_num_targets);
        SEND_STDOUT_CTRL(0x1);
        while (1);
    }

    VPRINTF(LOW, "AHB address toggle complete (fault_count=%u)\n",
            (uint32_t)g_fault_count);
    SEND_STDOUT_CTRL(0xff); // PASS
    while (1);
}

void main(void) {
    VPRINTF(LOW, "----------------------------------\nAHB Address Toggle Directed Test  !!\n----------------------------------\n");

    // Standard interrupt/CSR init.
    init_interrupts();

    // External AHB load errors arrive as imprecise D-bus NMIs, so route them to
    // a test-local handler instead of letting them escalate to a reset.
    lsu_write_32((uintptr_t)(CLP_SOC_IFC_REG_INTERNAL_NMI_VECTOR), (uint32_t)nmi_handler);
    csr_write_mdeau(0x0);
    g_hw_rev_id = lsu_read_32(CLP_SOC_IFC_REG_CPTRA_HW_REV_ID);
    if (lsu_read_32(CLP_SOC_IFC_REG_CPTRA_HW_CONFIG) &
        SOC_IFC_REG_CPTRA_HW_CONFIG_ITRNG_EN_MASK) {
        g_num_targets += 2 * NUM_CSR_ENDPOINTS;
        for (uint32_t endpoint = 0; endpoint < NUM_CSR_ENDPOINTS; endpoint++)
            csr_recovery_value[endpoint] =
                lsu_read_32(CSR_ENDPOINTS[endpoint].recovery_addr);
    } else {
        VPRINTF(LOW, "Internal TRNG disabled: skipping entropy/CSRNG endpoint probes\n");
    }

    run_targets();
}
