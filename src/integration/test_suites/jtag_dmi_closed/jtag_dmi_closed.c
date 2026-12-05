// SPDX-License-Identifier: Apache-2.0

#include "caliptra_defines.h"
#include "caliptra_isr.h"
#include "printf.h"
#include "riscv_hw_if.h"
#include <stdint.h>

volatile uint32_t *stdout = (uint32_t *)STDOUT;
volatile uint32_t intr_count = 0;
volatile caliptra_intr_received_s cptra_intr_rcv = {0};
enum printf_verbosity verbosity_g = LOW;

static void fail(void) {
    VPRINTF(ERROR, "DMI closed checker FAILED\n");
    SEND_STDOUT_CTRL(0x01);
    while (1);
}

void main(void) {
    init_interrupts();
    if (!(lsu_read_32(CLP_SOC_IFC_REG_CPTRA_SECURITY_STATE) &
          SOC_IFC_REG_CPTRA_SECURITY_STATE_DEBUG_LOCKED_MASK) ||
        lsu_read_32(CLP_SOC_IFC_REG_SS_DEBUG_INTENT) != 0)
        fail();
    uint32_t go = lsu_read_32(CLP_SOC_IFC_REG_CPTRA_BOOTFSM_GO);
    lsu_write_32(CLP_SOC_IFC_REG_CPTRA_DBG_MANUF_SERVICE_REG, 0x13572468);
    lsu_write_32(CLP_SOC_IFC_REG_CPTRA_FW_ERROR_ENC, 0x89abcdef);
    lsu_write_32(CLP_SOC_IFC_REG_CPTRA_BOOT_STATUS, 0xc10c0001);
    lsu_write_32(CLP_MBOX_CSR_MBOX_UNLOCK, 1);
    lsu_write_32(CLP_SOC_IFC_REG_SS_DBG_SERVICE_REG_RSP, 0x200);
    VPRINTF(LOW, "JTAG closed DMI fixture ready\n");

    uint32_t heartbeat = 0;
    while (1) {
        for (uint32_t repeat = 0; repeat < 256; repeat++) {
            if (lsu_read_32(CLP_SOC_IFC_REG_CPTRA_DBG_MANUF_SERVICE_REG) != 0x13572468 ||
                lsu_read_32(CLP_SOC_IFC_REG_CPTRA_FW_ERROR_ENC) != 0x89abcdef ||
                lsu_read_32(CLP_SOC_IFC_REG_CPTRA_BOOTFSM_GO) != go ||
                lsu_read_32(CLP_SOC_IFC_REG_SS_DEBUG_INTENT) != 0 ||
                (lsu_read_32(CLP_MBOX_CSR_MBOX_STATUS) & 0x040001c0) != 0)
                fail();
        }
        VPRINTF(LOW, "JTAG closed-aperture check %u\n", ++heartbeat);
    }
}
