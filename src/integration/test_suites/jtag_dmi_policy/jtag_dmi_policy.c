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
#include "printf.h"
#include "riscv_hw_if.h"
#include <stdint.h>

volatile uint32_t *stdout = (uint32_t *)STDOUT;
volatile uint32_t intr_count = 0;
volatile caliptra_intr_received_s cptra_intr_rcv = {0};
enum printf_verbosity verbosity_g = LOW;

static void fail(void) {
    VPRINTF(ERROR, "DMI policy firmware phase timeout/setup failure\n");
    SEND_STDOUT_CTRL(0x01);
    while (1);
}

static void settle(void) {
    for (volatile uint32_t delay = 0; delay < 512; delay++);
}

void main(void) {
    init_interrupts();
    lsu_write_32(CLP_SOC_IFC_REG_CPTRA_DBG_MANUF_SERVICE_REG, 0);
    lsu_write_32(CLP_SOC_IFC_REG_CPTRA_BOOT_STATUS, 0x534f0000);
    VPRINTF(LOW, "JTAG DMI policy fixture ready\n");

    for (uint32_t phase = 1; phase <= 7; phase++) {
        uint32_t retry;
        for (retry = 0; retry < 50000000; retry++) {
            if (lsu_read_32(CLP_SOC_IFC_REG_CPTRA_DBG_MANUF_SERVICE_REG) ==
                (0x4a540000 | phase))
                break;
        }
        if (retry == 50000000) fail();
        switch (phase) {
        case 1:
            lsu_write_32(CLP_SOC_IFC_REG_SS_DBG_SERVICE_REG_RSP, 0x100);
            break;
        case 2:
            lsu_write_32(CLP_SOC_IFC_REG_SS_DBG_SERVICE_REG_RSP, 0x80);
            break;
        case 3:
            lsu_write_32(CLP_SOC_IFC_REG_SS_DBG_SERVICE_REG_RSP, 0x40);
            break;
        case 4:
            if (lsu_read_32(CLP_SOC_IFC_REG_SS_DEBUG_INTENT) != 1 ||
                lsu_read_32(CLP_SOC_IFC_REG_SS_SOC_DBG_UNLOCK_LEVEL_0) != 1)
                fail();
            SEND_STDOUT_CTRL(0xf9);
            break;
        case 5:
            SEND_STDOUT_CTRL(0xfa);
            break;
        case 6:
            if (lsu_read_32(CLP_SOC_IFC_REG_SS_DEBUG_INTENT) != 0) fail();
            // Existing TB controls latch manufacturing while keeping debug locked.
            SEND_STDOUT_CTRL(0xf9);
            SEND_STDOUT_CTRL(0x7f);
            break;
        case 7:
            break;
        }
        settle();
        lsu_write_32(CLP_SOC_IFC_REG_CPTRA_BOOT_STATUS, 0x534f0000 | phase);
    }
    while (1);
}
