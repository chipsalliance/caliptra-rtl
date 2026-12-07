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

static volatile uint32_t sba_scratch[3]
    __attribute__((section(".dccm"), aligned(8))) = {0};

void main(void) {
    init_interrupts();
    __asm__ volatile("csrsi 0x7f9, 4" ::: "memory"); // Disable store merging.
    sba_scratch[0] = 0;
    sba_scratch[1] = 0;
    sba_scratch[2] = 0;
    uint32_t service_word = lsu_read_32(CLP_SOC_IFC_REG_CPTRA_DBG_MANUF_SERVICE_REG);
    lsu_write_32(CLP_SOC_IFC_REG_CPTRA_BOOT_STATUS, (uintptr_t)sba_scratch);
    __asm__ volatile("fence" ::: "memory");
    VPRINTF(LOW, "JTAG SBA LSU polling fixture ready\n");

    // Poll immutable IDs and a private reserved service bit, not SBA data words.
    while (1) {
        uint32_t ecc_name = lsu_read_32(CLP_ECC_REG_ECC_NAME_0);
        uint32_t hmac_name = lsu_read_32(CLP_HMAC_REG_HMAC512_NAME_0);
        if (ecc_name != 0x63707365 || hmac_name != 0x6163686d) {
            VPRINTF(ERROR, "LSU peripheral polling mismatch: ECC=0x%x HMAC=0x%x\n",
                    (unsigned)ecc_name, (unsigned)hmac_name);
            SEND_STDOUT_CTRL(0x01);
            while (1);
        }
        service_word ^= 0x100; // MFG_FLAG_RSVD bit 8; preserve defined service bits.
        lsu_write_32(CLP_SOC_IFC_REG_CPTRA_DBG_MANUF_SERVICE_REG, service_word);
        sba_scratch[2]++;
    }
}
