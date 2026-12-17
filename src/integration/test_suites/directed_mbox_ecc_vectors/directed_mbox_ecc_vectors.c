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
#include "riscv-csr.h"
#include "printf.h"
#include <stdint.h>

volatile uint32_t *stdout = (uint32_t *)STDOUT;
volatile uint32_t intr_count;
volatile caliptra_intr_received_s cptra_intr_rcv = {0};
enum printf_verbosity verbosity_g = LOW;

#define COR_STATUS CLP_SOC_IFC_REG_INTR_BLOCK_RF_NOTIF_INTERNAL_INTR_R
#define UNC_STATUS CLP_SOC_IFC_REG_INTR_BLOCK_RF_ERROR_INTERNAL_INTR_R
#define COR_MASK SOC_IFC_REG_INTR_BLOCK_RF_NOTIF_INTERNAL_INTR_R_NOTIF_MBOX_ECC_COR_STS_MASK
#define UNC_MASK SOC_IFC_REG_INTR_BLOCK_RF_ERROR_INTERNAL_INTR_R_ERROR_MBOX_ECC_UNC_STS_MASK

static void fail(uint32_t data, uint32_t actual, uint32_t count,
                 uint32_t cor, uint32_t unc) {
    VPRINTF(ERROR, "Mailbox ECC data=%x got=%x errors=%u cor=%x unc=%x\n",
            data, actual, count, cor, unc);
    SEND_STDOUT_CTRL(0x01);
    while (1);
}

static void check_word(uint32_t data, uint32_t count, uint32_t first, uint32_t second) {
    lsu_write_32(COR_STATUS, COR_MASK);
    lsu_write_32(UNC_STATUS, UNC_MASK);
    lsu_write_32(STDOUT, (count << 24) | (second << 16) | (first << 8) | 0xc7);
    lsu_write_32(CLP_MBOX_SRAM_BASE_ADDR, data);
    uint32_t actual = lsu_read_32(CLP_MBOX_SRAM_BASE_ADDR);
    uint32_t cor = 0;
    uint32_t unc = 0;
    uint32_t settle_reads = count ? 128 : 8;
    for (uint32_t wait = 0; wait < settle_reads; wait++) {
        cor = lsu_read_32(COR_STATUS) & COR_MASK;
        unc = lsu_read_32(UNC_STATUS) & UNC_MASK;
        if (cor || unc)
            break;
    }
    if ((count < 2 && actual != data) ||
        (!!cor != (count == 1)) || (!!unc != (count == 2)))
        fail(data, actual, count, cor, unc);
}

void main(void) {
    // Highest ten participating data bits, matching the bounded XOR vector space.
    static const uint32_t parity_masks[] = {
        0x56aaad5b, 0x9b33366d, 0xe3c3c78e,
        0x03fc07f0, 0x03fff800, 0xfc000000
    };
    init_interrupts();
    csr_clr_bits_mstatus(MSTATUS_MIE_BIT_MASK);
    while (lsu_read_32(CLP_MBOX_CSR_MBOX_LOCK) & MBOX_CSR_MBOX_LOCK_LOCK_MASK);

    for (uint32_t parity = 0; parity < 6; parity++) {
        uint32_t positions[10];
        uint32_t bits = 0;
        for (int bit = 31; bit >= 0 && bits < 10; bit--) {
            if ((parity_masks[parity] >> bit) & 1)
                positions[bits++] = bit;
        }
        VPRINTF(LOW, "Mailbox ECC parity %u: %u data combinations\n", parity, 1u << bits);
        for (uint32_t vector = 0; vector < (1u << bits); vector++) {
            uint32_t data = 0;
            for (uint32_t bit = 0; bit < bits; bit++)
                data |= ((vector >> bit) & 1u) << positions[bit];
            check_word(data, 0, 0, 0);
            check_word(data, 1, 32 + parity, 0);
        }
    }
    for (uint32_t bit = 0; bit < 39; bit++) {
        check_word(0xa5963cc3, 1, bit, 0);
        for (uint32_t second = bit + 1; second < 39; second++)
            check_word(0x5a69c33c, 2, bit, second);
    }
    check_word(1, 1, 38, 0);
    SEND_STDOUT_CTRL(0xe4);
    check_word(0, 0, 0, 0);
    SEND_STDOUT_CTRL(0xe4);
    lsu_write_32(CLP_MBOX_CSR_MBOX_UNLOCK, MBOX_CSR_MBOX_UNLOCK_UNLOCK_MASK);
    VPRINTF(LOW, "Mailbox ECC vector sweep complete\n");
}
