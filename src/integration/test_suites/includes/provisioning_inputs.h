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
#ifndef PROVISIONING_INPUTS_H
#define PROVISIONING_INPUTS_H

#include <stdint.h>
#include "caliptra_defines.h"
#include "riscv_hw_if.h"
#include "printf.h"

enum provisioning_input_operation {
    PROVISION_DOE_CAPTURE_HOLD = 0x00,
    PROVISION_DOE_RESULTS = 0x01,
    PROVISION_DOE_CLEARED = 0x02,
    PROVISION_DOE_NEXT_PROFILE = 0x10,
    PROVISION_CSR_CAPTURED = 0x20,
    PROVISION_CSR_LOCKED_HOLD = 0x21,
    PROVISION_CSR_NEXT_PROFILE = 0x30
};

// Tokens increase across boots; a prior acknowledgement cannot complete a new command.
static void provisioning_inputs_command(uint32_t token, uint32_t operation) {
    if (token > 0xff || operation > 0xff) {
        VPRINTF(ERROR, "Invalid provisioning-input command\n");
        SEND_STDOUT_CTRL(0x01);
        while (1);
    }
    uint32_t expected = 0xc6000000u | (token << 8) | operation;
    lsu_write_32(STDOUT, (token << 16) | (operation << 8) | 0xc6);
    for (uint32_t attempt = 0; attempt < 10000; attempt++) {
        if (lsu_read_32(CLP_SOC_IFC_REG_CPTRA_GENERIC_INPUT_WIRES_0) == expected)
            return;
    }
    VPRINTF(ERROR, "Provisioning-input command timeout: token=%d op=0x%x\n", token, operation);
    SEND_STDOUT_CTRL(0x01);
    while (1);
}

#endif
