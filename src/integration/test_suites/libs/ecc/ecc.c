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
//#include "riscv_hw_if.h"
//#include <string.h>
//#include <stdint.h>
#include "printf.h"
#include "ecc.h"
#include "caliptra_isr.h"

extern volatile caliptra_intr_received_s cptra_intr_rcv;

void wait_for_ecc_intr(){
    VPRINTF(LOW, "ECC flow in progress...\n");
    while((cptra_intr_rcv.ecc_error == 0) & (cptra_intr_rcv.ecc_notif == 0)){
        __asm__ volatile ("wfi"); // "Wait for interrupt"
        // Sleep during ECC operation to allow ISR to execute and show idle time in sims
        for (uint16_t slp = 0; slp < 100; slp++) {
            __asm__ volatile ("nop"); // Sleep loop as "nop"
        }
    };
    //VPRINTF(LOW, "Received ECC error intr with status = %d\n", cptra_intr_rcv.ecc_error);
    VPRINTF(LOW, "Received ECC notif/ err intr with status = %d/ %d\n", cptra_intr_rcv.ecc_notif, cptra_intr_rcv.ecc_error);
}

void ecc_zeroize(){
    VPRINTF(LOW, "ECC zeroize flow.\n");
    lsu_write_32(CLP_ECC_REG_ECC_CTRL, (1 << ECC_REG_ECC_CTRL_ZEROIZE_LOW) & ECC_REG_ECC_CTRL_ZEROIZE_MASK);
}

void ecc_keygen_flow(ecc_io seed, ecc_io nonce, ecc_io iv, ecc_io privkey, ecc_io pubkey_x, ecc_io pubkey_y, BOOL check_result){
    uint8_t offset;
    volatile uint32_t * reg_ptr;
    uint8_t fail_cmd = 0x1;
    BOOL kv_rd_error = FALSE;

    uint32_t ecc_privkey  [12];
    uint32_t ecc_pubkey_x [12];
    uint32_t ecc_pubkey_y [12];
    
    // wait for ECC to be ready
    while((lsu_read_32(CLP_ECC_REG_ECC_STATUS) & ECC_REG_ECC_STATUS_READY_MASK) == 0);

    if(seed.kv_intf){
        // Program ECC_SEED Read with 12 dwords from seed_kv_id
        lsu_write_32(CLP_ECC_REG_ECC_KV_RD_SEED_CTRL, (ECC_REG_ECC_KV_RD_SEED_CTRL_READ_EN_MASK |
                                                    ((seed.kv_id << ECC_REG_ECC_KV_RD_SEED_CTRL_READ_ENTRY_LOW) & ECC_REG_ECC_KV_RD_SEED_CTRL_READ_ENTRY_MASK)));

        // Try to overwrite ECC SEED from keyvault
        reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_SEED_0;
        while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_SEED_11) {
            *reg_ptr++ = 0;
        }

        // Check that ECC SEED is loaded (poll for valid or error)
        while((lsu_read_32(CLP_ECC_REG_ECC_KV_RD_SEED_STATUS) & (ECC_REG_ECC_KV_RD_SEED_STATUS_VALID_MASK | ECC_REG_ECC_KV_RD_SEED_STATUS_ERROR_MASK)) == 0);

        // Check for KV read error
        if ((lsu_read_32(CLP_ECC_REG_ECC_KV_RD_SEED_STATUS) & ECC_REG_ECC_KV_RD_SEED_STATUS_ERROR_MASK) != 0) {
            VPRINTF(LOW, "ECC seed kv_rd_err detected, skipping engine run\n");
            kv_rd_error = TRUE;
        }
    }
    else{
        reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_SEED_0;
        offset = 0;
        while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_SEED_11) {
            *reg_ptr++ = seed.data[offset++];
        }
    }

    if (privkey.kv_intf){
        // set privkey DEST to write
        lsu_write_32(CLP_ECC_REG_ECC_KV_WR_PKEY_CTRL, (ECC_REG_ECC_KV_WR_PKEY_CTRL_WRITE_EN_MASK |
                                                    ECC_REG_ECC_KV_WR_PKEY_CTRL_ECC_PKEY_DEST_VALID_MASK |
                                                    ((privkey.kv_id << ECC_REG_ECC_KV_WR_PKEY_CTRL_WRITE_ENTRY_LOW) & ECC_REG_ECC_KV_WR_PKEY_CTRL_WRITE_ENTRY_MASK)));
    }
    
    // Write ECC nonce
    reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_NONCE_0;
    offset = 0;
    while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_NONCE_11) {
        *reg_ptr++ = nonce.data[offset++];
    }

    // Write ECC IV
    reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_IV_0;
    offset = 0;
    while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_IV_11) {
        *reg_ptr++ = iv.data[offset++];
    }

    VPRINTF(LOW, "\nECC KEYGEN\n");
    // Enable ECC KEYGEN core
    lsu_write_32(CLP_ECC_REG_ECC_CTRL, ECC_CMD_KEYGEN);

    //Try to modify keyvault controls during operation
    lsu_write_32(CLP_ECC_REG_ECC_KV_RD_SEED_CTRL, (ECC_REG_ECC_KV_RD_SEED_CTRL_READ_EN_MASK |
                                                    ((!seed.kv_id << ECC_REG_ECC_KV_RD_SEED_CTRL_READ_ENTRY_LOW) & ECC_REG_ECC_KV_RD_SEED_CTRL_READ_ENTRY_MASK)));

    // Try to overwrite ECC SEED
    reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_SEED_0;
    while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_SEED_11) {
        *reg_ptr++ = 0;
    }

    // Skip wait and result checking if KV read error was detected
    if (kv_rd_error) {
        // Verify engine did not start after KV read error
        if ((lsu_read_32(CLP_ECC_REG_ECC_STATUS) & ECC_REG_ECC_STATUS_READY_MASK) == 0) {
            VPRINTF(ERROR, "ECC engine started after KV read error\n");
            SEND_STDOUT_CTRL(fail_cmd);
            while(1);
        }
        return;
    }

    // wait for ECC KEYGEN process to be done
    wait_for_ecc_intr();

    if (privkey.kv_intf){
        VPRINTF(LOW, "Wait for KV write\n");
        // check dest done
        while((lsu_read_32(CLP_ECC_REG_ECC_KV_WR_PKEY_STATUS) & ECC_REG_ECC_KV_WR_PKEY_STATUS_VALID_MASK) == 0);
    }
    else{
        // Read the data back from ECC register
        VPRINTF(LOW, "Load PRIVKEY data from ECC\n");
        reg_ptr = (uint32_t *) CLP_ECC_REG_ECC_PRIVKEY_OUT_0;
        offset = 0;
        while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_PRIVKEY_OUT_11) {
            ecc_privkey[offset] = *reg_ptr;
            if (ecc_privkey[offset] != privkey.data[offset]) {
                VPRINTF(ERROR, "At offset [%d], ecc_privkey data mismatch!\n", offset);
                VPRINTF(ERROR, "Actual   data: 0x%x\n", ecc_privkey[offset]);
                VPRINTF(ERROR, "Expected data: 0x%x\n", privkey.data[offset]);
                SEND_STDOUT_CTRL(fail_cmd);
                while(1);
            }
            reg_ptr++;
            offset++;
        }
    }

    if (check_result == TRUE) {
        // Read the data back from ECC register
        VPRINTF(LOW, "Load PUBKEY_X data from ECC\n");
        reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_PUBKEY_X_0;
        offset = 0;
        while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_PUBKEY_X_11) {
            ecc_pubkey_x[offset] = *reg_ptr;
            if (ecc_pubkey_x[offset] != pubkey_x.data[offset]) {
                VPRINTF(ERROR, "At offset [%d], ecc_pubkey_x data mismatch!\n", offset);
                VPRINTF(ERROR, "Actual   data: 0x%x\n", ecc_pubkey_x[offset]);
                VPRINTF(ERROR, "Expected data: 0x%x\n", pubkey_x.data[offset]);
                SEND_STDOUT_CTRL(fail_cmd);
                while(1);
            } 
            reg_ptr++;
            offset++;
        }

        VPRINTF(LOW, "Load PUBKEY_Y data from ECC\n");
        reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_PUBKEY_Y_0;
        offset = 0;
        while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_PUBKEY_Y_11) {
            ecc_pubkey_y[offset] = *reg_ptr;
            if (ecc_pubkey_y[offset] != pubkey_y.data[offset]) {
                VPRINTF(ERROR, "At offset [%d], ecc_pubkey_y data mismatch!\n", offset);
                VPRINTF(ERROR, "Actual   data: 0x%x\n", ecc_pubkey_y[offset]);
                VPRINTF(ERROR, "Expected data: 0x%x\n", pubkey_y.data[offset]);
                SEND_STDOUT_CTRL(fail_cmd);
                while(1);
            }
            reg_ptr++;
            offset++;
        }
    }
    
}


void ecc_sharedkey_flow(ecc_io iv, ecc_io privkey, ecc_io pubkey_x, ecc_io pubkey_y, ecc_io sharedkey){
    uint8_t offset;
    volatile uint32_t * reg_ptr;
    uint8_t fail_cmd = 0x1;
    BOOL kv_rd_error = FALSE;

    uint32_t ecc_privkey   [12];
    uint32_t ecc_sharedkey [12];
    
    // wait for ECC to be ready
    while((lsu_read_32(CLP_ECC_REG_ECC_STATUS) & ECC_REG_ECC_STATUS_READY_MASK) == 0);

    if(privkey.kv_intf){
        // Program PRIVKEY Read with 12 dwords from pkey_kv_id
        lsu_write_32(CLP_ECC_REG_ECC_KV_RD_PKEY_CTRL, (ECC_REG_ECC_KV_RD_PKEY_CTRL_READ_EN_MASK |
                                                    ((privkey.kv_id << ECC_REG_ECC_KV_RD_PKEY_CTRL_READ_ENTRY_LOW) & ECC_REG_ECC_KV_RD_PKEY_CTRL_READ_ENTRY_MASK)));

        // Check that ECC PKEY is loaded (poll for valid or error)
        while((lsu_read_32(CLP_ECC_REG_ECC_KV_RD_PKEY_STATUS) & (ECC_REG_ECC_KV_RD_PKEY_STATUS_VALID_MASK | ECC_REG_ECC_KV_RD_PKEY_STATUS_ERROR_MASK)) == 0);

        // Check for KV read error
        if ((lsu_read_32(CLP_ECC_REG_ECC_KV_RD_PKEY_STATUS) & ECC_REG_ECC_KV_RD_PKEY_STATUS_ERROR_MASK) != 0) {
            VPRINTF(LOW, "ECC privkey kv_rd_err detected, skipping engine run\n");
            kv_rd_error = TRUE;
        }
    }
    else{
        // Program ECC PRIVKEY
        reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_PRIVKEY_IN_0;
        offset = 0;
        while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_PRIVKEY_IN_11) {
            *reg_ptr++ = privkey.data[offset++];
        }
    }
    
    // Write PUBKEY_X
    VPRINTF(LOW, "Store PUBKEY_X data in ECC\n");
    reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_PUBKEY_X_0;
    offset = 0;
    while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_PUBKEY_X_11) {
        *reg_ptr++ = pubkey_x.data[offset++];
    }

    // Write PUBKEY_Y
    VPRINTF(LOW, "Store PUBKEY_Y data in ECC\n");
    reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_PUBKEY_Y_0;
    offset = 0;
    while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_PUBKEY_Y_11) {
        *reg_ptr++ = pubkey_y.data[offset++];
    }

    // Write ECC IV
    reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_IV_0;
    offset = 0;
    while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_IV_11) {
        *reg_ptr++ = iv.data[offset++];
    }

    if (sharedkey.kv_intf){
        // set privkey DEST to write
        lsu_write_32(CLP_ECC_REG_ECC_KV_WR_PKEY_CTRL, (ECC_REG_ECC_KV_WR_PKEY_CTRL_WRITE_EN_MASK |
                                                    ECC_REG_ECC_KV_WR_PKEY_CTRL_ECC_PKEY_DEST_VALID_MASK |
                                                    ECC_REG_ECC_KV_WR_PKEY_CTRL_HMAC_BLOCK_DEST_VALID_MASK |
                                                    ECC_REG_ECC_KV_WR_PKEY_CTRL_HMAC_KEY_DEST_VALID_MASK |
                                                    ECC_REG_ECC_KV_WR_PKEY_CTRL_AES_KEY_DEST_VALID_MASK |
                                                    ((sharedkey.kv_id << ECC_REG_ECC_KV_WR_PKEY_CTRL_WRITE_ENTRY_LOW) & ECC_REG_ECC_KV_WR_PKEY_CTRL_WRITE_ENTRY_MASK)));
    }

    VPRINTF(LOW, "\nECC SHAREDKEY\n");
    // Enable ECC SHAREDKEY core
    lsu_write_32(CLP_ECC_REG_ECC_CTRL, ECC_CMD_SHAREDKEY);

    //Try to modify keyvault controls during operation
    lsu_write_32(CLP_ECC_REG_ECC_KV_RD_PKEY_CTRL, (ECC_REG_ECC_KV_RD_PKEY_CTRL_READ_EN_MASK |
                                                  ((!privkey.kv_id << ECC_REG_ECC_KV_RD_PKEY_CTRL_READ_ENTRY_LOW) & ECC_REG_ECC_KV_RD_PKEY_CTRL_READ_ENTRY_MASK)));

    // Try to overwrite ECC PRIVKEY
    reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_PRIVKEY_IN_0;
    while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_PRIVKEY_IN_11) {
        *reg_ptr++ = 0;
    }

    // Verify engine did not start after KV read error
    if (kv_rd_error) {
        if ((lsu_read_32(CLP_ECC_REG_ECC_STATUS) & ECC_REG_ECC_STATUS_READY_MASK) == 0) {
            VPRINTF(ERROR, "ECC engine started after KV read error\n");
            SEND_STDOUT_CTRL(fail_cmd);
            while(1);
        }
        return;
    }

    // wait for ECC SHAREDKEY process to be done
    wait_for_ecc_intr();

    if (sharedkey.kv_intf){
        VPRINTF(LOW, "Wait for KV write\n");
        // check dest done
        while((lsu_read_32(CLP_ECC_REG_ECC_KV_WR_PKEY_STATUS) & ECC_REG_ECC_KV_WR_PKEY_STATUS_VALID_MASK) == 0);
    }
    else{
        // Read the data back from ECC register
        VPRINTF(LOW, "Load SHAREDKEY data from ECC\n");
        reg_ptr = (uint32_t *) CLP_ECC_REG_ECC_DH_SHARED_KEY_0;
        offset = 0;
        while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_DH_SHARED_KEY_11) {
            ecc_sharedkey[offset] = *reg_ptr;
            if (ecc_sharedkey[offset] != sharedkey.data[offset]) {
                VPRINTF(ERROR, "At offset [%d], ecc_sharedkey data mismatch!\n", offset);
                VPRINTF(ERROR, "Actual   data: 0x%x\n", ecc_sharedkey[offset]);
                VPRINTF(ERROR, "Expected data: 0x%x\n", sharedkey.data[offset]);
                SEND_STDOUT_CTRL(fail_cmd);
                while(1);
            }
            reg_ptr++;
            offset++;
        }
    }
    
}

void ecc_signing_flow(ecc_io privkey, ecc_io msg, ecc_io iv, ecc_io sign_r, ecc_io sign_s, BOOL check_result){
    uint8_t offset;
    volatile uint32_t * reg_ptr;
    uint8_t fail_cmd = 0x1;
    BOOL kv_rd_error = FALSE;

    uint32_t ecc_sign_r [12];
    uint32_t ecc_sign_s [12];

    // wait for ECC to be ready
    while((lsu_read_32(CLP_ECC_REG_ECC_STATUS) & ECC_REG_ECC_STATUS_READY_MASK) == 0);

    if (privkey.kv_intf){
        //inject privkey to kv key reg
        //suppose privkey is stored by ecc_keygen
        VPRINTF(LOW, "Inject PRIVKEY from kv to ECC\n");
        
        // Program ECC_PRIVKEY Read with 12 dwords from privkey_kv_id
        lsu_write_32(CLP_ECC_REG_ECC_KV_RD_PKEY_CTRL, (ECC_REG_ECC_KV_RD_PKEY_CTRL_READ_EN_MASK |
                                                    ((privkey.kv_id << ECC_REG_ECC_KV_RD_PKEY_CTRL_READ_ENTRY_LOW) & ECC_REG_ECC_KV_RD_PKEY_CTRL_READ_ENTRY_MASK)));

        // Try to overwrite ECC PRIVKEY from key vault
        reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_PRIVKEY_IN_0;
        while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_PRIVKEY_IN_11) {
            *reg_ptr++ = 0;
        }

        // Check that ECC PRIVKEY is loaded (poll for valid or error)
        while((lsu_read_32(CLP_ECC_REG_ECC_KV_RD_PKEY_STATUS) & (ECC_REG_ECC_KV_RD_PKEY_STATUS_VALID_MASK | ECC_REG_ECC_KV_RD_PKEY_STATUS_ERROR_MASK)) == 0);

        // Check for KV read error
        if ((lsu_read_32(CLP_ECC_REG_ECC_KV_RD_PKEY_STATUS) & ECC_REG_ECC_KV_RD_PKEY_STATUS_ERROR_MASK) != 0) {
            VPRINTF(LOW, "ECC privkey kv_rd_err detected, skipping engine run\n");
            kv_rd_error = TRUE;
        }
    }
    else{
        // Program ECC PRIVKEY
        reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_PRIVKEY_IN_0;
        offset = 0;
        while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_PRIVKEY_IN_11) {
            *reg_ptr++ = privkey.data[offset++];
        }
    }
    

    // Program ECC MSG
    reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_MSG_0;
    offset = 0;
    while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_MSG_11) {
        *reg_ptr++ = msg.data[offset++];
    }

    // Program ECC IV
    reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_IV_0;
    offset = 0;
    while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_IV_11) {
        *reg_ptr++ = iv.data[offset++];
    }

    // Enable ECC SIGNING core
    VPRINTF(LOW, "\nECC SIGNING\n");
    lsu_write_32(CLP_ECC_REG_ECC_CTRL, ECC_CMD_SIGNING);
    
    //Try to modify keyvault controls during operation
    lsu_write_32(CLP_ECC_REG_ECC_KV_RD_PKEY_CTRL, (ECC_REG_ECC_KV_RD_PKEY_CTRL_READ_EN_MASK |
                                                  ((!privkey.kv_id << ECC_REG_ECC_KV_RD_PKEY_CTRL_READ_ENTRY_LOW) & ECC_REG_ECC_KV_RD_PKEY_CTRL_READ_ENTRY_MASK)));

    // Try to overwrite ECC PRIVKEY
    reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_PRIVKEY_IN_0;
    while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_PRIVKEY_IN_11) {
        *reg_ptr++ = 0;
    }

    // Verify engine did not start after KV read error
    if (kv_rd_error) {
        if ((lsu_read_32(CLP_ECC_REG_ECC_STATUS) & ECC_REG_ECC_STATUS_READY_MASK) == 0) {
            VPRINTF(ERROR, "ECC engine started after KV read error\n");
            SEND_STDOUT_CTRL(fail_cmd);
            while(1);
        }
        return;
    }

    // wait for ECC SIGNING process to be done
    wait_for_ecc_intr();

    if (check_result == TRUE) {
        // Read the data back from ECC register
        VPRINTF(LOW, "Load SIGN_R data from ECC\n");
        reg_ptr = (uint32_t *) CLP_ECC_REG_ECC_SIGN_R_0;
        offset = 0;
        while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_SIGN_R_11) {
            ecc_sign_r[offset] = *reg_ptr;
            if (ecc_sign_r[offset] != sign_r.data[offset]) {
                VPRINTF(ERROR, "At offset [%d], ecc_sign_r data mismatch!\n", offset);
                VPRINTF(ERROR, "Actual   data: 0x%x\n", ecc_sign_r[offset]);
                VPRINTF(ERROR, "Expected data: 0x%x\n", sign_r.data[offset]);
                SEND_STDOUT_CTRL(fail_cmd);
                while(1);
            }
            reg_ptr++;
            offset++;
        }

        VPRINTF(LOW, "Load SIGN_S data from ECC\n");
        reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_SIGN_S_0;
        offset = 0;
        while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_SIGN_S_11) {
            ecc_sign_s[offset] = *reg_ptr;
            if (ecc_sign_s[offset] != sign_s.data[offset]) {
                VPRINTF(ERROR, "At offset [%d], ecc_sign_s data mismatch!\n", offset);
                VPRINTF(ERROR, "Actual   data: 0x%x\n", ecc_sign_s[offset]);
                VPRINTF(ERROR, "Expected data: 0x%x\n", sign_s.data[offset]);
                SEND_STDOUT_CTRL(fail_cmd);
                while(1);
            } 
            reg_ptr++;
            offset++;
        }
    }

}

void ecc_verifying_flow(ecc_io msg, ecc_io pubkey_x, ecc_io pubkey_y, ecc_io sign_r, ecc_io sign_s){
    ecc_verifying_flow_with_busy_hook(msg, pubkey_x, pubkey_y, sign_r, sign_s, 0);
}

void ecc_verifying_flow_with_busy_hook(ecc_io msg, ecc_io pubkey_x, ecc_io pubkey_y,
                                       ecc_io sign_r, ecc_io sign_s, void (*busy_hook)(void)){
    uint8_t offset;
    volatile uint32_t * reg_ptr;
    uint8_t fail_cmd = 0x1;

    uint32_t ecc_verify_r [12];

    // wait for ECC to be ready
    while((lsu_read_32(CLP_ECC_REG_ECC_STATUS) & ECC_REG_ECC_STATUS_READY_MASK) == 0);
    
    // Program ECC MSG
    reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_MSG_0;
    offset = 0;
    while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_MSG_11) {
        *reg_ptr++ = msg.data[offset++];
    }

    // Program ECC PUBKEY_X
    reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_PUBKEY_X_0;
    offset = 0;
    while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_PUBKEY_X_11) {
        *reg_ptr++ = pubkey_x.data[offset++];
    }

    // Program ECC PUBKEY_Y
    reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_PUBKEY_Y_0;
    offset = 0;
    while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_PUBKEY_Y_11) {
        *reg_ptr++ = pubkey_y.data[offset++];
    }

    // Program ECC SIGN_R
    reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_SIGN_R_0;
    offset = 0;
    while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_SIGN_R_11) {
        *reg_ptr++ = sign_r.data[offset++];
    }

    // Program ECC SIGN_S
    reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_SIGN_S_0;
    offset = 0;
    while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_SIGN_S_11) {
        *reg_ptr++ = sign_s.data[offset++];
    }

    // Enable ECC VERIFYING core
    VPRINTF(LOW, "\nECC VERIFYING\n");
    lsu_write_32(CLP_ECC_REG_ECC_CTRL, ECC_CMD_VERIFYING);

    if (busy_hook)
        busy_hook();
    
    // wait for ECC VERIFYING process to be done
    wait_for_ecc_intr();
    
    reg_ptr = (uint32_t *) CLP_ECC_REG_ECC_VERIFY_R_0;
    // Read the data back from ECC register
    VPRINTF(LOW, "Load VERIFY_R data from ECC\n");
    offset = 0;
    while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_VERIFY_R_11) {
        ecc_verify_r[offset] = *reg_ptr;
        if (ecc_verify_r[offset] != sign_r.data[offset]) {
            VPRINTF(ERROR, "At offset [%d], ecc_verify_r data mismatch!\n", offset);
            VPRINTF(ERROR, "Actual   data: 0x%x\n", ecc_verify_r[offset]);
            VPRINTF(ERROR, "Expected data: 0x%x\n", sign_r.data[offset]);
            SEND_STDOUT_CTRL(fail_cmd);
            while(1);
        }
        reg_ptr++;
        offset++;
    }

    // Hardware performs the ECC_VERIFY_R vs ECC_SIGN_R comparison internally and
    // reports it in ECC_STATUS.VERIFY_PASS. It must agree with the firmware-side
    // comparison performed above.
    ecc_check_verify_pass(1);

}

void ecc_check_verify_pass(uint8_t expected){
    uint8_t actual = (lsu_read_32(CLP_ECC_REG_ECC_STATUS) & ECC_REG_ECC_STATUS_VERIFY_PASS_MASK) ? 1 : 0;

    if (actual != expected) {
        VPRINTF(ERROR, "ECC_STATUS.VERIFY_PASS is %d, expected %d!\n", actual, expected);
        SEND_STDOUT_CTRL(0x1);
        while(1);
    }
    VPRINTF(LOW, "ECC_STATUS.VERIFY_PASS = %d as expected\n", actual);
}

// Negative verification flow: drives a well-formed but non-matching input set and
// checks that hardware reports a FAIL verdict through the ordinary comparison path
// rather than through the error path.
//
// The caller must mutate MSG, not the signature. MSG is the only VERIFY input with
// no validity check in ecc_dsa_ctrl.sv: it is merely reduced modulo GROUP_ORDER and
// contributes no term to error_flag. Mutating it therefore cannot steer the flow
// into the error path. By contrast SIGN_R and SIGN_S are range checked
// (r_input_outofrange / s_input_outofrange), and the error path is already covered
// by the ecc errortrigger tests without ever exercising a plain compare mismatch.
void ecc_verifying_flow_expect_fail(ecc_io msg, ecc_io pubkey_x, ecc_io pubkey_y, ecc_io sign_r, ecc_io sign_s){
    uint8_t offset;
    volatile uint32_t * reg_ptr;
    uint32_t ecc_verify_r[12];
    uint8_t  any_diff = 0;

    // wait for ECC to be ready
    while((lsu_read_32(CLP_ECC_REG_ECC_STATUS) & ECC_REG_ECC_STATUS_READY_MASK) == 0);

    // Program ECC MSG
    reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_MSG_0;
    offset = 0;
    while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_MSG_11) {
        *reg_ptr++ = msg.data[offset++];
    }

    // Program ECC PUBKEY_X
    reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_PUBKEY_X_0;
    offset = 0;
    while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_PUBKEY_X_11) {
        *reg_ptr++ = pubkey_x.data[offset++];
    }

    // Program ECC PUBKEY_Y
    reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_PUBKEY_Y_0;
    offset = 0;
    while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_PUBKEY_Y_11) {
        *reg_ptr++ = pubkey_y.data[offset++];
    }

    // Program ECC SIGN_R
    reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_SIGN_R_0;
    offset = 0;
    while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_SIGN_R_11) {
        *reg_ptr++ = sign_r.data[offset++];
    }

    // Program ECC SIGN_S
    reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_SIGN_S_0;
    offset = 0;
    while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_SIGN_S_11) {
        *reg_ptr++ = sign_s.data[offset++];
    }

    // Enable ECC VERIFYING core
    VPRINTF(LOW, "\nECC VERIFYING (negative case, expecting FAIL verdict)\n");
    lsu_write_32(CLP_ECC_REG_ECC_CTRL, ECC_CMD_VERIFYING);

    // wait for ECC VERIFYING process to be done
    wait_for_ecc_intr();

    // The operation must complete WITHOUT an error. If error_flag were asserted,
    // ECC_STATUS.VERIFY_PASS would be cleared by the error term and the ordinary
    // compare-mismatch branch would never be exercised, which is the coverage
    // goal of this flow.
    if (cptra_intr_rcv.ecc_error != 0) {
        VPRINTF(ERROR, "ECC error raised on negative verify; mismatch branch not exercised!\n");
        SEND_STDOUT_CTRL(0x1);
        while(1);
    }

    // Firmware side check: the recomputed R must differ from the supplied signature R
    reg_ptr = (uint32_t *) CLP_ECC_REG_ECC_VERIFY_R_0;
    VPRINTF(LOW, "Load VERIFY_R data from ECC\n");
    offset = 0;
    while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_VERIFY_R_11) {
        ecc_verify_r[offset] = *reg_ptr;
        if (ecc_verify_r[offset] != sign_r.data[offset]) {
            any_diff = 1;
        }
        reg_ptr++;
        offset++;
    }

    if (any_diff == 0) {
        VPRINTF(ERROR, "Negative verify produced a matching VERIFY_R; stimulus is not a mismatch!\n");
        SEND_STDOUT_CTRL(0x1);
        while(1);
    }

    // Hardware verdict must agree with the firmware side comparison
    ecc_check_verify_pass(0);
}

void ecc_pcr_signing_flow(ecc_io iv, ecc_io sign_r, ecc_io sign_s){
    uint8_t offset;
    volatile uint32_t * reg_ptr;
    uint8_t fail_cmd = 0x1;

    uint32_t ecc_sign_r [12];
    uint32_t ecc_sign_s [12];

    // wait for ECC to be ready
    while((lsu_read_32(CLP_ECC_REG_ECC_STATUS) & ECC_REG_ECC_STATUS_READY_MASK) == 0);

    // Program ECC IV
    reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_IV_0;
    offset = 0;
    while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_IV_11) {
        *reg_ptr++ = iv.data[offset++];
    }

    // Enable ECC PCR SIGNING core
    VPRINTF(LOW, "\nECC PCR SIGNING\n");
    lsu_write_32(CLP_ECC_REG_ECC_CTRL, ECC_CMD_SIGNING | 
                ((1 << ECC_REG_ECC_CTRL_PCR_SIGN_LOW) & ECC_REG_ECC_CTRL_PCR_SIGN_MASK));
    

    //Try to modify keyvault controls during operation
    lsu_write_32(CLP_ECC_REG_ECC_KV_RD_PKEY_CTRL, (ECC_REG_ECC_KV_RD_PKEY_CTRL_READ_EN_MASK |
                                                  ((0xFF << ECC_REG_ECC_KV_RD_PKEY_CTRL_READ_ENTRY_LOW) & ECC_REG_ECC_KV_RD_PKEY_CTRL_READ_ENTRY_MASK)));

    // Try to overwrite ECC PRIVKEY
    reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_PRIVKEY_IN_0;
    while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_PRIVKEY_IN_11) {
        *reg_ptr++ = 0;
    }

    // wait for ECC SIGNING process to be done
    wait_for_ecc_intr();
    
    // Read the data back from ECC register
    VPRINTF(LOW, "Load SIGN_R data from ECC\n");
    reg_ptr = (uint32_t *) CLP_ECC_REG_ECC_SIGN_R_0;
    offset = 0;
    while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_SIGN_R_11) {
        ecc_sign_r[offset] = *reg_ptr;
        if (ecc_sign_r[offset] != sign_r.data[offset]) {
            VPRINTF(ERROR, "At offset [%d], ecc_sign_r data mismatch!\n", offset);
            VPRINTF(ERROR, "Actual   data: 0x%x\n", ecc_sign_r[offset]);
            VPRINTF(ERROR, "Expected data: 0x%x\n", sign_r.data[offset]);
            SEND_STDOUT_CTRL(fail_cmd);
            while(1);
        }
        reg_ptr++;
        offset++;
    }

    VPRINTF(LOW, "Load SIGN_S data from ECC\n");
    reg_ptr = (uint32_t*) CLP_ECC_REG_ECC_SIGN_S_0;
    offset = 0;
    while (reg_ptr <= (uint32_t*) CLP_ECC_REG_ECC_SIGN_S_11) {
        ecc_sign_s[offset] = *reg_ptr;
        if (ecc_sign_s[offset] != sign_s.data[offset]) {
            VPRINTF(ERROR, "At offset [%d], ecc_sign_s data mismatch!\n", offset);
            VPRINTF(ERROR, "Actual   data: 0x%x\n", ecc_sign_s[offset]);
            VPRINTF(ERROR, "Expected data: 0x%x\n", sign_s.data[offset]);
            SEND_STDOUT_CTRL(fail_cmd);
            while(1);
        } 
        reg_ptr++;
        offset++;
    }

}
