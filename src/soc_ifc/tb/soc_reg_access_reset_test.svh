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

task automatic soc_reg_write(input access_t access_kind, input string register_name,
                           input dword_t value, input dword_t user_value = AXI_USER_DEFAULT);
    WordTransaction transaction = new();
    transaction.update_byname(register_name, value, 0);
    write_reg_trans(access_kind, transaction, user_value);
    repeat (2) @(negedge clk_tb);
endtask

task automatic soc_reg_check(input string register_name, input dword_t expected,
                           input dword_t user_value = AXI_USER_DEFAULT);
    WordTransaction transaction = new();
    dword_t predicted = socregs.get_exp_regval(register_name);
    if (predicted !== expected) begin
        $error("2.2 model mismatch for %s: predicted=%h expected=%h",
               register_name, predicted, expected);
        error_ctr++;
    end
    for (int port_index = 0; port_index < 2; port_index++) begin
        transaction.update_byname(register_name, '0, 0);
        read_reg_trans(port_index ? GET_AHB : GET_AXI, transaction, user_value);
        if (transaction.data !== expected) begin
            $error("2.2 read mismatch for %s over %s: observed=%h expected=%h",
                   register_name, port_index ? "AHB" : "AXI", transaction.data, expected);
            error_ctr++;
        end
    end
    tc_ctr++;
endtask

task automatic soc_reg_reset(input bit cold_reset = 1'b0);
    @(negedge clk_tb);
    cptra_hw_fatal_errors_tb = '0;
    if (cold_reset)
        reset_dut();
    else
        warm_reset_dut();
    sb.del_all();
    sb.record_reset_values(0, cold_reset ? COLD_RESET : WARM_RESET);
    update_CPTRA_HW_CONFIG();
    simulate_caliptra_boot();
endtask

task automatic soc_reg_fw_reset(input bit inject_dcls = 1'b0);
    bit observed;
    soc_reg_write(SET_AHB, "INTERNAL_FW_UPDATE_RESET_WAIT_CYCLES", 128);
    soc_reg_write(SET_AHB, "INTERNAL_FW_UPDATE_RESET", 1);
    observed = 1'b0;
    for (int cycles = 0; cycles < 512; cycles++) begin
        @(negedge clk_tb);
        if (!cptra_uc_rst_b_tb && dut.fw_update_rst_window) begin
            observed = 1'b1;
            break;
        end
    end
    if (!observed)
        $fatal(1, "2.2 firmware-update reset did not assert");
    cptra_hw_fatal_errors_tb.rv_dcls_error = inject_dcls;
    repeat (4) @(negedge clk_tb);
    if (!dut.fw_update_rst_window)
        $fatal(1, "2.2 reporting stimulus outlived the reset window");
    cptra_hw_fatal_errors_tb = '0;
    observed = 1'b0;
    for (int cycles = 0; cycles < 512; cycles++) begin
        @(negedge clk_tb);
        if (cptra_uc_rst_b_tb && !dut.fw_update_rst_window) begin
            observed = 1'b1;
            break;
        end
    end
    if (!observed)
        $fatal(1, "2.2 firmware-update reset did not complete");
    repeat (4) @(negedge clk_tb);
    update_exp_regval("INTERNAL_FW_UPDATE_RESET", '0, SET_DIRECT);
endtask

task automatic soc_reg_check_outputs(input bit trace_select, input bit key_lock,
                                   input bit report_asserted);
    if ({dut.trace_shadow_core_sel, dut.csr_hmac_key_lock, dut.cptra_error_fatal} !==
        {trace_select, key_lock, report_asserted}) begin
        $error("2.2 control outputs: trace=%b key_lock=%b report=%b expected=%b%b%b",
               dut.trace_shadow_core_sel, dut.csr_hmac_key_lock, dut.cptra_error_fatal,
               trace_select, key_lock, report_asserted);
        error_ctr++;
    end
    tc_ctr++;
endtask

task automatic stash_check_bank(input dword_t expected_words[SOC_IFC_STASH_NUM_SLOT_DATA]);
    for (int word_index = 0; word_index < SOC_IFC_STASH_NUM_SLOT_DATA; word_index++)
        soc_reg_check($sformatf("STASH_BANK_SLOT_DATA%0d", word_index), expected_words[word_index]);
endtask

task automatic stash_bank_test;
    dword_t expected_words[SOC_IFC_STASH_NUM_SLOT_DATA];
    dword_t user_value;
    dword_t lock_mask;
    string register_name;
    string control_names[4] = '{"STASH_BANK_SOC_LOCK", "STASH_END_STASH",
                                "STASH_BANK_CPTRA_LOCK", "STASH_BANK_STATUS"};
    int active_slots = subsystem_mode_tb ? 1 : SOC_IFC_STASH_NUM_SLOTS;

    simulate_caliptra_boot();
    foreach (control_names[index]) begin
        soc_reg_write(SET_AXI, control_names[index], 0);
        soc_reg_write(SET_AHB, control_names[index], 0);
        soc_reg_check(control_names[index], 0);
    end

    for (int word_index = 0; word_index < SOC_IFC_STASH_NUM_SLOT_DATA; word_index++) begin
        register_name = $sformatf("STASH_BANK_SLOT_DATA%0d", word_index);
        soc_reg_write(SET_AXI, register_name, 32'h51a5_0000 ^ dword_t'(word_index));
        expected_words[word_index] =
            word_index < active_slots * SOC_IFC_STASH_DWORDS_PER_SLOT ?
            (32'h51a5_0000 ^ dword_t'(word_index)) : '0;
    end
    stash_check_bank(expected_words);

    soc_reg_write(SET_AHB, "STASH_BANK_SLOT_DATA0", '1);
    soc_reg_write(SET_AHB, "STASH_BANK_SOC_LOCK", '1);
    soc_reg_write(SET_AHB, "STASH_END_STASH", 1);
    soc_reg_write(SET_AXI, "STASH_BANK_CPTRA_LOCK", 1);
    soc_reg_write(SET_AXI, "STASH_BANK_STATUS", '1);
    soc_reg_write(SET_AHB, "STASH_BANK_STATUS", '1);
    soc_reg_check("STASH_BANK_SLOT_DATA0", expected_words[0]);
    soc_reg_check("STASH_BANK_STATUS", 0);

    for (int user_index = 0; user_index < 5; user_index++) begin
        user_value = 32'h1234_0000 + dword_t'(user_index);
        soc_reg_write(SET_AXI, $sformatf("CPTRA_MBOX_VALID_AXI_USER%0d", user_index), user_value);
        // An unlocked PAUSER entry still resolves to the default user.
        soc_reg_write(SET_AXI, "STASH_BANK_SLOT_DATA0", '1, user_value);
        soc_reg_check("STASH_BANK_SLOT_DATA0", expected_words[0]);
        soc_reg_write(SET_AXI, $sformatf("CPTRA_MBOX_AXI_USER_LOCK%0d", user_index), 1);
        expected_words[0] = 32'hc001_0000 + dword_t'(user_index);
        soc_reg_write(SET_AXI, "STASH_BANK_SLOT_DATA0", expected_words[0], user_value);
        soc_reg_check("STASH_BANK_SLOT_DATA0", expected_words[0]);
    end
    expected_words[0] = 32'hc001_cafe;
    soc_reg_write(SET_AXI, "STASH_BANK_SLOT_DATA0", expected_words[0]);
    soc_reg_check("STASH_BANK_SLOT_DATA0", expected_words[0]);
    soc_reg_write(SET_AXI, "STASH_BANK_SLOT_DATA0", '1, 32'hbad0_0000);
    soc_reg_write(SET_AXI, "STASH_BANK_SOC_LOCK", '1, 32'hbad0_0000);
    soc_reg_write(SET_AXI, "STASH_END_STASH", 1, 32'hbad0_0000);
    soc_reg_check("STASH_BANK_SLOT_DATA0", expected_words[0]);
    soc_reg_check("STASH_BANK_SLOT_DATA0", expected_words[0], 32'hbad0_0000);
    soc_reg_check("STASH_BANK_STATUS", 0);
    if (subsystem_mode_tb) begin
        soc_reg_write(SET_AXI, "STASH_BANK_SOC_LOCK", 32'hfe);
        soc_reg_check("STASH_BANK_STATUS", 0);
    end

    lock_mask = '0;
    for (int slot_index = 0; slot_index < active_slots; slot_index++) begin
        soc_reg_write(SET_AXI, "STASH_BANK_SOC_LOCK", 32'h1 << slot_index);
        lock_mask |= 32'h1 << slot_index;
        soc_reg_check("STASH_BANK_SOC_LOCK", 0);
        soc_reg_check("STASH_BANK_STATUS", lock_mask);
        if (slot_index + 1 < active_slots) begin
            expected_words[(slot_index + 1) * SOC_IFC_STASH_DWORDS_PER_SLOT] =
                32'hdeca_0000 + dword_t'(slot_index);
            soc_reg_write(SET_AXI,
                $sformatf("STASH_BANK_SLOT_DATA%0d", (slot_index + 1) * SOC_IFC_STASH_DWORDS_PER_SLOT),
                expected_words[(slot_index + 1) * SOC_IFC_STASH_DWORDS_PER_SLOT]);
            soc_reg_check(
                $sformatf("STASH_BANK_SLOT_DATA%0d", (slot_index + 1) * SOC_IFC_STASH_DWORDS_PER_SLOT),
                expected_words[(slot_index + 1) * SOC_IFC_STASH_DWORDS_PER_SLOT]);
        end
        for (int word_index = slot_index * SOC_IFC_STASH_DWORDS_PER_SLOT;
             word_index < (slot_index + 1) * SOC_IFC_STASH_DWORDS_PER_SLOT; word_index++)
            soc_reg_write(SET_AXI, $sformatf("STASH_BANK_SLOT_DATA%0d", word_index),
                        ~expected_words[word_index]);
    end
    soc_reg_write(SET_AXI, "STASH_BANK_SOC_LOCK", 0);
    soc_reg_check("STASH_BANK_STATUS", lock_mask);
    soc_reg_fw_reset();
    soc_reg_check("STASH_BANK_STATUS", lock_mask);
    stash_check_bank(expected_words);

    soc_reg_reset();
    foreach (expected_words[index]) expected_words[index] = '0;
    soc_reg_check("STASH_BANK_STATUS", 0);
    stash_check_bank(expected_words);
    soc_reg_write(SET_AXI, "STASH_BANK_SLOT_DATA0", 32'habcd_1234);
    soc_reg_write(SET_AXI, "STASH_END_STASH", 1);
    soc_reg_write(SET_AXI, "STASH_END_STASH", 0);
    soc_reg_write(SET_AXI, "STASH_BANK_SLOT_DATA0", '1);
    soc_reg_write(SET_AXI, "STASH_BANK_SOC_LOCK", '1);
    soc_reg_check("STASH_BANK_SLOT_DATA0", 32'habcd_1234);
    soc_reg_check("STASH_BANK_STATUS", 32'h100);
    soc_reg_check("STASH_END_STASH", 0);
    soc_reg_write(SET_AHB, "STASH_BANK_CPTRA_LOCK", 1);
    soc_reg_write(SET_AHB, "STASH_BANK_CPTRA_LOCK", 0);
    soc_reg_check("STASH_BANK_CPTRA_LOCK", 0);
    soc_reg_check("STASH_BANK_STATUS", 32'h300);
    soc_reg_fw_reset();
    soc_reg_check("STASH_BANK_STATUS", 32'h300);
    soc_reg_check("STASH_BANK_SLOT_DATA0", 32'habcd_1234);

    soc_reg_reset(1'b1);
    soc_reg_check("STASH_BANK_STATUS", 0);
    stash_check_bank(expected_words);
    soc_reg_write(SET_AXI, "STASH_BANK_SLOT_DATA0", 32'h1234_abcd);
    soc_reg_write(SET_AHB, "STASH_BANK_CPTRA_LOCK", 1);
    soc_reg_write(SET_AXI, "STASH_BANK_SLOT_DATA0", '1);
    soc_reg_write(SET_AXI, "STASH_BANK_SOC_LOCK", '1);
    soc_reg_write(SET_AXI, "STASH_END_STASH", 1);
    soc_reg_check("STASH_BANK_SLOT_DATA0", 32'h1234_abcd);
    soc_reg_check("STASH_BANK_STATUS", 32'h200);
    soc_reg_reset();
    soc_reg_check("STASH_BANK_STATUS", 0);
    stash_check_bank(expected_words);
endtask

task automatic soc_reg_access_reset_test;
    dword_t dcls_mask = `SOC_IFC_REG_CPTRA_HW_ERROR_FATAL_RV_DCLS_ERR_MASK;
    simulate_caliptra_boot();
    soc_reg_check("INTERNAL_TRACE_CTRL", 0);
    soc_reg_check("INTERNAL_CSR_HMAC_KEY_LOCK", 0);
    soc_reg_write(SET_AXI, "INTERNAL_TRACE_CTRL", 1);
    soc_reg_write(SET_AXI, "INTERNAL_CSR_HMAC_KEY_LOCK", 1);
    soc_reg_check("INTERNAL_TRACE_CTRL", 0);
    soc_reg_check("INTERNAL_CSR_HMAC_KEY_LOCK", 0);
    soc_reg_write(SET_AHB, "INTERNAL_TRACE_CTRL", 1);
    soc_reg_check("INTERNAL_TRACE_CTRL", 1);
    soc_reg_write(SET_AHB, "INTERNAL_TRACE_CTRL", 0);
    soc_reg_check("INTERNAL_TRACE_CTRL", 0);
    soc_reg_write(SET_AHB, "INTERNAL_TRACE_CTRL", 1);
    soc_reg_write(SET_AHB, "INTERNAL_CSR_HMAC_KEY_LOCK", 1);
    soc_reg_write(SET_AHB, "INTERNAL_CSR_HMAC_KEY_LOCK", 0);
    soc_reg_write(SET_AXI, "INTERNAL_TRACE_CTRL", 0);
    soc_reg_write(SET_AXI, "INTERNAL_CSR_HMAC_KEY_LOCK", 0);
    soc_reg_check("INTERNAL_TRACE_CTRL", 1);
    soc_reg_check("INTERNAL_CSR_HMAC_KEY_LOCK", 1);
    soc_reg_check_outputs(1, 1, 0);

    soc_reg_fw_reset(1'b1);
    soc_reg_check("CPTRA_HW_ERROR_FATAL", 0);
    soc_reg_check("INTERNAL_TRACE_CTRL", 1);
    soc_reg_check("INTERNAL_CSR_HMAC_KEY_LOCK", 1);
    soc_reg_check_outputs(1, 1, 0);
    soc_reg_reset();
    soc_reg_check("INTERNAL_TRACE_CTRL", 0);
    soc_reg_check("INTERNAL_CSR_HMAC_KEY_LOCK", 0);
    soc_reg_check_outputs(0, 0, 0);

    @(negedge clk_tb);
    cptra_hw_fatal_errors_tb.rv_dcls_error = 1'b1;
    repeat (4) @(negedge clk_tb);
    cptra_hw_fatal_errors_tb = '0;
    soc_reg_check("CPTRA_HW_ERROR_FATAL", dcls_mask);
    soc_reg_check_outputs(0, 0, 1);
    soc_reg_fw_reset();
    soc_reg_check("CPTRA_HW_ERROR_FATAL", dcls_mask);
    soc_reg_check_outputs(0, 0, 1);
    soc_reg_reset();
    soc_reg_check("CPTRA_HW_ERROR_FATAL", dcls_mask);
    soc_reg_check_outputs(0, 0, 0);
    soc_reg_write(SET_AHB, "CPTRA_HW_ERROR_FATAL", dcls_mask);
    soc_reg_check("CPTRA_HW_ERROR_FATAL", 0);

    @(negedge clk_tb);
    cptra_hw_fatal_errors_tb.rv_dcls_error = 1'b1;
    repeat (4) @(negedge clk_tb);
    cptra_hw_fatal_errors_tb = '0;
    soc_reg_check("CPTRA_HW_ERROR_FATAL", dcls_mask);
    soc_reg_write(SET_AXI, "CPTRA_HW_ERROR_FATAL", dcls_mask);
    soc_reg_check("CPTRA_HW_ERROR_FATAL", 0);
    soc_reg_check_outputs(0, 0, 1);
    soc_reg_write(SET_AHB, "INTERNAL_TRACE_CTRL", 1);
    soc_reg_write(SET_AHB, "INTERNAL_CSR_HMAC_KEY_LOCK", 1);
    soc_reg_check_outputs(1, 1, 1);
    soc_reg_reset(1'b1);
    soc_reg_check("CPTRA_HW_ERROR_FATAL", 0);
    soc_reg_check("INTERNAL_TRACE_CTRL", 0);
    soc_reg_check("INTERNAL_CSR_HMAC_KEY_LOCK", 0);
    soc_reg_check_outputs(0, 0, 0);
endtask
