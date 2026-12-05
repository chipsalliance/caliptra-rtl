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
// Test-only provisioning epochs and late-input rejection checks. Never drive DUT state.
logic [`CLP_OBF_KEY_DWORDS-1:0][31:0] accepted_obf_key;
logic [`CLP_OBF_UDS_DWORDS-1:0][31:0] accepted_uds;
logic [`CLP_OBF_FE_DWORDS-1:0][31:0] accepted_fe;
logic [0:`CLP_OBF_UDS_DWORDS-1][31:0] expected_uds_plaintext;
logic [0:`CLP_OBF_FE_DWORDS-1][31:0] expected_fe_plaintext;
logic [0:OCP_LOCK_HEK_NUM_DWORDS-1][31:0] expected_hek_plaintext;
bit doe_input_fixture_valid = 0;
int pending_doe_input_profile = -1;
int pending_csr_input_profile = -1;
int last_provisioning_token = -1;
bit provisioning_command_active = 0;
bit provisioning_command_interrupted = 0;

// Remember interruptions even if RAS clears the error before the command finishes.
always @(negedge cptra_rst_b or posedge cptra_error_fatal or posedge cptra_error_non_fatal) begin
    if (provisioning_command_active)
        provisioning_command_interrupted = 1;
end

function automatic logic [31:0] provisioning_input_word(
    input logic [31:0] salt, input int word_index, input bit invert
);
    logic [31:0] word_value;
    word_value = salt ^ (32'h1020_4081 * (word_index + 1));
    return invert ? ~word_value : word_value;
endfunction

// Changing a strap between these epochs represents a different provisioned device.
always @(negedge cptra_rst_b) begin
    doe_input_fixture_valid = 0;
    if (pending_doe_input_profile >= 0) begin
        if (cptra_pwrgood !== 1'b0)
            $fatal(1, "[provisioning] DOE input profile requires a cold reset");
        for (int dw = 0; dw < `CLP_OBF_KEY_DWORDS; dw++)
            cptra_obf_key[dw] = provisioning_input_word(32'ha5c3_5a3c, dw, pending_doe_input_profile == 1);
        for (int dw = 0; dw < `CLP_OBF_UDS_DWORDS; dw++)
            cptra_uds_tb[dw] = provisioning_input_word(32'h6996_9669, dw, pending_doe_input_profile == 2);
        for (int dw = 0; dw < `CLP_OBF_FE_DWORDS; dw++)
            cptra_fe_tb[dw] = provisioning_input_word(32'h9669_6996, dw, pending_doe_input_profile == 3);
        $display("[provisioning] Applied DOE input profile %0d under cold reset", pending_doe_input_profile);
        pending_doe_input_profile = -1;
    end
    if (pending_csr_input_profile >= 0) begin
        for (int dw = 0; dw < `CLP_CSR_HMAC_KEY_DWORDS; dw++)
            cptra_csr_hmac_key[dw] = pending_csr_input_profile == 2 ? 32'h0b0b_0b0b :
                provisioning_input_word(32'h3c5a_a5c3, dw, pending_csr_input_profile == 1);
        $display("[provisioning] Applied CSR key profile %0d under noncore reset", pending_csr_input_profile);
        pending_csr_input_profile = -1;
    end
end

task automatic check_doe_input_assets(input bit cleared);
    if (`CPTRA_TOP_PATH.cptra_obf_key_reg !== (cleared ? '0 : accepted_obf_key) ||
        `CPTRA_TOP_PATH.obf_uds_seed !== (cleared ? '0 : accepted_uds) ||
        `CPTRA_TOP_PATH.obf_field_entropy !== (cleared ? '0 : accepted_fe))
        $fatal(1, "[provisioning] DOE captured assets mismatch (cleared=%0b)", cleared);
    if (`CPTRA_TOP_PATH.cptra_in_debug_scan_mode !== 1'b0 ||
        `CPTRA_TOP_PATH.cptra_obf_key_dbg !== (cleared ? '0 : accepted_obf_key) ||
        `CPTRA_TOP_PATH.obf_uds_seed_dbg !== (cleared ? '0 : accepted_uds) ||
        `CPTRA_TOP_PATH.obf_field_entropy_dbg !== (cleared ? '0 : accepted_fe) ||
        `CPTRA_TOP_PATH.doe.cptra_obf_key !== (cleared ? '0 : accepted_obf_key) ||
        `CPTRA_TOP_PATH.doe.obf_uds_seed !== (cleared ? '0 : accepted_uds) ||
        `CPTRA_TOP_PATH.doe.obf_field_entropy !== (cleared ? '0 : accepted_fe))
        $fatal(1, "[provisioning] DOE consumer inputs are masked or do not match captured assets");
endtask

task automatic prepare_doe_input_reference();
    int fixture_fd, reference_fd;
    bit fuse_done_seen;
    fuse_done_seen = 0;
    for (int attempt = 0; attempt < 4096; attempt++) begin
        @(negedge core_clk);
        if (`CPTRA_TOP_PATH.soc_ifc_top1.soc_ifc_reg_hwif_out.CPTRA_FUSE_WR_DONE.done.value === 1'b1) begin
            fuse_done_seen = 1;
            break;
        end
    end
    if (!fuse_done_seen) $fatal(1, "[provisioning] Timed out waiting for fuse provisioning");
`ifdef CALIPTRA_MODE_SUBSYSTEM
    if (cptra_obf_uds_fe_vld !== 1'b1)
        $fatal(1, "[provisioning] Expected valid SS fuse inputs before the hold check");
`endif
    accepted_obf_key = cptra_obf_key;
    for (int dw = 0; dw < `CLP_OBF_UDS_DWORDS; dw++) accepted_uds[dw] = cptra_uds_tb[dw];
    for (int dw = 0; dw < `CLP_OBF_FE_DWORDS; dw++) accepted_fe[dw] = cptra_fe_tb[dw];
    if ($isunknown({accepted_obf_key, accepted_uds, accepted_fe, cptra_hek_tb,
                    `CPTRA_TOP_PATH.ocp_lock_en}))
        $fatal(1, "[provisioning] Unknown provisioning fixture");
    check_doe_input_assets(0);
    fixture_fd = $fopen("doe_input_ciphertext.txt", "w");
    if (!fixture_fd) $fatal(1, "[provisioning] Cannot create DOE input fixture");
    for (int dw = 0; dw < `CLP_OBF_KEY_DWORDS; dw++) $fwrite(fixture_fd, "%08x", accepted_obf_key[dw]);
    $fwrite(fixture_fd, "\n2eb94297772851963dd39a1eb95d438f\n");
    for (int dw = 0; dw < `CLP_OBF_UDS_DWORDS; dw++) $fwrite(fixture_fd, "%08x", accepted_uds[dw]);
    $fwrite(fixture_fd, "\n000102030405060708090a0b0c0d0e0f\n");
    for (int dw = 0; dw < `CLP_OBF_FE_DWORDS; dw++) $fwrite(fixture_fd, "%08x", accepted_fe[dw]);
    $fwrite(fixture_fd, "\n101112131415161718191a1b1c1d1e1f\n");
    for (int dw = 0; dw < OCP_LOCK_HEK_NUM_DWORDS; dw++) $fwrite(fixture_fd, "%08x", cptra_hek_tb[dw]);
    $fwrite(fixture_fd, "\n");
    $fclose(fixture_fd);
    if ($system("python doe_test_gen.py --check-inputs") != 0)
        $fatal(1, "[provisioning] DOE input reference generation failed");
    reference_fd = $fopen("doe_input_plaintext.txt", "r");
    if (!reference_fd) $fatal(1, "[provisioning] Cannot open DOE input reference");
    if ($fscanf(reference_fd, "%h\n", expected_uds_plaintext) != 1 ||
        $fscanf(reference_fd, "%h\n", expected_fe_plaintext) != 1 ||
        $fscanf(reference_fd, "%h\n", expected_hek_plaintext) != 1)
        $fatal(1, "[provisioning] Malformed DOE input reference");
    $fclose(reference_fd);
    doe_input_fixture_valid = 1;
endtask

task automatic sweep_blocked_doe_inputs();
    bit saved_valid;
    saved_valid = cptra_obf_uds_fe_vld;
    if (`CPTRA_TOP_PATH.soc_ifc_top1.pwrgood_toggle_hint !== 1'b0 ||
        `CPTRA_TOP_PATH.soc_ifc_top1.Warm_Reset_Capture_Flag !== 1'b1)
        $fatal(1, "[provisioning] DOE late-input sweep requires closed capture windows");
    // Keep the accepted fixture and its plaintext oracle fixed while mutating pins.
`ifdef CALIPTRA_MODE_SUBSYSTEM
    for (int family = 0; family < 3; family++) begin
`else
    for (int family = 0; family < 1; family++) begin
`endif
        for (int phase = 0; phase < 3; phase++) begin
            @(negedge core_clk);
            case (family)
                0: for (int dw = 0; dw < `CLP_OBF_KEY_DWORDS; dw++)
                    cptra_obf_key[dw] = provisioning_input_word(32'ha5c3_5a3c, dw, phase == 1);
                1: for (int dw = 0; dw < `CLP_OBF_UDS_DWORDS; dw++)
                    cptra_uds_tb[dw] = provisioning_input_word(32'h6996_9669, dw, phase == 1);
                2: for (int dw = 0; dw < `CLP_OBF_FE_DWORDS; dw++)
                    cptra_fe_tb[dw] = provisioning_input_word(32'h9669_6996, dw, phase == 1);
            endcase
`ifdef CALIPTRA_MODE_SUBSYSTEM
            if (family != 0) cptra_obf_uds_fe_vld = phase == 1;
`endif
            repeat (4) begin
                @(negedge core_clk);
                check_doe_input_assets(0);
            end
        end
        cptra_obf_key = accepted_obf_key;
        for (int dw = 0; dw < `CLP_OBF_UDS_DWORDS; dw++) cptra_uds_tb[dw] = accepted_uds[dw];
        for (int dw = 0; dw < `CLP_OBF_FE_DWORDS; dw++) cptra_fe_tb[dw] = accepted_fe[dw];
        cptra_obf_uds_fe_vld = saved_valid;
        @(negedge core_clk);
        check_doe_input_assets(0);
    end
    $display("[provisioning] DOE late-input data/valid sweep preserved all captured assets");
endtask

task automatic check_doe_input_results();
    if (!doe_input_fixture_valid) $fatal(1, "[provisioning] DOE input oracle was not prepared");
    for (int dw = 0; dw < `CLP_OBF_UDS_DWORDS; dw++)
        if (`CPTRA_TOP_PATH.key_vault1.kv_reg1.hwif_out.KEY_ENTRY[0][dw].data.value !== expected_uds_plaintext[dw])
            $fatal(1, "[provisioning] DOE UDS plaintext mismatch at DWORD %0d", dw);
    for (int dw = 0; dw < `CLP_OBF_FE_DWORDS; dw++)
        if (`CPTRA_TOP_PATH.key_vault1.kv_reg1.hwif_out.KEY_ENTRY[6][dw].data.value !== expected_fe_plaintext[dw])
            $fatal(1, "[provisioning] DOE FE plaintext mismatch at DWORD %0d", dw);
    if (`CPTRA_TOP_PATH.ocp_lock_en)
        for (int dw = 0; dw < OCP_LOCK_HEK_NUM_DWORDS; dw++)
            if (`CPTRA_TOP_PATH.key_vault1.kv_reg1.hwif_out.KEY_ENTRY[22][dw].data.value !== expected_hek_plaintext[dw])
                $fatal(1, "[provisioning] DOE HEK plaintext mismatch at DWORD %0d", dw);
    check_doe_input_assets(0);
    $display("[provisioning] DOE plaintexts match the accepted input fixture");
endtask

task automatic check_csr_input_asset(input bit locked);
    if (`CPTRA_TOP_PATH.cptra_security_state_Latched.device_lifecycle !== DEVICE_MANUFACTURING ||
        `CPTRA_TOP_PATH.csr_hmac_key_lock !== locked ||
        `CPTRA_TOP_PATH.cptra_in_debug_scan_mode !== 1'b0 ||
        $isunknown(cptra_csr_hmac_key))
        $fatal(1, "[provisioning] CSR key lifecycle, lock, debug or source precondition failed");
    if (`CPTRA_TOP_PATH.cptra_csr_hmac_key_reg !== (locked ? '0 : cptra_csr_hmac_key) ||
        `CPTRA_TOP_PATH.cptra_csr_hmac_key_dbg !== (locked ? '0 : cptra_csr_hmac_key) ||
        `CPTRA_TOP_PATH.hmac.cptra_csr_hmac_key !== (locked ? '0 : cptra_csr_hmac_key))
        $fatal(1, "[provisioning] CSR captured/consumer key mismatch (locked=%0b)", locked);
endtask

task automatic sweep_blocked_csr_input();
    logic [`CLP_CSR_HMAC_KEY_DWORDS-1:0][31:0] saved_key;
    check_csr_input_asset(1);
    saved_key = cptra_csr_hmac_key;
    for (int phase = 0; phase < 3; phase++) begin
        @(negedge core_clk);
        for (int dw = 0; dw < `CLP_CSR_HMAC_KEY_DWORDS; dw++)
            cptra_csr_hmac_key[dw] = provisioning_input_word(32'h3c5a_a5c3, dw, phase == 1);
        repeat (4) begin
            @(negedge core_clk);
            check_csr_input_asset(1);
        end
    end
    cptra_csr_hmac_key = saved_key;
    @(negedge core_clk);
    check_csr_input_asset(1);
    $display("[provisioning] CSR late-input sweep preserved the locked zero key");
endtask

initial begin : provisioning_input_commands
    provisioning_test_ctrl_t command;
    bit cleared;
    if ($test$plusargs("CALIPTRA_TEST_DOE_INPUTS") && $test$plusargs("CALIPTRA_TEST_CSR_KEY_INPUTS"))
        $fatal(1, "DOE and CSR provisioning-input test modes are mutually exclusive");
    forever begin
        @(posedge provisioning_test_ctrl.request);
        command = provisioning_test_ctrl;
        if ($isunknown(command.token) || int'(command.token) <= last_provisioning_token)
            $fatal(1, "[provisioning] Command token did not advance across requests/resets");
        last_provisioning_token = int'(command.token);
        if (command.operation inside {8'h00, 8'h01, 8'h02, [8'h10:8'h13]}) begin
            if (!$test$plusargs("CALIPTRA_TEST_DOE_INPUTS"))
                $fatal(1, "[provisioning] DOE command requires CALIPTRA_TEST_DOE_INPUTS");
        end
        else if (command.operation inside {8'h20, 8'h21, [8'h30:8'h32]}) begin
            if (!$test$plusargs("CALIPTRA_TEST_CSR_KEY_INPUTS"))
                $fatal(1, "[provisioning] CSR command requires CALIPTRA_TEST_CSR_KEY_INPUTS");
        end
        else $fatal(1, "[provisioning] Unknown operation %02x", command.operation);
        provisioning_command_interrupted = 0;
        provisioning_command_active = 1;
        if (cptra_rst_b !== 1'b1 || cptra_error_fatal !== 1'b0 || cptra_error_non_fatal !== 1'b0)
            $fatal(1, "[provisioning] Command requires reset released and no hardware error");
        case (command.operation)
            8'h00: begin
                if (pending_doe_input_profile >= 0) $fatal(1, "[provisioning] DOE profile reset was not observed");
                prepare_doe_input_reference();
                sweep_blocked_doe_inputs();
            end
            8'h01: check_doe_input_results();
            8'h02: begin
                if (!doe_input_fixture_valid) $fatal(1, "[provisioning] No accepted DOE fixture to clear");
                cleared = 0;
                for (int attempt = 0; attempt < 128; attempt++) begin
                    @(negedge core_clk);
                    if (`CPTRA_TOP_PATH.cptra_obf_key_reg === '0 &&
                        `CPTRA_TOP_PATH.obf_uds_seed === '0 &&
                        `CPTRA_TOP_PATH.obf_field_entropy === '0) begin
                        cleared = 1;
                        break;
                    end
                end
                if (!cleared) $fatal(1, "[provisioning] Timed out waiting for DOE asset clearing");
                check_doe_input_assets(1);
                $display("[provisioning] DOE obfuscation assets cleared");
            end
            8'h10, 8'h11, 8'h12, 8'h13: begin
                if (pending_doe_input_profile >= 0) $fatal(1, "[provisioning] DOE profile already pending");
                if (!doe_input_fixture_valid) $fatal(1, "[provisioning] No accepted DOE fixture before profile change");
                check_doe_input_assets(1);
                pending_doe_input_profile = int'(command.operation[3:0]);
            end
            8'h20: begin
                if (pending_csr_input_profile >= 0) $fatal(1, "[provisioning] CSR profile reset was not observed");
                check_csr_input_asset(0);
                $display("[provisioning] CSR key captured and selected without debug masking");
            end
            8'h21: sweep_blocked_csr_input();
            8'h30, 8'h31, 8'h32: begin
                if (pending_csr_input_profile >= 0) $fatal(1, "[provisioning] CSR profile already pending");
                pending_csr_input_profile = int'(command.operation[3:0]);
            end
            default: $fatal(1, "[provisioning] Unknown operation %02x", command.operation);
        endcase
        if (provisioning_command_interrupted || cptra_rst_b !== 1'b1 ||
            cptra_error_fatal !== 1'b0 || cptra_error_non_fatal !== 1'b0)
            $fatal(1, "[provisioning] Command interrupted; not publishing completion");
        provisioning_command_active = 0;
        generic_input_wires = {32'h0, 8'hc6, 8'h00, command.token, command.operation};
    end
end
