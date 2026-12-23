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

`ifndef VERILATOR

interface hmac_ctrl_cov_if
    import kv_defines_pkg::*;
    (
    input logic           clk,
    input logic           reset_n,
    input logic           cptra_pwrgood,

    input logic           ocp_lock_in_progress
);

    logic init;
    logic next;
    logic zeroize;
    logic mode;
    logic csr_mode;
    logic last;
    logic ready;
    logic valid;
    logic restore;
    logic is_last_op;

    logic core_tag_we;

    logic kv_key_data_present;
    logic kv_block_data_present;
    logic dest_keyvault;
    logic tag_was_masked;
    logic awaiting_zeroize;

    logic key_mode_error_edge;
    logic key_zero_error_edge;
    logic invalid_cmd_error_edge;
    logic intermediate_tag_hidden_edge;

    logic error_intr;
    logic notif_intr;

    logic debug_scan_zeroize;

    logic [4:0] hmac_cmd;

    kv_write_filter_metrics_t kv_write_metrics;
    kv_write_ctrl_reg_t       kv_write_ctrl_reg;

    assign init       = hmac_ctrl.hmac_inst.init_reg;
    assign next       = hmac_ctrl.hmac_inst.next_reg;
    assign zeroize    = hmac_ctrl.hmac_inst.zeroize_reg;
    assign mode       = hmac_ctrl.hmac_inst.mode_reg;
    assign csr_mode   = hmac_ctrl.hmac_inst.csr_mode_reg;
    assign last       = hmac_ctrl.hmac_inst.last_reg;
    assign ready      = hmac_ctrl.hmac_inst.ready_reg;
    assign valid      = hmac_ctrl.hmac_inst.tag_valid_reg;
    assign restore    = hmac_ctrl.hmac_inst.restore_reg;
    assign is_last_op = hmac_ctrl.hmac_inst.is_last_op_reg;

    assign core_tag_we           = hmac_ctrl.hmac_inst.core_tag_we;
    assign kv_key_data_present   = hmac_ctrl.hmac_inst.kv_key_data_present;
    assign kv_block_data_present = hmac_ctrl.hmac_inst.kv_block_data_present;
    assign dest_keyvault         = hmac_ctrl.hmac_inst.dest_keyvault;
    assign tag_was_masked        = hmac_ctrl.hmac_inst.tag_was_masked_reg;
    assign awaiting_zeroize      = hmac_ctrl.hmac_inst.awaiting_zeroize;

    assign key_mode_error_edge          = hmac_ctrl.hmac_inst.key_mode_error_edge;
    assign key_zero_error_edge          = hmac_ctrl.hmac_inst.key_zero_error_edge;
    assign invalid_cmd_error_edge       = hmac_ctrl.hmac_inst.invalid_cmd_error_edge;
    assign intermediate_tag_hidden_edge = hmac_ctrl.hmac_inst.intermediate_tag_hidden_edge;

    assign error_intr = hmac_ctrl.hmac_inst.error_intr;
    assign notif_intr = hmac_ctrl.hmac_inst.notif_intr;

    assign debug_scan_zeroize = hmac_ctrl.hmac_inst.debugUnlock_or_scan_mode_switch;

    // hmac_cmd bit layout: {restore, last, next, init, zeroize}.
    assign hmac_cmd = {hmac_ctrl.hmac_inst.hwif_out.HMAC512_CTRL.RESTORE.value,
                       hmac_ctrl.hmac_inst.hwif_out.HMAC512_CTRL.LAST.value,
                       hmac_ctrl.hmac_inst.hwif_out.HMAC512_CTRL.NEXT.value,
                       hmac_ctrl.hmac_inst.hwif_out.HMAC512_CTRL.INIT.value,
                       hmac_ctrl.hmac_inst.hwif_out.HMAC512_CTRL.ZEROIZE.value};

    assign kv_write_metrics  = hmac_ctrl.hmac_inst.kv_write_metrics;
    assign kv_write_ctrl_reg = hmac_ctrl.hmac_inst.kv_write_ctrl_reg;

    covergroup hmac_ctrl_cov_grp @(posedge clk);
        reset_cp: coverpoint reset_n;

        init_cp:             coverpoint init;
        next_cp:             coverpoint next;
        zeroize_cp:          coverpoint zeroize;
        mode_cp:             coverpoint mode;
        csr_mode_cp:         coverpoint csr_mode;
        last_cp:             coverpoint last;
        restore_cp:          coverpoint restore;
        ready_cp:            coverpoint ready;
        valid_cp:            coverpoint valid;
        is_last_op_cp:       coverpoint is_last_op;
        awaiting_zeroize_cp: coverpoint awaiting_zeroize;

        core_tag_we_cp: coverpoint core_tag_we;

        // KV / CSR / dest-KV cause bins for intermediate_tag_hidden.
        kv_key_present_cp:   coverpoint kv_key_data_present   { bins asserted = {1'b1}; }
        kv_block_present_cp: coverpoint kv_block_data_present { bins asserted = {1'b1}; }
        dest_keyvault_cp:    coverpoint dest_keyvault         { bins asserted = {1'b1}; }
        tag_was_masked_cp:   coverpoint tag_was_masked        { bins asserted = {1'b1}; }

        // Per-bit error interrupt status.
        error0_sts_cp: coverpoint key_mode_error_edge          { bins fired = {1'b1}; }
        error1_sts_cp: coverpoint key_zero_error_edge          { bins fired = {1'b1}; }
        error2_sts_cp: coverpoint invalid_cmd_error_edge       { bins fired = {1'b1}; }
        error3_sts_cp: coverpoint intermediate_tag_hidden_edge { bins fired = {1'b1}; }

        // Aggregated SoC interrupts.
        error_intr_cp: coverpoint error_intr { bins asserted = {1'b1}; }
        notif_intr_cp: coverpoint notif_intr { bins asserted = {1'b1}; }

        // Debug-unlock / scan-mode driven zeroize.
        debug_scan_zeroize_cp: coverpoint debug_scan_zeroize;

        // {restore, last, next, init, zeroize} — 32 encodings.
        hmac_cmd_cp: coverpoint hmac_cmd {
            bins cmd[] = {[0:31]};
        }

        // Cross every CTRL encoding with MODE (HMAC-384 x HMAC-512).
        hmac_cmd_x_mode: cross hmac_cmd_cp, mode_cp;

        // Ready / zeroize crosses.
        mode_ready_cp:             cross ready_cp, mode_cp;
        zeroize_ready_cp:          cross ready_cp, zeroize_cp;
        awaiting_zeroize_ready_cp: cross awaiting_zeroize_cp, ready_cp {
            illegal_bins ready_before_zeroize = binsof(awaiting_zeroize_cp) intersect {1'b1}
                                               && binsof(ready_cp) intersect {1'b1};
        }

        // Per-bit x mode crosses.
        zeroize_x_mode_cp:  cross zeroize_cp,   mode_cp;
        restore_x_mode_cp:  cross restore_cp,   mode_cp;
        init_x_mode_cp:     cross init_cp,      mode_cp;
        next_x_mode_cp:     cross next_cp,      mode_cp;
        last_x_mode_cp:     cross last_cp,      mode_cp;
        error0_x_mode_cp:   cross error0_sts_cp, mode_cp;
        error1_x_mode_cp:   cross error1_sts_cp, mode_cp;
        error2_x_mode_cp:   cross error2_sts_cp, mode_cp;
        error3_x_mode_cp:   cross error3_sts_cp, mode_cp;

        // csr_mode dimension (HMAC-512 only — HMAC-256 has no CSR key path).
        csr_mode_ready_cp:  cross ready_cp, csr_mode_cp;
        csr_mode_x_mode_cp: cross csr_mode_cp, mode_cp;

    endgroup

    covergroup hmac_ocp_lock_cov_grp @(posedge clk);

        ocp_lock_in_progress_cp: coverpoint ocp_lock_in_progress;

        kv_read_entry_0_cp: coverpoint {kv_write_metrics.kv_data0_present, kv_write_metrics.kv_data0_entry} 
        iff (init | next) {
            bins fw = {[0:23]}; //{1'b0, [0:$]};
            bins lower_slots = {[32:47]}; //{1'b1, [0:15]};
            bins upper_slots = {[48:54]}; //{1'b1, [16:22]};
            bins slot_23 = {55}; //{1'b1, 23};
        }

        kv_read_entry_1_cp: coverpoint {kv_write_metrics.kv_data1_present, kv_write_metrics.kv_data1_entry} 
        iff (init | next) {
            bins fw = {[0:23]}; //{1'b0, [0:$]};
            bins lower_slots = {[32:47]}; //{1'b1, [0:15]};
            bins upper_slots = {[48:54]}; //{1'b1, [16:22]};
            bins slot_23 = {55}; //{1'b1, 23};
        }

        kv_write_entry_cp: coverpoint {kv_write_ctrl_reg.write_en, kv_write_metrics.kv_write_entry}
        iff (init | next) {
            bins fw = {[0:23]}; //{1'b0, [0:$]};
            bins lower_slots = {[32:47]}; //{1'b1, [0:15]};
            bins upper_slots = {[48:54]}; //{1'b1, [16:22]};
            bins slot_23 = {55}; //{1'b1, 23};
        }

        ocp_lock_X_kv_entry: cross ocp_lock_in_progress_cp, kv_write_entry_cp, kv_read_entry_0_cp, kv_read_entry_1_cp;

    endgroup    

    hmac_ctrl_cov_grp     hmac_ctrl_cov_grp1     = new();
    hmac_ocp_lock_cov_grp hmac_ocp_lock_cov_grp1 = new();

endinterface

`endif
