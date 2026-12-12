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

logic [SOC_IFC_ADDR_W-1:0] soc_ifc_reg_req_offset;
logic stash_data_access;
logic stash_control_access;
int unsigned stash_word_index;
int unsigned stash_slot_index;

// Requests retain the register-window base; keep the full width to avoid aliases.
assign soc_ifc_reg_req_offset =
    soc_ifc_reg_req_data.addr - SOC_IFC_ADDR_W'(SOC_IFC_REG_START_ADDR);

assign stash_data_access = soc_ifc_reg_req_dv &&
    (soc_ifc_reg_req_offset inside
     {[`SOC_IFC_REG_STASH_BANK_SLOT_DATA_0:`SOC_IFC_REG_STASH_BANK_SOC_LOCK-1]});
assign stash_control_access = soc_ifc_reg_req_dv &&
    (soc_ifc_reg_req_offset inside
     {[`SOC_IFC_REG_STASH_BANK_SOC_LOCK:`SOC_IFC_REG_STASH_BANK_STATUS]});
assign stash_word_index =
    int'((soc_ifc_reg_req_offset - `SOC_IFC_REG_STASH_BANK_SLOT_DATA_0) >> 2);
assign stash_slot_index = stash_word_index / SOC_IFC_STASH_DWORDS_PER_SLOT;

typedef enum logic [2:0] {
    STASH_WR_OPEN, STASH_WR_CPU, STASH_WR_USER, STASH_WR_SLOT_LOCK,
    STASH_WR_END, STASH_WR_CPTRA_LOCK, STASH_WR_UNUSED_SLOT
} stash_write_context_e;
stash_write_context_e stash_write_context;

always_comb begin
    stash_write_context = STASH_WR_OPEN;
`ifdef CALIPTRA_MODE_SUBSYSTEM
    if (stash_slot_index != 0)
        stash_write_context = STASH_WR_UNUSED_SLOT;
    else
`endif
    if (!soc_ifc_reg_req_data.soc_req)
        stash_write_context = STASH_WR_CPU;
    else if (!stash_axi_user_valid)
        stash_write_context = STASH_WR_USER;
    else if (soc_ifc_reg_hwif_out.STASH_BANK_CPTRA_LOCK.cptra_lock.value)
        stash_write_context = STASH_WR_CPTRA_LOCK;
    else if (soc_ifc_reg_hwif_out.STASH_END_STASH.end_stash.value)
        stash_write_context = STASH_WR_END;
    else if (stash_slot_index < SOC_IFC_STASH_NUM_SLOTS &&
             stash_slot_locked[stash_slot_index])
        stash_write_context = STASH_WR_SLOT_LOCK;
end

covergroup soc_ifc_stash_data_cg @(posedge clk iff (cptra_rst_b && stash_data_access));
    word_cp: coverpoint stash_word_index {
        bins word_index[] = {[0:SOC_IFC_STASH_NUM_SLOT_DATA-1]};
    }
    payload_cp: coverpoint (stash_word_index % SOC_IFC_STASH_DWORDS_PER_SLOT) {
        bins metadata = {0};
        bins measurement = {[1:12]};
        bins context_data = {[13:24]};
        bins svn = {25};
    }
    // These are access contexts; the directed test independently checks enforcement.
    write_context_cp: coverpoint stash_write_context iff (soc_ifc_reg_req_data.write) {
        bins open_bank = {STASH_WR_OPEN};
        bins cpu_write = {STASH_WR_CPU};
        bins invalid_user = {STASH_WR_USER};
        bins slot_locked = {STASH_WR_SLOT_LOCK};
        bins end_stash = {STASH_WR_END};
        bins cptra_locked = {STASH_WR_CPTRA_LOCK};
`ifdef CALIPTRA_MODE_SUBSYSTEM
        bins unused_slot = {STASH_WR_UNUSED_SLOT};
`endif
    }
    read_port_cp: coverpoint soc_ifc_reg_req_data.soc_req iff (!soc_ifc_reg_req_data.write);
endgroup
soc_ifc_stash_data_cg stash_data_cg = new();

covergroup soc_ifc_stash_control_cg @(posedge clk iff (cptra_rst_b && stash_control_access));
    register_cp: coverpoint ((soc_ifc_reg_req_offset - `SOC_IFC_REG_STASH_BANK_SOC_LOCK) >> 2) {
        bins soc_lock = {0};
        bins end_stash = {1};
        bins cptra_lock = {2};
        bins status = {3};
    }
    access_cp: coverpoint {soc_ifc_reg_req_data.soc_req, soc_ifc_reg_req_data.write};
    register_access_cross: cross register_cp, access_cp;
    slot_locks_cp: coverpoint stash_slot_locked iff (!soc_ifc_reg_req_data.write) {
        bins unlocked = {0};
`ifdef CALIPTRA_MODE_SUBSYSTEM
        bins all_locked = {1};
`else
        bins partial_locks = {[1:254]};
        bins all_locked = {255};
`endif
    }
    end_cp: coverpoint soc_ifc_reg_hwif_out.STASH_END_STASH.end_stash.value
        iff (!soc_ifc_reg_req_data.write);
    cptra_lock_cp: coverpoint soc_ifc_reg_hwif_out.STASH_BANK_CPTRA_LOCK.cptra_lock.value
        iff (!soc_ifc_reg_req_data.write);
    finalization_cross: cross end_cp, cptra_lock_cp;
endgroup
soc_ifc_stash_control_cg stash_control_cg = new();

covergroup soc_ifc_internal_trace_ctrl_cg @(posedge clk iff (cptra_noncore_rst_b &&
    soc_ifc_reg_req_dv && soc_ifc_reg_req_offset == `SOC_IFC_REG_INTERNAL_TRACE_CTRL));
    select_cp: coverpoint soc_ifc_reg_hwif_out.internal_trace_ctrl.trace_shadow_core_sel.value {
        bins main_core = {0};
        bins shadow_core = {1};
        bins select_shadow = (0 => 1);
        bins select_main = (1 => 0);
    }
    write_cp: coverpoint {soc_ifc_reg_req_data.soc_req, soc_ifc_reg_req_data.wdata[0]}
        iff (soc_ifc_reg_req_data.write);
    read_port_cp: coverpoint soc_ifc_reg_req_data.soc_req iff (!soc_ifc_reg_req_data.write);
endgroup
soc_ifc_internal_trace_ctrl_cg internal_trace_ctrl_cg = new();

covergroup soc_ifc_internal_csr_hmac_key_lock_cg @(posedge clk iff (cptra_noncore_rst_b &&
    soc_ifc_reg_req_dv && soc_ifc_reg_req_offset == `SOC_IFC_REG_INTERNAL_CSR_HMAC_KEY_LOCK));
    lock_cp: coverpoint soc_ifc_reg_hwif_out.internal_csr_hmac_key_lock.lock.value {
        bins unlocked = {0};
        bins locked = {1};
        bins set_lock = (0 => 1);
        bins reset_lock = (1 => 0);
    }
    write_cp: coverpoint {soc_ifc_reg_req_data.soc_req, soc_ifc_reg_req_data.wdata[0]}
        iff (soc_ifc_reg_req_data.write);
    read_port_cp: coverpoint soc_ifc_reg_req_data.soc_req iff (!soc_ifc_reg_req_data.write);
endgroup
soc_ifc_internal_csr_hmac_key_lock_cg internal_csr_hmac_key_lock_cg = new();

covergroup soc_ifc_hw_config_fields_cg @(posedge clk iff (cptra_noncore_rst_b &&
    soc_ifc_reg_req_dv && !soc_ifc_reg_req_data.write &&
    soc_ifc_reg_req_offset == `SOC_IFC_REG_CPTRA_HW_CONFIG));
    dcls_cp: coverpoint soc_ifc_reg_hwif_out.CPTRA_HW_CONFIG.DCLS_en.value;
    read_port_cp: coverpoint soc_ifc_reg_req_data.soc_req;
`ifdef CALIPTRA_MODE_SUBSYSTEM
    ocp_lock_cp: coverpoint soc_ifc_reg_hwif_out.CPTRA_HW_CONFIG.OCP_LOCK_MODE_en.value;
`ifdef CALIPTRA_INTERNAL_TRNG
    dual_itrng_cp: coverpoint soc_ifc_reg_hwif_out.CPTRA_HW_CONFIG.dual_iTRNG_en.value;
    config_read_cross: cross dcls_cp, ocp_lock_cp, dual_itrng_cp, read_port_cp;
`else
    config_read_cross: cross dcls_cp, ocp_lock_cp, read_port_cp;
`endif
`else
    config_read_cross: cross dcls_cp, read_port_cp;
`endif
endgroup
soc_ifc_hw_config_fields_cg hw_config_fields_cg = new();

covergroup soc_ifc_dcls_reporting_cg @(posedge clk iff cptra_noncore_rst_b);
    qualification_cp: coverpoint fw_update_rst_window iff (cptra_hw_fatal_errors.rv_dcls_error) {
        bins normal_report = {0};
        bins reset_window = {1};
    }
    status_cp: coverpoint soc_ifc_reg_hwif_out.CPTRA_HW_ERROR_FATAL.rv_dcls_err.value {
        bins clear = {0};
        bins set = {1};
        bins reported = (0 => 1);
        bins cleared = (1 => 0);
    }
    output_cp: coverpoint cptra_error_fatal {
        bins inactive = {0};
        bins active = {1};
        bins asserted = (0 => 1);
        bins reset_output = (1 => 0);
    }
    clear_port_cp: coverpoint soc_ifc_reg_req_data.soc_req iff (soc_ifc_reg_req_dv &&
        soc_ifc_reg_req_data.write && soc_ifc_reg_req_offset == `SOC_IFC_REG_CPTRA_HW_ERROR_FATAL &&
        soc_ifc_reg_req_data.wdata[`SOC_IFC_REG_CPTRA_HW_ERROR_FATAL_RV_DCLS_ERR_LOW]);
    fw_reset_key_lock_cp: coverpoint soc_ifc_reg_hwif_out.internal_csr_hmac_key_lock.lock.value
        iff (fw_update_rst_window);
endgroup
soc_ifc_dcls_reporting_cg dcls_reporting_cg = new();
