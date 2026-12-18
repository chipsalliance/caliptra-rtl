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
//----------------------------------------------------------------------
// kv_sva
//
// Observe-only block-level SVA monitors for Key Vault data-plane isolation,
// lock stickiness, clear preemption, OCP Lock region filtering, and sparse
// client FSM transitions. Bound non-intrusively into kv, kv_read_rule_check,
// kv_write_rule_check, and kv_fsm.
//----------------------------------------------------------------------

`include "caliptra_sva.svh"

module kv_sva
    import kv_defines_pkg::*;
    import kv_reg_pkg::*;
    (
    input logic                                             clk,
    input logic                                             rst_b,
    input logic                                             core_only_rst_b,
    input logic                                             fw_update_rst_window,
    input logic                                             debugUnlock_or_scan_mode_switch,
    input logic                                             flush_keyvault,
    input logic                                             kv_multi_write_err,
    input logic [KV_NUM_KEYS-1:0]                           lock_wr_q,
    input logic [KV_NUM_KEYS-1:0]                           lock_use_q,
    input logic [KV_NUM_KEYS-1:0]                           key_entry_clear,
    input logic [KV_NUM_KEYS-1:0]                           boot_flow_key_clear,
    input kv_read_t [KV_NUM_READ-1:0]                       kv_read,
    input kv_write_t [KV_NUM_WRITE-1:0]                     kv_write,
    input kv_rd_resp_t [KV_NUM_READ-1:0]                    kv_rd_resp,
    input kv_wr_resp_t [KV_NUM_WRITE-1:0]                   kv_wr_resp,
    input logic [ECC_NUM_DWORDS-1:0][31:0]                  pcr_ecc_signing_key,
    input logic [MLDSA_NUM_DWORDS-1:0][31:0]                pcr_mldsa_signing_key,
    input kv_reg__in_t                                      kv_reg_hwif_in,
    input kv_reg__out_t                                     kv_reg_hwif_out
    );

    // ------------------------------------------------------------------
    // 1. Software Key-Data Isolation & Per-Slot Lock / Clear Invariants
    // ------------------------------------------------------------------
    for (genvar entry = 0; entry < KV_NUM_KEYS; entry++) begin : gen_kv_slot_sva

        // Once set, lock_wr and lock_use registers remain sticky until core_only_rst_b.
        `CALIPTRA_ASSERT(A_kv_lock_wr_sticky,
            kv_reg_hwif_out.KEY_CTRL[entry].lock_wr.value |=>
                kv_reg_hwif_out.KEY_CTRL[entry].lock_wr.value,
            clk, (!core_only_rst_b || !rst_b))

        `CALIPTRA_ASSERT(A_kv_lock_use_sticky,
            kv_reg_hwif_out.KEY_CTRL[entry].lock_use.value |=>
                kv_reg_hwif_out.KEY_CTRL[entry].lock_use.value,
            clk, (!core_only_rst_b || !rst_b))

        // Software clear requests on a write-locked or use-locked slot must not
        // trigger key_entry_clear unless a hardware multi-write error or cold-boot
        // phase transition clear occurs.
        `CALIPTRA_ASSERT(A_kv_locked_slot_blocks_sw_clear,
            ((lock_wr_q[entry] || lock_use_q[entry]) &&
             !kv_multi_write_err && !boot_flow_key_clear[entry] && !key_entry_clear[entry]) |=>
                !key_entry_clear[entry],
            clk, !rst_b)

        // Active slot clear must assert hwclr and suppress write enables on metadata.
        `CALIPTRA_ASSERT(A_kv_clear_preempts_ctrl_we,
            key_entry_clear[entry] |->
                (kv_reg_hwif_in.KEY_CTRL[entry].dest_valid.hwclr &&
                 kv_reg_hwif_in.KEY_CTRL[entry].last_dword.hwclr &&
                 !kv_reg_hwif_in.KEY_CTRL[entry].dest_valid.we &&
                 !kv_reg_hwif_in.KEY_CTRL[entry].last_dword.we),
            clk, !rst_b)

        // Locked slots and fw_update_rst_window must suppress control metadata writes.
        `CALIPTRA_ASSERT(A_kv_locked_or_fw_upd_blocks_ctrl_we,
            (lock_wr_q[entry] || lock_use_q[entry] || fw_update_rst_window) |->
                (!kv_reg_hwif_in.KEY_CTRL[entry].dest_valid.we &&
                 !kv_reg_hwif_in.KEY_CTRL[entry].last_dword.we),
            clk, !rst_b)

        for (genvar dword = 0; dword < KV_NUM_DWORDS; dword++) begin : gen_kv_dword_sva
            // CPU AHB software writes to KEY_ENTRY are permanently disabled (swwel = 1).
            `CALIPTRA_ASSERT(A_kv_sw_write_always_locked,
                kv_reg_hwif_in.KEY_ENTRY[entry][dword].data.swwel == 1'b1,
                clk, !rst_b)

            // Locked slots block hardware key-data writes unless debug unlock / scan flush occurs.
            `CALIPTRA_ASSERT(A_kv_locked_slot_blocks_data_we,
                ((lock_wr_q[entry] || lock_use_q[entry]) && !debugUnlock_or_scan_mode_switch) |->
                    !kv_reg_hwif_in.KEY_ENTRY[entry][dword].data.we,
                clk, !rst_b)

            // Firmware-update reset window blocks hardware key-data writes unless flushing secrets.
            `CALIPTRA_ASSERT(A_kv_fw_upd_window_blocks_data_we,
                (fw_update_rst_window && !flush_keyvault) |->
                    !kv_reg_hwif_in.KEY_ENTRY[entry][dword].data.we,
                clk, !rst_b)

            // Active slot clear asserts hwclr and suppresses concurrent key-data writes.
            `CALIPTRA_ASSERT(A_kv_clear_preempts_data_we,
                key_entry_clear[entry] |->
                    (kv_reg_hwif_in.KEY_ENTRY[entry][dword].data.hwclr &&
                     !kv_reg_hwif_in.KEY_ENTRY[entry][dword].data.we),
                clk, !rst_b)
        end
    end

    // Simultaneous writes from multiple crypto producers must clear all slots next cycle.
    `CALIPTRA_ASSERT(A_kv_multi_write_err_clears_all_slots,
        kv_multi_write_err |=> (&key_entry_clear),
        clk, !rst_b)

    // ------------------------------------------------------------------
    // 2. Read Mux Access Control & Zero-Leakage Invariants
    // ------------------------------------------------------------------
    for (genvar rc = 0; rc < KV_NUM_READ; rc++) begin : gen_kv_read_mux_sva
        logic [KV_NUM_KEYS-1:0] rd_entry_unauthorized;
        for (genvar entry = 0; entry < KV_NUM_KEYS; entry++) begin : gen_rd_auth_vec
            assign rd_entry_unauthorized[entry] =
                (kv_read[rc].read_entry == KV_ENTRY_ADDR_W'(entry)) &&
                (lock_use_q[entry] ||
                 !kv_reg_hwif_out.KEY_CTRL[entry].dest_valid.value[rc] ||
                 fw_update_rst_window);
        end

        // Any read targeting a valid slot without dest_valid permission, with lock_use
        // set, or during fw_update_rst_window must flag error and return zero data.
        `CALIPTRA_ASSERT(A_kv_unauthorized_read_flags_error,
            (|rd_entry_unauthorized) |-> kv_rd_resp[rc].error,
            clk, !rst_b)

        `CALIPTRA_ASSERT(A_kv_unauthorized_read_zeros_data,
            ((|rd_entry_unauthorized) || (kv_read[rc].read_entry >= KV_ENTRY_ADDR_W'(KV_NUM_KEYS))) |->
                (kv_rd_resp[rc].read_data == '0),
            clk, !rst_b)
    end

    // ------------------------------------------------------------------
    // 3. Write Response Error Reporting
    // ------------------------------------------------------------------
    for (genvar wc = 0; wc < KV_NUM_WRITE; wc++) begin : gen_kv_write_resp_sva
        logic [KV_NUM_KEYS-1:0] wr_entry_blocked;
        for (genvar entry = 0; entry < KV_NUM_KEYS; entry++) begin : gen_wr_blk_vec
            assign wr_entry_blocked[entry] =
                kv_write[wc].write_en &&
                (kv_write[wc].write_entry == KV_ENTRY_ADDR_W'(entry)) &&
                (key_entry_clear[entry] || lock_wr_q[entry] || lock_use_q[entry] || fw_update_rst_window);
        end

        `CALIPTRA_ASSERT(A_kv_blocked_write_flags_error,
            (|wr_entry_blocked) |-> kv_wr_resp[wc].error,
            clk, !rst_b)
    end

    // ------------------------------------------------------------------
    // 4. PCR Signing Key Sideload Mapping
    // ------------------------------------------------------------------
    for (genvar dw = 0; dw < ECC_NUM_DWORDS; dw++) begin : gen_pcr_ecc_sva
        `CALIPTRA_ASSERT(A_kv_pcr_ecc_key_mapping,
            pcr_ecc_signing_key[dw] ==
                kv_reg_hwif_out.KEY_ENTRY[KV_ENTRY_FOR_ECC_SIGNING][dw].data.value,
            clk, !rst_b)
    end

    for (genvar dw = 0; dw < MLDSA_NUM_DWORDS; dw++) begin : gen_pcr_mldsa_sva
        `CALIPTRA_ASSERT(A_kv_pcr_mldsa_key_mapping,
            pcr_mldsa_signing_key[dw] ==
                kv_reg_hwif_out.KEY_ENTRY[KV_ENTRY_FOR_MLDSA_SIGNING][dw].data.value,
            clk, !rst_b)
    end

endmodule

module kv_read_rule_check_sva
    import kv_defines_pkg::*;
    (
    input logic                        clk,
    input logic                        rst_b,
    input logic                        read_en_i,
    input logic                        read_done,
    input logic                        read_en_o,
    input kv_read_filter_metrics_t     read_metrics,
    input logic                        read_allow
    );

    // During OCP Lock, only AXI DMA may read OCP_LOCK_KEY_RELEASE_KV_SLOT.
    `CALIPTRA_ASSERT(A_kv_rd_rule_blocks_non_dma_key_release,
        (!read_done && read_en_i && read_metrics.ocp_lock_in_progress &&
         (read_metrics.kv_key_entry == OCP_LOCK_KEY_RELEASE_KV_SLOT) &&
         (read_metrics.kv_read_dest != (KV_NUM_READ'(1) << KV_DEST_IDX_DMA_DATA))) |=>
            (read_en_o && !read_allow),
        clk, !rst_b)

    `CALIPTRA_ASSERT(A_kv_rd_rule_done_clears_allow,
        read_done |=> (!read_allow && !read_en_o),
        clk, !rst_b)

endmodule

module kv_write_rule_check_sva
    import kv_defines_pkg::*;
    (
    input logic                         clk,
    input logic                         rst_b,
    input kv_write_filter_metrics_t     write_metrics,
    input logic                         write_allow
    );

    // During OCP Lock, no engine other than AES may write OCP_LOCK_KEY_RELEASE_KV_SLOT.
    `CALIPTRA_ASSERT(A_kv_wr_rule_blocks_non_aes_key_release,
        (write_metrics.ocp_lock_in_progress &&
         (write_metrics.kv_write_entry == OCP_LOCK_KEY_RELEASE_KV_SLOT) &&
         |(write_metrics.kv_write_src & ~(KV_NUM_WRITE'(1) << KV_WRITE_IDX_AES))) |=>
            !write_allow,
        clk, !rst_b)

    // Standard-region inputs cannot write to OCP Lock slots while OCP Lock is active.
    `CALIPTRA_ASSERT(A_kv_wr_rule_blocks_std_to_lock,
        (write_metrics.ocp_lock_in_progress &&
         ((write_metrics.kv_data0_present &&
           (write_metrics.kv_data0_entry inside {[KV_STANDARD_SLOT_LOW:KV_STANDARD_SLOT_HI]})) ||
          (write_metrics.kv_data1_present &&
           (write_metrics.kv_data1_entry inside {[KV_STANDARD_SLOT_LOW:KV_STANDARD_SLOT_HI]}))) &&
         !(write_metrics.kv_write_entry inside {[KV_STANDARD_SLOT_LOW:KV_STANDARD_SLOT_HI]})) |=>
            !write_allow,
        clk, !rst_b)

    // OCP Lock inputs cannot write to Standard-region slots while OCP Lock is active.
    `CALIPTRA_ASSERT(A_kv_wr_rule_blocks_lock_to_std,
        (write_metrics.ocp_lock_in_progress &&
         ((write_metrics.kv_data0_present &&
           (write_metrics.kv_data0_entry inside {[KV_OCP_LOCK_SLOT_LOW:KV_OCP_LOCK_SLOT_HI]})) ||
          (write_metrics.kv_data1_present &&
           (write_metrics.kv_data1_entry inside {[KV_OCP_LOCK_SLOT_LOW:KV_OCP_LOCK_SLOT_HI]}))) &&
         !(write_metrics.kv_write_entry inside {[KV_OCP_LOCK_SLOT_LOW:KV_OCP_LOCK_SLOT_HI]})) |=>
            !write_allow,
        clk, !rst_b)

    // AES writes to Key Vault are permitted only for OCP Lock ECB decrypt of
    // OCP_LOCK_RT_OBF_KEY_KV_SLOT into OCP_LOCK_KEY_RELEASE_KV_SLOT.
    `CALIPTRA_ASSERT(A_kv_wr_rule_aes_strict_gate,
        (write_metrics.kv_write_src[KV_WRITE_IDX_AES] &&
         !(write_metrics.ocp_lock_in_progress &&
           write_metrics.aes_decrypt_ecb_op &&
           write_metrics.kv_data0_present &&
           (write_metrics.kv_data0_entry == OCP_LOCK_RT_OBF_KEY_KV_SLOT) &&
           (write_metrics.kv_write_entry == OCP_LOCK_KEY_RELEASE_KV_SLOT))) |=>
            !write_allow,
        clk, !rst_b)

endmodule

module kv_fsm_sva #(
    parameter DATA_WIDTH = 512,
    localparam OFFSET_W  = $clog2(DATA_WIDTH/32)
) (
    input logic                 clk,
    input logic                 rst_b,
    input logic                 zeroize,
    input logic                 start,
    input logic                 allow,
    input logic                 abort_i,
    input logic                 write_en,
    input logic                 done,
    input logic                 fsm_error,
    input logic [9:0]           kv_fsm_ps,
    input logic [OFFSET_W:0]    offset
);

    localparam logic [9:0] SVA_KV_IDLE  = 10'b1011010011;
    localparam logic [9:0] SVA_KV_RW    = 10'b0101000111;
    localparam logic [9:0] SVA_KV_DONE  = 10'b0010011101;
    localparam logic [9:0] SVA_KV_ERROR = 10'b1100011110;

    // KV_ERROR is terminal and sticky until reset, even across zeroize pulses.
    `CALIPTRA_ASSERT(A_kv_fsm_error_sticky,
        (kv_fsm_ps == SVA_KV_ERROR) |=> (kv_fsm_ps == SVA_KV_ERROR),
        clk, !rst_b)

    `CALIPTRA_ASSERT(A_kv_fsm_error_flag,
        (kv_fsm_ps == SVA_KV_ERROR) |-> fsm_error,
        clk, !rst_b)

    // Denied start must skip KV_RW without asserting write_en.
    `CALIPTRA_ASSERT(A_kv_fsm_denied_start_skips_rw,
        ((kv_fsm_ps == SVA_KV_IDLE) && !zeroize && start && !allow) |=>
            ((kv_fsm_ps == SVA_KV_DONE) && !write_en && done),
        clk, !rst_b)

    // Access-error abort during KV_RW must terminate transfer and reset offset.
    `CALIPTRA_ASSERT(A_kv_fsm_abort_halts_rw,
        ((kv_fsm_ps == SVA_KV_RW) && !zeroize && abort_i) |=>
            ((kv_fsm_ps == SVA_KV_DONE) && (offset == '0) && !write_en),
        clk, !rst_b)

endmodule

bind kv kv_sva i_kv_sva (
    .clk                            (clk                            ),
    .rst_b                          (rst_b                          ),
    .core_only_rst_b                (core_only_rst_b                ),
    .fw_update_rst_window           (fw_update_rst_window           ),
    .debugUnlock_or_scan_mode_switch(debugUnlock_or_scan_mode_switch),
    .flush_keyvault                 (flush_keyvault                 ),
    .kv_multi_write_err             (kv_multi_write_err             ),
    .lock_wr_q                      (lock_wr_q                      ),
    .lock_use_q                     (lock_use_q                     ),
    .key_entry_clear                (key_entry_clear                ),
    .boot_flow_key_clear            (boot_flow_key_clear            ),
    .kv_read                        (kv_read                        ),
    .kv_write                       (kv_write                       ),
    .kv_rd_resp                     (kv_rd_resp                     ),
    .kv_wr_resp                     (kv_wr_resp                     ),
    .pcr_ecc_signing_key            (pcr_ecc_signing_key            ),
    .pcr_mldsa_signing_key          (pcr_mldsa_signing_key          ),
    .kv_reg_hwif_in                 (kv_reg_hwif_in                 ),
    .kv_reg_hwif_out                (kv_reg_hwif_out                )
);

bind kv_read_rule_check kv_read_rule_check_sva i_kv_read_rule_check_sva (
    .clk         (clk         ),
    .rst_b       (rst_b       ),
    .read_en_i   (read_en_i   ),
    .read_done   (read_done   ),
    .read_en_o   (read_en_o   ),
    .read_metrics(read_metrics),
    .read_allow  (read_allow  )
);

bind kv_write_rule_check kv_write_rule_check_sva i_kv_write_rule_check_sva (
    .clk          (clk          ),
    .rst_b        (rst_b        ),
    .write_metrics(write_metrics),
    .write_allow  (write_allow  )
);

bind kv_fsm kv_fsm_sva #(
    .DATA_WIDTH(DATA_WIDTH)
) i_kv_fsm_sva (
    .clk      (clk      ),
    .rst_b    (rst_b    ),
    .zeroize  (zeroize  ),
    .start    (start    ),
    .allow    (allow    ),
    .abort_i  (abort_i  ),
    .write_en (write_en ),
    .done     (done     ),
    .fsm_error(fsm_error),
    .kv_fsm_ps(kv_fsm_ps),
    .offset   (offset   )
);
