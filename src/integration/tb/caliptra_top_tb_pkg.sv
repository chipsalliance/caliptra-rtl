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

package caliptra_top_tb_pkg;
import soc_ifc_pkg::*;
import axi_pkg::*;

`ifndef VERILATOR
class bitflip_mask_generator #(int CPTRA_MBOX_DATA_AND_ECC_W = 39);

    rand logic [CPTRA_MBOX_DATA_AND_ECC_W-1:0] rand_sram_bitflip_mask;
    logic do_double_bitflip;
    constraint bitflip_c {
        if (do_double_bitflip) {
            $countones(rand_sram_bitflip_mask) == 2;
        } else {
            $countones(rand_sram_bitflip_mask) == 1;
        }
    }

    function new;
        this.rand_sram_bitflip_mask = '0;
        this.do_double_bitflip = 1'b0;
    endfunction

    function logic [CPTRA_MBOX_DATA_AND_ECC_W-1:0] get_mask(bit do_double_bit = 1'b0);
        this.do_double_bitflip = do_double_bit;
        this.randomize();
        return this.rand_sram_bitflip_mask;
    endfunction

endclass
`else
function static logic [soc_ifc_pkg::CPTRA_MBOX_DATA_AND_ECC_W-1:0] get_bitflip_mask(bit do_double_bit = 1'b0);
    return 2<<($urandom%(soc_ifc_pkg::CPTRA_MBOX_DATA_AND_ECC_W-2)) | soc_ifc_pkg::CPTRA_MBOX_DATA_AND_ECC_W'(do_double_bit);
endfunction
`endif

typedef struct packed {
    //  [3] - Double bit, DCCM Error Injection
    //  [2] - Single bit, DCCM Error Injection
    //  [1] - Double bit, ICCM Error Injection
    //  [0] - Single bit, ICCM Error Injection
    logic dccm_double_bit_error;
    logic dccm_single_bit_error;
    logic iccm_double_bit_error;
    logic iccm_single_bit_error;
} veer_sram_error_injection_mode_t;

typedef struct packed {
    logic [31:0] addr;
    logic [19:0] count;
    logic        start;
} rv_ccm_read_burst_pkt;
typedef struct packed {
    rv_ccm_read_burst_pkt dccm_read_burst;
    rv_ccm_read_burst_pkt iccm_read_burst;
    logic error_injection_seen;
    logic reset_generic_input_wires;
    logic do_no_lock_access;
    logic do_ooo_access;
} ras_test_ctrl_t;

// Stash bank (RFC #673) BFM test-control signals. Split out of ras_test_ctrl_t
// since these are unrelated to smoke_test_ras and its RAS error-injection bundle.
typedef struct packed {
    logic do_stash_bad_pauser_writes;
    logic do_stash_post_cptra_lock_writes;
} stash_test_ctrl_t;

typedef struct packed {
    logic request;
    logic [7:0] token;
    logic [7:0] operation;
} provisioning_test_ctrl_t;

// FW-directed drive of generic_input_wires for toggle coverage (TB command
// 8'h96). Kept separate from ras_test_ctrl_t so the RAS control struct is not
// disturbed. Once 'override_en' is set, the top-level testbench mux forces
// generic_input_wires to 'value' (independent of the SoC BFM's mailbox loop).
typedef struct packed {
    logic        override_en;
    logic [63:0] value;
} generic_input_wire_ctrl_t;

typedef struct packed {
    logic fifo_auto_push;
    logic fifo_auto_pop;
    logic fifo_clear;
    logic rand_delays;
    logic en_recovery_emulation;
    logic dma_gen_done;
    logic [99:0] [11:0] dma_gen_block_size;
} axi_complex_ctrl_t;

// Transfer types enum
typedef enum logic [2:0] {
    AHB2AXI, 
    MBOX2AXI,
    AXI2AXI,
    AXI2MBOX,
    AXI2AHB
} dma_transfer_type_e;

// Values to drive onto GENERIC INPUT WIRES in response to RAS testing
localparam MBOX_NON_FATAL_OBSERVED         = 32'h600dab1e;
localparam PROT_NO_LOCK_NON_FATAL_OBSERVED = 32'h600dbabe;
localparam PROT_OOO_NON_FATAL_OBSERVED     = 32'h600dcafe;
localparam ICCM_FATAL_OBSERVED             = 32'hdeadaca1;
localparam DCCM_FATAL_OBSERVED             = 32'hdeadbeef;
localparam NMI_FATAL_OBSERVED              = 32'hdeadc0a7;
localparam CRYPTO_ERROR_OBSERVED           = 32'hdeadface;
localparam FSM_ERROR_OBSERVED              = 32'hdead0f5e;
localparam DMA_ERROR_OBSERVED              = 32'hfadebadd;
localparam ERROR_NONE_SET                  = 32'hba5eba11; /* default value for a test with no activity observed by TB */
localparam STASH_POST_CPTRA_LOCK_DONE      = 32'h600d573b; /* BFM finished post-CPTRA_LOCK stash negative writes */
localparam STASH_BAD_PAUSER_DONE           = 32'h600d573a; /* BFM finished invalid-PAUSER stash bank overwrite attempt */
localparam FW_CFG_POST_LOCK_WR_DONE        = 32'h600dfc01; /* BFM finished fw cfg register writes after CPTRA_FUSE_WR_DONE */
localparam FW_CFG_AXI_USER_CHECK_PASS      = 32'h600dfc02; /* BFM fw cfg reset-value and fuse AXI_USER checks passed */
localparam FW_CFG_AXI_USER_CHECK_FAIL      = 32'hdeadfc03; /* BFM fw cfg reset-value or fuse AXI_USER checks failed */

// smoke_test_fw_cfg_lock: register i of the fw cfg register list is written with
// (pattern ^ (32'h1111_1111 * (i+1))). Must match smoke_test_fw_cfg_lock.c.
localparam FW_CFG_PATTERN_A                = 32'ha5a55a5a; /* boot 0: before CPTRA_FUSE_WR_DONE, must land     */
localparam FW_CFG_PATTERN_B                = 32'h5a5aa5a5; /* boot 0/1: CPTRA_FUSE_WR_DONE set, must be dropped */
localparam FW_CFG_PATTERN_C                = 32'h0ff0f00f; /* boot 2: invalid fuse AXI_USER, must be rejected  */
localparam FW_CFG_PATTERN_D                = 32'h3cc3c33c; /* boot 2: valid fuse AXI_USER, must land           */
localparam FW_CFG_VALID_AXI_USER           = 32'h0000c0de; /* fuse AXI_USER locked in by the boot 2 check      */

// AXI SRAM config
localparam AXI_SRAM_SIZE_BYTES   = 262144;
localparam AXI_SRAM_ADDR_WIDTH   = $clog2(AXI_SRAM_SIZE_BYTES);
localparam AXI_SRAM_DEPTH        = AXI_SRAM_SIZE_BYTES / (CPTRA_AXI_DMA_DATA_WIDTH/8);
localparam logic [`CALIPTRA_AXI_DMA_ADDR_WIDTH-1:0] AXI_SRAM_BASE_ADDR = `CALIPTRA_AXI_DMA_ADDR_WIDTH'h0001_2344_0000; 

// AXI FIFO config
localparam AXI_FIFO_SIZE_BYTES   = 65536;
localparam AXI_FIFO_ADDR_WIDTH   = $clog2(AXI_SRAM_SIZE_BYTES);
localparam AXI_FIFO_DEPTH        = AXI_SRAM_SIZE_BYTES / (CPTRA_AXI_DMA_DATA_WIDTH/8);
localparam logic [`CALIPTRA_AXI_DMA_ADDR_WIDTH-1:0] AXI_FIFO_BASE_ADDR = `CALIPTRA_AXI_DMA_ADDR_WIDTH'h0000_fa57_0000; 

`include "dma_transfer_randomizer.sv"

endpackage
