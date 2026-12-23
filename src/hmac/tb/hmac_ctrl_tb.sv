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
//======================================================================
//
// hmac_ctrl_tb.sv
// --------
// HMAC testbench for the hmac AHb_lite interface controller.
//
//
// 
//======================================================================

`include "caliptra_reg_defines.svh"
`include "caliptra_reg_field_defines.svh"
`include "kv_macros.svh"

module hmac_ctrl_tb
  import hmac_param_pkg::*;
  ();

  //----------------------------------------------------------------
  // Internal constant and parameter definitions.
  //----------------------------------------------------------------
  parameter DEBUG = 0;

  parameter CLK_HALF_PERIOD = 2;
  parameter CLK_PERIOD = 2 * CLK_HALF_PERIOD;

  parameter CTRL_INIT_VALUE  = `HMAC_REG_HMAC512_CTRL_INIT_MASK;
  parameter CTRL_NEXT_VALUE  = `HMAC_REG_HMAC512_CTRL_NEXT_MASK;
  parameter CTRL_LAST_VALUE  = `HMAC_REG_HMAC512_CTRL_LAST_MASK;
  parameter CTRL_RESTORE_VALUE = `HMAC_REG_HMAC512_CTRL_RESTORE_MASK;

  parameter HMAC512_MODE     = (1'b1 << `HMAC_REG_HMAC512_CTRL_MODE_LOW) & `HMAC_REG_HMAC512_CTRL_MODE_MASK;
  parameter HMAC384_MODE     = (1'b0 << `HMAC_REG_HMAC512_CTRL_MODE_LOW) & `HMAC_REG_HMAC512_CTRL_MODE_MASK;

  parameter CTRL_ZEROIZE  = `HMAC_REG_HMAC512_CTRL_ZEROIZE_MASK;

  parameter AHB_HTRANS_IDLE     = 0;
  parameter AHB_HTRANS_BUSY     = 1;
  parameter AHB_HTRANS_NONSEQ   = 2;
  parameter AHB_HTRANS_SEQ      = 3;

  // Match caliptra_top SS-mode instantiation for coverage merge compatibility
  parameter AHB_ADDR_WIDTH = 12;
  parameter AHB_DATA_WIDTH = 64;

  //----------------------------------------------------------------
  // Register and Wire declarations.
  //----------------------------------------------------------------
  reg [63 : 0] cycle_ctr;
  reg [63 : 0] error_ctr;
  reg [63 : 0] tc_ctr;

  reg           clk_tb;
  reg           reset_n_tb;
  reg           cptra_pwrgood_tb;

  reg [`CLP_CSR_HMAC_KEY_DWORDS-1:0][31:0] cptra_csr_hmac_key_tb;

  reg [AHB_ADDR_WIDTH-1:0]  haddr_i_tb;
  reg [AHB_DATA_WIDTH-1:0]  hwdata_i_tb;
  reg           hsel_i_tb;
  reg           hwrite_i_tb; 
  reg           hready_i_tb;
  reg [1:0]     htrans_i_tb;
  reg [2:0]     hsize_i_tb;

  wire          hresp_o_tb;
  wire          hreadyout_o_tb;
  wire [AHB_DATA_WIDTH-1:0] hrdata_o_tb;

  reg [31 : 0]          read_data;
  reg [TAG_SIZE-1 : 0]  digest_data;

  kv_defines_pkg::kv_write_t kv_write_tb;
  kv_defines_pkg::kv_read_t [1:0] kv_read_tb;
  kv_defines_pkg::kv_rd_resp_t [1:0] kv_rd_resp_tb;
  logic kv_source_enable;

  always_comb begin
    kv_rd_resp_tb = '0;
    if (kv_source_enable) begin
      kv_rd_resp_tb[0].read_data = 32'h0b0b_0b0b;
      kv_rd_resp_tb[0].last = (kv_read_tb[0].read_offset == 15);
      kv_rd_resp_tb[0].entry_last_dword = 15;
    end
  end

  // KV write monitor: counts the dwords HMAC writes to the key vault and
  // records any dword whose slot or destination differs from what the TB
  // programmed before the command was issued
  logic                                       kvw_mon_en;
  int                                         kvw_mon_cnt;
  int                                         kvw_mon_bad;
  logic [kv_defines_pkg::KV_ENTRY_ADDR_W-1:0] kvw_exp_entry;
  logic [kv_defines_pkg::KV_NUM_READ-1:0]     kvw_exp_dest;

  always @(posedge clk_tb)
    if (kvw_mon_en && kv_write_tb.write_en)
      begin
        kvw_mon_cnt = kvw_mon_cnt + 1;
        if ((kv_write_tb.write_entry != kvw_exp_entry) ||
            ((kv_write_tb.write_dest_valid != '0) && (kv_write_tb.write_dest_valid != kvw_exp_dest)))
          begin
            kvw_mon_bad = kvw_mon_bad + 1;
            $display("KV write monitor: entry=%0d dest=0x%0h offset=%0d, expected entry=%0d dest=0x%0h",
                     kv_write_tb.write_entry, kv_write_tb.write_dest_valid, kv_write_tb.write_offset,
                     kvw_exp_entry, kvw_exp_dest);
          end
      end

  //bind coverage file
  hmac_ctrl_cov_bind i_hmac_ctrl_cov_bind();

  //----------------------------------------------------------------
  // Device Under Test.
  //----------------------------------------------------------------
  hmac_ctrl #(
             .AHB_DATA_WIDTH(AHB_DATA_WIDTH),
             .AHB_ADDR_WIDTH(AHB_ADDR_WIDTH)
            )
            dut (
             .clk(clk_tb),
             .reset_n(reset_n_tb),
             .cptra_pwrgood(cptra_pwrgood_tb),

             .cptra_csr_hmac_key(cptra_csr_hmac_key_tb),

             .haddr_i(haddr_i_tb),
             .hwdata_i(hwdata_i_tb),
             .hsel_i(hsel_i_tb),
             .hwrite_i(hwrite_i_tb),
             .hready_i(hready_i_tb),
             .htrans_i(htrans_i_tb),
             .hsize_i(hsize_i_tb),

             .hresp_o(hresp_o_tb),
             .hreadyout_o(hreadyout_o_tb),
             .hrdata_o(hrdata_o_tb),

             .kv_read(kv_read_tb),
             .kv_write(kv_write_tb),
             .kv_rd_resp(kv_rd_resp_tb),
             .kv_wr_resp('0),
             .busy_o(),
             .error_intr(),
             .notif_intr(),
             .ocp_lock_in_progress(1'b0),
             .debugUnlock_or_scan_mode_switch('0)
            );


  //----------------------------------------------------------------
  // clk_gen
  //
  // Clock generator process.
  //----------------------------------------------------------------
  always
    begin : clk_gen
      #CLK_HALF_PERIOD clk_tb = !clk_tb;
    end // clk_gen


  //----------------------------------------------------------------
  // sys_monitor
  //
  // Generates a cycle counter and displays information about
  // the dut as needed.
  //----------------------------------------------------------------
  always
    begin : sys_monitor
      #(CLK_PERIOD);
      cycle_ctr = cycle_ctr + 1;
    end

  //----------------------------------------------------------------
  // Randomize function
  //
  // 
  //----------------------------------------------------------------
  function logic [LFSR_SEED_SIZE-1 : 0] random_gen();
    return { $random, $random, $random, $random, $random, $random };
  endfunction

  //----------------------------------------------------------------
  // reset_dut()
  //
  // Toggles reset to force the DUT into a well defined state.
  //----------------------------------------------------------------
  task reset_dut;
    begin
      $display("*** Toggle reset.");
      cptra_pwrgood_tb = '0;
      reset_n_tb = 0;

      #(2 * CLK_PERIOD);
      cptra_pwrgood_tb = 1;

      #(2 * CLK_PERIOD);
      reset_n_tb = 1;
    end
  endtask // reset_dut


  //----------------------------------------------------------------
  // init_sim()
  //
  // Initialize all counters and testbed functionality as well
  // as setting the DUT inputs to defined values.
  //----------------------------------------------------------------
  task init_sim;
    begin
      cycle_ctr = '0;
      error_ctr = '0;
      tc_ctr    = '0;

      clk_tb        = 0;
      reset_n_tb    = 0;
      cptra_pwrgood_tb = 0;

      cptra_csr_hmac_key_tb = 0;

      kvw_mon_en    = 0;
      kvw_mon_cnt   = 0;
      kvw_mon_bad   = 0;
      kv_source_enable = 0;

      haddr_i_tb      = 0;
      hwdata_i_tb     = 0;
      hsel_i_tb       = 0;
      hwrite_i_tb     = 0;
      hready_i_tb     = 0;
      htrans_i_tb     = AHB_HTRANS_IDLE;
      hsize_i_tb      = 3'b011;
    end
  endtask // init_dut


  //----------------------------------------------------------------
  // display_test_result()
  //
  // Display the accumulated test results.
  //----------------------------------------------------------------
  task display_test_result;
    begin
      if (error_ctr == 0)
        begin
          $display("*** All %02d test cases completed successfully.", tc_ctr);
          $display("* TESTCASE PASSED");
        end
      else
        begin
          $display("*** %02d test cases completed.", tc_ctr);
          $display("*** %02d errors detected during testing.", error_ctr);
          $display("* TESTCASE FAILED");
        end
    end
  endtask // display_test_result


  //----------------------------------------------------------------
  // wait_ready()
  //
  // Wait for the ready flag in the dut to be set.
  // (Actually we wait for either ready or valid to be set.)
  //
  // Note: It is the callers responsibility to call the function
  // when the dut is actively processing and will in fact at some
  // point set the flag.
  //----------------------------------------------------------------
  task wait_ready;
    begin
      read_data = 0;
      #(CLK_PERIOD);

      while (read_data == 0)
        begin
          read_single_word(`HMAC_REG_HMAC512_STATUS);
        end
    end
  endtask // wait_ready


  //----------------------------------------------------------------
  // write_single_word()
  //
  // Write the given word to the DUT using the DUT interface.
  //----------------------------------------------------------------
  task write_single_word(input [31 : 0]  address,
                  input [31 : 0] word);
    begin
      hsel_i_tb       = 1;
      haddr_i_tb      = address[AHB_ADDR_WIDTH-1:0];
      hwrite_i_tb     = 1;
      hready_i_tb     = 1;
      htrans_i_tb     = AHB_HTRANS_NONSEQ;
      hsize_i_tb      = 3'b010;
      #(CLK_PERIOD);

      haddr_i_tb      = 'Z;
      hwdata_i_tb     = address[2] ? {word, 32'b0} : {32'b0, word};
      hwrite_i_tb     = 0;
      htrans_i_tb     = AHB_HTRANS_IDLE;
    end
  endtask // write_single_word


  //----------------------------------------------------------------
  // write_block()
  //
  // Write the given block to the dut.
  //----------------------------------------------------------------
  task write_block(input [BLOCK_SIZE-1 : 0] block);
    begin
      write_single_word(`HMAC_REG_HMAC512_BLOCK_0, block[1023: 992]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_1,  block[991: 960]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_2,  block[959: 928]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_3,  block[927: 896]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_4,  block[895: 864]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_5,  block[863: 832]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_6,  block[831: 800]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_7,  block[799: 768]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_8,  block[767: 736]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_9,  block[735: 704]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_10, block[703: 672]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_11, block[671: 640]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_12, block[639: 608]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_13, block[607: 576]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_14, block[575: 544]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_15, block[543: 512]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_16, block[511: 480]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_17, block[479: 448]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_18, block[447: 416]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_19, block[415: 384]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_20, block[383: 352]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_21, block[351: 320]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_22, block[319: 288]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_23, block[287: 256]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_24, block[255: 224]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_25, block[223: 192]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_26, block[191: 160]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_27, block[159: 128]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_28, block[127: 96 ]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_29, block[95 : 64 ]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_30, block[63 : 32 ]);
      write_single_word(`HMAC_REG_HMAC512_BLOCK_31, block[31 : 0  ]);
      
    end
  endtask // write_block


  //----------------------------------------------------------------
  // hmac_write_key()
  //
  // Write the given key to the dut.
  //----------------------------------------------------------------
  task hmac_write_key(input [KEY_SIZE-1 : 0] key);
    begin
      write_single_word(`HMAC_REG_HMAC512_KEY_0,  key[511: 480]);
      write_single_word(`HMAC_REG_HMAC512_KEY_1,  key[479: 448]);
      write_single_word(`HMAC_REG_HMAC512_KEY_2,  key[447: 416]);
      write_single_word(`HMAC_REG_HMAC512_KEY_3,  key[415: 384]);
      write_single_word(`HMAC_REG_HMAC512_KEY_4,  key[383: 352]);
      write_single_word(`HMAC_REG_HMAC512_KEY_5,  key[351: 320]);
      write_single_word(`HMAC_REG_HMAC512_KEY_6,  key[319: 288]);
      write_single_word(`HMAC_REG_HMAC512_KEY_7,  key[287: 256]);
      write_single_word(`HMAC_REG_HMAC512_KEY_8,  key[255: 224]);
      write_single_word(`HMAC_REG_HMAC512_KEY_9,  key[223: 192]);
      write_single_word(`HMAC_REG_HMAC512_KEY_10, key[191: 160]);
      write_single_word(`HMAC_REG_HMAC512_KEY_11, key[159: 128]);
      write_single_word(`HMAC_REG_HMAC512_KEY_12, key[127: 96 ]);
      write_single_word(`HMAC_REG_HMAC512_KEY_13, key[95 : 64 ]);
      write_single_word(`HMAC_REG_HMAC512_KEY_14, key[63 : 32 ]);
      write_single_word(`HMAC_REG_HMAC512_KEY_15, key[31 : 0  ]);
    end
  endtask // hmac384_write_key

  //----------------------------------------------------------------
  // write_seed()
  //
  // Write the given seed to the dut.
  //----------------------------------------------------------------
  task write_seed(input [LFSR_SEED_SIZE-1 : 0] seed);
    begin
      write_single_word(`HMAC_REG_HMAC512_LFSR_SEED_0,  seed[191: 160]);
      write_single_word(`HMAC_REG_HMAC512_LFSR_SEED_1,  seed[159: 128]);
      write_single_word(`HMAC_REG_HMAC512_LFSR_SEED_2,  seed[127:  96]);
      write_single_word(`HMAC_REG_HMAC512_LFSR_SEED_3,  seed[ 95:  64]);
      write_single_word(`HMAC_REG_HMAC512_LFSR_SEED_4,  seed[ 63:  32]);
      write_single_word(`HMAC_REG_HMAC512_LFSR_SEED_5,  seed[ 31:   0]);
    end
  endtask // write_seed

  //----------------------------------------------------------------
  // read_single_word()
  //
  // Read a data word from the given address in the DUT.
  // the word read will be available in the global variable
  // read_data.
  //----------------------------------------------------------------
  task read_single_word(input [31 : 0]  address);
    begin
      hsel_i_tb       = 1;
      haddr_i_tb      = address[AHB_ADDR_WIDTH-1:0];
      hwrite_i_tb     = 0;
      hready_i_tb     = 1;
      htrans_i_tb     = AHB_HTRANS_NONSEQ;
      hsize_i_tb      = 3'b010;
      #(CLK_PERIOD);
      
      hwdata_i_tb     = 0;
      haddr_i_tb     = 'Z;
      htrans_i_tb     = AHB_HTRANS_IDLE;
      read_data = address[2] ? hrdata_o_tb[63:32] : hrdata_o_tb[31:0];
    end
  endtask // read_single_word


  //----------------------------------------------------------------
  // check_name_version()
  //
  // Read the name and version from the DUT.
  //----------------------------------------------------------------
  task check_name_version;
    reg [63 : 0] name;
    reg [63 : 0] version;
    begin

      read_single_word(`HMAC_REG_HMAC512_NAME_0);
      name = read_data;
      read_single_word(`HMAC_REG_HMAC512_VERSION_0);
      version = read_data;

      $display("DUT name: %c%c%c%c%c%c%c%c",
               name[15 :  8], name[7  :  0],
               name[31 : 24], name[23 : 16], 
               name[47 : 40], name[39 : 32],
               name[63 : 56], name[55 : 48]);
      $display("DUT version: %c%c%c%c%c%c%c%c",
               version[15 :  8], version[7  :  0],
               version[31 : 24], version[23 : 16],
               version[47 : 40], version[39 : 32],
               version[63 : 56], version[55 : 48]);
    end
  endtask // check_name_version


  //----------------------------------------------------------------
  // hmac_read_digest()
  //
  // Read the digest in the dut. The resulting digest will be
  // available in the global variable digest_data.
  //----------------------------------------------------------------
  task hmac_read_digest;
    begin
      read_single_word(`HMAC_REG_HMAC512_TAG_0);
      digest_data[511 : 480] = read_data;
      read_single_word(`HMAC_REG_HMAC512_TAG_1);
      digest_data[479 : 448] = read_data;
      read_single_word(`HMAC_REG_HMAC512_TAG_2);
      digest_data[447 : 416] = read_data;
      read_single_word(`HMAC_REG_HMAC512_TAG_3);
      digest_data[415 : 384] = read_data;
      read_single_word(`HMAC_REG_HMAC512_TAG_4);
      digest_data[383 : 352] = read_data;
      read_single_word(`HMAC_REG_HMAC512_TAG_5);
      digest_data[351 : 320] = read_data;
      read_single_word(`HMAC_REG_HMAC512_TAG_6);
      digest_data[319 : 288] = read_data;
      read_single_word(`HMAC_REG_HMAC512_TAG_7);
      digest_data[287 : 256] = read_data;
      read_single_word(`HMAC_REG_HMAC512_TAG_8);
      digest_data[255 : 224] = read_data;
      read_single_word(`HMAC_REG_HMAC512_TAG_9);
      digest_data[223 : 192] = read_data;
      read_single_word(`HMAC_REG_HMAC512_TAG_10);
      digest_data[191 : 160] = read_data;
      read_single_word(`HMAC_REG_HMAC512_TAG_11);
      digest_data[159 : 128] = read_data;
      read_single_word(`HMAC_REG_HMAC512_TAG_12);
      digest_data[127 : 96] = read_data;
      read_single_word(`HMAC_REG_HMAC512_TAG_13);
      digest_data[95 : 64] = read_data;
      read_single_word(`HMAC_REG_HMAC512_TAG_14);
      digest_data[63 :  32] = read_data;
      read_single_word(`HMAC_REG_HMAC512_TAG_15);
      digest_data[31  :   0] = read_data;
    end
  endtask // hmac_read_digest

  //----------------------------------------------------------------
  // write_tag()
  //
  //
  // Write the given tag value back to TAG[0..15] big-endian.
  //----------------------------------------------------------------
  task write_tag(input [TAG_SIZE-1 : 0] tag);
    begin
      write_single_word(`HMAC_REG_HMAC512_TAG_0,  tag[511 : 480]);
      write_single_word(`HMAC_REG_HMAC512_TAG_1,  tag[479 : 448]);
      write_single_word(`HMAC_REG_HMAC512_TAG_2,  tag[447 : 416]);
      write_single_word(`HMAC_REG_HMAC512_TAG_3,  tag[415 : 384]);
      write_single_word(`HMAC_REG_HMAC512_TAG_4,  tag[383 : 352]);
      write_single_word(`HMAC_REG_HMAC512_TAG_5,  tag[351 : 320]);
      write_single_word(`HMAC_REG_HMAC512_TAG_6,  tag[319 : 288]);
      write_single_word(`HMAC_REG_HMAC512_TAG_7,  tag[287 : 256]);
      write_single_word(`HMAC_REG_HMAC512_TAG_8,  tag[255 : 224]);
      write_single_word(`HMAC_REG_HMAC512_TAG_9,  tag[223 : 192]);
      write_single_word(`HMAC_REG_HMAC512_TAG_10, tag[191 : 160]);
      write_single_word(`HMAC_REG_HMAC512_TAG_11, tag[159 : 128]);
      write_single_word(`HMAC_REG_HMAC512_TAG_12, tag[127 :  96]);
      write_single_word(`HMAC_REG_HMAC512_TAG_13, tag[95  :  64]);
      write_single_word(`HMAC_REG_HMAC512_TAG_14, tag[63  :  32]);
      write_single_word(`HMAC_REG_HMAC512_TAG_15, tag[31  :   0]);
    end
  endtask // write_tag

  //----------------------------------------------------------------
  // hmac_single_block_test()
  //
  //
  // Perform test of a single block digest.
  //----------------------------------------------------------------
  task hmac_single_block_test(input [31:0] mode,
                         input [KEY_SIZE-1 : 0] key,
                         input [BLOCK_SIZE-1: 0] block,
                         input [LFSR_SEED_SIZE-1 : 0] seed,
                         input [TAG_SIZE-1 : 0] expected
                        );
    begin
      reg [31  : 0] start_time;
      reg [31 : 0] end_time;

      start_time = cycle_ctr;

      $display("*** TC%01d - Single block test started.", tc_ctr);

      hmac_write_key(key);
      write_block(block);
      write_seed(seed);
      
      write_single_word(`HMAC_REG_HMAC512_CTRL, mode | CTRL_INIT_VALUE | CTRL_LAST_VALUE);
      #CLK_PERIOD;
      hsel_i_tb       = 0;

      #(CLK_PERIOD);
      wait_ready();
      hmac_read_digest();

      end_time = cycle_ctr - start_time;
      $display("*** Single block test processing time = %01d cycles", end_time);

      write_single_word(`HMAC_REG_HMAC512_CTRL, CTRL_ZEROIZE); //zeroize

      if (digest_data == expected)
        begin
          $display("TC%01d: OK.", tc_ctr);
        end
      else
        begin
          $display("TC%01d: ERROR.", tc_ctr);
          $display("TC%01d: Expected: 0x%0128x", tc_ctr, expected);
          $display("TC%01d: Got:      0x%0128x", tc_ctr, digest_data);
          error_ctr = error_ctr + 1;
        end
      
      $display("*** TC%01d - Single block test done.", tc_ctr);
      tc_ctr = tc_ctr + 1;
    end
  endtask // hmac_single_block_test


  //----------------------------------------------------------------
  // hmac_double_block_test()
  //
  //
  // Perform test of a double block digest. Note that we check
  // the digests for both the first and final block.
  //----------------------------------------------------------------
  task hmac_double_block_test(input [31:0] mode,
                         input [KEY_SIZE-1 : 0] key,
                         input [BLOCK_SIZE-1: 0] block0,
                         input [BLOCK_SIZE-1: 0] block1,
                         input [LFSR_SEED_SIZE-1 : 0] seed,
                         input [TAG_SIZE-1 : 0] expected
                        );
    begin
      reg [31  : 0] start_time;
      reg [31 : 0] end_time;

      start_time = cycle_ctr;
      $display("*** TC%01d - Double block test started.", tc_ctr);

      hmac_write_key(key);

      // First block
      write_block(block0);

      write_seed(seed);

      write_single_word(`HMAC_REG_HMAC512_CTRL, mode | CTRL_INIT_VALUE);
      #CLK_PERIOD;
      hsel_i_tb       = 0;

      #(CLK_PERIOD);
      wait_ready();

      // Final block — finalize via NEXT|LAST (LAST is a modifier, never standalone)
      write_block(block1);

      write_single_word(`HMAC_REG_HMAC512_CTRL, mode | CTRL_NEXT_VALUE | CTRL_LAST_VALUE);
      #CLK_PERIOD;
      hsel_i_tb       = 0;

      #(CLK_PERIOD);
      wait_ready();
      hmac_read_digest();

      write_single_word(`HMAC_REG_HMAC512_CTRL, CTRL_ZEROIZE); //zeroize

      end_time = cycle_ctr - start_time;
      $display("*** Double block test processing time = %01d cycles", end_time);

      if (digest_data == expected)
        begin
          $display("TC%01d final block: OK.", tc_ctr);
        end
      else
        begin
          $display("TC%01d: ERROR in final digest", tc_ctr);
          $display("TC%01d: Expected: 0x%0128x", tc_ctr, expected);
          $display("TC%01d: Got:      0x%0128x", tc_ctr, digest_data);
          error_ctr = error_ctr + 1;
        end

      $display("*** TC%01d - Double block test done.", tc_ctr);
      tc_ctr = tc_ctr + 1;
    end
  endtask // hmac_double_block_test


  //----------------------------------------------------------------
  // hmac_save_restore_test()
  //
  // Save inner state from operation A, then run a complete,
  // unrelated single-block operation B (different key + block,
  // finalized with LAST.
  //----------------------------------------------------------------
  task hmac_save_restore_test(
        input [31:0]                 mode,
        input [KEY_SIZE-1   : 0]     keyA,
        input [BLOCK_SIZE-1 : 0]     blockA0,
        input [BLOCK_SIZE-1 : 0]     blockA1,
        input [LFSR_SEED_SIZE-1 : 0] seedA,
        input [TAG_SIZE-1   : 0]     expectedA,
        input [KEY_SIZE-1   : 0]     keyB,
        input [BLOCK_SIZE-1 : 0]     blockB,
        input [LFSR_SEED_SIZE-1 : 0] seedB);
    reg [TAG_SIZE-1 : 0] saved_tag;
    begin
      $display("*** TC%01d - Restore with unrelated op test started.", tc_ctr);

      // ---- Operation A, session 1: INIT blockA0 (no LAST) ----
      hmac_write_key(keyA);
      write_block(blockA0);
      write_seed(seedA);
      write_single_word(`HMAC_REG_HMAC512_CTRL, mode | CTRL_INIT_VALUE);
      #CLK_PERIOD;
      hsel_i_tb = 0;
      #(CLK_PERIOD);
      wait_ready();
      hmac_read_digest();
      saved_tag = digest_data;

      write_single_word(`HMAC_REG_HMAC512_CTRL, CTRL_ZEROIZE);
      #(4*CLK_PERIOD);

      // ---- Unrelated operation B: single block with LAST ----
      hmac_write_key(keyB);
      write_block(blockB);
      write_seed(seedB);
      write_single_word(`HMAC_REG_HMAC512_CTRL,
                        mode | CTRL_INIT_VALUE | CTRL_LAST_VALUE);
      #CLK_PERIOD;
      hsel_i_tb = 0;
      #(CLK_PERIOD);
      wait_ready();

      write_single_word(`HMAC_REG_HMAC512_CTRL, CTRL_ZEROIZE);
      #(4*CLK_PERIOD);

      // ---- Operation A, session 2: restore saved state + finalize ----
      hmac_write_key(keyA);
      write_block(blockA1);
      write_seed(seedA);
      write_tag(saved_tag);
      write_single_word(`HMAC_REG_HMAC512_CTRL,
                        mode | CTRL_RESTORE_VALUE | CTRL_NEXT_VALUE | CTRL_LAST_VALUE);
      #CLK_PERIOD;
      hsel_i_tb = 0;
      #(CLK_PERIOD);
      wait_ready();
      hmac_read_digest();

      write_single_word(`HMAC_REG_HMAC512_CTRL, CTRL_ZEROIZE);

      if (digest_data == expectedA)
        begin
          $display("TC%01d final block: OK.", tc_ctr);
        end
      else
        begin
          $display("TC%01d: ERROR in final digest after unrelated-op restore", tc_ctr);
          $display("TC%01d: Expected: 0x%0128x", tc_ctr, expectedA);
          $display("TC%01d: Got:      0x%0128x", tc_ctr, digest_data);
          error_ctr = error_ctr + 1;
        end

      $display("*** TC%01d - Restore with unrelated op test done.", tc_ctr);
      tc_ctr = tc_ctr + 1;
    end
  endtask // hmac_save_restore_test


  task hmac_restore_last_test(
        input [31:0]                 mode,
        input [KEY_SIZE-1   : 0]     keyA,
        input [BLOCK_SIZE-1 : 0]     blockA0,
        input [BLOCK_SIZE-1 : 0]     blockA1,
        input [LFSR_SEED_SIZE-1 : 0] seedA,
        input [TAG_SIZE-1   : 0]     expectedA);
    reg [TAG_SIZE-1 : 0] saved_tag;
    begin
      $display("*** TC%01d - Restore|LAST test started.", tc_ctr);

      hmac_write_key(keyA);
      write_block(blockA0);
      write_seed(seedA);
      write_single_word(`HMAC_REG_HMAC512_CTRL, mode | CTRL_INIT_VALUE);
      #CLK_PERIOD;
      hsel_i_tb = 0;
      #(CLK_PERIOD);
      wait_ready();
      hmac_read_digest();
      saved_tag = digest_data;

      write_single_word(`HMAC_REG_HMAC512_CTRL, CTRL_ZEROIZE);
      #(4*CLK_PERIOD);

      hmac_write_key(keyA);
      write_block(blockA1);
      write_seed(seedA);
      write_tag(saved_tag);
      write_single_word(`HMAC_REG_HMAC512_CTRL,
                        mode | CTRL_RESTORE_VALUE | CTRL_LAST_VALUE);
      #CLK_PERIOD;
      hsel_i_tb = 0;
      #(CLK_PERIOD);
      wait_ready();
      hmac_read_digest();

      write_single_word(`HMAC_REG_HMAC512_CTRL, CTRL_ZEROIZE);

      if (digest_data == expectedA)
        begin
          $display("TC%01d: OK.", tc_ctr);
        end
      else
        begin
          $display("TC%01d: ERROR in final digest after RESTORE|LAST.", tc_ctr);
          $display("TC%01d: Expected: 0x%0128x", tc_ctr, expectedA);
          $display("TC%01d: Got:      0x%0128x", tc_ctr, digest_data);
          error_ctr = error_ctr + 1;
        end

      $display("*** TC%01d - Restore|LAST test done.", tc_ctr);
      tc_ctr = tc_ctr + 1;
    end
  endtask // hmac_restore_last_test


  //----------------------------------------------------------------
  // continuous_cmd_test()
  //
  // Issues a 2-block digest while spraying redundant INIT/NEXT
  // writes at CTRL during BUSY. Engine must ignore the noise and
  // still produce the correct final digest.
  //----------------------------------------------------------------
  task continuous_cmd_test(input [31:0] mode,
                         input [KEY_SIZE-1 : 0] key,
                         input [BLOCK_SIZE-1: 0] block0,
                         input [BLOCK_SIZE-1: 0] block1,
                         input [LFSR_SEED_SIZE-1 : 0] seed,
                         input [TAG_SIZE-1 : 0] expected
                        );
    begin
      reg [31  : 0] start_time;
      reg [31 : 0] end_time;

      start_time = cycle_ctr;
      $display("*** TC%01d - continuous_cmd_test started.", tc_ctr);

      hmac_write_key(key);

      // First block
      write_block(block0);

      write_seed(seed);

      write_single_word(`HMAC_REG_HMAC512_CTRL, mode | CTRL_INIT_VALUE);
      #CLK_PERIOD;
      hsel_i_tb       = 0;

      #(CLK_PERIOD);

      for (int i=0; i<10; i++)
        begin
          write_single_word(`HMAC_REG_HMAC512_CTRL, mode | CTRL_INIT_VALUE);
          #CLK_PERIOD;
          hsel_i_tb       = 0;
          #CLK_PERIOD;
          write_single_word(`HMAC_REG_HMAC512_CTRL, mode | CTRL_NEXT_VALUE);
          #CLK_PERIOD;
          hsel_i_tb       = 0;
          #CLK_PERIOD;
        end

      #(CLK_PERIOD);
      wait_ready();

      // Final block — finalize via NEXT|LAST (LAST is a modifier, never standalone)
      write_block(block1);

      write_single_word(`HMAC_REG_HMAC512_CTRL, mode | CTRL_NEXT_VALUE | CTRL_LAST_VALUE);
      #CLK_PERIOD;
      hsel_i_tb       = 0;

      #(CLK_PERIOD);
      wait_ready();
      hmac_read_digest();

      write_single_word(`HMAC_REG_HMAC512_CTRL, CTRL_ZEROIZE); //zeroize

      end_time = cycle_ctr - start_time;
      $display("*** continuous_cmd_test processing time = %01d cycles", end_time);

      if (digest_data == expected)
        begin
          $display("TC%01d final block: OK.", tc_ctr);
        end
      else
        begin
          $display("TC%01d: ERROR in final digest", tc_ctr);
          $display("TC%01d: Expected: 0x%0128x", tc_ctr, expected);
          $display("TC%01d: Got:      0x%0128x", tc_ctr, digest_data);
          error_ctr = error_ctr + 1;
        end

      $display("*** TC%01d - continuous_cmd_test done.", tc_ctr);
      tc_ctr = tc_ctr + 1;
    end
  endtask // continuous_cmd_test


  //----------------------------------------------------------------
  // hmac_three_block_test()
  //
  // Three-block HMAC test. Sequence: INIT (b0), NEXT (b1),
  // NEXT|LAST (b2). Exercises the FSM path that loops once
  // through CTRL_MSG with is_last_block=0 before the final
  // NEXT|LAST that drives the OPAD/HMAC tail.
  //----------------------------------------------------------------
  task hmac_three_block_test(input [31:0]  mode,
                             input [KEY_SIZE-1:0] key,
                             input [BLOCK_SIZE-1:0] block0,
                             input [BLOCK_SIZE-1:0] block1,
                             input [BLOCK_SIZE-1:0] block2,
                             input [LFSR_SEED_SIZE-1:0]  seed,
                             input [TAG_SIZE-1:0]  expected);
    begin
      reg [31:0] start_time;
      reg [31:0] end_time;

      start_time = cycle_ctr;
      $display("*** TC%01d - Three-block test started.", tc_ctr);

      hmac_write_key(key);

      // Block 0 - kick off with INIT
      write_block(block0);
      write_seed(seed);
      write_single_word(`HMAC_REG_HMAC512_CTRL, mode | CTRL_INIT_VALUE);
      #CLK_PERIOD;
      hsel_i_tb       = 0;
      #(CLK_PERIOD);
      wait_ready();

      // Block 1 - intermediate NEXT
      write_block(block1);
      write_single_word(`HMAC_REG_HMAC512_CTRL, mode | CTRL_NEXT_VALUE);
      #CLK_PERIOD;
      hsel_i_tb       = 0;
      #(CLK_PERIOD);
      wait_ready();

      // Block 2 - final NEXT|LAST
      write_block(block2);
      write_single_word(`HMAC_REG_HMAC512_CTRL, mode | CTRL_NEXT_VALUE | CTRL_LAST_VALUE);
      #CLK_PERIOD;
      hsel_i_tb       = 0;
      #(CLK_PERIOD);
      wait_ready();
      hmac_read_digest();

      write_single_word(`HMAC_REG_HMAC512_CTRL, CTRL_ZEROIZE); //zeroize

      end_time = cycle_ctr - start_time;
      $display("*** Three-block test processing time = %01d cycles", end_time);

      if (digest_data == expected)
        begin
          $display("TC%01d final block: OK.", tc_ctr);
        end
      else
        begin
          $display("TC%01d: ERROR in final digest", tc_ctr);
          $display("TC%01d: Expected: 0x%0128x", tc_ctr, expected);
          $display("TC%01d: Got:      0x%0128x", tc_ctr, digest_data);
          error_ctr = error_ctr + 1;
        end

      $display("*** TC%01d - Three-block test done.", tc_ctr);
      tc_ctr = tc_ctr + 1;
    end
  endtask // hmac_three_block_test


  //----------------------------------------------------------------
  // last_alone_error_test()
  //
  // LAST alone (no INIT or NEXT) must not start the engine and
  // must set the error2_sts interrupt bit (HMAC uses the generic
  // error2 slot to flag this condition). Confirms STATUS.READY
  // stays high, the error status is raised, and a follow-up valid
  // op still produces the expected digest.
  //----------------------------------------------------------------
  task last_alone_error_test(input [31:0]  mode,
                             input [KEY_SIZE-1:0] key,
                             input [BLOCK_SIZE-1:0] block,
                             input [LFSR_SEED_SIZE-1:0]  seed,
                             input [TAG_SIZE-1:0]  expected);
    begin
      $display("*** TC%01d - LAST-alone error2_sts test started.", tc_ctr);

      hmac_write_key(key);
      write_block(block);
      write_seed(seed);

      // Bogus write: LAST alone, no INIT or NEXT companion.
      write_single_word(`HMAC_REG_HMAC512_CTRL, mode | CTRL_LAST_VALUE);
      #CLK_PERIOD;
      hsel_i_tb       = 0;
      #(CLK_PERIOD * 4);

      // Engine must still be IDLE/READY.
      read_single_word(`HMAC_REG_HMAC512_STATUS);
      if ((read_data & `HMAC_REG_HMAC512_STATUS_READY_MASK) !== `HMAC_REG_HMAC512_STATUS_READY_MASK)
        begin
          $display("TC%01d: ERROR - STATUS.READY dropped after LAST-alone write.", tc_ctr);
          error_ctr = error_ctr + 1;
        end

      // error2_sts (used as last_alone_error indicator) must be set.
      read_single_word(`HMAC_REG_INTR_BLOCK_RF_ERROR_INTERNAL_INTR_R);
      if ((read_data & `HMAC_REG_INTR_BLOCK_RF_ERROR_INTERNAL_INTR_R_ERROR2_STS_MASK) == 0) begin
        $display("TC%01d: ERROR - error2_sts not set after LAST-alone write.", tc_ctr);
        error_ctr = error_ctr + 1;
      end

      // Now drive a valid single-block op and confirm the digest.
      write_single_word(`HMAC_REG_HMAC512_CTRL, mode | CTRL_INIT_VALUE | CTRL_LAST_VALUE);
      #CLK_PERIOD;
      hsel_i_tb       = 0;
      #(CLK_PERIOD);
      wait_ready();
      hmac_read_digest();

      write_single_word(`HMAC_REG_HMAC512_CTRL, CTRL_ZEROIZE); //zeroize

      if (digest_data == expected)
        begin
          $display("TC%01d: OK (LAST alone raised error2_sts; follow-up op produced expected digest).", tc_ctr);
        end
      else
        begin
          $display("TC%01d: ERROR - state corruption after LAST-alone write.", tc_ctr);
          $display("TC%01d: Expected: 0x%0128x", tc_ctr, expected);
          $display("TC%01d: Got:      0x%0128x", tc_ctr, digest_data);
          error_ctr = error_ctr + 1;
        end

      $display("*** TC%01d - LAST-alone error2_sts test done.", tc_ctr);
      tc_ctr = tc_ctr + 1;
    end
  endtask // last_alone_error_test


  //----------------------------------------------------------------
  // restore_alone_error_test()
  //
  // RESTORE without NEXT (or LAST) is not a defined firmware flow.
  // The engine must reject it: STATUS.READY must stay high and the
  // operation that follows must produce the expected digest.
  //----------------------------------------------------------------
  task restore_alone_error_test(input [31:0]  mode,
                                input [KEY_SIZE-1:0] key,
                                input [BLOCK_SIZE-1:0] block,
                                input [LFSR_SEED_SIZE-1:0]  seed,
                                input [TAG_SIZE-1:0]  expected);
    begin
      $display("*** TC%01d - RESTORE-alone reject test started.", tc_ctr);

      hmac_write_key(key);
      write_block(block);
      write_seed(seed);

      // Bogus write: RESTORE alone, no NEXT companion.
      write_single_word(`HMAC_REG_HMAC512_CTRL, mode | CTRL_RESTORE_VALUE);
      #CLK_PERIOD;
      hsel_i_tb       = 0;
      #(CLK_PERIOD * 4);

      // Engine must still be IDLE/READY.
      read_single_word(`HMAC_REG_HMAC512_STATUS);
      if ((read_data & `HMAC_REG_HMAC512_STATUS_READY_MASK) !== `HMAC_REG_HMAC512_STATUS_READY_MASK)
        begin
          $display("TC%01d: ERROR - STATUS.READY dropped after RESTORE-alone write.", tc_ctr);
          error_ctr = error_ctr + 1;
        end

      // error2_sts must be set to notify SW that the command was rejected.
      read_single_word(`HMAC_REG_INTR_BLOCK_RF_ERROR_INTERNAL_INTR_R);
      if ((read_data & `HMAC_REG_INTR_BLOCK_RF_ERROR_INTERNAL_INTR_R_ERROR2_STS_MASK) == 0) begin
        $display("TC%01d: ERROR - error2_sts not set after RESTORE-alone write.", tc_ctr);
        error_ctr = error_ctr + 1;
      end

      // Now drive a valid single-block op and confirm the digest.
      write_single_word(`HMAC_REG_HMAC512_CTRL, mode | CTRL_INIT_VALUE | CTRL_LAST_VALUE);
      #CLK_PERIOD;
      hsel_i_tb       = 0;
      #(CLK_PERIOD);
      wait_ready();
      hmac_read_digest();

      write_single_word(`HMAC_REG_HMAC512_CTRL, CTRL_ZEROIZE); //zeroize

      if (digest_data == expected)
        begin
          $display("TC%01d: OK (RESTORE alone rejected; follow-up op produced expected digest).", tc_ctr);
        end
      else
        begin
          $display("TC%01d: ERROR - state corruption after RESTORE-alone write.", tc_ctr);
          $display("TC%01d: Expected: 0x%0128x", tc_ctr, expected);
          $display("TC%01d: Got:      0x%0128x", tc_ctr, digest_data);
          error_ctr = error_ctr + 1;
        end

      $display("*** TC%01d - RESTORE-alone reject test done.", tc_ctr);
      tc_ctr = tc_ctr + 1;
    end
  endtask // restore_alone_error_test


  //----------------------------------------------------------------
  // continuous_cmd_last_test()
  //
  // Stress variant of continuous_cmd_test. Between INIT and the
  // closing NEXT|LAST, bombard CTRL with every command variant:
  // INIT, INIT|LAST, NEXT and LAST alone. Engine must reject all
  // of them during BUSY (block_reg_lock + ready_reg gating) and
  // still produce the correct digest at the end.
  //----------------------------------------------------------------
  task continuous_cmd_last_test(input [31:0]  mode,
                                input [KEY_SIZE-1:0] key,
                                input [BLOCK_SIZE-1:0] block0,
                                input [BLOCK_SIZE-1:0] block1,
                                input [LFSR_SEED_SIZE-1:0]  seed,
                                input [TAG_SIZE-1:0]  expected);
    begin
      reg [31:0] start_time;
      reg [31:0] end_time;

      start_time = cycle_ctr;
      $display("*** TC%01d - continuous_cmd_last_test started.", tc_ctr);

      hmac_write_key(key);
      write_block(block0);
      write_seed(seed);

      write_single_word(`HMAC_REG_HMAC512_CTRL, mode | CTRL_INIT_VALUE);
      #CLK_PERIOD;
      hsel_i_tb       = 0;
      #(CLK_PERIOD);

      // Bombard with all four command variants during BUSY, and
      // verify STATUS.READY stays low (engine truly rejected them).
      for (int i = 0; i < 5; i++)
        begin
          write_single_word(`HMAC_REG_HMAC512_CTRL, mode | CTRL_INIT_VALUE);
          #CLK_PERIOD; hsel_i_tb = 0; #CLK_PERIOD;
          write_single_word(`HMAC_REG_HMAC512_CTRL, mode | CTRL_INIT_VALUE | CTRL_LAST_VALUE);
          #CLK_PERIOD; hsel_i_tb = 0; #CLK_PERIOD;
          write_single_word(`HMAC_REG_HMAC512_CTRL, mode | CTRL_NEXT_VALUE);
          #CLK_PERIOD; hsel_i_tb = 0; #CLK_PERIOD;
          write_single_word(`HMAC_REG_HMAC512_CTRL, mode | CTRL_LAST_VALUE);
          #CLK_PERIOD; hsel_i_tb = 0; #CLK_PERIOD;

          read_single_word(`HMAC_REG_HMAC512_STATUS);
          if ((read_data & `HMAC_REG_HMAC512_STATUS_READY_MASK) === `HMAC_REG_HMAC512_STATUS_READY_MASK)
            begin
              $display("TC%01d: ERROR - engine went READY during BUSY bombardment (iter %0d).", tc_ctr, i);
              error_ctr = error_ctr + 1;
            end
        end

      wait_ready();

      // Final block via NEXT|LAST.
      write_block(block1);
      write_single_word(`HMAC_REG_HMAC512_CTRL, mode | CTRL_NEXT_VALUE | CTRL_LAST_VALUE);
      #CLK_PERIOD;
      hsel_i_tb       = 0;
      #(CLK_PERIOD);
      wait_ready();
      hmac_read_digest();

      write_single_word(`HMAC_REG_HMAC512_CTRL, CTRL_ZEROIZE); //zeroize

      end_time = cycle_ctr - start_time;
      $display("*** continuous_cmd_last_test processing time = %01d cycles", end_time);

      if (digest_data == expected)
        begin
          $display("TC%01d: OK.", tc_ctr);
        end
      else
        begin
          $display("TC%01d: ERROR in final digest after BUSY bombardment.", tc_ctr);
          $display("TC%01d: Expected: 0x%0128x", tc_ctr, expected);
          $display("TC%01d: Got:      0x%0128x", tc_ctr, digest_data);
          error_ctr = error_ctr + 1;
        end

      $display("*** TC%01d - continuous_cmd_last_test done.", tc_ctr);
      tc_ctr = tc_ctr + 1;
    end
  endtask // continuous_cmd_last_test


  //----------------------------------------------------------------
  // zeroize_mid_op_test()
  //
  // Aborts an op via CTRL.ZEROIZE while the engine is still BUSY,
  // then verifies (a) READY returns to 1, and (b) a fresh INIT|LAST
  // produces the expected digest. Confirms the new CTRL_ENTROPY
  // state (and all later states) abort cleanly back to IDLE.
  //----------------------------------------------------------------
  task zeroize_mid_op_test(input [31:0]  mode,
                           input [KEY_SIZE-1:0] key,
                           input [BLOCK_SIZE-1:0] block,
                           input [LFSR_SEED_SIZE-1:0]  seed,
                           input [TAG_SIZE-1:0]  expected);
    begin
      $display("*** TC%01d - Zeroize mid-op test started.", tc_ctr);

      hmac_write_key(key);
      write_block(block);
      write_seed(seed);

      // Kick off an op, then zeroize after a randomized delay so
      // different seeds catch the FSM in different mid-op states.
      write_single_word(`HMAC_REG_HMAC512_CTRL, mode | CTRL_INIT_VALUE | CTRL_LAST_VALUE);
      #CLK_PERIOD;
      hsel_i_tb       = 0;
      repeat ($urandom_range(5, 60)) #CLK_PERIOD;
      write_single_word(`HMAC_REG_HMAC512_CTRL, CTRL_ZEROIZE);
      #CLK_PERIOD;
      hsel_i_tb       = 0;
      #(CLK_PERIOD * 4);

      // Engine must be back to IDLE/READY.
      read_single_word(`HMAC_REG_HMAC512_STATUS);
      if ((read_data & `HMAC_REG_HMAC512_STATUS_READY_MASK) !== `HMAC_REG_HMAC512_STATUS_READY_MASK)
        begin
          $display("TC%01d: ERROR - STATUS.READY did not return high after mid-op ZEROIZE.", tc_ctr);
          error_ctr = error_ctr + 1;
        end

      // Now re-load and run a clean op, expecting the reference digest.
      hmac_write_key(key);
      write_block(block);
      write_seed(seed);
      write_single_word(`HMAC_REG_HMAC512_CTRL, mode | CTRL_INIT_VALUE | CTRL_LAST_VALUE);
      #CLK_PERIOD;
      hsel_i_tb       = 0;
      #(CLK_PERIOD);
      wait_ready();
      hmac_read_digest();

      write_single_word(`HMAC_REG_HMAC512_CTRL, CTRL_ZEROIZE); //zeroize

      if (digest_data == expected)
        begin
          $display("TC%01d: OK (mid-op ZEROIZE recovered cleanly).", tc_ctr);
        end
      else
        begin
          $display("TC%01d: ERROR - post-ZEROIZE op produced wrong digest.", tc_ctr);
          $display("TC%01d: Expected: 0x%0128x", tc_ctr, expected);
          $display("TC%01d: Got:      0x%0128x", tc_ctr, digest_data);
          error_ctr = error_ctr + 1;
        end

      $display("*** TC%01d - Zeroize mid-op test done.", tc_ctr);
      tc_ctr = tc_ctr + 1;
    end
  endtask // zeroize_mid_op_test


  //----------------------------------------------------------------
  task init_next_conflict_test(input [31:0]  mode,
                               input [KEY_SIZE-1:0] key,
                               input [BLOCK_SIZE-1:0] block,
                               input [LFSR_SEED_SIZE-1:0]  seed,
                               input [TAG_SIZE-1:0]  expected);
    begin
      $display("*** TC%01d - INIT|NEXT conflict test started.", tc_ctr);

      hmac_write_key(key);
      write_block(block);
      write_seed(seed);

      write_single_word(`HMAC_REG_HMAC512_CTRL,
                        mode | CTRL_INIT_VALUE | CTRL_NEXT_VALUE | CTRL_LAST_VALUE);
      #CLK_PERIOD;
      hsel_i_tb       = 0;
      #(CLK_PERIOD * 4);

      read_single_word(`HMAC_REG_HMAC512_STATUS);
      if ((read_data & `HMAC_REG_HMAC512_STATUS_READY_MASK) !== `HMAC_REG_HMAC512_STATUS_READY_MASK)
        begin
          $display("TC%01d: ERROR - STATUS.READY dropped after INIT|NEXT write.", tc_ctr);
          error_ctr = error_ctr + 1;
        end

      read_single_word(`HMAC_REG_INTR_BLOCK_RF_ERROR_INTERNAL_INTR_R);
      if ((read_data & `HMAC_REG_INTR_BLOCK_RF_ERROR_INTERNAL_INTR_R_ERROR2_STS_MASK) == 0) begin
        $display("TC%01d: ERROR - error2_sts not set after INIT|NEXT write.", tc_ctr);
        error_ctr = error_ctr + 1;
      end

      write_single_word(`HMAC_REG_INTR_BLOCK_RF_ERROR_INTERNAL_INTR_R,
                        `HMAC_REG_INTR_BLOCK_RF_ERROR_INTERNAL_INTR_R_ERROR2_STS_MASK);

      write_single_word(`HMAC_REG_HMAC512_CTRL, mode | CTRL_INIT_VALUE | CTRL_LAST_VALUE);
      #CLK_PERIOD;
      hsel_i_tb       = 0;
      #(CLK_PERIOD);
      wait_ready();
      hmac_read_digest();

      write_single_word(`HMAC_REG_HMAC512_CTRL, CTRL_ZEROIZE);

      if (digest_data == expected)
        begin
          $display("TC%01d: OK (INIT|NEXT raised error2_sts; follow-up op produced expected digest).", tc_ctr);
        end
      else
        begin
          $display("TC%01d: ERROR - state corruption after INIT|NEXT write.", tc_ctr);
          $display("TC%01d: Expected: 0x%0128x", tc_ctr, expected);
          $display("TC%01d: Got:      0x%0128x", tc_ctr, digest_data);
          error_ctr = error_ctr + 1;
        end

      $display("*** TC%01d - INIT|NEXT conflict test done.", tc_ctr);
      tc_ctr = tc_ctr + 1;
    end
  endtask // init_next_conflict_test


  //----------------------------------------------------------------
  // zeroize_test()
  //
  // Four zeroize scenarios: mid-op, ZEROIZE issued together with
  // INIT, ZEROIZE issued together with NEXT, and ZEROIZE after a
  // real INIT+NEXT sequence. Each sub-test expects digest == 0.
  //----------------------------------------------------------------
  task zeroize_test(input [31:0] mode,
                    input [KEY_SIZE-1 : 0] key,
                    input [BLOCK_SIZE-1: 0] block0,
                    input [BLOCK_SIZE-1: 0] block1,
                    input [LFSR_SEED_SIZE-1 : 0] seed,
                    input [TAG_SIZE-1 : 0] expected
                  );
    begin

      $display("*** TC%01d - zeroize test started.", tc_ctr);

      // First test: assert zeroize when engine is working
      hmac_write_key(key);
      
      write_block(block0);

      write_seed(seed);

      write_single_word(`HMAC_REG_HMAC512_CTRL, mode | CTRL_INIT_VALUE);
      #CLK_PERIOD;
      hsel_i_tb       = 0;

      for (int i=0; i<10; i++)
        begin
          #(CLK_PERIOD);
        end

      write_single_word(`HMAC_REG_HMAC512_CTRL, CTRL_ZEROIZE); //zeroize

      wait_ready();
      hmac_read_digest();
      if (digest_data == 0)
        begin
          $display("TC%01d final block: OK.", tc_ctr);
        end
      else
        begin
          $display("TC%01d: ERROR in final digest", tc_ctr);
          $display("TC%01d: Expected: 0x%0128x", tc_ctr, 0);
          $display("TC%01d: Got:      0x%0128x", tc_ctr, digest_data);
          error_ctr = error_ctr + 1;
        end
      tc_ctr = tc_ctr + 1;

      // Second test: assert zeroize with INIT
      hmac_write_key(key);
      
      write_block(block0);

      write_seed(seed);

      write_single_word(`HMAC_REG_HMAC512_CTRL, CTRL_ZEROIZE | mode | CTRL_INIT_VALUE); //zeroize
      #CLK_PERIOD;
      hsel_i_tb       = 0;
      #(CLK_PERIOD);

      wait_ready();
      hmac_read_digest();
      if (digest_data == 0)
        begin
          $display("TC%01d final block: OK.", tc_ctr);
        end
      else
        begin
          $display("TC%01d: ERROR in final digest", tc_ctr);
          $display("TC%01d: Expected: 0x%0128x", tc_ctr, 0);
          $display("TC%01d: Got:      0x%0128x", tc_ctr, digest_data);
          error_ctr = error_ctr + 1;
        end
      tc_ctr = tc_ctr + 1;

      // Third test: assert zeroize with NEXT
      hmac_write_key(key);
      
      write_block(block0);

      write_seed(seed);

      write_single_word(`HMAC_REG_HMAC512_CTRL, CTRL_ZEROIZE | mode | CTRL_NEXT_VALUE); //zeroize
      #CLK_PERIOD;
      hsel_i_tb       = 0;
      #(CLK_PERIOD);

      wait_ready();
      hmac_read_digest();
      if (digest_data == 0)
        begin
          $display("TC%01d final block: OK.", tc_ctr);
        end
      else
        begin
          $display("TC%01d: ERROR in final digest", tc_ctr);
          $display("TC%01d: Expected: 0x%0128x", tc_ctr, 0);
          $display("TC%01d: Got:      0x%0128x", tc_ctr, digest_data);
          error_ctr = error_ctr + 1;
        end
      tc_ctr = tc_ctr + 1;

      // Fourth test: real INIT then NEXT, then zeroize while BUSY.
      hmac_write_key(key);

      write_block(block0);

      write_seed(seed);

      write_single_word(`HMAC_REG_HMAC512_CTRL, mode | CTRL_INIT_VALUE);
      #CLK_PERIOD;
      hsel_i_tb       = 0;
      #(CLK_PERIOD);
      wait_ready();

      write_block(block1);
      write_single_word(`HMAC_REG_HMAC512_CTRL, mode | CTRL_NEXT_VALUE);
      #CLK_PERIOD;
      hsel_i_tb       = 0;

      for (int i=0; i<10; i++)
        begin
          #(CLK_PERIOD);
        end

      write_single_word(`HMAC_REG_HMAC512_CTRL, CTRL_ZEROIZE); //zeroize

      wait_ready();
      hmac_read_digest();
      if (digest_data == 0)
        begin
          $display("TC%01d final block: OK.", tc_ctr);
        end
      else
        begin
          $display("TC%01d: ERROR in final digest", tc_ctr);
          $display("TC%01d: Expected: 0x%0128x", tc_ctr, 0);
          $display("TC%01d: Got:      0x%0128x", tc_ctr, digest_data);
          error_ctr = error_ctr + 1;
        end

      $display("*** TC%01d - zeroize test done.", tc_ctr);
      tc_ctr = tc_ctr + 1;
    end
  endtask // zeroize_test

  //----------------------------------------------------------------
  // hmac384_tests()
  //
  // Run test cases for hmac.
  // Test cases taken from:
  // https://datatracker.ietf.org/doc/html/rfc4868#section-2.7 
  //----------------------------------------------------------------
  task hmac384_tests;
    begin : hmac384_tests_block
      reg [HMAC384_KEY_SIZE-1 : 0]    key0;
      reg [BLOCK_SIZE-1  : 0]    data0;
      reg [LFSR_SEED_SIZE-1 : 0] seed0;
      reg [HMAC384_TAG_SIZE-1 : 0]    expected0;

      reg [HMAC384_KEY_SIZE-1 : 0]    key1;
      reg [BLOCK_SIZE-1  : 0]    data1;
      reg [LFSR_SEED_SIZE-1 : 0] seed1;
      reg [HMAC384_TAG_SIZE-1 : 0]    expected1;

      reg [HMAC384_KEY_SIZE-1 : 0]    key2;
      reg [BLOCK_SIZE-1  : 0]    data2;
      reg [LFSR_SEED_SIZE-1 : 0] seed2;
      reg [HMAC384_TAG_SIZE-1 : 0]    expected2;

      reg [HMAC384_KEY_SIZE-1 : 0]    key3;
      reg [BLOCK_SIZE-1  : 0]    data3;
      reg [LFSR_SEED_SIZE-1 : 0] seed3;
      reg [HMAC384_TAG_SIZE-1 : 0]    expected3;

      reg [HMAC384_KEY_SIZE-1 : 0]    key4;
      reg [BLOCK_SIZE-1  : 0]    data40;
      reg [BLOCK_SIZE-1  : 0]    data41;
      reg [LFSR_SEED_SIZE-1 : 0] seed4;
      reg [HMAC384_TAG_SIZE-1 : 0]    expected4;

      // Three-block vector (RFC 4868 / NIST CAVS HMAC-SHA-384 COUNT=1)
      reg [HMAC384_KEY_SIZE-1 : 0]    key5;
      reg [BLOCK_SIZE-1  : 0]    data50;
      reg [BLOCK_SIZE-1  : 0]    data51;
      reg [BLOCK_SIZE-1  : 0]    data52;
      reg [LFSR_SEED_SIZE-1 : 0] seed5;
      reg [HMAC384_TAG_SIZE-1 : 0]    expected5;

      $display("\n\n*** Testcases for PRF-HMAC-SHA-384 functionality started.");

      key0 = 384'h0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b;
      data0 = 1024'h4869205468657265800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440;
      expected0 = 384'hb6a8d5636f5c6a7224f9977dcf7ee6c7fb6d0c48cbdee9737a959796489bddbc4c5df61d5b3297b4fb68dab9f1b582c2;
      seed0 = random_gen();

      key1      = 384'h4a6566654a6566654a6566654a6566654a6566654a6566654a6566654a6566654a6566654a6566654a6566654a656665  ;
      data1 = 1024'h7768617420646f2079612077616e7420666f72206e6f7468696e673f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e0;
      expected1 = 384'h2c7353974f1842fd66d53c452ca42122b28c0b594cfb184da86a368e9b8e16f5349524ca4e82400cbde0686d403371c9;
      seed1 = random_gen();

      key2      = 384'haaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa;
      data2 = 1024'hdddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000590;
      expected2 = 384'h809f439be00274321d4a538652164b53554a508184a0c3160353e3428597003d35914a18770f9443987054944b7c4b4a;
      seed2 = random_gen();

      key3      = 384'h0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f200a0b0c0d0e0f10111213141516171819;
      data3     = 1024'hcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000590;
      expected3 = 384'h5b540085c6e6358096532b2493609ed1cb298f774f87bb5c2ebf182c83cc7428707fb92eab2536a5812258228bc96687;
      seed3 = random_gen();
            
      hmac_single_block_test(HMAC384_MODE, {key0, {HMAC384_KEY_PAD{1'b0}}}, data0, seed0, {expected0, {HMAC384_TAG_PAD{1'b0}}});

      hmac_single_block_test(HMAC384_MODE, {key1, {HMAC384_KEY_PAD{1'b0}}}, data1, seed1, {expected1, {HMAC384_TAG_PAD{1'b0}}});

      hmac_single_block_test(HMAC384_MODE, {key2, {HMAC384_KEY_PAD{1'b0}}}, data2, seed2, {expected2, {HMAC384_TAG_PAD{1'b0}}});

      hmac_single_block_test(HMAC384_MODE, {key3, {HMAC384_KEY_PAD{1'b0}}}, data3, seed3, {expected3, {HMAC384_TAG_PAD{1'b0}}});

      key4   = 384'h1e6a3e8998be7c36c5a511c4f03fcfba543d678f1000e2f6a61c2a95f79bb006fc782a679a0b890e3374b20df710f6c2;
      data40 = 1024'hdbf031b43f84bcf3cc9339e65c3659151d3061dd2d5fb0b2d37fbe4fca4ea373b567ae3513ea095013efc7b19f6851ad73c26176034964999c2c3cf2fd58561a9f791839a2199f2a9405edd0478ac64a9557aec86940d465d90364489e4d32f168ce2eefec74eb7e653f8da640308f72f0bd7b1a698c683870c7439869b969ae;
      data41 = 1024'hbea9f4f6bacdc04d4ec4f6bcc17874940336c7899553800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b0;
      expected4 = 384'h8aba65c07793e1d8a709fbda35ae71804dc0741166dda5746fb3b1c0e91957bbd0d539a469c2ea3577b75d5c0f150ce7;
      seed4 = random_gen();

      hmac_double_block_test(HMAC384_MODE, {key4, {HMAC384_KEY_PAD{1'b0}}}, data40, data41, seed4, {expected4, {HMAC384_TAG_PAD{1'b0}}});

      // Save state, run an unrelated complete op (clobbers TAG), then restore + finalize.
      hmac_save_restore_test(HMAC384_MODE,
                                          {key4, {HMAC384_KEY_PAD{1'b0}}}, data40, data41, seed4,
                                          {expected4, {HMAC384_TAG_PAD{1'b0}}},
                                          {key0, {HMAC384_KEY_PAD{1'b0}}}, data0, seed0);

      hmac_restore_last_test(HMAC384_MODE,
                                          {key4, {HMAC384_KEY_PAD{1'b0}}}, data40, data41, seed4,
                                          {expected4, {HMAC384_TAG_PAD{1'b0}}});

      continuous_cmd_test(HMAC384_MODE, {key4, {HMAC384_KEY_PAD{1'b0}}}, data40, data41, seed4, {expected4, {HMAC384_TAG_PAD{1'b0}}});

      // Stress: bombard CTRL with every command variant during BUSY.
      continuous_cmd_last_test(HMAC384_MODE, {key4, {HMAC384_KEY_PAD{1'b0}}}, data40, data41, seed4, {expected4, {HMAC384_TAG_PAD{1'b0}}});

      // Modifier-only LAST must be ignored when written alone.
      // Reuses TC0 single-block vector to verify state is intact after the bogus write.
      last_alone_error_test(HMAC384_MODE, {key0, {HMAC384_KEY_PAD{1'b0}}}, data0, seed0, {expected0, {HMAC384_TAG_PAD{1'b0}}});

      // RESTORE without NEXT must not start the engine.
      restore_alone_error_test(HMAC384_MODE, {key0, {HMAC384_KEY_PAD{1'b0}}}, data0, seed0, {expected0, {HMAC384_TAG_PAD{1'b0}}});

      // Three-block HMAC-SHA-384 (RFC 4868 / NIST CAVS HMAC-SHA-384 COUNT=1).
      key5     = 384'h236e161c1b3fa17d8ee87427b56986f3b9779bb3b28b6200e46fafc436887f98f675f3bbc33384f38f60f77d14993863;
      data50   = 1024'h8dbc773dac62e446067bca3a361ab54da9e5f8b43aeb7eed2666d4efa98c7a3fd8ccfa285ea19650b4efc000061d39458bebedcd6a140fe5032a98ed9131f078a594c95ee6e2383dca9b47ac304622093cfdab71bffa5dd843f1d06952c3580f6e0db840b06084b22e200c77a74b7b01a2a47d2b2c2ff885cd688bb6a96b30f4;
      data51   = 1024'ha576778214cf8c8a552b806cf287cd13aa6df4ec9aad70fdfdd4744ff52b2739cd6bbc5c2f82e2ea84340325dafd2a8b9eff488d1d1ed697c5770eef651d0288677d87796f541fd7a797cac728d0b948daca9ac5a27de97947ab217e16c165b6a50e227245a01f6cd5f0fdf9980c49ebaa59e14ee56588bbecb4696cba50bb53;
      data52   = 1024'h611aed9d86915a085981c8f303efe5fe91dc8365c19ebc612fb0b337e7750f96383062748f414edcd6d81e8bde4e012cc16bd8388c387c5e338000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc8;
      expected5 = 384'ha310a3b1d68c66000e48b34505aea9f3e3d628013f086801711610ed2b4524a24d69e6f2bb0a48368e7ab6a703f18b10;
      seed5    = random_gen();

      hmac_three_block_test(HMAC384_MODE, {key5, {HMAC384_KEY_PAD{1'b0}}}, data50, data51, data52, seed5, {expected5, {HMAC384_TAG_PAD{1'b0}}});

      // Mid-op ZEROIZE recovers cleanly back to IDLE.
      zeroize_mid_op_test(HMAC384_MODE, {key0, {HMAC384_KEY_PAD{1'b0}}}, data0, seed0, {expected0, {HMAC384_TAG_PAD{1'b0}}});

      // INIT|NEXT|LAST -- INIT wins, NEXT silently dropped (single-block path).
      init_next_conflict_test(HMAC384_MODE, {key0, {HMAC384_KEY_PAD{1'b0}}}, data0, seed0, {expected0, {HMAC384_TAG_PAD{1'b0}}});

      zeroize_test(HMAC384_MODE, {key4, {HMAC384_KEY_PAD{1'b0}}}, data40, data41, seed4, {expected4, {HMAC384_TAG_PAD{1'b0}}});
      
      $display("*** Testcases for PRF-HMAC-SHA-384 functionality completed.");
    end
  endtask // hmac384_tests

  //----------------------------------------------------------------
  // hmac512_tests()
  //
  // Run test cases for hmac.
  // Test cases taken from:
  // https://datatracker.ietf.org/doc/html/rfc4868#section-2.7 
  //----------------------------------------------------------------
  task hmac512_tests;
    begin : hmac512_tests_block
      reg [KEY_SIZE-1   : 0] key0;
      reg [BLOCK_SIZE-1 : 0] data0;
      reg [LFSR_SEED_SIZE-1 : 0] seed0;
      reg [TAG_SIZE-1   : 0] expected0;

      reg [KEY_SIZE-1   : 0] key1;
      reg [BLOCK_SIZE-1 : 0] data1;
      reg [LFSR_SEED_SIZE-1 : 0] seed1;
      reg [TAG_SIZE-1   : 0] expected1;

      reg [KEY_SIZE-1   : 0] key2;
      reg [BLOCK_SIZE-1 : 0] data2;
      reg [LFSR_SEED_SIZE-1 : 0] seed2;
      reg [TAG_SIZE-1   : 0] expected2;

      reg [KEY_SIZE-1   : 0] key3;
      reg [BLOCK_SIZE-1 : 0] data3;
      reg [LFSR_SEED_SIZE-1 : 0] seed3;
      reg [TAG_SIZE-1   : 0] expected3;

      reg [KEY_SIZE-1   : 0] key4;
      reg [BLOCK_SIZE-1 : 0] data40;
      reg [BLOCK_SIZE-1 : 0] data41;
      reg [LFSR_SEED_SIZE-1 : 0] seed4;
      reg [TAG_SIZE-1   : 0] expected4;

      // Three-block HMAC-SHA-512 vector. Same key/message as the
      // HMAC-SHA-384 COUNT=1 vector in hmac_vectors_multiblk.txt;
      // expected tag computed via Python's hmac.new(...,sha512).
      reg [KEY_SIZE-1   : 0] key5;
      reg [BLOCK_SIZE-1 : 0] data50;
      reg [BLOCK_SIZE-1 : 0] data51;
      reg [BLOCK_SIZE-1 : 0] data52;
      reg [LFSR_SEED_SIZE-1 : 0] seed5;
      reg [TAG_SIZE-1   : 0] expected5;

      $display("\n\n*** Testcases for PRF-HMAC-SHA-512 functionality started.");
                      
      key0 =  {4{128'h0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b}};
      data0 = 1024'h4869205468657265800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440;
      expected0 = 512'h637edc6e01dce7e6742a99451aae82df23da3e92439e590e43e761b33e910fb8ac2878ebd5803f6f0b61dbce5e251ff8789a4722c1be65aea45fd464e89f8f5b;
      seed0 = random_gen();

      key1      = {4{128'h4a6566654a6566654a6566654a656665}};
      data1 = 1024'h7768617420646f2079612077616e7420666f72206e6f7468696e673f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004e0;
      expected1 = 512'hcb370917ae8a7ce28cfd1d8f4705d6141c173b2a9362c15df235dfb251b154546aa334ae9fb9afc2184932d8695e397bfa0ffb93466cfcceaae38c833b7dba38;
      seed1 = random_gen();

      key2      = {4{128'haaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa}};
      data2 = 1024'hdddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000590;
      expected2 = 512'h2ee7acd783624ca9398710f3ee05ae41b9f9b0510c87e49e586cc9bf961733d8623c7b55cebefccf02d5581acc1c9d5fb1ff68a1de45509fbe4da9a433922655;
      seed2 = random_gen();

      key3      = 512'h0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f40;
      data3     = 1024'hcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000590;
      expected3 = 512'h5e6688e5a3daec826ca32eaea224eff5e700628947470e13ad01302561bab108b8c48cbc6b807dcfbd850521a685babc7eae4a2a2e660dc0e86b931d65503fd2;
      seed3 = random_gen();
            
      hmac_single_block_test(HMAC512_MODE, key0, data0, seed0, expected0);

      hmac_single_block_test(HMAC512_MODE, key1, data1, seed1, expected1);

      hmac_single_block_test(HMAC512_MODE, key2, data2, seed2, expected2);

      hmac_single_block_test(HMAC512_MODE, key3, data3, seed3, expected3);

      //Key4=sha512('haaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)
      key4   = 512'he1b52c4ff8ce9c4b60bd8ec785ab7bf3dffc7023f7c51588f96b94eeba80ca3b9b9ed05ab2ac8797bb7039d681f2e41fcfe6dddab2e95122d9c716c2b8406bd4;
      data40 = 1024'h5468697320697320612074657374207573696e672061206c6172676572207468616e20626c6f636b2d73697a65206b657920616e642061206c6172676572207468616e20626c6f636b2d73697a6520646174612e20546865206b6579206e6565647320746f20626520686173686564206265666f7265206265696e6720757365;
      data41 = 1024'h642062792074686520484d414320616c676f726974686d2e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008C0;
      expected4 = 512'he37b6a775dc87dbaa4dfa9f96e5e3ffddebd71f8867289865df5a32d20cdc944b6022cac3c4982b10d5eeb55c3e4de15134676fb6de0446065c97440fa8c6a58;
      seed4 = random_gen();

      hmac_double_block_test(HMAC512_MODE, key4, data40, data41, seed4, expected4);

      continuous_cmd_test(HMAC512_MODE, key4, data40, data41, seed4, expected4);

      // Stress: bombard CTRL with every command variant during BUSY.
      continuous_cmd_last_test(HMAC512_MODE, key4, data40, data41, seed4, expected4);

      // Modifier-only LAST must be ignored when written alone.
      last_alone_error_test(HMAC512_MODE, key0, data0, seed0, expected0);

      // RESTORE without NEXT must not start the engine.
      restore_alone_error_test(HMAC512_MODE, key0, data0, seed0, expected0);

      // Three-block HMAC-SHA-512. Same underlying key/message as the
      // HMAC-SHA-384 COUNT=1 vector; tag re-derived for SHA-512.
      // 384-bit key is zero-extended to 512 bits to match SHA-384's
      // K' = (key || 80 zero bytes); for SHA-512 we get the same K'
      // by passing (key || 16 zero bytes) into the 64-byte key reg.
      key5     = {384'h236e161c1b3fa17d8ee87427b56986f3b9779bb3b28b6200e46fafc436887f98f675f3bbc33384f38f60f77d14993863, {HMAC384_KEY_PAD{1'b0}}};
      data50   = 1024'h8dbc773dac62e446067bca3a361ab54da9e5f8b43aeb7eed2666d4efa98c7a3fd8ccfa285ea19650b4efc000061d39458bebedcd6a140fe5032a98ed9131f078a594c95ee6e2383dca9b47ac304622093cfdab71bffa5dd843f1d06952c3580f6e0db840b06084b22e200c77a74b7b01a2a47d2b2c2ff885cd688bb6a96b30f4;
      data51   = 1024'ha576778214cf8c8a552b806cf287cd13aa6df4ec9aad70fdfdd4744ff52b2739cd6bbc5c2f82e2ea84340325dafd2a8b9eff488d1d1ed697c5770eef651d0288677d87796f541fd7a797cac728d0b948daca9ac5a27de97947ab217e16c165b6a50e227245a01f6cd5f0fdf9980c49ebaa59e14ee56588bbecb4696cba50bb53;
      data52   = 1024'h611aed9d86915a085981c8f303efe5fe91dc8365c19ebc612fb0b337e7750f96383062748f414edcd6d81e8bde4e012cc16bd8388c387c5e338000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc8;
      expected5 = 512'h0b2b297297049be263e8ea4bb6c46a572f23067542515ade93e1685f3995f76aa74a2b67991ab2bc870eb85b85ad0cf3671df5e8752034c9258c210403c788e0;
      seed5    = random_gen();

      hmac_three_block_test(HMAC512_MODE, key5, data50, data51, data52, seed5, expected5);

      // Save state, run an unrelated complete op (clobbers TAG), then restore + finalize.
      hmac_save_restore_test(HMAC512_MODE,
                                          key4, data40, data41, seed4, expected4,
                                          key0, data0, seed0);

      hmac_restore_last_test(HMAC512_MODE,
                                          key4, data40, data41, seed4, expected4);

      // Mid-op ZEROIZE recovers cleanly back to IDLE.
      zeroize_mid_op_test(HMAC512_MODE, key0, data0, seed0, expected0);

      // INIT|NEXT|LAST -- INIT wins, NEXT silently dropped.
      init_next_conflict_test(HMAC512_MODE, key0, data0, seed0, expected0);

      zeroize_test(HMAC512_MODE, key4, data40, data41, seed4, expected4);
      
      $display("*** Testcases for PRF-HMAC-SHA-512 functionality completed.");
    end
  endtask // hmac_tests

  //----------------------------------------------------------------
  // csr_back_to_back_last_test()
  //
  // CSR-keyed three-block HMAC. Right after the intermediate NEXT is
  // accepted, a NEXT|LAST is written `gap` cycles later while the core
  // is busy. The core ignores it, so the intermediate CSR-keyed state
  // must stay hidden from TAG and the real final block must still
  // produce HMAC-SHA512(csr_key, M).
  //----------------------------------------------------------------
  task csr_back_to_back_last_test(input int gap,
                                  input [BLOCK_SIZE-1:0] block0,
                                  input [BLOCK_SIZE-1:0] block1,
                                  input [BLOCK_SIZE-1:0] block2,
                                  input [LFSR_SEED_SIZE-1:0] seed,
                                  input [TAG_SIZE-1:0] expected);
    begin
      reg [31:0] csr_ctrl;
      csr_ctrl = HMAC512_MODE | `HMAC_REG_HMAC512_CTRL_CSR_MODE_MASK;

      $display("*** TC%01d - CSR back-to-back NEXT|LAST test (gap=%0d) started.", tc_ctr, gap);

      hmac_write_key('0);
      write_block(block0);
      write_seed(seed);
      write_single_word(`HMAC_REG_HMAC512_CTRL, csr_ctrl | CTRL_INIT_VALUE);
      #CLK_PERIOD;
      hsel_i_tb       = 0;
      #(CLK_PERIOD);
      wait_ready();

      write_block(block1);
      write_single_word(`HMAC_REG_HMAC512_CTRL, csr_ctrl | CTRL_NEXT_VALUE);
      if (gap > 0)
        begin
          hsel_i_tb       = 0;
          repeat (gap) #(CLK_PERIOD);
        end
      write_single_word(`HMAC_REG_HMAC512_CTRL, csr_ctrl | CTRL_NEXT_VALUE | CTRL_LAST_VALUE);
      #CLK_PERIOD;
      hsel_i_tb       = 0;
      #(CLK_PERIOD);
      wait_ready();
      hmac_read_digest();

      if (digest_data != '0)
        begin
          $display("TC%01d: ERROR - CSR-keyed intermediate state exposed in TAG (gap=%0d)", tc_ctr, gap);
          $display("TC%01d: Got:      0x%0128x", tc_ctr, digest_data);
          error_ctr = error_ctr + 1;
        end

      write_block(block2);
      write_single_word(`HMAC_REG_HMAC512_CTRL, csr_ctrl | CTRL_NEXT_VALUE | CTRL_LAST_VALUE);
      #CLK_PERIOD;
      hsel_i_tb       = 0;
      #(CLK_PERIOD);
      wait_ready();
      hmac_read_digest();

      write_single_word(`HMAC_REG_HMAC512_CTRL, CTRL_ZEROIZE); //zeroize

      if (digest_data == expected)
        begin
          $display("TC%01d final block: OK.", tc_ctr);
        end
      else
        begin
          $display("TC%01d: ERROR in final digest (gap=%0d)", tc_ctr, gap);
          $display("TC%01d: Expected: 0x%0128x", tc_ctr, expected);
          $display("TC%01d: Got:      0x%0128x", tc_ctr, digest_data);
          error_ctr = error_ctr + 1;
        end

      $display("*** TC%01d - CSR back-to-back NEXT|LAST test done.", tc_ctr);
      tc_ctr = tc_ctr + 1;
    end
  endtask // csr_back_to_back_last_test

  //----------------------------------------------------------------
  // csr_init_edge_test()
  //
  // Single-block CSR-keyed HMAC. `gap` cycles after INIT|LAST|CSR_MODE,
  // CTRL is rewritten with CSR_MODE=0 and no command, landing on or right
  // after the cycle the core accepts INIT. The operation must still use
  // the CSR key, so the tag must equal HMAC-SHA512(csr_key, M).
  //----------------------------------------------------------------
  task csr_init_edge_test(input int gap,
                          input [BLOCK_SIZE-1:0] block,
                          input [LFSR_SEED_SIZE-1:0] seed,
                          input [TAG_SIZE-1:0] expected);
    begin
      $display("*** TC%01d - CSR INIT-edge CSR_MODE clear test (gap=%0d) started.", tc_ctr, gap);

      hmac_write_key('0);
      write_block(block);
      write_seed(seed);
      write_single_word(`HMAC_REG_HMAC512_CTRL, HMAC512_MODE | CTRL_INIT_VALUE | CTRL_LAST_VALUE | `HMAC_REG_HMAC512_CTRL_CSR_MODE_MASK);
      if (gap > 0)
        begin
          hsel_i_tb       = 0;
          repeat (gap) #(CLK_PERIOD);
        end
      write_single_word(`HMAC_REG_HMAC512_CTRL, HMAC512_MODE);
      #CLK_PERIOD;
      hsel_i_tb       = 0;
      #(CLK_PERIOD);
      wait_ready();
      hmac_read_digest();

      write_single_word(`HMAC_REG_HMAC512_CTRL, CTRL_ZEROIZE); //zeroize

      if (digest_data == expected)
        begin
          $display("TC%01d: OK.", tc_ctr);
        end
      else
        begin
          $display("TC%01d: ERROR - operation did not use the CSR key (gap=%0d)", tc_ctr, gap);
          $display("TC%01d: Expected: 0x%0128x", tc_ctr, expected);
          $display("TC%01d: Got:      0x%0128x", tc_ctr, digest_data);
          error_ctr = error_ctr + 1;
        end

      $display("*** TC%01d - CSR INIT-edge CSR_MODE clear test done.", tc_ctr);
      tc_ctr = tc_ctr + 1;
    end
  endtask // csr_init_edge_test

  //----------------------------------------------------------------
  // kv_wr_ctrl_lock_test()
  //
  // HMAC512 whose tag is written to the key vault. KV_WR_CTRL is
  // programmed with slot/destination A before the final command (for
  // two_block, it is first armed with C before INIT and rewritten to A
  // between blocks, which must remain allowed). If rewrite is set,
  // KV_WR_CTRL is rewritten `gap` cycles after the final command with
  // a different slot, all destinations and write_en=0. Every dword
  // written to the key vault must go to slot A with destination A,
  // and exactly 16 dwords (512-bit tag) must be written.
  //----------------------------------------------------------------
  task kv_wr_ctrl_lock_test(input int gap,
                            input bit two_block,
                            input bit rewrite,
                            input [KEY_SIZE-1:0] key,
                            input [BLOCK_SIZE-1:0] block0,
                            input [BLOCK_SIZE-1:0] block1,
                            output int op_cycles);
    begin
      localparam [31:0] ALL_DEST = `HMAC_REG_HMAC512_KV_WR_CTRL_HMAC_KEY_DEST_VALID_MASK   |
                                   `HMAC_REG_HMAC512_KV_WR_CTRL_HMAC_BLOCK_DEST_VALID_MASK |
                                   `HMAC_REG_HMAC512_KV_WR_CTRL_MLDSA_SEED_DEST_VALID_MASK |
                                   `HMAC_REG_HMAC512_KV_WR_CTRL_ECC_PKEY_DEST_VALID_MASK   |
                                   `HMAC_REG_HMAC512_KV_WR_CTRL_ECC_SEED_DEST_VALID_MASK   |
                                   `HMAC_REG_HMAC512_KV_WR_CTRL_AES_KEY_DEST_VALID_MASK    |
                                   `HMAC_REG_HMAC512_KV_WR_CTRL_MLKEM_SEED_DEST_VALID_MASK |
                                   `HMAC_REG_HMAC512_KV_WR_CTRL_DMA_DATA_DEST_VALID_MASK;
      localparam [31:0] CTRL_A = `HMAC_REG_HMAC512_KV_WR_CTRL_WRITE_EN_MASK |
                                 ((32'd3 << `HMAC_REG_HMAC512_KV_WR_CTRL_WRITE_ENTRY_LOW) & `HMAC_REG_HMAC512_KV_WR_CTRL_WRITE_ENTRY_MASK) |
                                 `HMAC_REG_HMAC512_KV_WR_CTRL_HMAC_KEY_DEST_VALID_MASK;
      localparam [31:0] CTRL_B = ((32'd20 << `HMAC_REG_HMAC512_KV_WR_CTRL_WRITE_ENTRY_LOW) & `HMAC_REG_HMAC512_KV_WR_CTRL_WRITE_ENTRY_MASK) |
                                 ALL_DEST;
      localparam [31:0] CTRL_C = `HMAC_REG_HMAC512_KV_WR_CTRL_WRITE_EN_MASK |
                                 ((32'd9 << `HMAC_REG_HMAC512_KV_WR_CTRL_WRITE_ENTRY_LOW) & `HMAC_REG_HMAC512_KV_WR_CTRL_WRITE_ENTRY_MASK) |
                                 `HMAC_REG_HMAC512_KV_WR_CTRL_ECC_SEED_DEST_VALID_MASK;
      reg [31:0] cmd;
      reg [63:0] start_cycle;
      int        polls;

      kvw_exp_entry = CTRL_A[`HMAC_REG_HMAC512_KV_WR_CTRL_WRITE_ENTRY_LOW +: kv_defines_pkg::KV_ENTRY_ADDR_W];
      kvw_exp_dest  = CTRL_A[`HMAC_REG_HMAC512_KV_WR_CTRL_HMAC_KEY_DEST_VALID_LOW +: kv_defines_pkg::KV_NUM_READ];
      kvw_mon_cnt   = 0;
      kvw_mon_bad   = 0;
      kvw_mon_en    = 1;

      hmac_write_key(key);
      write_block(block0);
      write_seed(random_gen());
      if (two_block)
        begin
          write_single_word(`HMAC_REG_HMAC512_KV_WR_CTRL, CTRL_C);
          write_single_word(`HMAC_REG_HMAC512_CTRL, HMAC512_MODE | CTRL_INIT_VALUE);
          #CLK_PERIOD;
          hsel_i_tb       = 0;
          #(CLK_PERIOD);
          wait_ready();
          write_block(block1);
          cmd = HMAC512_MODE | CTRL_NEXT_VALUE | CTRL_LAST_VALUE;
        end
      else
        cmd = HMAC512_MODE | CTRL_INIT_VALUE | CTRL_LAST_VALUE;
      write_single_word(`HMAC_REG_HMAC512_KV_WR_CTRL, CTRL_A);

      start_cycle = cycle_ctr;
      write_single_word(`HMAC_REG_HMAC512_CTRL, cmd);
      if (rewrite)
        begin
          if (gap > 0)
            begin
              hsel_i_tb       = 0;
              repeat (gap) #(CLK_PERIOD);
            end
          write_single_word(`HMAC_REG_HMAC512_KV_WR_CTRL, CTRL_B);
        end
      #CLK_PERIOD;
      hsel_i_tb       = 0;
      #(CLK_PERIOD);

      // Wait for the KV write to complete (bounded)
      read_data = 0;
      polls     = 0;
      while (((read_data & `HMAC_REG_HMAC512_KV_WR_STATUS_VALID_MASK) == 0) && (polls < 4000))
        begin
          read_single_word(`HMAC_REG_HMAC512_KV_WR_STATUS);
          polls = polls + 1;
        end
      op_cycles = cycle_ctr - start_cycle;
      repeat (4) #(CLK_PERIOD);
      kvw_mon_en = 0;

      if ((read_data & `HMAC_REG_HMAC512_KV_WR_STATUS_VALID_MASK) == 0)
        begin
          $display("TC%01d: ERROR - KV write never completed (gap=%0d two_block=%0d rewrite=%0d)", tc_ctr, gap, two_block, rewrite);
          error_ctr = error_ctr + 1;
        end
      if ((read_data & `HMAC_REG_HMAC512_KV_WR_STATUS_ERROR_MASK) != 0)
        begin
          $display("TC%01d: ERROR - KV write status error 0x%0h (gap=%0d two_block=%0d rewrite=%0d)", tc_ctr, read_data, gap, two_block, rewrite);
          error_ctr = error_ctr + 1;
        end
      if ((kvw_mon_cnt != 16) || (kvw_mon_bad != 0))
        begin
          $display("TC%01d: ERROR - KV write mismatch: %0d dwords, %0d to wrong slot/dest (gap=%0d two_block=%0d rewrite=%0d)",
                   tc_ctr, kvw_mon_cnt, kvw_mon_bad, gap, two_block, rewrite);
          error_ctr = error_ctr + 1;
        end

      write_single_word(`HMAC_REG_HMAC512_CTRL, CTRL_ZEROIZE); //zeroize
      #CLK_PERIOD;
      hsel_i_tb       = 0;
      #(CLK_PERIOD);
    end
  endtask // kv_wr_ctrl_lock_test

  //----------------------------------------------------------------
  // hmac_kv_wr_ctrl_tests()
  //
  // Measure the operation length without a rewrite, then rewrite
  // KV_WR_CTRL at every cycle offset from the final command through
  // the end of the KV write, for one- and two-block operations.
  //----------------------------------------------------------------
  task hmac_kv_wr_ctrl_tests;
    begin
      reg [KEY_SIZE-1:0]   key;
      reg [BLOCK_SIZE-1:0] block0;
      reg [BLOCK_SIZE-1:0] block1;
      int                  op_cycles;
      int                  sweep_end;
      int                  err_before;

      $display("\n\n*** Testcases for KV_WR_CTRL lock started.");
      key    = {16{$random}};
      block0 = 1024'h4869205468657265800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440;
      block1 = {32{$random}};

      for (int two_block = 0; two_block < 2; two_block++)
        begin
          err_before = error_ctr;
          kv_wr_ctrl_lock_test(0, two_block, 1'b0, key, block0, block1, op_cycles);
          $display("*** TC%01d - KV_WR_CTRL lock: two_block=%0d, final command to KV write done = %0d cycles",
                   tc_ctr, two_block, op_cycles);
          sweep_end = op_cycles + 4;
          for (int gap = 0; gap <= sweep_end; gap++)
            kv_wr_ctrl_lock_test(gap, two_block, 1'b1, key, block0, block1, op_cycles);
          if (error_ctr == err_before)
            $display("TC%01d: OK.", tc_ctr);
          tc_ctr = tc_ctr + 1;
        end

      $display("*** Testcases for KV_WR_CTRL lock completed.");
    end
  endtask // hmac_kv_wr_ctrl_tests

  task hmac_busy_mode_test;
    reg [BLOCK_SIZE-1:0] block;
    reg [TAG_SIZE-1:0] expected;
    int polls;
    begin
      $display("*** TC%01d - Busy MODE write rejection test started.", tc_ctr);
      block = 1024'h4869205468657265800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440;
      expected = 512'hafd03944d84895626b0825f4ab46907f15f9dadbe4101ec682aa034c7cebc59cfaea9ea9076ede7f4af152e8b2fa9cb600000000000000000000000000000000;
      hmac_write_key({{5{32'h0b0b_0b0b}}, {11{32'h0}}});
      write_block(block);
      write_seed(random_gen());
      write_single_word(`HMAC_REG_HMAC512_CTRL, HMAC384_MODE | CTRL_INIT_VALUE | CTRL_LAST_VALUE);
      #CLK_PERIOD;
      hsel_i_tb = 0;
      repeat (10) #CLK_PERIOD;
      read_single_word(`HMAC_REG_HMAC512_STATUS);
      if (read_data & (`HMAC_REG_HMAC512_STATUS_READY_MASK | `HMAC_REG_HMAC512_STATUS_VALID_MASK)) begin
        $display("TC%01d: ERROR - MODE rejection stimulus did not reach a busy operation.", tc_ctr);
        error_ctr++;
      end
      write_single_word(`HMAC_REG_HMAC512_CTRL, HMAC512_MODE);
      #CLK_PERIOD;
      hsel_i_tb = 0;
      if (dut.hmac_inst.mode_reg !== 1'b0) begin
        $display("TC%01d: ERROR - busy MODE write was accepted.", tc_ctr);
        error_ctr++;
      end
      read_data = 0;
      polls = 0;
      while (!(read_data & `HMAC_REG_HMAC512_STATUS_VALID_MASK) && polls < 4000) begin
        read_single_word(`HMAC_REG_HMAC512_STATUS);
        polls++;
      end
      hmac_read_digest();
      if (polls == 4000 || digest_data !== expected) begin
        $display("TC%01d: ERROR - busy MODE write changed the full HMAC384 tag.", tc_ctr);
        error_ctr++;
      end
      write_single_word(`HMAC_REG_HMAC512_CTRL, CTRL_ZEROIZE);
      #CLK_PERIOD;
      hsel_i_tb = 0;
      #CLK_PERIOD;
      tc_ctr++;
    end
  endtask

  task hmac_kv_completion_clear_test;
    reg [BLOCK_SIZE-1:0] block;
    reg [TAG_SIZE-1:0] expected;
    int polls;
    begin
      $display("*** TC%01d - KV completion KEY clear test started.", tc_ctr);
      block = 1024'h4869205468657265800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440;
      expected = 512'h637edc6e01dce7e6742a99451aae82df23da3e92439e590e43e761b33e910fb8ac2878ebd5803f6f0b61dbce5e251ff8789a4722c1be65aea45fd464e89f8f5b;
      kv_source_enable = 1;
      write_single_word(`HMAC_REG_HMAC512_KV_RD_KEY_CTRL,
                        `HMAC_REG_HMAC512_KV_RD_KEY_CTRL_READ_EN_MASK);
      #CLK_PERIOD;
      hsel_i_tb = 0;
      read_data = 0;
      polls = 0;
      while (!(read_data & `HMAC_REG_HMAC512_KV_RD_KEY_STATUS_VALID_MASK) && polls < 100) begin
        read_single_word(`HMAC_REG_HMAC512_KV_RD_KEY_STATUS);
        polls++;
      end
      if (!(read_data & `HMAC_REG_HMAC512_KV_RD_KEY_STATUS_VALID_MASK) ||
          (read_data & `HMAC_REG_HMAC512_KV_RD_KEY_STATUS_ERROR_MASK) ||
          dut.hmac_inst.key_reg !== {16{32'h0b0b_0b0b}} ||
          dut.hmac_inst.kv_key_data_present !== 1'b1) begin
        $display("TC%01d: ERROR - nonzero KV key was not loaded.", tc_ctr);
        error_ctr++;
      end

      write_block(block);
      write_seed(random_gen());
      write_single_word(`HMAC_REG_HMAC512_CTRL, HMAC512_MODE | CTRL_INIT_VALUE | CTRL_LAST_VALUE);
      #CLK_PERIOD;
      hsel_i_tb = 0;
      read_data = 0;
      polls = 0;
      while (!(read_data & `HMAC_REG_HMAC512_STATUS_VALID_MASK) && polls < 4000) begin
        read_single_word(`HMAC_REG_HMAC512_STATUS);
        polls++;
      end
      if (!(read_data & `HMAC_REG_HMAC512_STATUS_VALID_MASK) ||
          dut.hmac_inst.kv_reg !== expected) begin
        $display("TC%01d: ERROR - KV-keyed operation did not produce the expected tag.", tc_ctr);
        error_ctr++;
      end
      // Check completion-driven clearing before any explicit ZEROIZE can mask it.
      if (dut.hmac_inst.key_reg !== '0) begin
        $display("TC%01d: ERROR - completion did not clear the KV KEY registers.", tc_ctr);
        error_ctr++;
      end
      hmac_read_digest();
      if (digest_data !== '0) begin
        $display("TC%01d: ERROR - KV-keyed TAG became software-visible.", tc_ctr);
        error_ctr++;
      end
      write_single_word(`HMAC_REG_HMAC512_CTRL, CTRL_ZEROIZE);
      #CLK_PERIOD;
      hsel_i_tb = 0;
      #CLK_PERIOD;
      kv_source_enable = 0;
      tc_ctr++;
    end
  endtask

  task hmac_csr_tests;
    begin
      reg [KEY_SIZE-1   : 0] key;
      reg [BLOCK_SIZE-1 : 0] data;
      reg [LFSR_SEED_SIZE-1 : 0] seed;
      reg [TAG_SIZE-1   : 0] expected;
      
      $display("\n\n*** Testcases for CSR started.");
                      
      cptra_csr_hmac_key_tb =  {4{128'h0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b}};
      key = 512'h0;
      data = 1024'h4869205468657265800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440;
      expected = 512'h637edc6e01dce7e6742a99451aae82df23da3e92439e590e43e761b33e910fb8ac2878ebd5803f6f0b61dbce5e251ff8789a4722c1be65aea45fd464e89f8f5b;
      seed = random_gen();
            
      hmac_write_key(key);
      write_block(data);
      write_seed(seed);
      
      write_single_word(`HMAC_REG_HMAC512_CTRL, HMAC512_MODE | CTRL_INIT_VALUE | CTRL_LAST_VALUE | `HMAC_REG_HMAC512_CTRL_CSR_MODE_MASK);
      #CLK_PERIOD;
      hsel_i_tb       = 0;

      #(CLK_PERIOD);
      wait_ready();
      hmac_read_digest();

      write_single_word(`HMAC_REG_HMAC512_CTRL, CTRL_ZEROIZE); //zeroize

      if (digest_data == expected)
        begin
          $display("TC%01d: OK.", tc_ctr);
        end
      else
        begin
          $display("TC%01d: ERROR.", tc_ctr);
          $display("TC%01d: Expected: 0x%0128x", tc_ctr, expected);
          $display("TC%01d: Got:      0x%0128x", tc_ctr, digest_data);
          error_ctr = error_ctr + 1;
        end
      
      $display("*** TC%01d - CSR test done.", tc_ctr);
      tc_ctr = tc_ctr + 1;

      // Expected = HMAC-SHA512(csr_key, M) from Python hmac/hashlib, with M
      // recovered from the padded blocks below
      for (int gap = 0; gap < 4; gap++)
        csr_back_to_back_last_test(gap,
          1024'h8dbc773dac62e446067bca3a361ab54da9e5f8b43aeb7eed2666d4efa98c7a3fd8ccfa285ea19650b4efc000061d39458bebedcd6a140fe5032a98ed9131f078a594c95ee6e2383dca9b47ac304622093cfdab71bffa5dd843f1d06952c3580f6e0db840b06084b22e200c77a74b7b01a2a47d2b2c2ff885cd688bb6a96b30f4,
          1024'ha576778214cf8c8a552b806cf287cd13aa6df4ec9aad70fdfdd4744ff52b2739cd6bbc5c2f82e2ea84340325dafd2a8b9eff488d1d1ed697c5770eef651d0288677d87796f541fd7a797cac728d0b948daca9ac5a27de97947ab217e16c165b6a50e227245a01f6cd5f0fdf9980c49ebaa59e14ee56588bbecb4696cba50bb53,
          1024'h611aed9d86915a085981c8f303efe5fe91dc8365c19ebc612fb0b337e7750f96383062748f414edcd6d81e8bde4e012cc16bd8388c387c5e338000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc8,
          random_gen(),
          512'hf39ba60c96000cc7478073c5d30fb6390c07d9366b79022d9b3e85cb6f6f769041388e545c0c05f73ee469f5beeb6293f07fe076c1a72cee922ec86570d084f3);

      for (int gap = 0; gap < 4; gap++)
        csr_init_edge_test(gap, data, random_gen(), expected);
      
      // Partial-op intermediate-tag-hidden check.
      // INIT alone in CSR_MODE; engine completes the first SHA block
      // but TAG must read back all-zero (chaining state masked).
      hmac_write_key(512'h0);
      write_block(data);
      write_seed(seed);

      write_single_word(`HMAC_REG_HMAC512_CTRL, HMAC512_MODE | CTRL_INIT_VALUE | `HMAC_REG_HMAC512_CTRL_CSR_MODE_MASK);
      #CLK_PERIOD;
      hsel_i_tb       = 0;

      #(CLK_PERIOD);
      wait_ready();
      hmac_read_digest();

      write_single_word(`HMAC_REG_HMAC512_CTRL, CTRL_ZEROIZE); //zeroize

      if (digest_data == '0)
        begin
          $display("TC%01d: OK (CSR intermediate TAG masked to 0).", tc_ctr);
        end
      else
        begin
          $display("TC%01d: ERROR - CSR intermediate TAG leaked.", tc_ctr);
          $display("TC%01d: Got: 0x%0128x", tc_ctr, digest_data);
          error_ctr = error_ctr + 1;
        end

      // error3_sts must be set to notify SW.
      read_single_word(`HMAC_REG_INTR_BLOCK_RF_ERROR_INTERNAL_INTR_R);
      if ((read_data & `HMAC_REG_INTR_BLOCK_RF_ERROR_INTERNAL_INTR_R_ERROR3_STS_MASK) == 0) begin
        $display("TC%01d: ERROR - error3_sts not set after CSR partial op.", tc_ctr);
        error_ctr = error_ctr + 1;
      end

      $display("*** TC%01d - CSR intermediate-TAG mask test done.", tc_ctr);
      tc_ctr = tc_ctr + 1;

      $display("*** Testcases for CSR completed.");
    end
  endtask // hmac_csr_tests

  //----------------------------------------------------------------
  // The main test functionality.
  //----------------------------------------------------------------
  initial
    begin : main
      $display("   -- Testbench for HMAC started --");

      init_sim();
      reset_dut();

      check_name_version();
      hmac384_tests();
      hmac512_tests();

      hmac_csr_tests();

      hmac_kv_wr_ctrl_tests();
      hmac_busy_mode_test();
      hmac_kv_completion_clear_test();

      display_test_result();

      $display("   -- Testbench for HMAC done. --");
      $finish;
    end // main
endmodule // hmac_ctrl_tb

//======================================================================
// EOF hmac_ctrl_tb.sv
//======================================================================
