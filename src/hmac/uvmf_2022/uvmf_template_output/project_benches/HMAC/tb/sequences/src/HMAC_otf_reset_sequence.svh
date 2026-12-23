//----------------------------------------------------------------------
// SPDX-License-Identifier: Apache-2.0
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
// http://www.apache.org/licenses/LICENSE-2.0
//----------------------------------------------------------------------
// Description: HMAC_otf_reset_sequence
//   Start an HMAC operation, then trigger an on-the-fly reset partway
//   through the block sequence. After the reset the DUT must come
//   back to STATUS.READY=1 cleanly, prove RAL still works, and run
//   a small follow-on operation to confirm recovery.
//----------------------------------------------------------------------

class HMAC_otf_reset_sequence extends HMAC_bench_sequence_base;

  `uvm_object_utils(HMAC_otf_reset_sequence)

  uvm_event ev_rst;

  function new(string name = "HMAC_otf_reset_sequence");
    super.new(name);
  endfunction

  virtual task body();
    bit [31:0] read_data;
    bit [31:0] ctrl_init;
    bit [31:0] tag [16];
    bit [31:0] key [16];
    bit [31:0] block [32];
    bit [511:0] expected_tag;

    ev_rst = uvm_event_pool::get_global("ev_rst");

    fork
      hmac_rst_agent_config.wait_for_reset();
    join
    reg_model.reset();

    wait_for_status(32'h1, "READY", read_data);

    // Kick off an HMAC-384 op with garbage KEY/BLOCK -- we only care
    // about reset recovery, not the tag.
    foreach (reg_model.HMAC512_KEY[i])
      reg_model.HMAC512_KEY[i].write(status, $urandom());
    foreach (reg_model.HMAC512_BLOCK[i])
      reg_model.HMAC512_BLOCK[i].write(status, $urandom());

    ctrl_init      = 32'h0;
    ctrl_init[0]   = 1'b1;
    reg_model.HMAC512_CTRL.write(status, ctrl_init);

    // Let the engine grind a bit, then yank reset.
    fork
      hmac_rst_agent_config.wait_for_num_clocks(40);
    join
    reg_model.HMAC512_STATUS.read(status, read_data);
    if (status != UVM_IS_OK || (read_data & 32'h3) != 0)
      `uvm_error("HMAC_OTF", "Operation was not busy before reset")

    `uvm_info("HMAC_OTF", "Triggering on-the-fly reset", UVM_LOW)
    ev_rst.trigger();

    // Wait long enough for hdl_top to deassert rst and the DUT to
    // become responsive again (200 ns hold + a few clocks).
    fork
      hmac_rst_agent_config.wait_for_num_clocks(50);
    join
    reg_model.reset();

    // Follow-on probe: STATUS.READY must come back high and RAL
    // traffic must succeed.
    wait_for_status(32'h1, "READY", read_data);
    if ((read_data & 32'h2) != 0)
      `uvm_error("HMAC_OTF", "STATUS.VALID survived reset")
    read_tag_regs(tag);
    foreach (tag[i])
      if (tag[i] != 0)
        `uvm_error("HMAC_OTF",
          $sformatf("TAG[%0d]=0x%08h after mid-operation reset", i, tag[i]))
    `uvm_info("HMAC_OTF",
      $sformatf("Post-reset STATUS recovered: 0x%08h", read_data), UVM_LOW)

    // RFC 4231 case 1 independently checks recovery after the aborted operation.
    foreach (key[i]) key[i] = (i < 5) ? 32'h0b0b_0b0b : 32'h0;
    foreach (block[i]) block[i] = 0;
    block[0] = 32'h4869_2054;
    block[1] = 32'h6865_7265;
    block[2] = 32'h8000_0000;
    block[31] = 32'h440;
    expected_tag = 512'hafd03944d84895626b0825f4ab46907f15f9dadbe4101ec682aa034c7cebc59cfaea9ea9076ede7f4af152e8b2fa9cb600000000000000000000000000000000;
    write_key_regs(key);
    write_block_regs(block);
    ctrl_init = 0;
    ctrl_init[reg_model.HMAC512_CTRL.INIT.get_lsb_pos()] = 1'b1;
    ctrl_init[reg_model.HMAC512_CTRL.LAST.get_lsb_pos()] = 1'b1;
    reg_model.HMAC512_CTRL.write(status, ctrl_init);
    wait_for_status(32'h2, "VALID", read_data);
    read_tag_regs(tag);
    foreach (tag[i])
      if (tag[i] != expected_tag[511-i*32 -: 32])
        `uvm_error("HMAC_OTF",
          $sformatf("Recovery TAG[%0d]=0x%08h, expected 0x%08h",
                    i, tag[i], expected_tag[511-i*32 -: 32]))
    `uvm_info("HMAC_OTF", "Recovery known-answer comparison completed (16 tag words)", UVM_LOW)
    zeroize_and_wait();

    `uvm_info("HMAC_OTF", "HMAC_otf_reset_sequence complete", UVM_LOW)
    // Report the final status. The regression log parser keys off the
    // "* TESTCASE PASSED"/"* TESTCASE FAILED" string; printing PASSED
    // unconditionally makes every uvm_error check in this sequence
    // unenforceable, so gate it on the report server's error/fatal count.
    begin
      uvm_report_server svr = uvm_report_server::get_server();
      int unsigned num_fail = svr.get_severity_count(UVM_ERROR)
                            + svr.get_severity_count(UVM_FATAL);
      if (num_fail == 0)
        $display("* TESTCASE PASSED");
      else
        $display("* TESTCASE FAILED (%0d error/fatal reports)", num_fail);
    end
  endtask

endclass
