//----------------------------------------------------------------------
// Created with uvmf_gen version 2022.3
//----------------------------------------------------------------------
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
// pragma uvmf custom header begin
// pragma uvmf custom header end
//----------------------------------------------------------------------
//----------------------------------------------------------------------
//                                          
// DESCRIPTION: This file contains the top level sequence used in register_test.
// It uses the UVM built in register test.  Specific UVM built-in tests can be
// selected in the body task.
//
//----------------------------------------------------------------------
//----------------------------------------------------------------------
//

class register_test_sequence extends HMAC256_bench_sequence_base;

  `uvm_object_utils( register_test_sequence );

  uvm_reg_mem_built_in_seq uvm_register_test_seq;

  // pragma uvmf custom class_item_additional begin
  // pragma uvmf custom class_item_additional end

  function new(string name = "" );
    super.new(name);
  endfunction

  task check_trigger(uvm_reg trigger_reg, uvm_reg pending_reg,
                     uvm_reg count_reg, int unsigned bit_index);
    uvm_reg_data_t data;
    uvm_reg_data_t count_before;
    uvm_reg_data_t count_after;

    pending_reg.write(status, '1);
    if (status != UVM_IS_OK) `uvm_fatal("HMAC256_PULSE", "Status clear failed")
    count_reg.read(status, count_before);
    if (status != UVM_IS_OK) `uvm_fatal("HMAC256_PULSE", "Counter read failed")
    trigger_reg.write(status, 32'h1 << bit_index);
    if (status != UVM_IS_OK) `uvm_fatal("HMAC256_PULSE", "Trigger write failed")
    hmac256_rst_agent_config.wait_for_num_clocks(4);
    trigger_reg.read(status, data);
    if (status != UVM_IS_OK || data !== 0)
      `uvm_fatal("HMAC256_PULSE", "Trigger did not self-clear")
    pending_reg.read(status, data);
    if (status != UVM_IS_OK || data !== (32'h1 << bit_index))
      `uvm_fatal("HMAC256_PULSE", "Trigger set the wrong pending status")
    count_reg.read(status, count_after);
    if (status != UVM_IS_OK || count_after !== count_before + 1)
      `uvm_fatal("HMAC256_PULSE", "Trigger must increment its counter exactly once")

    pending_reg.write(status, '1);
    if (status != UVM_IS_OK) `uvm_fatal("HMAC256_PULSE", "W1C write failed")
    trigger_reg.write(status, 0);
    if (status != UVM_IS_OK) `uvm_fatal("HMAC256_PULSE", "Zero trigger write failed")
    hmac256_rst_agent_config.wait_for_num_clocks(4);
    pending_reg.read(status, data);
    if (status != UVM_IS_OK || data !== 0)
      `uvm_fatal("HMAC256_PULSE", "W1C failed or zero write triggered an event")
    count_reg.read(status, count_before);
    if (status != UVM_IS_OK || count_before !== count_after)
      `uvm_fatal("HMAC256_PULSE", "Zero trigger write incremented the counter")
    `uvm_info("HMAC256_PULSE_CHECK",
      $sformatf("%s bit %0d: pulse, status, counter and W1C checked",
                trigger_reg.get_name(), bit_index), UVM_LOW)
  endtask

  // ****************************************************************************
  virtual task body();
    uvm_register_test_seq = new("uvm_register_test_seq");

    // Reset the DUT
    fork
      // pragma uvmf custom register_test_reset begin
      // UVMF_CHANGE_ME 
      // Select the desired wait_for_reset or provide custom mechanism.
      // fork-join for this code block may be unnecessary based on your situation.
      hmac256_rst_agent_config.wait_for_reset();
      // pragma uvmf custom register_test_reset end
    join

      // pragma uvmf custom register_test_setup begin
      // UVMF_CHANGE_ME perform potentially necessary operations before running the sequence.
      // pragma uvmf custom register_test_setup end

    // Reset the register model
    reg_model.reset();
    // Identify the register model to test
    uvm_register_test_seq.model = reg_model;
    // Perform the register test
    // Disable particular tests in sequence by commenting options below
    uvm_register_test_seq.tests = {
    // pragma uvmf custom register_test_operation begin
                                   UVM_DO_REG_HW_RESET      |
                                   UVM_DO_REG_BIT_BASH      |
                                   UVM_DO_REG_ACCESS        |
                                   UVM_DO_MEM_ACCESS        |
                                   UVM_DO_SHARED_ACCESS     |
                                   UVM_DO_MEM_WALK          |
                                   UVM_DO_ALL_REG_MEM_TESTS
    // pragma uvmf custom register_test_operation end
                                  };

    uvm_register_test_seq.start(null);

    reg_model.intr_block_rf.error_intr_en_r.write(status, 32'hf);
    if (status != UVM_IS_OK) `uvm_fatal("HMAC256_PULSE", "Error enable failed")
    reg_model.intr_block_rf.notif_intr_en_r.write(status, 32'h1);
    if (status != UVM_IS_OK) `uvm_fatal("HMAC256_PULSE", "Notif enable failed")
    check_trigger(reg_model.intr_block_rf.error_intr_trig_r,
                  reg_model.intr_block_rf.error_internal_intr_r,
                  reg_model.intr_block_rf.error0_intr_count_r, 0);
    check_trigger(reg_model.intr_block_rf.error_intr_trig_r,
                  reg_model.intr_block_rf.error_internal_intr_r,
                  reg_model.intr_block_rf.error1_intr_count_r, 1);
    check_trigger(reg_model.intr_block_rf.error_intr_trig_r,
                  reg_model.intr_block_rf.error_internal_intr_r,
                  reg_model.intr_block_rf.error2_intr_count_r, 2);
    check_trigger(reg_model.intr_block_rf.error_intr_trig_r,
                  reg_model.intr_block_rf.error_internal_intr_r,
                  reg_model.intr_block_rf.error3_intr_count_r, 3);
    check_trigger(reg_model.intr_block_rf.notif_intr_trig_r,
                  reg_model.intr_block_rf.notif_internal_intr_r,
                  reg_model.intr_block_rf.notif_cmd_done_intr_count_r, 0);
    `uvm_info("HMAC256_REGISTER_CHECK", "Built-in and pulse-register tests complete", UVM_LOW)

  endtask

endclass

// pragma uvmf custom external begin
// pragma uvmf custom external end

