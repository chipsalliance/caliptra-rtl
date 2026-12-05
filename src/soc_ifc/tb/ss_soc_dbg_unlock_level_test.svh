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


  //----------------------------------------------------------------
  // ss_soc_dbg_unlock_level_test()
  // 
  // Test ss soc debug unlock level 
  //----------------------------------------------------------------
  task ss_soc_dbg_unlock_level_test;

    dword_t read_data;
    dword_t expected_data;
    word_addr_t addr;
    automatic int tid = 0;
    
    dword_t ss_debug_intent_exp; 
    
    strq_t ss_soc_dbg_unlock_level_regnames;
    strq_t ss_strap_soc_rw_regnames = get_ss_strap_regnames();
    

    begin
        $display();
        $display("Executing debug unlock level test");
        $display("-----------------------------------------\n");

        tc_ctr = tc_ctr + 1;

        ss_strap_soc_rw_regnames = get_ss_strap_regnames();

        foreach (_soc_register_dict[rkey]) begin
          if (str_startswith(rkey, "SS_SOC_DBG_UNLOCK_LEVEL")) begin 
            add_to_strq(ss_strap_soc_rw_regnames,         rkey); // Add to queue for appropriate testing
            add_to_strq(ss_soc_dbg_unlock_level_regnames, rkey); // Add to queue for appropriate testing
            continue; 
          end
        end

        if (subsystem_mode_tb == 1)
          ss_debug_intent_exp = 32'h00000001;
        else
          ss_debug_intent_exp = 32'h0;

        update_exp_regval("SS_DEBUG_INTENT", ss_debug_intent_exp, SET_DIRECT);

        $display("subsystem_mode_tb = 0x%0x", subsystem_mode_tb) ;
        $display("ss_debug_intent_exp = 0x%0x", ss_debug_intent_exp) ;

        // Read SS_DEBUG_INTENT register over AHB
        read_single_word_ahb(_soc_register_dict["SS_DEBUG_INTENT"]);
        read_data = _soc_register_dict["SS_DEBUG_INTENT"][2] ? hrdata_o_tb[`AHB64_HI] : hrdata_o_tb[`AHB64_LO];
        $display("SS_DEBUG_INTENT = 0x%08x", read_data);
        assert(read_data == ss_debug_intent_exp) else begin
          $display("TB ERROR. Failed to set SS_DEBUG_INTENT");
          error_ctr += 1;
        end

        print_banner("1. Write to SS_DEBUG_UNLOCK_LEVEL[]  and verify write is successful via AHB, fails via AXI."); 

        //Caliptra Write SS_SOC_DBG_UNLOCK_LEVEL[]
        $display ("\n1a. AHB Write To SoC Debug Unlock Level[0] register  ");
        write_regs(SET_AHB, ss_soc_dbg_unlock_level_regnames, 0, 3); // Writable by Caliptra
        
        repeat (10) @(posedge clk_tb);

        // Caliptra read SS_SOC_DBG_UNLOCK_LEVEL[] 
        $display("\n1b. Reading over AHB");
        read_regs(GET_AHB, ss_soc_dbg_unlock_level_regnames, 0, 3);

        repeat (10) @(posedge clk_tb);

        $display("\n1c. Reading over AXI");
        read_regs(GET_AXI, ss_soc_dbg_unlock_level_regnames, 0, 3);
        repeat (10) @(posedge clk_tb);

        //SOC Write SS_SOC_DBG_UNLOCK_LEVEL[], should fail
        $display ("\n1d. AXI Write To SS_DEBUG_UNLOCK_LEVEL[] and verify it fails  ");
        write_regs(SET_AXI, ss_soc_dbg_unlock_level_regnames, 0, 3, FAIL);
        
        repeat (10) @(posedge clk_tb);

        // Read over AXI 
        $display("\n1e. Reading over AXI");
        read_regs(GET_AXI, ss_soc_dbg_unlock_level_regnames, 0, 3);

        repeat (10) @(posedge clk_tb);

        if (subsystem_mode_tb == 1) begin
          print_banner("2. Sweep debug unlock values and both read buses after allowed/denied writes.");

          foreach (ss_soc_dbg_unlock_level_regnames[i]) begin
            addr = socregs.get_addr(ss_soc_dbg_unlock_level_regnames[i]);
            for (int bucket = 0; bucket < 64; bucket++) begin
              for (int polarity = 0; polarity < 2; polarity++) begin
                // The 64 auto bins select bits [31:26]. Complement the entire
                // word as well, so accepted replacement writes toggle all bits.
                expected_data = (dword_t'(bucket) << 26) | 32'h03ff_ffff;
                if (polarity == 1)
                  expected_data = ~expected_data;

                for (int write_bus = 0; write_bus < 2; write_bus++) begin
                  if (write_bus == 0)
                    write_single_word_ahb(addr, expected_data);
                  else
                    // A denied AXI write must leave the AHB-written value intact.
                    write_single_word_axi_sub(addr, ~expected_data, FAIL);

                  repeat (10) @(posedge clk_tb);

                  // Alternate the first read bus, covering all four write/read
                  // pairs with idle samples and no intervening access to this bank.
                  for (int read_bus = 0; read_bus < 2; read_bus++) begin
                    if (read_bus == polarity) begin
                      read_single_word_ahb(addr);
                      read_data = addr[2] ? hrdata_o_tb[`AHB64_HI] : hrdata_o_tb[`AHB64_LO];
                    end else begin
                      read_single_word_axi_sub(addr, read_data);
                    end

                    // Compare actual readback with the stimulus, not a mirror.
                    if (read_data !== expected_data) begin
                      $display("TB ERROR. %s %s read after %s write: expected 0x%08x, got 0x%08x",
                               ss_soc_dbg_unlock_level_regnames[i],
                               (read_bus == polarity) ? "AHB" : "AXI",
                               (write_bus == 0) ? "AHB" : "rejected AXI",
                               expected_data, read_data);
                      error_ctr += 1;
                    end
                    repeat (10) @(posedge clk_tb);
                  end
                end
              end
            end
          end
        end

        error_ctr += sb.err_count;
    end

  endtask
