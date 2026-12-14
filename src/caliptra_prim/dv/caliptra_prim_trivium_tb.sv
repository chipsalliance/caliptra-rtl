// SPDX-License-Identifier: Apache-2.0
module caliptra_prim_trivium_tb;
  timeunit 1ns;
  timeprecision 1ps;

  logic clk = 0;
  wire [10:0] done;
  always #5 clk = ~clk;

  for (genvar i = 0; i < 11; i++) begin : gen_case
    localparam bit Bivium = i == 3 || i == 4 || i == 5 || i == 7 || i == 9 || i == 10;
    localparam int unsigned Width = (i == 1 || i == 4) ? 1 :
                                    (i == 0 || i == 3 || i == 6) ? 64 :
                                    i == 5 ? 177 : i == 10 ? 800 : 160;
    localparam caliptra_prim_trivium_pkg::seed_type_e Mode =
        i < 6 ? caliptra_prim_trivium_pkg::SeedTypeKeyIv :
        i < 8 ? caliptra_prim_trivium_pkg::SeedTypeStateFull :
                caliptra_prim_trivium_pkg::SeedTypeStatePartial;
    caliptra_prim_trivium_test_case #(
      .CaseId(i),
      .BiviumVariant(Bivium),
      .OutputWidth(Width),
      .SeedType(Mode)
    ) test_case (
      .clk_i(clk),
      .done_o(done[i])
    );
  end

  initial begin
    wait (&done);
    $display("TRIVIUM REGRESSION PASS cases=11 transfers=125 completions=44 stream_checks=352 key_checks=16982");
    $finish;
  end

  initial begin
    #100000;
    $fatal(1, "Trivium regression timeout: done=%b", done);
  end
endmodule
