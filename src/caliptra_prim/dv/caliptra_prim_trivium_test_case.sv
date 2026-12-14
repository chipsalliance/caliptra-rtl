// SPDX-License-Identifier: Apache-2.0
//
// The oracle uses the one-based serial equations in De Canniere's "Trivium
// Specifications" and Raddum's Bivium B construction, not the DUT's package
// functions. See README.md for references, bit ordering, and acceptance criteria.
module caliptra_prim_trivium_test_case #(
  parameter int unsigned CaseId = 0,
  parameter bit BiviumVariant = 0,
  parameter int unsigned OutputWidth = 64,
  parameter caliptra_prim_trivium_pkg::seed_type_e SeedType =
      caliptra_prim_trivium_pkg::SeedTypeKeyIv
) (
  input logic clk_i,
  output bit done_o
);
  timeunit 1ns;
  timeprecision 1ps;

  localparam int unsigned StateWidth = BiviumVariant ? 177 : 288;
  localparam int unsigned PartialWidth = 32;
  localparam int unsigned NumParts =
      SeedType == caliptra_prim_trivium_pkg::SeedTypeStatePartial ?
      (StateWidth + PartialWidth - 1) / PartialWidth : 1;
  localparam int unsigned InitCycles = (4 * StateWidth + OutputWidth - 1) / OutputWidth;
  // Test-owned reset stimulus, passed to the DUT rather than read from its state.
  localparam logic [287:0] ResetSeed = {9{32'hf1e2d3c4}};
  localparam bit NeedsAbort = SeedType != caliptra_prim_trivium_pkg::SeedTypeStateFull;
  localparam int unsigned ExpectedCycles = 49 + 9 * NumParts +
      (SeedType == caliptra_prim_trivium_pkg::SeedTypeKeyIv ? 4 * InitCycles + 3 :
       SeedType == caliptra_prim_trivium_pkg::SeedTypeStatePartial ? 1 : 0);

  logic rst_ni = 0;
  logic en = 0, seed_en = 0, seed_ack = 0;
  logic seed_req, seed_done, err;
  logic [79:0] seed_key = '0, seed_iv = '0;
  logic [StateWidth-1:0] seed_full = '0;
  logic [PartialWidth-1:0] seed_partial = '0;
  logic [OutputWidth-1:0] key, observed_key;
  logic observed_done;
  logic [1:288] model;
  string fault_mode = "none";
  bit fault_armed = 0;
  int unsigned cycles = 0, key_checks = 0, resets = 0;
  int unsigned transfers = 0, completions = 0, stream_checks = 0, kat_checks = 0;

  caliptra_prim_trivium #(
    .BiviumVariant(BiviumVariant),
    .OutputWidth(OutputWidth),
    .SeedType(SeedType),
    .PartialSeedWidth(PartialWidth),
    .RndCnstTriviumLfsrSeed(ResetSeed)
  ) dut (
    .clk_i,
    .rst_ni,
    .en_i(en),
    .allow_lockup_i(1'b0),
    .seed_en_i(seed_en),
    .seed_done_o(seed_done),
    .seed_req_o(seed_req),
    .seed_ack_i(seed_ack),
    .seed_key_i(seed_key),
    .seed_iv_i(seed_iv),
    .seed_state_full_i(seed_full),
    .seed_state_partial_i(seed_partial),
    .key_o(key),
    .err_o(err)
  );

  // Faults alter only one channel before the normal monitor captures it.
  always_comb begin
    observed_key = key;
    observed_done = seed_done;
    if (fault_armed) begin
      if (fault_mode == "actual") observed_key[0] = ~key[0];
      if (fault_mode == "unknown") observed_key[0] = 1'bx;
      if (fault_mode == "missing") observed_done = 1'b0;
    end
  end

  task automatic serial_step(ref logic [1:288] s, output logic z);
    logic a, b, c;
    a = s[66] ^ s[93];
    b = s[162] ^ s[177];
    c = BiviumVariant ? 1'b0 : s[243] ^ s[288];
    z = a ^ b ^ c;
    a = a ^ (s[91] & s[92]) ^ s[171];
    b = b ^ (s[175] & s[176]) ^ (BiviumVariant ? s[69] : s[264]);
    c = c ^ (s[286] & s[287]) ^ s[69];
    s[2:93] = s[1:92];
    s[95:177] = s[94:176];
    if (!BiviumVariant) s[179:288] = s[178:287];
    s[1] = BiviumVariant ? b : c;
    s[94] = a;
    if (!BiviumVariant) s[178] = b;
  endtask

  task automatic key_iv_state(
    input logic [79:0] key_bits, iv_bits,
    output logic [1:288] s
  );
    s = '0;
    for (int i = 0; i < 80; i++) begin
      s[i+1] = key_bits[i];
      s[i+94] = iv_bits[i];
    end
    if (!BiviumVariant) begin
      s[286] = 1;
      s[287] = 1;
      s[288] = 1;
    end
  endtask

  task automatic advance_model;
    logic unused_bit;
    repeat (OutputWidth) serial_step(model, unused_bit);
  endtask

  task automatic check_key;
    logic [1:288] s;
    logic [OutputWidth-1:0] expected, actual;
    s = model;
    for (int i = 0; i < OutputWidth; i++) serial_step(s, expected[i]);
    if (fault_armed && fault_mode == "expected") expected[0] = ~expected[0];
    actual = observed_key;
    if (actual !== expected)
      $fatal(1, "case %0d keystream mismatch cycle=%0d actual=%h expected=%h",
             CaseId, cycles, actual, expected);
    key_checks++;
  endtask

  task automatic check_status(input bit request_expected, completion_expected);
    if (seed_req !== request_expected)
      $fatal(1, "case %0d request mismatch cycle=%0d actual=%b expected=%b",
             CaseId, cycles, seed_req, request_expected);
    if (observed_done !== completion_expected)
      $fatal(1, "case %0d completion mismatch cycle=%0d actual=%b expected=%b",
             CaseId, cycles, observed_done, completion_expected);
    if (err !== 1'b0) $fatal(1, "case %0d unexpected lockup/unknown error", CaseId);
  endtask

  // Check before the accepting edge, then check the new state after that edge.
  // Initialization progress and handshake expectations come from the scenario,
  // never from DUT counters, helper functions, or observed completion.
  task automatic tick(
    input bit start, ack, enable,
    input bit request_expected, completion_expected,
    input int part = -1,
    input bit initializing = 0,
    input bit stream_sample = 0
  );
    @(negedge clk_i);
    seed_en = start;
    seed_ack = ack;
    en = enable;
    fault_armed = CaseId == 0 &&
                  ((stream_sample && fault_mode != "none" && fault_mode != "missing") ||
                   (completion_expected && fault_mode == "missing"));
    if (fault_armed) $display("INJECT case=%0d channel=%s cycle=%0d",
                              CaseId, fault_mode, cycles);
    #1;
    check_status(request_expected, completion_expected);
    check_key();
    if (seed_req && seed_ack) transfers++;
    if (observed_done) completions++;
    if (stream_sample) stream_checks++;
    cycles++;
    @(posedge clk_i);
    if (enable || initializing) advance_model();
    if (part >= 0) begin
      case (SeedType)
        caliptra_prim_trivium_pkg::SeedTypeKeyIv:
          key_iv_state(seed_key, seed_iv, model);
        caliptra_prim_trivium_pkg::SeedTypeStateFull:
          for (int i = 0; i < StateWidth; i++) model[i+1] = seed_full[i];
        caliptra_prim_trivium_pkg::SeedTypeStatePartial:
          for (int i = 0; i < PartialWidth; i++)
            if (part * PartialWidth + i < StateWidth)
              model[part * PartialWidth + i + 1] = seed_partial[i];
        default: $fatal(1, "invalid test configuration");
      endcase
    end
    #1;
    check_key();
    if (err !== 1'b0) $fatal(1, "case %0d unexpected post-edge error", CaseId);
    fault_armed = 0;
  endtask

  task automatic reset_case;
    @(negedge clk_i);
    rst_ni = 0;
    seed_en = 0;
    seed_ack = 0;
    en = 0;
    fault_armed = 0;
    model = '0;
    for (int i = 0; i < StateWidth; i++) model[i+1] = ResetSeed[i];
    #1;
    check_status(0, 0);
    check_key();
    repeat (2) begin
      @(posedge clk_i);
      #1;
      check_status(0, 0);
      check_key();
    end
    @(negedge clk_i);
    rst_ni = 1;
    #1;
    check_status(0, 0);
    check_key();
    resets++;
  endtask

  task automatic set_fixture(input int fixture);
    case (fixture)
      0: begin
        // The zero key/IV is a valid Trivium KAT, but locks up Bivium B.
        seed_key = BiviumVariant ? 80'h00000000000000000001 : '0;
        seed_iv = '0;
      end
      1: begin
        seed_key = '1;
        seed_iv = 80'h0123456789abcdef0123;
      end
      default: begin
        seed_key = 80'h0123456789abcdef0123 ^ 80'(fixture);
        seed_iv = 80'hfedcba9876543210fedc;
      end
    endcase
    for (int i = 0; i < StateWidth; i++)
      seed_full[i] = ((13 * i + 7 * fixture) % 17) < 9;
  endtask

  task automatic select_part(input int part);
    // Bits above a fractional last part are deliberately nonzero don't-cares.
    seed_partial = '1;
    for (int i = 0; i < PartialWidth; i++)
      if (part * PartialWidth + i < StateWidth)
        seed_partial[i] = seed_full[part * PartialWidth + i];
  endtask

  task automatic reseed(input int ack_style, fixture);
    int unsigned transfers_before, completions_before;
    bit keep_ack, last_part, active_partial;
    transfers_before = transfers;
    completions_before = completions;
    keep_ack = ack_style == 0;
    active_partial = SeedType == caliptra_prim_trivium_pkg::SeedTypeStatePartial &&
                     ack_style == 1;
    set_fixture(fixture);
    // Held-high ACK must not load anything without a request.
    tick(0, keep_ack, 0, 0, 0);
    tick(0, keep_ack, 0, 0, 0);
    if (!keep_ack) begin
      tick(1, 0, 0, 1, 0);
      // Exercise both pulsed and level requests before a delayed acceptance.
      if (ack_style == 2) tick(1, 0, 0, 1, 0);
      repeat (ack_style == 1 ? 1 : 3) tick(0, 0, 0, 1, 0);
    end
    for (int part = 0; part < NumParts; part++) begin
      select_part(part);
      last_part = part == NumParts - 1;
      if (part != 0 && !keep_ack)
        repeat (ack_style) tick(0, 0, active_partial, 1, 0);
      tick(keep_ack && part == 0, 1, active_partial, 1,
           last_part && SeedType != caliptra_prim_trivium_pkg::SeedTypeKeyIv, part);
    end
    // Change all seed inputs with ACK still asserted to detect an unwanted reload.
    seed_key = ~seed_key;
    seed_iv = ~seed_iv;
    seed_full = ~seed_full;
    seed_partial = ~seed_partial;
    if (SeedType == caliptra_prim_trivium_pkg::SeedTypeKeyIv) begin
      for (int i = 0; i < InitCycles; i++)
        tick(0, keep_ack, ack_style == 1, 0, i == InitCycles - 1, -1, 1);
      if (!BiviumVariant && OutputWidth == 64 && fixture == 0) begin
        // eSTREAM Set 2, vector 0: first bytes FB E0 BF 26 58 59 05 1B.
        if (observed_key !== OutputWidth'(64'h1b05595826bfe0fb))
          $fatal(1, "case %0d zero-key KAT mismatch", CaseId);
        kat_checks++;
      end
    end
    for (int i = 0; i < 8; i++)
      tick(0, keep_ack || (i % 2 == 0), i % 3 != 1, 0, 0, -1, 0, 1);
    if (transfers != transfers_before + NumParts ||
        completions != completions_before + 1)
      $fatal(1, "case %0d incomplete/duplicate reseed", CaseId);
  endtask

  initial begin : run
    logic [1:288] kat_state;
    logic [127:0] kat;
    logic unused_bit;
    done_o = 0;
    if ($value$plusargs("trivium_fault=%s", fault_mode)) begin
      if (!(fault_mode == "none" || fault_mode == "actual" ||
            fault_mode == "expected" || fault_mode == "missing" || fault_mode == "unknown"))
        $fatal(1, "unknown trivium_fault=%s", fault_mode);
    end
    if (!BiviumVariant) begin
      key_iv_state('0, '0, kat_state);
      repeat (1152) serial_step(kat_state, unused_bit);
      for (int i = 0; i < 128; i++) serial_step(kat_state, kat[i]);
      if (kat !== 128'h7fc99f234e2e7a511b05595826bfe0fb)
        $fatal(1, "independent serial oracle failed eSTREAM KAT");
    end
    reset_case();
    // Three successive reseeds without reset: held-high, pulsed, delayed ACK.
    for (int style = 0; style < 3; style++) reseed(style, style);
    // Reset must cancel an unacknowledged, latched request.
    tick(1, 0, 0, 1, 0);
    tick(0, 0, 0, 1, 0);
    reset_case();
    if (NeedsAbort) begin
      set_fixture(3);
      select_part(0);
      tick(1, 1, 0, 1, 0, 0);
      if (SeedType == caliptra_prim_trivium_pkg::SeedTypeKeyIv)
        repeat (2) tick(0, 0, 0, 0, 0, -1, 1);
      reset_case();
    end
    reseed(2, 3);
    if (transfers != 4 * NumParts + int'(NeedsAbort) || completions != 4 ||
        stream_checks != 32 || resets != 2 + int'(NeedsAbort) || cycles != ExpectedCycles ||
        key_checks != 2 * cycles + 4 * resets ||
        kat_checks != int'(!BiviumVariant && OutputWidth == 64 &&
                          SeedType == caliptra_prim_trivium_pkg::SeedTypeKeyIv))
      $fatal(1, "case %0d missing work/count mismatch", CaseId);
    $display("CASE PASS id=%0d bivium=%0b width=%0d mode=%0d cycles=%0d key_checks=%0d transfers=%0d completions=%0d stream_checks=%0d resets=%0d kat_checks=%0d",
             CaseId, BiviumVariant, OutputWidth, SeedType, cycles, key_checks,
             transfers, completions, stream_checks, resets, kat_checks);
    done_o = 1;
  end
endmodule
