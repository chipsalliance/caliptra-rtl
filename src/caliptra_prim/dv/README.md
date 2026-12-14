# Trivium reseed regression

`caliptra_prim_trivium_tb` is a standalone, self-checking regression. From the
repository root, using Verilator with timing support:

```sh
export CALIPTRA_ROOT="$PWD"
verilator --binary --timing --assert -Wno-fatal -CFLAGS -O0 \
  -f src/caliptra_prim/config/caliptra_prim_trivium_tb.vf \
  --top-module caliptra_prim_trivium_tb --Mdir obj_dir/trivium -o sim
obj_dir/trivium/sim
```

For a four-state simulator, the same file list can be used, for example:

```sh
vcs -full64 -sverilog -timescale=1ns/1ps \
  -f src/caliptra_prim/config/caliptra_prim_trivium_tb.vf \
  -top caliptra_prim_trivium_tb -o simv_trivium
./simv_trivium -exitstatus
```

The `caliptra_prim_trivium_tb` entry in `config/compile.yml` also registers the
testbench and its direct RTL dependency.

## Contract and oracle

The eleven cases cover Trivium KeyIv widths 1, 64, and 160; Bivium B KeyIv widths 1,
64, and 177; Trivium Full at width 64; Bivium Full at width 160; Trivium Partial
at width 160; and Bivium Partial at widths 160 and 800 (the AES masking and KMAC
entropy configurations). Partial reseeding uses 32-bit transfers, including
Bivium's 17-bit final part. Widths cover serial,
64-bit, wider-than-64-bit, exact initialization divisions, and rounded-up divisions.
KeyIv initialization takes exactly `ceil(4 * StateWidth / OutputWidth)` clocks
after acceptance, including the final updating edge. `seed_done_o` must be high
only in the cycle leading into that edge; the fully initialized keystream is
checked after it.

Every case runs held-high, pulsed, and delayed ACK scenarios with repeated reseeds
without reset, then resets while a request is pending. KeyIv and Partial cases
also reset an accepted but unfinished reseed. Every case performs a final recovery
reseed. Checks cover request persistence and release, exact completion timing,
no duplicate completion, unsolicited ACKs, changed seed inputs after acceptance,
output pauses and advances, reset state, and absence of lockup/unknown errors.
Partial mode also runs updates concurrently with reseeding at a permitted width.
Bivium B's zero key/IV would produce an all-zero locked state: it is deliberately
excluded, not treated as a valid seed.

Expected bits come from an independent one-bit-at-a-time, one-based state oracle:

* De Canniere, [Trivium Specifications](https://www.ecrypt.eu.org/stream/p3ciphers/trivium/trivium_p3.pdf).
* Raddum, [Cryptanalytic Results on Trivium](https://www.ecrypt.eu.org/stream/papersdir/2006/039.ps),
  Bivium B's two-register construction.
* [eSTREAM Trivium vectors, Set 2, vector 0](https://github.com/cantora/avr-crypto-lib/blob/master/testvectors/trivium-80.80.test-vectors):
  the zero-key/IV stream begins `FB E0 BF 26 58 59 05 1B 51 7A 2E 4E 23 9F C9 7F`.

The oracle is anchored against those 128 KAT bits; the 64-bit Trivium case also
compares its first initialized output directly to the KAT. Key/IV bit zero maps
to specification state bits 1/94, respectively. Output bit zero is the first
serial output bit, so the first eight KAT bytes pack as `64'h1b05595826bfe0fb`.
The oracle does not call DUT update, seed, or keystream helpers, inspect internal
state/counters, or use DUT completion to decide how far to advance. Reset state is
test-owned parameter stimulus. Actual values are captured from `key_o`,
`seed_req_o`, `seed_done_o`, and `err_o`.

Acceptance requires all eleven cases, 125 accepted seed transfers, 44 completed
reseeds, 352 post-initialization stream observations, 16,982 keystream comparisons,
and successful process exit before the 100 us watchdog. Each case checks exact
transfer/completion/stream/reset/comparison counts and prints its counts.
Unknown values fail case-inequality comparisons on four-state simulators.

| Case | Variant/mode/width | Clock checks | Keystream checks | Transfers |
|---|---|---:|---:|---:|
| 0 | Trivium KeyIv 64 | 133 | 278 | 5 |
| 1 | Trivium KeyIv 1 | 4669 | 9350 | 5 |
| 2 | Trivium KeyIv 160 | 93 | 198 | 5 |
| 3 | Bivium KeyIv 64 | 109 | 230 | 5 |
| 4 | Bivium KeyIv 1 | 2893 | 5798 | 5 |
| 5 | Bivium KeyIv 177 | 77 | 166 | 5 |
| 6 | Trivium Full 64 | 58 | 124 | 4 |
| 7 | Bivium Full 160 | 58 | 124 | 4 |
| 8 | Trivium Partial 160 | 131 | 274 | 37 |
| 9 | Bivium Partial 160 | 104 | 220 | 25 |
| 10 | Bivium Partial 800 | 104 | 220 | 25 |

Each case also checks four completion pulses and 32 post-initialization stream
observations. Reset checks are additional to the clock checks in this table.

## Checker sensitivity

Run each negative control separately through the same executable and checker:

```sh
obj_dir/trivium/sim +trivium_fault=actual
obj_dir/trivium/sim +trivium_fault=expected
obj_dir/trivium/sim +trivium_fault=missing
./simv_trivium -exitstatus +trivium_fault=unknown
```

`actual` flips one output bit before capture; `expected` flips only its comparison
expectation with unchanged DUT inputs; `missing` suppresses a required completion;
`unknown` replaces a captured output bit with X. Only case 0 is faulted. Each run
must print its `INJECT` marker, then exit unsuccessfully with the corresponding
keystream/completion mismatch, not a crash or watchdog timeout. A passing negative
control is a validation failure. The unknown control requires a four-state
simulator, not Verilator's two-state execution. Keep baseline and negative-control
logs separate and check process status in addition to the final PASS line. VCS's
`-exitstatus` option is required so checker failures also return a nonzero status.

Reverting only KeyIv's `last_state_part` to zero is a further RTL negative control:
the held-high ACK case must fail the request-release check. The regression does
not validate consumer integration, entropy quality, or physical side-channel
resistance.
