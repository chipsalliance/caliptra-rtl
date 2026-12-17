# SPDX-License-Identifier: Apache-2.0
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
# http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
#
proc policy_expect {address golden} {
    set actual [riscv dmi_read $address]
    if {[compare $actual $golden] != 0} {
        error [format "DMI policy mismatch at 0x%02x: expected 0x%08x, got %s" $address $golden $actual]
    }
}

proc policy_phase {phase} {
    riscv dmi_write 0x60 [expr {0x4a540000 | $phase}]
    set expected [expr {0x534f0000 | $phase}]
    set deadline [expr {[clock milliseconds] + 60000}]
    while {[clock milliseconds] < $deadline} {
        if {[riscv dmi_read 0x53] == $expected} {return}
        after 1
    }
    error "DMI policy firmware phase $phase timed out"
}

proc policy_request {expected} {
    riscv dmi_write 0x70 0xffffffff
    policy_expect 0x70 $expected
    riscv dmi_write 0x70 0
    policy_expect 0x70 0
}

if {[catch {
    init
    if {![[target current] was_examined]} {
        error "OpenOCD target examination failed"
    }
    # Initialize while unlocked, then use uncore DMI without core polling.
    poll off
    set script_dir [file dirname [info script]]
    source [file join $script_dir ../infinite_loop/common.tcl]
    riscv set_mem_access sysbus
    if {([riscv dmi_read $dmstatus_addr] & 0xf00) != 0xc00} {
        error "Expected an initially running debug-unlocked hart"
    }
    if {([riscv dmi_read 0x10] & 1) != 1} {error "Debug module is not active"}
    policy_expect 0x4f 0
    policy_expect 0x53 0x534f0000

    foreach {address memory} {
        0x56 0x30030520 0x57 0x30030524
        0x58 0x30030000 0x5a 0x30030004
    } {
        set saved [read_memory $memory 32 1 phys]
        policy_expect $address $saved
        riscv dmi_write $address [expr {[lindex $saved 0] ^ 0xffffffff}]
        policy_expect $address $saved
        if {[compare [read_memory $memory 32 1 phys] $saved] != 0} {
            error "DMI changed a read-only backing register"
        }
    }

    foreach {address memory} {0x61 0x300300b8 0x63 0x30030530} {
        set original [riscv dmi_read $address]
        foreach pattern {0 1 0xfffffffe 0xffffffff} {
            riscv dmi_write $address $pattern
            policy_expect $address [expr {$pattern & 1}]
            if {[compare [read_memory $memory 32 1 phys] [expr {$pattern & 1}]] != 0} {
                error "Single-bit DMI/SBA disagreement"
            }
        }
        riscv dmi_write $address $original
        policy_expect $address $original
    }

    policy_request 2
    foreach {phase response} {1 0x100 2 0x80 3 0x40} {
        policy_phase $phase
        policy_expect 0x71 $response
        riscv dmi_write 0x71 [expr {$response ^ 0x3ff}]
        policy_expect 0x71 $response
    }
    set restricted {0x64 0x65 0x66 0x67 0x68 0x69 0x6a 0x6b
                    0x6c 0x6d 0x6e 0x6f 0x72 0x73 0x74 0x78 0x79}
    set index 0
    foreach address $restricted {
        set saved_rw($address) [riscv dmi_read $address]
        set seeded($address) [expr {$address == 0x72 ? 1 : (0x12340000 | $index)}]
        riscv dmi_write $address $seeded($address)
        policy_expect $address $seeded($address)
        incr index
    }
    foreach address {0x5c 0x5d 0x5e 0x5f 0x7a 0x7b 0x7c 0x7d 0x7e 0x7f} {
        policy_expect $address 0
        riscv dmi_write $address 0xffffffff
        policy_expect $address 0
    }
    foreach address $restricted {policy_expect $address $seeded($address)}
    policy_expect 0x60 0x4a540003
    riscv dmi_write 0x63 1
    policy_phase 4
    riscv dmi_write 0x10 0
    policy_expect 0x71 0x40
    policy_request 2
    foreach address $restricted {
        policy_expect $address 0
        riscv dmi_write $address [expr {$seeded($address) ^ 0xffffffff}]
        policy_expect $address 0
    }
    # Locked-accessible control/scratch aliases must still function.
    policy_expect 0x61 1
    riscv dmi_write 0x61 1
    policy_expect 0x61 1
    policy_phase 5
    if {([riscv dmi_read 0x10] & 1) != 1 ||
        ([riscv dmi_read $dmstatus_addr] & 0xf00) != 0xc00} {
        error "Locked core DMI write changed the debug module or hart state"
    }
    foreach address $restricted {
        policy_expect $address $seeded($address)
        riscv dmi_write $address $saved_rw($address)
        policy_expect $address $saved_rw($address)
    }

    riscv dmi_write 0x63 0
    policy_phase 6
    policy_expect 0x63 0
    policy_request 7
    set index 0
    foreach address $restricted {
        set golden [expr {0xa5a50000 | $index}]
        riscv dmi_write $address $golden
        policy_expect $address $golden
        incr index
    }
    foreach address $restricted {
        riscv dmi_write $address $saved_rw($address)
        policy_expect $address $saved_rw($address)
    }
    policy_phase 7
} reason]} {
    puts "JTAG DMI policy checks FAILED: $reason"
    shutdown error
    return -code error $reason
}

puts "JTAG DMI policy checks completed successfully."
shutdown
return
