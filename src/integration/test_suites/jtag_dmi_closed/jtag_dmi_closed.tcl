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
proc tap_scan {bits value} {
    set response [drscan riscv.tap $bits [format 0x%x $value]]
    if {![regexp {^[0-9a-fA-F]+$} $response]} {
        error "Invalid TAP scan response: $response"
    }
    return [expr 0x$response]
}

proc closed_dmi {address operation {value 0}} {
    tap_scan 41 [expr {($address << 34) | (($value & 0xffffffff) << 2) | $operation}]
    runtest 8
    set response [tap_scan 41 0]
    if {($response & 3) != 0 || (($response >> 2) & 0xffffffff) != 0} {
        error [format "Closed DMI aperture returned data/status for address 0x%02x" $address]
    }
}

proc checker_counter {} {
    set handle [open [file join $::env(SIM_DIR) console.log] r]
    if {[file size [file join $::env(SIM_DIR) console.log]] > 65536} {
        seek $handle -65536 end
    }
    set text [read $handle]
    close $handle
    if {[string first "DMI closed checker FAILED" $text] >= 0} {
        error "Firmware detected an unauthorized DMI side effect"
    }
    set latest -1
    foreach line [lrange [split $text "\n"] 0 end-1] {
        if {[regexp {JTAG closed-aperture check ([0-9]+)} $line unused counter]} {
            set latest $counter
        }
    }
    return $latest
}

proc wait_checker {previous} {
    set deadline [expr {[clock milliseconds] + 60000}]
    while {[clock milliseconds] < $deadline} {
        if {[checker_counter] > $previous} {return}
        after 1
    }
    error "Closed-DMI firmware checker stopped progressing"
}

if {[catch {
    transport select jtag
    jtag newtap riscv tap -irlen 5
    init
    irscan riscv.tap 0x01
    set idcode [tap_scan 32 0]
    if {$idcode != 0x6a5c39d1} {
        error [format "IDCODE mismatch: actual=0x%08x expected=0x6a5c39d1" $idcode]
    }
    puts [format "JTAG IDCODE verified: 0x%08x" $idcode]
    irscan riscv.tap 0x10
    # This proves a functioning transport without requiring core examination.
    if {[tap_scan 32 0] != 0x71} {
        error "Unexpected DTMCS version/address width/status"
    }
    wait_checker -1
    irscan riscv.tap 0x11
    foreach address {0x10 0x11 0x38 0x39 0x3c 0x4f
                    0x50 0x51 0x52 0x53 0x54 0x55 0x56 0x57 0x58 0x59 0x5a 0x5b
                    0x60 0x61 0x62 0x63 0x64 0x65 0x66 0x67 0x68 0x69
                    0x6a 0x6b 0x6c 0x6d 0x6e 0x6f 0x70 0x71 0x72 0x73
                    0x74 0x75 0x76 0x77 0x78 0x79} {
        closed_dmi $address 1
        foreach pattern {0 0xffffffff 0x80000001} {
            closed_dmi $address 2 $pattern
        }
    }
    # Require another complete FW sweep after the last probe, not an old banner.
    wait_checker [checker_counter]
} reason]} {
    puts "JTAG closed DMI checks FAILED: $reason"
    shutdown error
    return -code error $reason
}

puts "JTAG closed DMI checks completed successfully."
shutdown
return
