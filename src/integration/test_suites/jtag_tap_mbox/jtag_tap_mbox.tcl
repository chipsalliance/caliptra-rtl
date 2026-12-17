# SPDX-License-Identifier: Apache-2.0
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
# http://www.apache.org/licenses/LICENSE-2.0
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

set script_dir [file dirname [info script]]
source [file join $script_dir common.tcl]

proc phase_wait {phase {base 0x1000}} {
    global mbox_sync_dmi_addr
    mbox_poll $mbox_sync_dmi_addr 0xffffffff [expr {$base + 4 * $phase}] "FW phase $phase"
}
proc phase_ack {phase {base 0x9000}} {
    global mbox_sync_dmi_addr
    riscv dmi_write $mbox_sync_dmi_addr [expr {$base + 4 * $phase}]
}
proc check_status {state status owner} {
    global mbox_status_dmi_addr
    # Ignore the read pointer, check both lock owners and both ECC flags.
    set actual [riscv dmi_read $mbox_status_dmi_addr]
    if {[llength $actual] != 1} {error "empty/non-scalar mailbox status"}
    mbox_expect [expr {$actual & 0x040003ff}] \
        [expr {($state << 6) | $status | $owner}] "state/status/owner/ECC"
}
proc check_header {cmd bytes} {
    global mbox_cmd_dmi_addr mbox_dlen_dmi_addr
    mbox_expect [riscv dmi_read $mbox_cmd_dmi_addr] $cmd "command"
    mbox_expect [riscv dmi_read $mbox_dlen_dmi_addr] $bytes "DLEN"
}
proc pattern {mode word} {
    if {$mode == 0} {return [expr {$word * 0x11111111}]}
    if {$mode == 1} {return [expr {(7 - $word) * 0x11111111}]}
    set values {0xffffffff 0x88888888 0 0x77777777 0xaaaaaaaa
                0x55555555 0x80000001 0x7ffffffe 0xfedcba98}
    return [expr {[lindex $values $word] ^ ($mode == 3 ? 0xffffffff : 0)}]
}
proc read_payload {bytes written mode} {
    global mbox_dout_dmi_addr
    set words [expr {($bytes + 3) / 4}]
    for {set i 0} {$i < $words + 2} {incr i} {
        set expected [expr {$i < $words && $i < $written ? [pattern $mode $i] : 0}]
        mbox_expect [riscv dmi_read $mbox_dout_dmi_addr] $expected "payload word $i"
    }
}
proc write_payload {words mode} {
    global mbox_din_dmi_addr
    for {set i 0} {$i < $words} {incr i} {
        riscv dmi_write $mbox_din_dmi_addr [pattern $mode $i]
    }
}
proc denied_csrs {} {
    global mbox_lock_dmi_addr mbox_cmd_dmi_addr mbox_dlen_dmi_addr
    global mbox_status_dmi_addr mbox_execute_dmi_addr
    mbox_expect [riscv dmi_read $mbox_lock_dmi_addr] 1 "lock unavailable/owned by FW"
    riscv dmi_write $mbox_cmd_dmi_addr 0xdeadbeef
    riscv dmi_write $mbox_dlen_dmi_addr 33
    riscv dmi_write $mbox_status_dmi_addr 3
    riscv dmi_write $mbox_execute_dmi_addr 1
    check_header 0x13579bdf 0
    check_status 3 0 0
    # EXECUTE is WO on DMI. FW checks its readback, not a bogus DMI value.
}
proc transfer {phase from_fw req_bytes rsp_bytes req_words rsp_words req_mode rsp_mode cmd rsp_cmd completion} {
    global mbox_lock_dmi_addr mbox_cmd_dmi_addr mbox_dlen_dmi_addr
    global mbox_status_dmi_addr mbox_execute_dmi_addr
    phase_wait $phase
    puts "Mailbox phase $phase: from_fw=$from_fw DLEN=$req_bytes/$rsp_bytes status=$completion"
    if {$from_fw} {
        check_status 5 0 0
        mbox_expect [riscv dmi_read $mbox_lock_dmi_addr] 1 "FW owns lock"
        # TAP may respond but cannot clear execute when FW owns the lock.
        riscv dmi_write $mbox_execute_dmi_addr 0
        check_status 5 0 0
        check_header $cmd $req_bytes
        read_payload $req_bytes $req_words $req_mode
        riscv dmi_write $mbox_cmd_dmi_addr $rsp_cmd
        riscv dmi_write $mbox_dlen_dmi_addr $rsp_bytes
        write_payload $rsp_words $rsp_mode
        riscv dmi_write $mbox_status_dmi_addr $completion
        mbox_poll $mbox_status_dmi_addr 0x040003ff \
            [expr {(6 << 6) | $completion}] "FW response handoff"
        phase_ack $phase
    } else {
        check_status 0 0 0
        mbox_poll $mbox_lock_dmi_addr 1 0 "acquire TAP lock"
        check_status 1 0 0x04000000
        mbox_expect [riscv dmi_read $mbox_lock_dmi_addr] 1 "TAP lock retained"
        riscv dmi_write $mbox_cmd_dmi_addr $cmd
        check_status 3 0 0x04000000
        riscv dmi_write $mbox_dlen_dmi_addr $req_bytes
        check_status 2 0 0x04000000
        write_payload $req_words $req_mode
        riscv dmi_write $mbox_execute_dmi_addr 1
        mbox_poll $mbox_status_dmi_addr 0x040003ff 0x04000180 "UC request handoff"
        check_header $cmd $req_bytes
        phase_ack $phase
        phase_wait $phase 0x2000
        check_status 5 $completion 0x04000000
        check_header $rsp_cmd $rsp_bytes
        read_payload $rsp_bytes $rsp_words $rsp_mode
        riscv dmi_write $mbox_execute_dmi_addr 0
        mbox_poll $mbox_status_dmi_addr 0x040003ff 0 "TAP release to IDLE"
        phase_ack $phase 0xa000
    }
}

# Errors propagate out of the sourced script with their original context.
# "shutdown error" alone is not a Tcl control-flow barrier.
init
set dmstatus [riscv dmi_read $dmstatus_addr]
if {[llength $dmstatus] != 1 || ($dmstatus & 0xc00) != 0xc00} {
    error "Expected running hart, dmstatus='$dmstatus'"
}
phase_wait 0
mbox_expect [riscv dmi_read $mbox_service_rsp_dmi_addr] 0 "initial availability"
denied_csrs
phase_ack 0
phase_wait 1
mbox_expect [riscv dmi_read $mbox_service_rsp_dmi_addr] 0x200 "service response bit 9"
riscv dmi_write $mbox_service_rsp_dmi_addr 0xffffffff
mbox_expect [riscv dmi_read $mbox_service_rsp_dmi_addr] 0x200 "service response is RO"
riscv dmi_write $mbox_service_rsp_dmi_addr 0
mbox_expect [riscv dmi_read $mbox_service_rsp_dmi_addr] 0x200 "cannot clear availability via DMI"
denied_csrs
phase_ack 1

transfer 2 1 32 32 8 8 0 1 0xaface0ff 0x4e110df7 1
puts "JTAG Mailbox flow 0 completed successfully."
transfer 3 0 32 32 8 8 0 1 0xaface0ff 0x4e110df7 1
puts "JTAG Mailbox flow 1 completed successfully."
transfer 4 0 32 32 8 8 1 0 0x4e110df7 0xaface0ff 1
puts "JTAG Mailbox flow 2 completed successfully."

phase_wait 5
check_status 5 0 0
check_header 0xabc00005 0
mbox_expect [riscv dmi_read $mbox_lock_dmi_addr] 1 "abort phase FW lock"
phase_ack 5

set requests  {0 1 2 3 4 5 31 32 33 5 3}
set responses {5 0 3 2 33 1 32 4 31 0 0}
for {set row 0} {$row < 11} {incr row} {
    set req [lindex $requests $row]
    set rsp [lindex $responses $row]
    set req_words [expr {($req + 3) / 4 - ($row == 8)}]
    set rsp_words [expr {($rsp + 3) / 4 - ($row == 8)}]
    set completion [expr {$row < 9 ? 1 : ($row == 9 ? 2 : 3)}]
    for {set direction 0} {$direction < 2} {incr direction} {
        set phase [expr {6 + 2 * $row + $direction}]
        transfer $phase [expr {$direction == 0}] $req $rsp $req_words $rsp_words \
            2 3 [expr {0xc0010000 + $phase}] [expr {0xface0000 + $phase}] $completion
    }
}

# FW publishes this only after checking the final response, IDLE, reacquire,
# force-unlock, and execute clear. Availability=0 is stable until finish.
mbox_poll $mbox_sync_dmi_addr 0xffffffff 0x7ffc "FW final checks"
check_status 0 0 0
mbox_expect [riscv dmi_read $mbox_service_rsp_dmi_addr] 0 "final availability"
mbox_expect [riscv dmi_read $mbox_lock_dmi_addr] 1 "unavailable lock must not acquire"
check_status 0 0 0
riscv dmi_write $mbox_sync_dmi_addr 0
puts "JTAG TAP mailbox enhanced checks completed successfully."

if {[info exists env(CALIPTRA_JTAG_HOST_COMPLETION)] && $env(CALIPTRA_JTAG_HOST_COMPLETION) eq "1"} {
    puts "Mailbox checks complete; host supervisor will finish the test."
} else {
    puts "Flagging test successful completion in TB..."
    write_memory $STDOUT 32 0xff phys
}
shutdown
return
