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
proc sba_wait {{expected_error 0}} {
    for {set retry 0} {$retry < 2000} {incr retry} {
        set status [riscv dmi_read 0x38]
        if {($status & 0x200000) == 0} {
            if {($status & 0x400000) != 0 ||
                (($status >> 12) & 7) != $expected_error} {
                error [format "Unexpected SBCS 0x%08x, expected sberror=%d" $status $expected_error]
            }
            return
        }
        after 1
    }
    error "SBA busy timeout"
}

proc sba_word_write {address value} {
    riscv dmi_write 0x38 0x40000
    riscv dmi_write 0x39 $address
    riscv dmi_write 0x3c $value
    sba_wait
}

proc sba_word_read {address} {
    riscv dmi_write 0x38 0x140000
    riscv dmi_write 0x39 $address
    sba_wait
    return [riscv dmi_read 0x3c]
}

proc sba_sized_write {address size low {high 0} {expected_error 0}} {
    riscv dmi_write 0x38 [expr {$size << 17}]
    riscv dmi_write 0x39 $address
    if {$size == 3} {riscv dmi_write 0x3d $high}
    riscv dmi_write 0x3c $low
    sba_wait $expected_error
}

proc sba_sized_read {address size} {
    riscv dmi_write 0x38 [expr {0x100000 | ($size << 17)}]
    riscv dmi_write 0x39 $address
    sba_wait
    set low [riscv dmi_read 0x3c]
    if {$size == 3} {return [list $low [riscv dmi_read 0x3d]]}
    return $low
}

if {[catch {
    init
    if {![[target current] was_examined]} {
        error "OpenOCD target examination failed"
    }
    set script_dir [file dirname [info script]]
    source [file join $script_dir common.tcl]
    if {([riscv dmi_read $dmstatus_addr] & 0xf00) != 0xc00} {
        error "Expected a running debug-unlocked hart"
    }
    riscv set_mem_access sysbus
    sba_wait
    set saved_control [expr {[riscv dmi_read 0x38] & 0x1f8000}]
    set saved_address [riscv dmi_read 0x39]
    # These adjacent full-width RW encoding words do not assert error flags.
    set addresses {0x30030010 0x30030014}
    set aliases {0x54 0x55}
    set saved [read_memory 0x30030010 32 2 phys]
    if {[llength $saved] != 2} {
        error "Missing SBA fixture snapshot"
    }
    # The firmware publishes its allocated data buffer, followed by a poll counter.
    set scratch [riscv dmi_read 0x53]
    if {($scratch & 7) != 0 || $scratch < 0x50000000 || $scratch > 0x5003fff0} {
        error [format "Invalid firmware SBA scratch address: 0x%08x" $scratch]
    }
    set saved_ram [read_memory $scratch 32 2 phys]
    if {[llength $saved_ram] != 2} {error "Missing SBA RAM snapshot"}
    set first_poll_count [read_memory [expr {$scratch + 8}] 32 1 phys]
    if {[llength $first_poll_count] != 1} {error "Missing LSU polling counter"}

    foreach pattern {0 0xffffffff 0x88888888 0xaaaaaaaa 0x55555555 0x80000001} {
        for {set lane 0} {$lane < 2} {incr lane} {
            set address [lindex $addresses $lane]
            set golden [expr {($pattern ^ ($lane * 0x01010101)) & 0xffffffff}]
            sba_word_write $address $golden
            if {[compare [sba_word_read $address] $golden] != 0 ||
                [compare [riscv dmi_read [lindex $aliases $lane]] $golden] != 0} {
                error [format "SBA lane/data mismatch at 0x%08x" $address]
            }
        }
    }

    set golden {0x13579bdf 0xfdb97531}
    riscv dmi_write 0x38 0x50000
    riscv dmi_write 0x39 0x30030010
    foreach value $golden {
        riscv dmi_write 0x3c $value
        sba_wait
    }
    if {[compare [riscv dmi_read 0x39] 0x30030018] != 0 ||
        [compare [read_memory 0x30030010 32 2 phys] $golden] != 0} {
        error "SBA write autoincrement/address independence failed"
    }

    # DATA0 reads start the next transfer; disable read-on-data before the last.
    riscv dmi_write 0x38 0x158000
    riscv dmi_write 0x39 0x30030010
    sba_wait
    set actual [list [riscv dmi_read 0x3c]]
    sba_wait
    riscv dmi_write 0x38 0x40000
    lappend actual [riscv dmi_read 0x3c]
    if {[compare $actual $golden] != 0 ||
        [compare [riscv dmi_read 0x39] 0x30030018] != 0} {
        error "SBA read-on-address/read-on-data/autoincrement failed"
    }

    set ram_words {0x89abcdef 0x01234567}
    sba_sized_write $scratch 3 [lindex $ram_words 0] [lindex $ram_words 1]
    if {[compare [sba_sized_read $scratch 3] $ram_words] != 0 ||
        [compare [read_memory $scratch 32 2 phys] $ram_words] != 0} {
        error "SBA 64-bit RAM transfer failed"
    }
    foreach size {0 1} {
        set bytes [expr {1 << $size}]
        set mask [expr {(1 << (8 * $bytes)) - 1}]
        for {set offset 0} {$offset < 8} {incr offset $bytes} {
            set word [expr {$offset / 4}]
            set shift [expr {8 * ($offset % 4)}]
            set expected [expr {([lindex $ram_words $word] >> $shift) & $mask}]
            if {[compare [sba_sized_read [expr {$scratch + $offset}] $size] $expected] != 0} {
                error "SBA RAM subword read-lane selection failed"
            }
            # el2_dma_ctrl rejects DCCM writes narrower than a word.
            sba_sized_write [expr {$scratch + $offset}] $size [expr {$expected ^ $mask}] 0 2
            riscv dmi_write 0x38 0x447000
            sba_wait
            if {[compare [sba_sized_read $scratch 3] $ram_words] != 0} {
                error "Rejected narrow SBA write changed DCCM contents"
            }
        }
    }

    # 0x20000000 is outside every config_defines.svh AHB responder range.
    foreach operation {read write} {
        riscv dmi_write 0x38 [expr {$operation eq "read" ? 0x140000 : 0x40000}]
        riscv dmi_write 0x39 0x20000000
        if {$operation eq "write"} {riscv dmi_write 0x3c 0xdeadbeef}
        sba_wait 2
        riscv dmi_write 0x38 0x447000
        sba_wait
        if {[compare [sba_word_read 0x30030010] [lindex $golden 0]] != 0} {
            error "SBA did not recover from the AHB error"
        }
    }

    # Rejected in the SBA controller; no misaligned peripheral transfer occurs.
    foreach {control address expected_error} {
        0x180000 0x30030010 4
        0x140000 0x50000001 3
    } {
        riscv dmi_write 0x38 $control
        riscv dmi_write 0x39 $address
        sba_wait $expected_error
        riscv dmi_write 0x38 0x447000
        sba_wait
    }

    set last_poll_count [read_memory [expr {$scratch + 8}] 32 1 phys]
    if {[llength $last_poll_count] != 1 ||
        [lindex $last_poll_count 0] <= [lindex $first_poll_count 0]} {
        error "Firmware LSU peripheral polling did not progress during SBA traffic"
    }
    for {set lane 0} {$lane < 2} {incr lane} {
        sba_word_write [lindex $addresses $lane] [lindex $saved $lane]
    }
    if {[compare [read_memory 0x30030010 32 2 phys] $saved] != 0} {
        error "SBA fixture restore failed"
    }
    for {set lane 0} {$lane < 2} {incr lane} {
        sba_word_write [expr {$scratch + 4 * $lane}] [lindex $saved_ram $lane]
    }
    if {[compare [read_memory $scratch 32 2 phys] $saved_ram] != 0} {
        error "SBA RAM restore failed"
    }
    riscv dmi_write 0x38 0x40000
    riscv dmi_write 0x39 $saved_address
    riscv dmi_write 0x38 $saved_control
    if {([riscv dmi_read $dmstatus_addr] & 0xf00) != 0xc00} {
        error "Hart stopped running during SBA checks"
    }
} reason]} {
    puts "JTAG SBA checks FAILED: $reason"
    shutdown error
    return -code error $reason
}

puts "JTAG SBA checks completed successfully."
shutdown
return
