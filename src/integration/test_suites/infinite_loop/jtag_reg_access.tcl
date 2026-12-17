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

# A shutdown request need not stop Tcl evaluation. Raise on every failed
# oracle/transport command, and emit the completion marker only outside catch.
if {[catch {
    init
    # Native OpenOCD can log examination failure yet return success from init.
    if {![[target current] was_examined]} {
        error "OpenOCD target examination failed"
    }
    set script_dir [file dirname [info script]]
    source [file join $script_dir common.tcl]

    # Full-width DMI RW fields (soc_ifc_top.sv DMI write enables/read mux).
    # Use a list: both OTP address words must be exercised independently.
    # Single-bit GO/DEBUG_INTENT and side-effecting service requests are omitted.
    set rw_regs {
        dmi_reg_cptra_dbg_manuf_service_reg
        dmi_reg_ss_caliptra_base_addr_l
        dmi_reg_ss_caliptra_base_addr_h
        dmi_reg_ss_mci_base_addr_l
        dmi_reg_ss_mci_base_addr_h
        dmi_reg_ss_recovery_ifc_base_addr_l
        dmi_reg_ss_recovery_ifc_base_addr_h
        dmi_reg_ss_otp_fc_base_addr_l
        dmi_reg_ss_otp_fc_base_addr_h
        dmi_reg_ss_strap_generic_0
        dmi_reg_ss_strap_generic_1
        dmi_reg_ss_strap_generic_2
        dmi_reg_ss_strap_generic_3
        dmi_reg_ss_dbg_unlock_level0
        dmi_reg_ss_dbg_unlock_level1
        dmi_reg_ss_strap_caliptra_dma_axi_user
        dmi_reg_ss_external_staging_area_base_addr_l
        dmi_reg_ss_external_staging_area_base_addr_h
    }

    set val [riscv dmi_read $dmstatus_addr]
    puts "dmstatus: $val"
    if {($val & 0x00000f00) != 0x00000c00} {
        error "Expected the debug-unlocked hart to be running"
    }
    riscv set_mem_access sysbus

    puts "Checking all 18 full-width DMI writable registers..."
    set i 0
    foreach reg $rw_regs {
        set addr [set $reg]
        set saved_rw($reg) [riscv dmi_read $addr]
        set tag [expr {0x01010101 * ($i + 1)}]
        foreach golden [list 0x5a5a5a5a 0xa5a5a5a5 $tag] {
            riscv dmi_write $addr $golden
            if {[compare [riscv dmi_read $addr] $golden] != 0} {
                error "DMI RW readback failed: $reg"
            }
        }
        incr i
    }

    # Check retention/address independence before restoring the fixture.
    set i 0
    foreach reg $rw_regs {
        set golden [expr {0x01010101 * ($i + 1)}]
        if {[compare [riscv dmi_read [set $reg]] $golden] != 0} {
            error "DMI RW retention failed: $reg"
        }
        incr i
    }
    foreach reg $rw_regs {
        riscv dmi_write [set $reg] $saved_rw($reg)
        if {[compare [riscv dmi_read [set $reg]] $saved_rw($reg)] != 0} {
            error "DMI RW restore failed: $reg"
        }
    }

    # All five backing fields are 32-bit RW from the uC/SBA side and RO on
    # DMI, not reserved-bit-masked fields (soc_ifc_external_reg.rdl).
    # SBA joins the LSU AHB path, so BOOT_STATUS's SoC write lock does not
    # apply. Mask only FW error interrupts while testing their data fields:
    # otherwise the SoC BFM deliberately warm-resets on a fatal error.
    # These are internal_fw_error_{fatal,non_fatal}_mask at offsets 638/63c.
    set ro_regs {
        {dmi_reg_boot_status mem_reg_boot_status 0}
        {dmi_reg_cptra_hw_errror_enc mem_reg_cptra_hw_errror_enc 0}
        {dmi_reg_cptra_fw_error_enc mem_reg_cptra_fw_error_enc 0}
        {dmi_reg_fw_fatal_error mem_reg_fw_fatal_error 0x30030638}
        {dmi_reg_fw_non_fatal_error mem_reg_fw_non_fatal_error 0x3003063c}
    }
    puts "Checking SBA-to-DMI readback and DMI read-only policy..."
    foreach entry $ro_regs {
        set reg [lindex $entry 0]
        set addr [set $reg]
        set mem_addr [set [lindex $entry 1]]
        set mask_addr [lindex $entry 2]
        set saved [read_memory $mem_addr 32 1 phys]
        if {[compare [riscv dmi_read $addr] $saved] != 0} {
            error "Initial SBA/DMI disagreement: $reg"
        }
        if {$mask_addr != 0} {
            set saved_mask [read_memory $mask_addr 32 1 phys]
            write_memory $mask_addr 32 0xffffffff phys
            if {[compare [read_memory $mask_addr 32 1 phys] 0xffffffff] != 0} {
                error "FW error interrupt mask write failed: $reg"
            }
        }
        foreach golden {0x5a5a5a5a 0xa5a5a5a5} {
            write_memory $mem_addr 32 $golden phys
            if {[compare [read_memory $mem_addr 32 1 phys] $golden] != 0} {
                error "SBA write/readback failed: $reg"
            }
            if {[compare [riscv dmi_read $addr] $golden] != 0} {
                error "SBA-to-DMI readback failed: $reg"
            }
            # A different DMI write must leave the nonzero backing value intact.
            riscv dmi_write $addr [expr {$golden ^ 0xffffffff}]
            if {[compare [riscv dmi_read $addr] $golden] != 0 ||
                [compare [read_memory $mem_addr 32 1 phys] $golden] != 0} {
                error "DMI write changed a read-only register: $reg"
            }
        }
        write_memory $mem_addr 32 $saved phys
        if {[compare [read_memory $mem_addr 32 1 phys] $saved] != 0 ||
            [compare [riscv dmi_read $addr] $saved] != 0} {
            error "RO backing register restore failed: $reg"
        }
        if {$mask_addr != 0} {
            write_memory $mask_addr 32 $saved_mask phys
            if {[compare [read_memory $mask_addr 32 1 phys] $saved_mask] != 0} {
                error "FW error interrupt mask restore failed: $reg"
            }
        }
    }
    set val [riscv dmi_read $dmstatus_addr]
    if {($val & 0x00000f00) != 0x00000c00} {
        error "Hart stopped running during register checks"
    }
} reason]} {
    puts "JTAG register access checks FAILED: $reason"
    shutdown error
    return -code error $reason
}

puts "JTAG register access checks completed successfully."
shutdown
return
