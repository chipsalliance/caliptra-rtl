![OCP Logo](./images/OCP_logo.png)

<p style="text-align: center;">Caliptra Integration Specification</p>

<p style="text-align: center;">Version 2.2.0</p>

<div style="page-break-after: always"></div>

# Scope

This document describes the Caliptra hardware implementation requirements, details, and release notes. This document is intended for a high-level overview of the IP used in Caliptra.

This document is not intended for any micro-architectural design specifications. Detailed information on each of the IP components are shared in individual documents, where applicable.

# Overview

This document contains high level information on the Caliptra hardware design. The details include open-source IP information, configuration settings for open-source IP (if applicable), and IP written specifically for Caliptra.

For more information, see[ Caliptra: A Datacenter System on a Chip (SoC) Root of Trust (RoT)](https://chipsalliance.github.io/Caliptra/doc/Caliptra.html).

## References and related specifications

The blocks described in this document are either obtained from open-source GitHub repositories, developed from scratch, or modification of open-source implementations. Links to relevant documentation and GitHub sources are shared in the following table.

*Table 1: Related specifications*

| IP/Block | GitHub URL | Documentation | Link |
| :--------- | :--------- | :--------- |:--------- |
| Cores-VeeR | [GitHub - chipsalliance/Cores-VeeR-EL2](https://github.com/chipsalliance/Cores-VeeR-EL2) | VeeR EL2 Programmer’s Reference Manual | [chipsalliance/Cores-VeeR-EL2 · GitHubPDF](http://cores-swerv-el2/RISC-V_SweRV_EL2_PRM.pdf%20at%20master%20%C2%B7) |
| AHB Lite Bus | [aignacio/ahb_lite_bus: AHB Bus lite v3.0 (github.com)](https://github.com/aignacio/ahb_lite_bus) | AHB Lite Protocol<br> [Figure: SoC interface block diagram](#soc-interface-definition) | [ahb_lite_bus/docs at master · aignacio/ahb_lite_bus (github.com)](https://github.com/aignacio/ahb_lite_bus/tree/master/docs)<br> [ahb_lite_bus/diagram_ahb_bus.png at master · aignacio/ahb_lite_bus (github.com)](https://github.com/aignacio/ahb_lite_bus/blob/master/diagram_ahb_bus.png) |
| SHA 256 | [secworks/sha256: Hardware implementation of the SHA-256 cryptographic hash function (github.com)](https://github.com/secworks/sha256) | | |
| SHA 512 | | | |

# Caliptra Core

For information on the Caliptra Core, see the [High level architecture](https://chipsalliance.github.io/Caliptra/doc/Caliptra.html#high-level-architecture) section of [Caliptra: A Datacenter System on a Chip (SoC) Root of Trust (RoT)](https://chipsalliance.github.io/Caliptra/doc/Caliptra.html).

# SoC interface definition

The following figure shows the SoC interface definition.

*Figure: SoC Interface Block Diagram*

![](./images/Caliptra_soc_interface_block.png)

## Integration parameters

The following table describes integration parameters.

*Table 2: Integration parameters*

| **Parameter name** | **Width** | **Defines file** | **Description** |
| :--------- | :--------- | :--------- | :--------- |
| CPTRA_SET_MBOX_AXI_USER_INTEG | 5               | soc_ifc_pkg.sv | Each bit hardcodes the valid AXI_USER for mailbox at integration time. |
| CPTRA_MBOX_VALID_AXI_USER     | \[4:0\]\[31:0\] | soc_ifc_pkg.sv | Each parameter corresponds to a hardcoded valid AXI_USER value for mailbox, set at integration time. Must set corresponding bit in the CPTRA_SET_MBOX_AXI_USER_INTEG parameter for this valid axi user override to be used. CANNOT use value 0xFFFFFFFF. This is reserved for Caliptra-internal usage. |
| CPTRA_DEF_MBOX_VALID_AXI_USER | 32              | soc_ifc_pkg.sv | Sets the default valid AXI_USER for mailbox accesses. This AXI_USER is valid at all times. CANNOT use value 0xFFFFFFFF. This is reserved for Caliptra-internal usage. |
| CPTRA_SET_FUSE_AXI_USER_INTEG | 1               | soc_ifc_pkg.sv | Sets the valid AXI_USER for fuse accesses at integration time. |
| CPTRA_FUSE_VALID_AXI_USER     | 32              | soc_ifc_pkg.sv | Overrides the programmable valid AXI_USER for fuse accesses when CPTRA_SET_FUSE_AXI_USER_INTEG is set to 1. CANNOT use value 0xFFFFFFFF. This is reserved for Caliptra-internal usage. |

*Table 3: Integration Defines*

| **Defines** | **Defines file** | **Description** |
| :--------- | :--------- | :--------- |
| CALIPTRA_FUSE_GRANULARITY_32| config_defines.svh   | Defining this means fuse row granularity is 32-bits. If not defined it means fuse row granularity is 64 bits. If defined, the ``CPTRA_HW_CONFIG.CALIPTRA_FUSE_GRANULARITY_32`` SOC_IFC register bit is set to 1 for 32-bit granularity. Otherwise, it is set to 0 for 64-bit granularity. This is used by Caliptra ROM for UDS and Field Entropy provisioning.|
| CALIPTRA_INTERNAL_TRNG      | config_defines.svh   | Defining this enables the internal TRNG source. This is recommended to be set to 1 in Core (Passive) mode and must be set to 1 in Subsystem mode. |
| CALIPTRA_MODE_SUBSYSTEM     | config_defines.svh   | Defining this enables Caliptra to operate in Subsystem mode. This includes features such as the debug unlock flow, AXI DMA (for recovery flow), Subsystem-level straps, among other capabilities. See [Caliptra Subsystem Architectural Flows](https://github.com/chipsalliance/Caliptra/blob/main/doc/Caliptra.md#caliptra-subsystem-architectural-flows) for more details |
| USER_ICG                    | config_defines.svh   | If added by an integrator, provides the name of the custom clock gating module that is used in [clk_gate.sv](../src/libs/rtl/clk_gate.sv). USER_ICG replaces the clock gating module, CALIPTRA_ICG, defined in [caliptra_icg.sv](../src/libs/rtl/caliptra_icg.sv). This substitution is only performed if integrators also define TECH_SPECIFIC_ICG. |
| TECH_SPECIFIC_ICG           | config_defines.svh   | Defining this causes the custom, integrator-defined clock gate module (indicated by the USER_ICG macro) to be used in place of the native Caliptra clock gate module. |
| USER_EC_RV_ICG              | config_defines.svh   | If added by an integrator, provides the name of the custom clock gating module that is used in the RISC-V core. USER_EC_RV_ICG replaces the clock gating module, TEC_RV_ICG, defined in [beh_lib.sv](../src/riscv_core/veer_el2/rtl/lib/beh_lib.sv). This substitution is only performed if integrators also define TECH_SPECIFIC_EC_RV_ICG. |
| TECH_SPECIFIC_EC_RV_ICG     | config_defines.svh   | Defining this causes the custom, integrator-defined clock gate module (indicated by the USER_EC_RV_ICG macro) to be used in place of the native RISC-V core clock gate module. |
| CALIPTRA_AXI_DMA_ADDR_WIDTH | config_defines.svh   | Defines the address width for the Caliptra AXI Manager interface, driven by Caliptra's DMA assist block. The address width value assigned to this macro should match the address width that is expected at the integrator's SoC AXI interconnect. |
| CALIPTRA_PRIM_ROOT          | environment variable | The integrator needs to set this environment variable to the path to technology-specific Caliptra and Adams Bridge primitive wrappers for synthesis. Defaults to $CALIPTRA_ROOT/src/caliptra_prim_generic for the generic Caliptra implementation. |
| CALIPTRA_PRIM_MODULE_PREFIX | environment variable | The integrator needs to set this environment variable to specify the module name prefix for technology-specific Caliptra modules for synthesis. Defaults to 'caliptra_prim_generic'. Adams Bridge's own primitives automatically resolve to this same prefix when compiled as part of Caliptra, so no separate Adams Bridge module name prefix is needed. |

## Interface

The following tables describe the interface signals.

*Table 4: Clocks and resets*

| Signal name | Width | Driver | Synchronous (as viewed from Caliptra’s boundary) | Description|
| :--------- | :--------- | :--------- | :--------- | :--------- |
| cptra_pwrgood | 1 | Input | Synchronous to clk | Active high power good indicator.<br> Deassertion synchronously hard resets Caliptra. Clock must run while asserted. |
| cptra_rst_b | 1 | Input | Synchronous to clk | Active low synchronous reset. Clock must run while asserted. |
| clk | 1 | Input | | Convergence and validation done at 400MHz. All other frequencies are up to the user. |

*Table 5: AXI Subordinate Interface*

| Signal name | Width | Driver | Synchronous (as viewed from Caliptra’s boundary) | Description |
| :--------- | :--------- | :--------- | :--------- | :--------- |
| araddr  | AW   | Input  | Synchronous to clk | AR channel address |
| arburst | 2    | Input  | Synchronous to clk | AR channel burst encoding |
| arsize  | 3    | Input  | Synchronous to clk | AR channel size encoding |
| arlen   | 8    | Input  | Synchronous to clk | AR channel length, beats in the burst |
| aruser  | UW   | Input  | Synchronous to clk | AR channel user signal. Identifies the requester for mailbox and fuse access. See AXI_USER details for more information. |
| arid    | IW   | Input  | Synchronous to clk | AR channel id signal |
| arlock  | 1    | Input  | Synchronous to clk | AR channel lock signal |
| arvalid | 1    | Input  | Synchronous to clk | AR channel valid handshake signal |
| arready | 1    | Output | Synchronous to clk | AR channel ready handshake signal |
| rdata   | DW   | Output | Synchronous to clk | R channel read response data |
| rresp   | 2    | Output | Synchronous to clk | R channel read response encoding |
| rid     | IW   | Output | Synchronous to clk | R channel read response id signal |
| ruser   | UW   | Output | Synchronous to clk | R channel read response user signal |
| rlast   | 1    | Output | Synchronous to clk | R channel read response last beat signal |
| rvalid  | 1    | Output | Synchronous to clk | R channel valid handshake signal |
| rready  | 1    | Input  | Synchronous to clk | R channel ready handshake signal |
| awaddr  | AW   | Input  | Synchronous to clk | AW channel address |
| awburst | 2    | Input  | Synchronous to clk | AW channel burst encoding |
| awsize  | 3    | Input  | Synchronous to clk | AW channel size encoding |
| awlen   | 8    | Input  | Synchronous to clk | AW channel length, beats in the burst |
| awuser  | UW   | Input  | Synchronous to clk | AW channel user signal. Identifies the requester for mailbox and fuse access. See AXI_USER details for more information. |
| awid    | IW   | Input  | Synchronous to clk | AW channel id signal |
| awlock  | 1    | Input  | Synchronous to clk | AW channel lock signal |
| awvalid | 1    | Input  | Synchronous to clk | AW channel valid handshake signal |
| awready | 1    | Output | Synchronous to clk | AW channel ready handshake signal |
| wdata   | DW   | Input  | Synchronous to clk | W channel write data |
| wuser   | UW   | Input  | Synchronous to clk | W channel write user |
| wstrb   | DW/8 | Input  | Synchronous to clk | W channel write strobe. Byte enable. |
| wlast   | 1    | Input  | Synchronous to clk | W channel write last beat signal |
| wvalid  | 1    | Input  | Synchronous to clk | W channel valid handshake signal |
| wready  | 1    | Output | Synchronous to clk | W channel ready handshake signal |
| bresp   | 2    | Output | Synchronous to clk | B channel write response encoding |
| bid     | IW   | Output | Synchronous to clk | B channel write response id signal |
| buser   | UW   | Output | Synchronous to clk | B channel write response user signal |
| bvalid  | 1    | Output | Synchronous to clk | B channel valid handshake signal |
| bready  | 1    | Input  | Synchronous to clk | B channel ready handshake signal |

*Table 6: Mailbox notifications*

| Signal name | Width | Driver | Synchronous (as viewed from Caliptra’s boundary) | Description |
| :--------- | :--------- | :--------- | :--------- | :--------- |
| ready_for_fuses | 1 | Output | Synchronous to clk | Indicates that Caliptra is ready for fuse programming. |
| ready_for_mb_processing | 1 | Output | Synchronous to clk | Indicates that Caliptra is ready for processing mailbox commands. |
| ready_for_runtime | 1 | Output | Synchronous to clk | Indicates that Caliptra firmware is ready for RT flow. |
| mailbox_data_avail | 1 | Output | Synchronous to clk | Indicates that the mailbox has a response for SoC to read. Signal is set when the mailbox transitions to the EXECUTE_SOC state, which is also reported in the `mbox_status` register. |
| mailbox_flow_done | 1 | Output | Synchronous to clk | Deprecated output signal. Reflects the value from the CPTRA_FLOW_STATUS register field `mailbox_flow_done`, which is not used by firmware. For an indicator that Caliptra has completed its processing of the mailbox flow, an SoC may use the `mailbox_data_avail` signal. |

*Table 7: Caliptra SRAM interface*

| Signal name | Width | Driver | Synchronous (as viewed from Caliptra’s boundary) | Description |
| :--------- | :--------- | :--------- | :--------- | :--------- |
| mbox_sram_cs | 1 | Output | Synchronous to clk | Chip select for mbox SRAM  |
| mbox_sram_we | 1 | Output | Synchronous to clk | Write enable for mbox SRAM |
| mbox_sram_addr | MBOX_ADDR_W | Output | Synchronous to clk | Addr lines for mbox SRAM |
| mbox_sram_wdata | MBOX_DATA_W | Output | Synchronous to clk | Write data for mbox SRAM |
| mbox_sram_rdata | MBOX_DATA_W | Input | Synchronous to clk | Read data for mbox SRAM |
| imem_cs | 1 | Output | Synchronous to clk | Chip select for imem SROM |
| imem_addr | IMEM_ADDR_WIDTH | Output | Synchronous to clk | Addr lines for imem SROM |
| imem_rdata | IMEM_DATA_WIDTH | Input | Synchronous to clk | Read data for imem SROM |
| iccm_clken | ICCM_NUM_BANKS | Input | Synchronous to clk | Per-bank clock enable |
| iccm_wren_bank | ICCM_NUM_BANKS | Input | Synchronous to clk | Per-bank write enable |
| iccm_addr_bank | ICCM_NUM_BANKS x (ICCM_BITS-4) | Input | Synchronous to clk | Per-bank address |
| iccm_bank_wr_data | ICCM_NUM_BANKS x 32 | Input | Synchronous to clk | Per-bank input data |
| iccm_bank_wr_ecc  | ICCM_NUM_BANKS x 7  | Input | Synchronous to clk | Per-bank input ecc  |
| iccm_bank_dout | ICCM_NUM_BANKS x 32 | Output | Synchronous to clk | Per-bank output data |
| iccm_bank_ecc  | ICCM_NUM_BANKS x 7  | Output | Synchronous to clk | Per-bank output ecc  |
| dccm_clken | DCCM_NUM_BANKS | Input | Synchronous to clk | Per-bank clock enable |
| dccm_wren_bank | DCCM_NUM_BANKS | Input | Synchronous to clk | Per-bank write enable |
| dccm_addr_bank | DCCM_NUM_BANKS x (DCCM_BITS-4) | Input | Synchronous to clk | Per-bank address |
| dccm_wr_data_bank | DCCM_NUM_BANKS x DCCM_DATA_WIDTH | Input | Synchronous to clk | Per-bank input data |
| dccm_wr_ecc_bank | DCCM_NUM_BANKS x DCCM_ECC_WIDTH | Input | Synchronous to clk | Per-bank input ecc |
| dccm_bank_dout | DCCM_NUM_BANKS x DCCM_DATA_WIDTH | Output | Synchronous to clk | Per-bank output data |
| dccm_bank_ecc  | DCCM_NUM_BANKS x DCCM_ECC_WIDTH | Output | Synchronous to clk | Per-bank output ecc |

*Table 8: Adams-Bridge SRAM Interface*

Adams-Bridge SRAM interface is used to connect the necessary SRAM instances for Adams-Bridge.
There are 8 SRAMs, 2 of which have 2 banks. Each SRAM has a parameterized data width and depth used to calculate the addr width.

All memories are modeled as 1 read 1 write port RAMs with a flopped read data.
See abr_1r1w_ram.sv and abr_1r1w_be_ram.sv for examples.
Strobe width describes the number of bits enabled by each strobe. All strobed memories are byte enabled in the design.
See [ABR Memory requirement](https://github.com/chipsalliance/adams-bridge/blob/main/docs/AdamsBridgeHardwareSpecification.md#memory-requirement) for more details.

The full set of wires is encapsulated in the abr_mem_if construct abr_memory_export at the Caliptra boundary.

The table below details the interface required for each SRAM. Driver direction is from the perspective of Caliptra.

| Signal name | Width      | Driver     | Synchronous (as viewed from Caliptra’s boundary) | Description |
| :---------- | :--------- | :--------- | :---------         | :---------                                 |
| we_i        | 1          | Output     | Synchronous to clk | Write enable                                  |
| waddr_i     | ADDR_W     | Output     | Synchronous to clk | Write address                                 |
| wdata_i     | DATA_W     | Output     | Synchronous to clk | Write data                                    |
| wstrobe_i   | DATA_W/8   | Output     | Synchronous to clk | Write strobe (only for sig_z and pk memories) |
| re_i        | 1          | Output     | Synchronous to clk | Read enable                                   |
| raddr_i     | ADDR_W     | Output     | Synchronous to clk | Read address                                  |
| rdata_o     | DATA_W     | Input      | Synchronous to clk | Read data                                     |

*Table 9: JTAG interface*

| Signal name | Width | Driver | Synchronous (as viewed from Caliptra’s boundary) | Description |
| :--------- | :--------- | :--------- | :--------- | :--------- |
| jtag_tck | 1 | Input | | |
| jtag_tms | 1 | Input | Synchronous to jtag_tck | |
| jtag_tdi | 1 | Input | Synchronous to jtag_tck | |
| jtag_trst_n | 1 | Input | Asynchronous assertion<br>Synchronous deassertion to jtag_tck | |
| jtag_tdo | 1 | Output | Synchronous to jtag_tck | |
| jtag_tdoEn | 1 | Output | Synchronous to jtag_tck<br>Asynchronously forced low when jtag_trst_n is asserted | Active-high TDO output enable. High in the TAP Shift-IR and Shift-DR states; low otherwise. Use it to control a pad tri-state buffer or a chain-level TDO mux. |

Connect `jtag_tdoEn` to the TDO pad output-enable control, with any required polarity conversion, or preserve its behavior through the SoC's JTAG routing logic. Caliptra exports `jtag_tdo` and `jtag_tdoEn` separately; the integrator must implement the inactive drive state (high impedance for a tri-state pad) outside Caliptra when its TDO output is not enabled.

*Table 10: RISC-V Trace interface*
Trace ports have been directly connected from Caliptra's instance of the VeeR-EL2 RISC-V core to the top-level. However, use of these ports has not been validated. Integrators shall leave these ports unconnected. Support for these ports may be added in a future release.
| Signal name | Width | Driver | Synchronous (as viewed from Caliptra’s boundary) | Description |
| :--------- | :--------- | :--------- | :--------- | :--------- |
| trace_rv_i_insn_ip      | 32 | Output | Synchronous to clk | Trace signals from Caliptra RV core instance. Refer to VeeR documentation for more details. |
| trace_rv_i_address_ip   | 32 | Output | Synchronous to clk | Trace signals from Caliptra RV core instance. Refer to VeeR documentation for more details. |
| trace_rv_i_valid_ip     |  1 | Output | Synchronous to clk | Trace signals from Caliptra RV core instance. Refer to VeeR documentation for more details. |
| trace_rv_i_exception_ip |  1 | Output | Synchronous to clk | Trace signals from Caliptra RV core instance. Refer to VeeR documentation for more details. |
| trace_rv_i_ecause_ip    |  5 | Output | Synchronous to clk | Trace signals from Caliptra RV core instance. Refer to VeeR documentation for more details. |
| trace_rv_i_interrupt_ip |  1 | Output | Synchronous to clk | Trace signals from Caliptra RV core instance. Refer to VeeR documentation for more details. |
| trace_rv_i_tval_ip      | 32 | Output | Synchronous to clk | Trace signals from Caliptra RV core instance. Refer to VeeR documentation for more details. |

The RISC-V core is instantiated in a dual-core lockstep (DCLS) configuration, so both the main core and the redundant shadow core produce a trace stream. The `trace_rv_i_*` ports above expose one of them at a time, selected by a software-controlled mux inside `caliptra_top`. The select is the `internal_trace_ctrl.trace_shadow_core_sel` register field, which is accessible to Caliptra firmware only (SoC writes are rejected):

- `0` (reset default): the **main core** trace is driven onto the `trace_rv_i_*` ports.
- `1`: the **shadow (lockstep) core** trace is driven onto the ports. The shadow core runs a fixed number of cycles behind the main core, so its trace is identical in content but shifted later in time.

The mux only re-sources these observation-only ports; it does not affect functional behavior, lockstep comparison, or error reporting, and it resets to the main core so default trace behavior is unchanged. The integration guidance above is unaffected — these ports remain unvalidated and integrators shall leave them unconnected regardless of the selected core.

*Table 11: Subsystem Straps, Controls, and iTRNG Configuration*

| Signal name | Width      | Driver     | Synchronous (as viewed from Caliptra’s boundary) | Description |
| :---------- | :--------- | :--------- | :----------------------------------------------- | :--------- |
|  strap_ss_caliptra_base_addr                              | 64  | Input Strap | Synchronous to clk | Used in Subsystem mode only. In Passive mode, integrators shall tie this input to 0.|
|  strap_ss_mci_base_addr                                   | 64  | Input Strap | Synchronous to clk | Used in Subsystem mode only. In Passive mode, integrators shall tie this input to 0.|
|  strap_ss_recovery_ifc_base_addr                          | 64  | Input Strap | Synchronous to clk | Used in Subsystem mode only. In Passive mode, integrators shall tie this input to 0.|
|  strap_ss_external_staging_area_base_addr                 | 64  | Input Strap | Synchronous to clk | UNUSED IN DESIGN - In all modes, integrators shall tie this input to 0.|
|  strap_ss_otp_fc_base_addr                                | 64  | Input Strap | Synchronous to clk | Used in Subsystem mode only. In Passive mode, integrators shall tie this input to 0.|
|  strap_ss_uds_seed_base_addr                              | 64  | Input Strap | Synchronous to clk | Used in Subsystem mode only. In Passive mode, integrators shall tie this input to 0.|
|  strap_ss_key_release_base_addr                           | 64  | Input Strap | Synchronous to clk | Used in Subsystem mode only. This is the full destination address for MEK generated via OCP LOCK flow. In Passive mode, integrators shall tie this input to 0.|
|  strap_ss_key_release_key_size                            | 16  | Input Strap | Synchronous to clk | Used in Subsystem mode only. This is the size of MEK generated via OCP LOCK flow. In Passive mode, integrators shall tie this input to 0.|
|  strap_ss_prod_debug_unlock_auth_pk_hash_reg_bank_offset  | 32  | Input Strap | Synchronous to clk | Used in Subsystem mode only. In Passive mode, integrators shall tie this input to 0.|
|  strap_ss_num_of_prod_debug_unlock_auth_pk_hashes         | 32  | Input Strap | Synchronous to clk | Used in Subsystem mode only. In Passive mode, integrators shall tie this input to 0.|
|  strap_ss_caliptra_dma_axi_user                           | 32  | Input Strap | Synchronous to clk | Used in Subsystem mode only. In Passive mode, integrators shall tie this input to 0.|
|  strap_ss_strap_generic_0                                 | 32  | Input Strap | Synchronous to clk | Formerly provided the Caliptra ROM with the OTP fuse controller STATUS register offset and DAI idle bit index. That configuration has moved to the `SS_OTP_FC_STATUS_CFG` register. It remains available as a general-purpose late-binding strap; integrators shall tie this input to 0 if unused.|
|  strap_ss_strap_generic_1                                 | 32  | Input Strap | Synchronous to clk | Formerly provided the Caliptra ROM with the OTP fuse controller DIRECT_ACCESS_CMD register offset. That configuration has moved to the `SS_OTP_FC_CMD_CFG` register. It remains available as a general-purpose late-binding strap; integrators shall tie this input to 0 if unused.|
|  strap_ss_strap_generic_2                                 | 32  | Input Strap | Synchronous to clk | Formerly provided the Caliptra ROM with entropy source (CSRNG) configuration. That configuration has moved to the `CPTRA_iTRNG_ENTROPY_CONFIG_*` (ES0) and `CPTRA_iTRNG1_ENTROPY_CONFIG_*` (ES1) architectural registers and this strap is **no longer used for entropy-source configuration**. It remains available as a general-purpose late-binding strap; integrators shall tie this input to 0 if unused.|
|  strap_ss_strap_generic_3                                 | 32  | Input Strap | Synchronous to clk | Formerly provided Caliptra firmware feature controls (Stable Owner Key enable, vendor-authorized debug image disable). Those controls have moved to the `SS_FW_FEATURE_CFG` register. It remains available as a general-purpose late-binding strap; integrators shall tie this input to 0 if unused.|
|  ss_debug_intent                                          | 1   | Input | Synchronous to clk | Sampled on cold reset. Used in Subsystem mode only. Indicates that the SoC is in debug mode and a user intends to request unlock of debug mode through the TAP mailbox. In Passive mode, integrators shall tie this input to 0. |
|  ss_ocp_lock_en                                           | 1   | Input | Synchronous to clk | Sampled on cold reset. Used in Subsystem mode only. In Passive mode, this input is ignored and the effective OCP LOCK enable is forced to 0. Indicates that the SoC enables OCP LOCK features of Caliptra. Must be tied to a constant value. For example, driving this input from a programmable register or from a package pin is not permitted. |
|  ss_dbg_manuf_enable                                      | 1   | Output      | Synchronous to clk | Enables unlock of the debug interface in the Manufacturing security state, for Subsystem mode only. |
|  ss_soc_dbg_unlock_level                                  | 64  | Output      | Synchronous to clk | Enables unlock of the debug interface in the Production security state, for Subsystem mode only. |
|  ss_generic_fw_exec_ctrl                                  | 128 | Output      | Synchronous to clk | Enables SoC processors to execute firmware once authenticated by Caliptra. |
|  recovery_data_avail                                      | 1   | Input       | Synchronous to clk | Input from streaming boot interface (a.k.a. recovery interface) indicating that a payload is available in the data buffer. |
|  recovery_image_activated                                 | 1   | Input       | Synchronous to clk | Input from streaming boot interface (a.k.a. recovery interface) indicating that firmware image is activated. |

*Table 12: Security and miscellaneous*

| Signal name | Width | Driver  | Synchronous (as viewed from Caliptra’s boundary) | Description |
| :--------- | :--------- | :--------- | :--------- | :--------- |
| dcls_en | 1 | Input Strap | Synchronous to clk | Sampled on noncore reset release. Used in both Passive and Subsystem modes. Enables normal RISC-V dual-core lockstep (DCLS) mismatch reporting (1 = enabled, 0 = disabled). Must be stable before `cptra_rst_b` deassertion and through capture. The sampled value is held until the next noncore reset and reflected read-only in `CPTRA_HW_CONFIG.DCLS_en`. |
| cptra_obf_key | 256 | Input Strap | Asynchronous | Obfuscation key is driven by SoC at integration time. Ideally this occurs just before tape-in and the knowledge of this key must be protected unless PUF is driving this. The key is latched by Caliptra upon first deassertion of the warm reset following caliptra powergood assertion. It is not resampled during subsequent warm resets, therefore the value is only captured upon a cold boot. It is cleared after its use and can only re-latched on a power cycle (powergood deassertion to assertion). |
| cptra_csr_hmac_key | 512 | Input Strap | Asynchronous | CSR HMAC key is driven by SoC at integration time. Ideally this occurs just before tape-in and the knowledge of this key must be protected. The key is latched by Caliptra following deassertion of the noncore warm reset during DEVICE_MANUFACTURING lifecycle state. This key input is ignored in all other lifecycle states.|
| cptra_obf_field_entropy_vld | 1 | Input | Synchronous to clk | Used in Subsystem mode only. In Passive mode, integrators shall tie this input to 0. Valid signal used to sample cptra_obf_field_entropy if it is driven by wires from the fuse controller. |
| cptra_obf_field_entropy | 256 | Input | Synchronous to clk | Used in Subsystem mode only. In Passive mode, integrators shall tie this input to 0. Fuse controller can optionally drive the field entropy value over wires through this interface. The value is sampled after warm reset if the valid cptra_obf_field_entropy_vld is asserted. |
| cptra_obf_uds_seed_vld | 1 | Input | Synchronous to clk | Used in Subsystem mode only. In Passive mode, integrators shall tie this input to 0. Valid signal used to sample cptra_obf_uds_seed if it is driven by wires from the fuse controller. |
| cptra_obf_uds_seed | 512 | Input | Synchronous to clk | Used in Subsystem mode only. In Passive mode, integrators shall tie this input to 0. Fuse controller can optionally drive the uds seed value over wires through this interface. The value is sampled after warm reset if the valid cptra_obf_uds_seed_vld is asserted. |
| security_state | 6 | Input Strap | Synchronous to clk | Security state that Caliptra should take (for example, manufacturing, secure, unsecure, etc.). The strap is latched by Caliptra on cptra_noncore_rst_b deassertion. Any time the state changes to debug mode, all keys, assets, and secrets stored in fuses or key vault are cleared. Cryptography core states are also flushed if they were being used. <br>The strap is encoded as `{debug_locked[3:0], device_lifecycle[1:0]}`: <br>&bull; Bits [5:2] `debug_locked` are a multi-bit (MuBi4) glitch-hardened encoding: `4'h6` (MuBi4True) = debug **locked**, `4'h9` (MuBi4False) = debug **unlocked**. The two legal values are bitwise complements for fault-injection resistance. Any other (invalid) encoding is interpreted as **locked** (fail-secure). Integrators must drive one of the two legal MuBi4 values; a single-bit strap is no longer sufficient. <br>&bull; Bits [1:0] `device_lifecycle`: `2'b00` = DEVICE_UNPROVISIONED, `2'b01` = DEVICE_MANUFACTURING, `2'b11` = DEVICE_PRODUCTION. |
| scan_mode | 1 | Input Strap | Synchronous to clk | Must be set before entering scan mode. This is a separate signal than the scan chain enable signal that goes into scan cells. This allows Caliptra to flush any assets or secrets present in key vault and flops if the transition is happening from a secure state. While `scan_mode` is set, and until the next Caliptra reset after it is cleared, RISC-V dual-core lockstep (DCLS) corruption detection is suspended. |
| generic_input_wires | 64 | Input | Synchronous to clk | Placeholder of input wires for late binding features. These values are reflected into registers that are exposed to firmware. |
| generic_output_wires  | 64 | Output | Synchronous to clk | Placeholder of output wires for late binding features. Firmware can set the wires appropriately via register writes. |
| cptra_error_fatal | 1 | Output | Synchronous to clk | Indicates a fatal error from Caliptra. |
| cptra_error_non_fatal | 1 | Output | Synchronous to clk | Indicates a non fatal error from Caliptra. |
| BootFSM_BrkPoint | 1 | Input Strap | Asynchronous | Stops the BootFSM to allow TAP writes set up behavior. Examples of these behaviors are skipping or running ROM flows, or stepping through BootFSM. |
| etrng0_req | 1 | Output | Synchronous to clk | External source mode: TRNG_REQ to SoC. SoC writes to TRNG architectural registers with a NIST-compliant entropy.<br> Internal source mode: request for the primary internal entropy source (ES0). SoC enables external RNG digital bitstream input into itrng0_data/itrng0_valid. |
| etrng1_req | 1 | Output | Synchronous to clk | Internal source, dual-iTRNG mode only: request for the secondary internal entropy source (ES1). Only meaningful when the dual iTRNG entropy combiner is enabled (see itrng1_en); held 0 in External source mode and when dual iTRNG is disabled. |
| itrng0_data | 4 | Input | Synchronous to clk | External source mode: Not used. Internal source mode only: primary Physical True Random Noise Source (PTRNG) digital bit stream from SoC, which is sampled when itrng0_valid is high. See the [Hardware Specification](./CaliptraHardwareSpecification.md#integrated-trng) for details on PTRNG expectations and iTRNG entropy capabilities. |
| itrng0_valid | 1 | Input | Synchronous to clk | External source mode: Not used.<br> Internal source mode only: primary RNG bit valid. This is valid per transaction. itrng0_data can be sampled whenever this bit is high. The expected valid output rate is dependent on the process node technology. For 40nm, it is expected to be at least 50kHz. For latest industry standard, moderately advanced technology, it is expected to be greater than 400kHz. |
| itrng1_data | 4 | Input | Synchronous to clk | Secondary PTRNG digital bit stream (ES1), used only when the dual iTRNG entropy combiner is enabled. Integrators using a single iTRNG shall tie this input to 0. See the [Hardware Specification](./CaliptraHardwareSpecification.md#dual-itrng-entropy-combiner). |
| itrng1_valid | 1 | Input | Synchronous to clk | Secondary RNG bit valid (ES1). itrng1_data is sampled whenever this bit is high. Used only in dual-iTRNG mode; tie to 0 if the secondary source is not present. |
| itrng1_en | 1 | Input Strap | Synchronous to clk | Dual iTRNG enable strap. When set, enables the secondary entropy source (ES1) and the SHA3-384 entropy combiner (combine mode); when 0, the combiner is bypassed (ES0 only). Only takes effect in Subsystem mode with CALIPTRA_INTERNAL_TRNG. Must be tied to a constant value. For example, driving this input from a programmable register, a package pin, or any other source that can change while Caliptra is out of reset is not permitted. Integrators using a single iTRNG shall tie this input to 0. Reflected in CPTRA_HW_CONFIG.dual_iTRNG_en. |

## Dual iTRNG (secondary entropy source)

Integrators that need a second physical noise source (for example, a different
noise-generation technology) can enable Caliptra's dual iTRNG feature, which adds
a secondary entropy source (ES1) and a SHA3-384 entropy combiner ahead of the
single CSRNG. See the [Hardware Specification](./CaliptraHardwareSpecification.md#dual-itrng-entropy-combiner)
for the architecture. When the feature is disabled the combiner is bypassed and
behavior is identical to a single iTRNG, so single-source integrations need only
tie off the unused inputs.

To use the dual iTRNG feature correctly, an integrator must:

1. Instantiate the internal TRNG (`CALIPTRA_INTERNAL_TRNG`) in Subsystem mode. The
   feature only takes effect in Subsystem mode with the internal TRNG present.
2. Connect the primary physical noise source to `itrng0_data` / `itrng0_valid` and
   the secondary source to `itrng1_data` / `itrng1_valid`. Each source has its own
   external request output (`etrng0_req`, `etrng1_req`).
3. Tie the `itrng1_en` strap to a constant 1 to enable combine mode. This is
   reflected in the software-readable `CPTRA_HW_CONFIG.dual_iTRNG_en` bit, which
   the hardware uses to enable ES1 and the combiner. Tying `itrng1_en` to a
   constant 0 keeps the combiner in bypass (ES0 only). This strap must not be
   driven dynamically or changed while Caliptra is out of reset.
4. Provide the ROM-time entropy-source configuration through the architectural
   registers described below (rather than a strap).
5. Configure **each** entropy source independently for the noise source connected
   to it. The combiner uses two `entropy_src` instances (ES0 and ES1), and each
   has its own health-test thresholds, window size, and mode controls. Because
   the two physical noise sources may use different noise-generation technologies
   with different statistical behavior (bit rate, bias, correlation), their
   health-test parameters may differ and must each be derived from the
   corresponding source's characterization.

Single-iTRNG integrations shall tie `itrng1_en`, `itrng1_data`, and `itrng1_valid`
to 0; the secondary entropy source and combiner then remain inactive.

### Entropy source configuration registers

Earlier revisions delivered the ROM-time entropy-source (CSRNG) configuration
through the `strap_ss_strap_generic_2` late-binding strap. That strap is **no
longer used for entropy-source configuration**; the configuration is now provided
through dedicated architectural registers so that each entropy source can be
configured independently and so the values are software-readable:

* `CPTRA_iTRNG_ENTROPY_CONFIG_0/1/2` — primary entropy source (ES0).
* `CPTRA_iTRNG1_ENTROPY_CONFIG_0/1/2` — secondary entropy source (ES1).

For each source, `..._CONFIG_0` carries the adaptive-proportion low/high
thresholds, `..._CONFIG_1` carries the repetition-count and alert thresholds, and
`..._CONFIG_2` carries the health-test window size, single-bit mode /
`rng_bit_sel`, and entropy bypass (`es_type`) controls — the same fields
previously encoded in the strap. Refer to the Caliptra ROM Specification for the
programming sequence.

These registers follow the same access rules as the fuse registers:

* They are reset only by `cptra_pwrgood`, so their values persist across warm resets.
* The SoC may write them prior to `CPTRA_FUSE_WR_DONE`; writes are locked once `CPTRA_FUSE_WR_DONE` is set.
* They are read-only to Caliptra.
* SoC access is restricted to the fuse AXI USER (see [FUSE AXI USER attribute](#fuse-axi-user-attribute)).

## Architectural registers and fuses

Control registers and fuses are documented on GitHub.

* External Registers: [caliptra\_top\_reg — caliptra\_top\_reg Reference (chipsalliance.github.io)](https://chipsalliance.github.io/caliptra-rtl/v2_2/external-regs/?p=)
* Internal Registers (Passive mode) - [clp — clp Reference (chipsalliance.github.io)](https://chipsalliance.github.io/caliptra-rtl/v2_2/internal-regs/?p=)
* Internal Registers (Subsystem mode) - [clp — clp Reference (chipsalliance.github.io)](https://chipsalliance.github.io/caliptra-rtl/v2_2/internal-regs-ss/?p=)

## Fuses

Fuses may only be written during the BOOT_FUSE state of the Boot FSM and require a cptra\_pwrgood to be recycled to be written again.

After all fuses are written, the fuse done register at the end of the fuse address space must be set to 1 to lock the fuse writes and to proceed with the boot flow.

Although fuse values (and the fuse done register) persist across a warm reset, SoC is still required to perform a write to the fuse done register while in the BOOT\_FUSE state in order to complete the bringup from reset. See [Boot FSM](#boot-fsm) for further details.

**Note**: Starting in Caliptra 2.0 subsystem strap and other configuration registers have been added to the fuse region. Subsystem [straps](#straps) are expected to be programmed during the same time as fuses per [Caliptra spec](https://github.com/chipsalliance/Caliptra/blob/main/doc/Caliptra.md#subsystem-pre-fw-load-boot-flow). The following SS registers in the fuse region are not straps, are intended for internal use in Caliptra, and cannot be written by any SoC agents; therefore, categorizing them under the FUSE range has no effect:

- `SS_DBG_SERVICE_REG_RSP`
- `SS_SOC_DBG_UNLOCK_LEVEL`
- `SS_GENERIC_FW_EXEC_CTRL`

The remaining register `SS_DBG_SERVICE_REG_REQ` is initialized by the same SoC agent as fuses and is the only agent that can make subsystem debug service requests. 

### FUSE AXI USER attribute

The CPTRA_FUSE_VALID_AXI_USER attribute is used to restrict access to the fuse registers via AXI to a single permitted SoC configuration agent. It is strongly recommended that the CPTRA_FUSE_VALID_AXI_USER value is either set at integration time through integration parameters or be programmed by the SoC ROM via register write before any mutable firmware or ROM patches are applied.

SoC SHALL not use value 0xFFFFFFFF as a valid AXI user value for any of the below settings. This is reserved for Caliptra-internal usage.

#### FUSE AXI USER Programmable register

Caliptra provides 1 programmable register that SoC can set at boot time to limit access to the fuse register set. The fuse register set includes the fuse registers, the subsystem strap and configuration registers in the same address range, and the `CPTRA_iTRNG_ENTROPY_CONFIG_*` / `CPTRA_iTRNG1_ENTROPY_CONFIG_*` registers. If the CPTRA_FUSE_AXI_USER_LOCK.LOCK is set to ‘0, then access to the fuse registers by any agent is allowed. If the lock is set to ‘1, only an agent whose AXI USER matches the register CPTRA_FUSE_VALID_AXI_USER.AXI_USER can write to fuse registers. Any access by an unallowed AXI USER will return an AXI error response. CPTRA_FUSE_VALID_AXI_USER registers become valid once the corresponding lock bit CPTRA_FUSE_AXI_USER_LOCK.LOCK is set.

#### FUSE AXI USER Parameter override

Another option for limiting access to the fuse registers is the integration time parameter, which overrides the programmable AXI_USER register. At integration time, the CPTRA_SET_FUSE_AXI_USER_INTEG parameter can be set to 1 which enables the corresponding CPTRA_FUSE_VALID_AXI_USER parameter to override the programmable register. If CPTRA_SET_FUSE_AXI_USER_INTEG is set to ‘0, then access to the fuse registers by any agent is allowed. If this parameter is set to ‘1, only an agent whose AXI USER matches the parameter CPTRA_FUSE_VALID_AXI_USER can write to fuse registers. Any access by an unallowed AXI USER will return an AXI error response.

## Interface rules

The following figure shows the reset rules and timing for cold boot flows.

*Figure: Reset rules and timing diagram*

![](./images/Caliptra_reset_timing.png)

Deassertion of cptra\_pwrgood indicates a power cycle that results in returning Caliptra to its default state. All resettable flops are reset.

Deassertion of cptra\_rst\_b indicates a warm reset cycle that resets all but the “sticky” registers (fuses, error logging, etc.).

Assertion of BootFSM\_BrkPoint stops the boot flow from releasing Caliptra from reset after fuse download. Writing a 1 to the GO field of the CPTRA\_BOOTFSM\_GO register allows the boot flow to proceed.

### AXI

#### Arbitration

Caliptra has two interfaces attached to the AXI bus: a subordinate, incapable of initiating transfers, and a manager interface. The AXI manager is only enabled in Caliptra Subsystem mode, and must be tied to 0 in all other use-cases. The AXI subordinate is used by SoC agents to interact with the Caliptra external registers. If SoCs have multiple AXI agents or other proprietary-fabric protocols that require any special fabric arbitration, that arbitration is done at SoC level.

#### AXI User

AXI address user request signals (ARUSER and AWUSER, collectively "AxUSER") are used to uniquely identify AXI agents that have issued the request to Caliptra. Refer to [Mailbox AXI User Attribute Register](#mailbox-axi-user-attribute-register) and [SoC Integration Requirements](#soc-integration-requirements) for additional details.

#### Unsupported features

The Caliptra AXI subordinate has the following usage restrictions:
* Single outstanding transaction is serviced at a time (read or write). Operation is half-duplex due to the underlying register access interface.
  * AXI read and write requests may be accepted simultaneously by the AXI subordinate, but internal arbitration will service them one at a time.
* Responses are in order
* Burst data interleaving is not supported
* SoC agents shall not initiate AXI burst transfers to the SoC interface, except as write bursts to the mbox_datain register or read bursts from the mbox_dataout register. Such bursts shall be of the AXI "FIXED" burst type.
* Accesses to these registers shall not be "narrow". This means that AxSIZE must be set to 0x2 and WSTRB must be set to 0xF.
  * mbox_datain
  * mbox_dataout
  * CPTRA_TRNG_DATA
* Violations of the AXI specification by AXI managers will result in undefined behavior. Examples include:
  * AxSIZE values larger than interface width (greater than 0x2).
  * AxLEN larger than legal value (256 maximum burst size, 16 for FIXED bursts, and total burst length must be 4096 Bytes or less).
  * Number of data beats on W channel does not match burst length indicated on AWLEN.
  * RRESP or BRESP has an undefined value.
  * WLAST is driven incorrectly, driven on multiple beats, or never driven.
* Exclusive accesses are not supported. I.e. AxLOCK must be tied to 0.
* The following signals are unused/unconnected:
  * AxCACHE
  * AxPROT
  * AxREGION
  * AxQOS

#### Undefined address accesses

All accesses that are outside of the defined address space of Caliptra are responded to by Caliptra’s SoC interface:
* All reads to undefined addresses get completions with zero data.
* All writes to undefined addresses are dropped.
* All other undefined opcodes are silently dropped.
* Access to mailbox memory region with invalid AXI_USER are dropped.
* Access to a fuse with invalid AXI_USER are dropped.
* Access to the trng with invalid AXI_USER are dropped.
* Access to the AXI DMA via the AXI interface are dropped.
* SLVERR is asserted for any of the above conditions.

All accesses must be 32-bit aligned. Misaligned writes are dropped and reads return 0x0.

#### DMA Assist Engine

Caliptra contains a DMA assist engine and AXI manager interface that is used in Subsystem mode to initiate AXI transactions to the SoC AXI interconnect. When Caliptra is integrated in passive mode the DMA assist block is not available for use; all AXI manager interfaces must be tied to 0 and must not be connected to the SoC interconnect. For details on the DMA block in Subsystem mode operation, refer to the [Caliptra Subsystem Hardware Specification](https://github.com/chipsalliance/caliptra-ss/blob/main/docs/CaliptraSSHardwareSpecification.md#caliptra-core-axi-manager--dma-assist).

### Undefined mailbox usages

A trusted/valid requester that locks the mailbox and never releases the lock will cause the mailbox to be locked indefinitely.

Caliptra firmware internally has the capability to force release the mailbox based on various timers but there is no architectural requirement to use this capability.

### Straps

Straps are signal inputs to Caliptra that are sampled once on reset exit, and the latched value persists throughout the remaining uptime of the system. Straps are sampled on either cptra_pwrgood signal assertion (cold reset exit) or cptra\_noncore\_rst\_b deassertion (warm reset exit)  – refer to interface table for list of straps.
In 2.0, Caliptra adds support for numerous Subsystem-level straps. These straps are initialized on warm reset deassertion to the value from the external port, but may also be rewritten by the SoC firmware at any time prior to CPTRA_FUSE_WR_DONE being set. These must be programmed by SoC FW at the same time as Caliptra [Fuses](#fuses) per [Caliptra Spec](https://github.com/chipsalliance/Caliptra/blob/main/doc/Caliptra.md#subsystem-pre-fw-load-boot-flow). Once written and locked, the values of these straps persist until a cold reset.

### Obfuscation key

SoC drives the key at the tape-in time of the SoC using an Engineering Change Order (ECO) and must be protected from common knowledge. For a given SoC construction, this can be driven using a PUF too.

The key must follow the security rules defined in the [SOC integration requirements](#soc-integration-requirements).

SoC must ensure that there are no SCAN cells on the flops that latch this key internally to Caliptra.

### CSR HMAC key

SoC drives the key at the tape-in time of the SoC using an Engineering Change Order (ECO) and must be protected from common knowledge.

The key must follow the security rules defined in the [SOC integration requirements](#soc-integration-requirements).

SoC must ensure that there are no SCAN cells on the flops that latch this key internally to Caliptra.

Caliptra ROM sets `internal_csr_hmac_key_lock` before handing off to FMC. After that, the key is cleared internally and is not available to FMC or Runtime FW until the next warm or cold reset.

## Late binding interface signals

The interface signals generic\_input\_wires, generic\_output\_wires, and strap\_ss\_strap\_generic\_N are placeholders on the SoC interface reserved for late binding features. This may include any feature that is required for correct operation of the design in the final integrated SoC and that may not be accommodated through existing interface signaling (such as the mailbox).

While these late binding interface pins are generic in nature until assigned a function, integrators must not define non-standard use cases for these pins. Defining standard use cases ensures that the security posture of Caliptra in the final implementation is not degraded relative to the consortium design intent. Bits in generic\_input\_wires and strap\_ss\_strap\_generic\_N that don't have a function defined in Caliptra must be tied to a 0-value. These undefined input bits shall not be connected to any flip flops (which would allow run-time transitions on the value).

Each wire connects to a register in the SoC Interface register bank through which communication to the internal microprocessor may be facilitated. Each of the generic wire signals is 64 bits in size. The size of the generic strap is indicated in Table 11.

Activity on any bit of the generic\_input\_wires triggers a notification interrupt to the microcontroller indicating a bit toggle.

The following table describes the allocation of functionality on generic\_input\_wires. All bits not listed in this table must be tied to 0.

*Table 13: generic\_input\_wires function binding*

| Bit  | Name               | Description                                         |
| :--------- | :--------- | :--------- |
| 0    | Zeroization status | Used by SoC to provide zeroization status of fuses. |
| 63:1 | RESERVED           | No allocated function.                              |

The following table describes the allocation of functionality to strap\_ss\_strap\_generic\_N. All straps not listed in this table must be tied to 0.

*Table 14: strap\_ss\_strap\_generic\_N function binding*

| N          | Name               | Description                                                                                                                 |
| :--------- | :---------         | :---------                                                                                                                  |
| 0          | strap_ss_strap_generic_0           | Formerly provided the Caliptra ROM with the location of the fuse controller's status register and the bit position of the DAI idle indicator. That configuration has moved to `SS_OTP_FC_STATUS_CFG` (`STATUS_OFFSET`, `DAI_IDLE_BIT_NUM`). This strap is available as a general-purpose late-binding strap. |
| 1          | strap_ss_strap_generic_1           | Formerly provided the Caliptra ROM with the offset of the fuse controller's DIRECT_ACCESS_CMD register. That configuration has moved to `SS_OTP_FC_CMD_CFG` (`DIRECT_ACCESS_CMD_OFFSET`). This strap is available as a general-purpose late-binding strap. |
| 2          | strap_ss_strap_generic_2           | Formerly provided the Caliptra ROM with entropy source (CSRNG) configuration during initialization. That configuration (health-test window size, single-bit mode / `rng_bit_sel`, and entropy bypass `es_type`) has moved to the `CPTRA_iTRNG_ENTROPY_CONFIG_2` (ES0) and `CPTRA_iTRNG1_ENTROPY_CONFIG_2` (ES1) architectural registers, with thresholds/repetition count in the `..._CONFIG_0`/`..._CONFIG_1` registers. This strap is **no longer used for entropy-source configuration** and is available as a general-purpose late-binding strap. Refer to the Caliptra ROM Specification for additional details. |
| 3          | strap_ss_strap_generic_3           | Formerly provided Caliptra firmware feature controls. Those controls have moved to `SS_FW_FEATURE_CFG` (`STABLE_OWNER_KEY_EN`, `VENDOR_DEBUG_IMAGES_DIS`). This strap is available as a general-purpose late-binding strap. |

The following registers carry the firmware configuration previously provided through `strap_ss_strap_generic_N`. They have no input ports: they reset to 0 on `cptra_pwrgood`, may be written by the SoC prior to `CPTRA_FUSE_WR_DONE`, are locked once `CPTRA_FUSE_WR_DONE` is set, and are read-only to Caliptra.

*Firmware configuration registers*

| Register               | Bits    | Field                      | Description |
| :---------             | :------ | :---------                 | :---------  |
| SS_OTP_FC_STATUS_CFG   | [15:0]  | STATUS_OFFSET              | Offset of the OTP fuse controller STATUS register, relative to `SS_OTP_FC_BASE_ADDR`. |
| SS_OTP_FC_STATUS_CFG   | [31:16] | DAI_IDLE_BIT_NUM           | Bit index of the DAI idle indicator within the OTP fuse controller STATUS register. |
| SS_OTP_FC_CMD_CFG      | [15:0]  | DIRECT_ACCESS_CMD_OFFSET   | Offset of the OTP fuse controller DIRECT_ACCESS_CMD register, relative to `SS_OTP_FC_BASE_ADDR`. |
| SS_FW_FEATURE_CFG      | [0]     | STABLE_OWNER_KEY_EN        | Stable Owner Key enable. When set to 1, ROM derives the Stable Owner Root Key from the HEK seed and allows `CM_DERIVE_STABLE_KEY` with `key_type = OwnerKey` when the other availability requirements are met (subsystem mode active and OCP LOCK disabled). Hardware also uses this bit to preserve key vault slot 15 at the ROM to FMC and FMC to RT transitions. |
| SS_FW_FEATURE_CFG      | [31]    | VENDOR_DEBUG_IMAGES_DIS    | Disable vendor-authorized debug images. |

The assigned `FUSE_SOC_MANIFEST_SVN` registers hold minimum SVNs as unsigned integers decoded by the SoC from integrator-defined OTP (not raw one-hot OTP bits):

| Register                 | Description |
| :---------               | :---------  |
| FUSE_SOC_MANIFEST_SVN[0] | SoC authorization manifest minimum SVN. |
| FUSE_SOC_MANIFEST_SVN[1] | MCU runtime minimum SVN. |
| FUSE_SOC_MANIFEST_SVN[2] | Owner SoC authorization manifest minimum SVN. |
| FUSE_SOC_MANIFEST_SVN[3] | Not used by Caliptra firmware; available for late-binding features. |

# SoC interface operation

The Caliptra mailbox is the primary communication method between Caliptra and the SoC that Caliptra is integrated into.

The Caliptra mailbox uses an AXI interface to communicate with the SoC. The SoC can write to and read from various memory mapped register locations over the AXI interface in order to pass information to Caliptra.

Caliptra in turn also uses the mailbox to pass information back to the SoC. The interface does not author any transaction on the AXI interface. The interface only signals to the SoC that data is available in the mailbox and it is the responsibility of the SoC to read that data from the mailbox.

## Boot FSM

The Boot FSM detects that the SoC is bringing Caliptra out of reset. Part of this flow involves signaling to the SoC that Caliptra is ready for fuses. After fuses are populated and the SoC indicates that it is done downloading fuses, the boot FSM wakes up the rest of Caliptra by deasserting the internal reset. Refer to [CaliptraHardwareSpecification.md](./CaliptraHardwareSpecification.md#boot-fsm) for more details and diagrams.

The boot FSM first waits for the SoC to assert cptra\_pwrgood and deassert cptra\_rst\_b. The SoC first provides a stable clock to Caliptra. After a minimum of 10 clock cycles have elapsed on the stable clock, the SoC asserts cptra\_pwrgood. The SoC waits for a minimum of 10 clocks after asserting cptra\_pwrgood before deasserting cptra\_rst\_b.
In the BOOT\_FUSE state, Caliptra signals to the SoC that it is ready for fuses. After the SoC is done writing fuses, it sets the fuse done register and the FSM advances to BOOT\_DONE.

BOOT\_DONE enables Caliptra reset deassertion through a two flip-flop synchronizer.

## SoC access mechanism

The SoC communicates with the mailbox through an AXI Interface. The SoC acts as the requester with the Caliptra mailbox as the receiver.

The AXI_USER bits are used by the SoC to identify which device is accessing the mailbox.

## External Staging Area


To save SRAM area when Caliptra operates in Subsystem mode, the mailbox (MBOX) SRAM is reduced to 16 KiB. Instead of passing images directly to Caliptra through the MBOX, the SoC can configure an external staging SRAM that Caliptra fetches from and processes.

The SoC must load the complete image into the external staging area and then assert an access lock before notifying Caliptra that the image is ready. The access lock must have the following properties:

- Caliptra is the only agent permitted to read from or write to the external staging area when it is locked.
- All other agents are prevented from reading from or writing to the external staging area when it is locked.
- The lock is one-way, meaning SoC can set but not release the lock. Only Caliptra can release the access lock.
- The access lock must remain asserted while Caliptra processes the image.
- When Caliptra does NOT have access lock all Caliptra reads shall return either 0s or AXI error. 

This ownership handoff should follow the MCU MBOX SRAM access-control architecture, in which the MCU transfers control of the SRAM to Caliptra and only Caliptra can release the access lock.

Caliptra needs to be given the external staging-area base address, the staging-area unlock CSR address, and the value that must be written to the CSR to release the access lock. These values must be provided to Caliptra through a verified mechanism that prevents arbitrary address and value writes. These addresses must be an AXI address accessible by the Caliptra DMA controller.

Since images are now provided and verified through the external staging area, the Caliptra MBOX will be used as the command interface to:

1. Notify Caliptra that an image is available for processing.  
2. Specify the command to run on the image.  
3. Indicate the size of the image
4. Indicate location of the staging area (must be verified by Caliptra Core)
5. Indicate location and value of unlock CSR (must be verified by Caliptra Core)

References:

- [Caliptra ROM MBOX Commands](https://github.com/chipsalliance/caliptra-sw/blob/main/rom/dev/README.md#handling-commands-from-mailbox)
- [Caliptra Runtime FW MBOX Commands](https://github.com/chipsalliance/caliptra-sw/blob/main/runtime/README.md#mailbox-commands)
- [Caliptra HW API](#mailbox)

## Mailbox

The Caliptra mailbox is a 256 KiB when in passive mode and 16 KiB when in subsystem mode buffer used for exchanging data between the SoC and the Caliptra microcontroller. See [External Staging Area](#external-staging-area) why the MBOX SRAM size is smaller in subsystem mode. 

When a mailbox is populated by the SoC, initiation of the operation by writing the execute bit triggers an interrupt to the microcontroller. This interrupt indicates that a command is available in the mailbox. The microcontroller is responsible for reading from and responding to the command.

When a mailbox is populated by the microcontroller, an output wire to the SoC indicates that a command is available in the mailbox. The SoC is responsible for reading from and responding to the command.

Mailboxes are generic data-passing structures with a specific protocol that defines legal operations. This protocol for writing to and reading from the mailbox is enforced in hardware as described in the [Caliptra mailbox errors](#caliptra-mailbox-errors) section. How the command and data are interpreted by the microcontroller and SoC are not enforced in this specification.

## Sender Protocol

**Sending data to the mailbox:**

1. Requester queries the mailbox by reading the LOCK control register.
    1. If LOCK returns 0, LOCK is granted and will be set to 1.
    2. If LOCK returns 1, MBOX is locked for another device.
2. 	Requester writes the command to the COMMAND register.
3. 	Requester writes the data length in bytes to the DLEN register.
4. 	Requester writes data packets to the MBOX DATAIN register.
5. 	Requester writes to the EXECUTE register.
6. 	Requester reads the STATUS register. Status can return:
    1. CMD\_BUSY - 2’b00 – Indicates the requested command is still in progress
    2. DATA\_READY - 2’b01 – Indicates the return data is in the mailbox for requested command
    3. CMD\_COMPLETE- 2’b10 – Indicates the successful completion of the requested command
    4. CMD\_FAILURE- 2’b11 – Indicates the requested command failed
7. Requester reads the response if DATA\_READY was the status.
8. Requester resets the EXECUTE register to release the lock.

**Notes on behavior:**

Once LOCK is granted, the mailbox is locked until that device has concluded its operation. Caliptra has access to an internal mechanism to terminate a lock early or release the lock if the device does not proceed to use it or to recover from deadlock scenarios. If used, the force unlock mechanism has several effects:
* Returns the mailbox FSM (indicated in the mbox_status register) to the IDLE state.
* Resets the status field of the mbox_status register to CMD_BUSY.
* Resets the soc_has_lock field of the mbox_status register to 0.
* If the mailbox was in the ERROR state, internal hardware would continuously assert the error interrupt signals as described in [Caliptra mailbox errors](#Caliptra-mailbox-errors). The force unlock mechanism causes hardware to stop asserting these conditions, though any interrupts that are already asserted remain asserted and require firmware intervention to be cleared.

To address these conditions, integrators may wish to add timeout handling logic to their implementation of the mailbox protocol. This timeout handling logic may determine that a pending mailbox request has been terminated by observing the deassertion of mbox_status.soc_has_lock, or by observing that mbox_status.mbox_fsm_ps indicates the IDLE state. Upon observing these conditions, SoC logic may check for any error conditions reported in [CPTRA_HW_ERROR_FATAL](https://chipsalliance.github.io/caliptra-rtl/v2_2/external-regs/?p=caliptra_top_reg.generic_and_fuse_reg.CPTRA_HW_ERROR_FATAL) or [CPTRA_HW_ERROR_NON_FATAL](https://chipsalliance.github.io/caliptra-rtl/v2_2/external-regs/?p=caliptra_top_reg.generic_and_fuse_reg.CPTRA_HW_ERROR_NON_FATAL), and may attempt a retry of the command depending on any SoC retry policies.

The following figure shows the sender protocol flow.

*Figure: Sender protocol flow chart*

![](./images/Caliptra_mbox-sender.png)

## Receiver Protocol

Upon receiving indication that mailbox has been populated, the appropriate device can read the mailbox. This is indicated by a dedicated wire that is asserted when Caliptra populates the mailbox for SoC consumption.

Caliptra will not initiate any mailbox commands that require a response from the SoC. Caliptra initiated mailbox commands are “broadcast” and available to any user on the SoC. SoC will not be able to write the DLEN or DATAIN register while processing a Caliptra initiated mailbox command.

**Receiving data from the mailbox:**

1. On mailbox\_data\_avail assertion, the receiver reads the COMMAND register.
2. Receiver reads the DLEN register.
3. Receiver reads the CMD register.
4. Receiver reads the MBOX DATAOUT register.
    * Continue reading MBOX DATAOUT register until DLEN bytes are read.
5. If a response is required, the receiver can populate the mailbox with the response by updating the DLEN register and writing to DATAIN with the response. (NOTE: The new DLEN value will not take effect until control is returned to the sender via write to the status register).
6. Set the mailbox status register appropriately to hand control back to the sender.
7. The sender will reset the EXECUTE register.
    * This releases the LOCK on the mailbox.

The following figure shows the receiver protocol flow.

*Figure: Receiver protocol flowchart*

![](./images/Caliptra_mbox_receiver.png)

## TAP mailbox mode

When Caliptra sets the tap_mode register, the mailbox will transition from RDY_FOR_DATA to EXECUTE_TAP instead of EXECUTE_SOC.
This will pass control of the mailbox to the TAP. TAP will follow the **Receiving data from the mailbox** protocol detailed above.

When TAP acquires the mailbox lock, the mailbox will transition from RDY_FOR_DATA to EXECUTE_UC. This transition results in the assertion of the internal interrupt signal `uc_mailbox_data_avail` to UC.
This will pass control of the mailbox to the UC. UC will follow the **Receiving data from the mailbox** protocol detailed above.

## Mailbox arbitration

From a mailbox protocol perspective, as long as CPTRA\_VALID\_AXI\_USER registers carry valid requesters, mailbox lock can be obtained by any of those valid requesters but only one of them at any given time. While the mailbox flow is happening, all other requesters will not get a grant.

A request for lock that is denied due to firmware having the lock results in an interrupt to the firmware. Firmware can optionally use this interrupt to release the lock.

There is no fair arbitration scheme between SoC and microcontroller. It is first come, first served. When the mailbox is locked for microcontroller use and SoC has unsuccessfully requested the mailbox (due to mailbox actively being used), the mailbox generates an interrupt to the microcontroller as a notification.

Further, there is no arbitration between various AXI_USER attributes. AXI_USER attributes exist for security and filtering reasons only.

## MAILBOX AXI USER attribute register

It is strongly recommended that these AXI_USER registers are either set at integration time through integration parameters or be programmed by the SoC ROM before any mutable firmware or ROM patches are applied.

SoC SHALL not use value 0xFFFFFFFF as a valid AXI user value for any of the below settings. This is reserved for Caliptra-internal usage.

### Programmable registers

Caliptra provides 5 programmable registers that SoC can set at boot time to limit access to the mailbox peripheral. The default AXI_USER set by the integration parameter CPTRA\_DEF\_MBOX\_VALID\_AXI\_USER is valid at all times. CPTRA\_MBOX\_VALID\_AXI\_USER registers become valid once the corresponding lock bit CPTRA\_MBOX\_AXI\_USER\_LOCK is set.

*Table 15: AXI\_USER register definition*

| Register                               | Description |
| :--------- | :--------- |
| CPTRA_MBOX_VALID_AXI_USER\[4:0\]\[31:0\] | 5 registers for programming AXI_USER values that are considered valid for accessing the mailbox protocol. Requests with AXI_USER attributes that are not in this list will return an AXI error response. |
| CPTRA_MBOX_AXI_USER_LOCK\[4:0\]          | 5 registers, bit 0 of each locks the corresponding VALID_AXI_USER register and marks it VALID.                                                                                                           |

### Parameter override

Another option for limiting access to the mailbox peripheral are the integration time parameters that override the programmable AXI_USER registers. At integration time, the CPTRA\_SET\_MBOX\_AXI\_USER\_INTEG parameters can be set to 1 which enables the corresponding CPTRA\_MBOX\_VALID\_AXI\_USER parameters to override the programmable register.

*Table 16: AXI_USER Parameter definition*

| Parameter                          | Description                                                                                                                            |
| :--------- | :--------- |
| CPTRA_SET_MBOX_AXI_USER_INTEG\[4:0\] | Setting to 1 enables the corresponding CPTRA_MBOX_VALID_AXI_USER parameter.                                                              |
| CPTRA_MBOX_VALID_AXI_USER\[4:0\]     | Value to override programmable AXI_USER register at integration time if corresponding CPTRA_SET_MBOX_AXI_USER_INTEG parameter is set to 1. |

## Caliptra mailbox protocol

After the SoC side has written the EXECUTE register, the mailbox sends an interrupt to the microcontroller.

The microcontroller reads the COMMAND and DLEN registers, as well as the data populated in the mailbox.

The microcontroller can signal back to SoC through functional registers, and populate COMMAND, DLEN, and MAILBOX as well.

## Caliptra mailbox errors

Mailbox is responsible for only accepting writes from the device that requested and locked the mailbox.

If the SoC violates this protocol, the mailbox flags a protocol violation and enters an error state. Two protocol violations are detected:
1. Access without lock: Writes to any mailbox register by SoC or reads from the dataout register, without having first acquired the lock, are a violation.
    1. If any agent currently has the lock, accesses by agents other than the one holding the lock are ignored.
    2. If no agent currently has the lock, the violation results in a flagged error.
2. 	Out of order access: SoC must follow the rules for the sender and receiver protocol that define access ordering and progression for a mailbox command.
    1. If, after acquiring the lock, an SoC agent performs any register write (or read from the dataout register) outside of the prescribed ordering, this is a flagged violation.
    2. Such access by any SoC agent that does not have the lock is ignored.

After a mailbox protocol violation is flagged, it is reported to the system in several ways:
* The mailbox FSM enters the ERROR state in response to an out of order access violation, and the new FSM state is readable via the mailbox status register. The LOCK value is preserved on entry to the ERROR state. The access without lock violation does not result in a state change. After entering the ERROR state, the mailbox may only be restored to the IDLE state by:
    * System reset
    * Write to the force unlock register by firmware inside Caliptra (via internal bus)

    Either of these mechanisms will also clear the mailbox LOCK.
* Mailbox protocol violations are reported as fields in the HW ERROR non-fatal register. These events also cause assertion of the cptra\_error\_non\_fatal interrupt signal to SoC. Upon detection, SoC may acknowledge the error by clearing the error field in this register via bus write.
* Mailbox protocol violations generate an internal interrupt to the Caliptra microcontroller.  Caliptra firmware is aware of the protocol violation.

The following table describes AXI transactions that cause the Mailbox FSM to enter the ERROR state, given that the register “mbox\_user” contains the value of the AXI USER that was used to originally acquire the mailbox lock.

*Table 17: Mailbox protocol error trigger conditions*

| FSM state         | SoC HAS LOCK | AXI USER eq mbox_user | Error state trigger condition                                                        |
| :--------- | :--------- | :--------- | :--------- |
| MBOX_RDY_FOR_CMD  | 1            | true                    | Read from mbox_dataout. Write to any register other than mbox_cmd.                    |
| MBOX_RDY_FOR_CMD  | 1            | false                   | \-                                                                                   |
| MBOX_RDY_FOR_CMD  | 0            | \-                      | \-                                                                                   |
| MBOX_RDY_FOR_DLEN | 1            | true                    | Read from mbox_dataout. Write to any register other than mbox_dlen.                   |
| MBOX_RDY_FOR_DLEN | 1            | false                   | \-                                                                                   |
| MBOX_RDY_FOR_DLEN | 0            | \-                      | \-                                                                                   |
| MBOX_RDY_FOR_DATA | 1            | true                    | Read from mbox_dataout. Write to any register other than mbox_datain or mbox_execute. |
| MBOX_RDY_FOR_DATA | 1            | false                   | \-                                                                                   |
| MBOX_RDY_FOR_DATA | 0            | \-                      | \-                                                                                   |
| MBOX_EXECUTE_UC   | 1            | true                    | Read from mbox_dataout. Write to any register.                                        |
| MBOX_EXECUTE_UC   | 1            | false                   | \-                                                                                   |
| MBOX_EXECUTE_UC   | 0            | \-                      | \-                                                                                   |
| MBOX_EXECUTE_SOC  | 1            | true                    | Write to any register other than mbox_execute.                                       |
| MBOX_EXECUTE_SOC  | 1            | false                   | \-                                                                                   |
| MBOX_EXECUTE_SOC  | 0            | true/false\*            | Write to any register other than mbox_status.                                        |

\* mbox\_user value is not used when Caliptra has lock and is sending a Caliptra to SoC mailbox operation.

# SoC SHA acceleration block

## Overview

The SHA acceleration block is in the SoC interface. The SoC can access the accelerator’s hardware API and stream data to be hashed over the AXI interface.

SHA acceleration block uses a similar protocol to the mailbox, but has its own dedicated registers. Caliptra is the only permitted user of SHA acceleration, either in streaming mode (via AXI) or in mailbox mode. Use of the SHA acceleration block over AXI is only available in Caliptra Subsystem, and is only available to Caliptra, which will access it via the AXI DMA block. The SHA accelerator checks the AXI AxUSER signal to block any access that originates from an agent other than Caliptra's AXI DMA.

SHA\_LOCK register is set on read. A read of 0 indicates the SHA was unlocked and will now be locked for the requesting user.

SHA\_MODE register sets the mode of operation for the SHA.

See the Hardware specification for additional details.
* 2’b00 - SHA384 streaming mode
* 2’b01 - SHA512 streaming mode
* 2’b10 - SHA384 mailbox mode (Caliptra only, invalid for SoC requests)
* 2’b11 - SHA512 mailbox mode (Caliptra only, invalid for SoC requests)

## SoC Sender Protocol

**Sending data to the SHA accelerator:**
1. Requester queries the accelerator by reading the SHA\_LOCK control register.
    * If SHA\_LOCK returns 0, SHA\_LOCK is granted and is set to 1.
    * If SHA\_LOCK returns 1, it is locked for another device.
2. Requester writes the SHA\_MODE register to the appropriate mode of operation.
3. Requester writes the data length in bytes to the SHA\_DLEN register.
4. Requester writes data packets to the SHA\_DATAIN register until SHA\_DLEN bytes are written.
5. Requester writes the SHA\_EXECUTE register, this indicates that it is done streaming data.
6. Requesters can poll the SHA\_STATUS register for the VALID field to be asserted.
7. Once VALID is asserted, the completed hash can be read from the SHA\_DIGEST register.
8. Requester must write 1 to the LOCK register to release the lock.

# TRNG REQ HW API

For SoCs integrating Caliptra core without Subsystem (i.e., passive mode) that choose not to instantiate Caliptra’s internal TRNG, Caliptra provides a TRNG REQ HW API.

**While the use of this API is convenient for early enablement, the current
Caliptra hardware is unable to provide the same security guarantees with an
external TRNG. The internal TRNG is recommended at a minimum, and required in Subsystem mode. In particular, it is highly advisable to instantiate an internal
TRNG if ROM glitch protection is important.**

1. Caliptra asserts TRNG\_REQ wire (this may be because Caliptra’s internal hardware or firmware made the request for a TRNG).
2. SoC writes the TRNG architectural registers.
3. SoC write a done bit in the TRNG architectural registers.
4. Caliptra deasserts TRNG\_REQ.

Having an interface that is separate from the SoC mailbox ensures that this request is not intercepted by any SoC firmware agents (which communicate with SoC mailbox). It is a requirement for FIPS compliance that this TRNG HW API is always handled by SoC hardware gasket logic (and not some SoC ROM or firmware code). SoC implementations of this gasket logic must guarantee that only one AXI agent has access to the Caliptra TRNG REQ HW API.

Access to TRNG DATA register is controlled by TRNG VALID AXI USER. SoC can program the TRNG VALID AXI USER and lock the register using TRNG\_AXI\_USER\_LOCK[LOCK]. This ensures that TRNG DATA register is read-writeable by only the AXI USER programmed into the TRNG\_VALID\_AXI\_USER register. If the CPTRA\_TRNG\_AXI\_USER\_LOCK.LOCK is set to ‘0, then any agent can write to the TRNG DATA register. If the lock is set to ‘1, only an agent whose AXI USER matches TRNG\_VALID\_AXI\_USER can write to TRNG DATA. It is strongly recommended that these AXI USER registers are either set at integration time through integration parameters or be programmed by the SoC ROM before any mutable FW or ROM patches are absorbed. If integrators do not use these registers to filter agent access to the TRNG REQ HW API, then the SoC implementation must allow no more than one AXI agent in total to access Caliptra's SoC interface.

The ROM and firmware currently time out on the TRNG interface after 250,000
attempts to read a DONE bit. This bit is set in the architectural registers, as
referenced in 3 in the preceding list.

# Internal TRNG

## TRNG self-test ROM configuration

The internal TRNG is configured by the ROM to extract entropy used to
initialize Control Flow Integrity (CFI) countermeasures. Since the ROM does not
use entropy for any cryptographic operations, the TRNG self-tests are not
configured for FIPS compliance, but rather to ensure that the quality of the
entropy output is sufficient for ROM operation.

The default self-test parameters are provided to the ROM via the
`CPTRA_iTRNG_ENTROPY_CONFIG_0`, `CPTRA_iTRNG_ENTROPY_CONFIG_1`, and
`CPTRA_iTRNG_ENTROPY_CONFIG_2` registers (`CPTRA_iTRNG1_ENTROPY_CONFIG_*` for
the secondary entropy source).

> Previous versions of `entropy_src` multiplied the FIPS mode window
> size (`HEALTH_TEST_WINDOWS.FIPS_WINDOW`) by 4 in single-bit mode
> (`CONF.RNG_BIT_ENABLE` enabled). This is no longer the case: in FIPS mode
> and single-bit mode, the window size is now used as is. A window size
> programmed in `CPTRA_iTRNG_ENTROPY_CONFIG_2.fips_window_size` based on the
> old behavior now results
> in a window that is 4 times smaller. For example, a value of 256 that
> previously resulted in a 1024-bit window now results in a 256-bit window.
>
> In multi-channel mode, the FIPS mode window size is unchanged. In boot-time
> / bypass mode, the window (`HEALTH_TEST_WINDOWS.BYPASS_WINDOW`) is given in
> bits over all tested lines (previously in symbols), so single-bit mode still
> tests 4 times as many samples as multi-channel mode.

The ROM configures self tests with the following parameters.

### Adaptive test

The ROM configures the Adaptive Proportion test (`ADAPTP`) in single-bit mode
and the Adaptive Proportion Symbol test (`ADAPTPS`) in multi-channel mode. The
test that is not used is left at its reset value, which never fails.

Single-bit mode (`CPTRA_iTRNG_ENTROPY_CONFIG_2.single_bit_mode` = 1), if the
high and low thresholds provided in `CPTRA_iTRNG_ENTROPY_CONFIG_0` are
non-zero:

`entropy_src.ADAPTP_HI_THRESHOLD` = `CPTRA_iTRNG_ENTROPY_CONFIG_0.high_threshold`\
`entropy_src.ADAPTP_LO_THRESHOLD` = `CPTRA_iTRNG_ENTROPY_CONFIG_0.low_threshold`\
`entropy_src.ADAPTPS_THRESHOLD` = 0xFFFF (reset value)

Otherwise, the ROM will use 75% and 25% of `N` for the default high and low
thresholds, where `N` is the number of bits over which the count of the
Adaptive Proportion test is taken (see the Adaptive Proportion test in the
[hardware specification](CaliptraHardwareSpecification.md#adaptive-proportion-test)).
In single-bit mode, `N` is equal to the window size configured in
`CPTRA_iTRNG_ENTROPY_CONFIG_2.fips_window_size`.

`entropy_src.ADAPTP_HI_THRESHOLD` = $3 * (N / 4)$ \
`entropy_src.ADAPTP_LO_THRESHOLD` = $N / 4$

Multi-channel mode (`CPTRA_iTRNG_ENTROPY_CONFIG_2.single_bit_mode` = 0), if
the high threshold provided in `CPTRA_iTRNG_ENTROPY_CONFIG_0` is non-zero
(the low threshold is not used and must be 0):

`entropy_src.ADAPTPS_THRESHOLD` = `CPTRA_iTRNG_ENTROPY_CONFIG_0.high_threshold`\
`entropy_src.ADAPTP_HI_THRESHOLD` = 0xFFFF (reset value)\
`entropy_src.ADAPTP_LO_THRESHOLD` = 0x0000 (reset value)

Otherwise, the ROM uses a default `ADAPTPS_THRESHOLD`. Refer to the Caliptra
ROM Specification for the default value.

It is strongly recommended to avoid using the default values.

### Repetition count test

Caliptra supports two implementations of the repetition count test, one that
counts repetitions per physical noise source (REPCNT); and, another
that counts repetitions at the symbol level (REPCNTS). The ROM configures
REPCNT in single-bit mode and REPCNTS in multi-channel mode. The test that is
not used is left at its reset value, which never fails.

The self-test is configured as follows if the `CPTRA_iTRNG_ENTROPY_CONFIG_1`
register is not zero.

Single-bit mode (`CPTRA_iTRNG_ENTROPY_CONFIG_2.single_bit_mode` = 1):

`entropy_src.REPCNT_THRESHOLD` = `CPTRA_iTRNG_ENTROPY_CONFIG_1.repetition_count`\
`entropy_src.REPCNTS_THRESHOLD` = 0xFFFF (reset value)

Multi-channel mode (`CPTRA_iTRNG_ENTROPY_CONFIG_2.single_bit_mode` = 0):

`entropy_src.REPCNTS_THRESHOLD` = `CPTRA_iTRNG_ENTROPY_CONFIG_1.repetition_count`\
`entropy_src.REPCNT_THRESHOLD` = 0xFFFF (reset value)

Otherwise, the ROM will use a default value configuration (refer to the
Caliptra ROM Specification for the default value in multi-channel mode):

`entropy_src.REPCNT_THRESHOLD` = 41

It is strongly recommended to avoid using the default values.

### Recommended TRNG self-test thresholds

The thresholds should be tuned to match the entropy estimate of the
noise source (H), which is calculated by applying a NIST-approved entropy
estimate calculation against raw entropy extracted from the target silicon.

> Choosing a noise-source model: A single window size (`FIPS_WINDOW`)
> drives every health test and the conditioner. An integrator therefore needs
> to select one of the following models:
>
> * One 4-bit symbol source: the 4 lines are treated as a single non-binary
>   noise source, tested with `ADAPTPS` and `REPCNTS` over the window size
>   defined by NIST SP 800-90B for non-binary noise sources (512 samples).
> * Single-bit mode: one selected line is treated as a binary noise source,
>   tested with `ADAPTP` and `REPCNT` over the window size defined by
>   NIST SP 800-90B for binary noise sources (1024 samples).
>
> Treating the 4 lines as independent binary noise sources requires an
> additional justification, see the recommended configuration in the
> [hardware specification](CaliptraHardwareSpecification.md#recommended-configuration).

#### Configuring the health tests for the selected model

`entropy_src` knows the operating mode only through `CONF.RNG_BIT_ENABLE`
(single-bit mode or multi-channel mode). All health tests are always active.
A test is effectively disabled by leaving its threshold at the reset value,
which never fails: 0xFFFF for the high and count thresholds, and 0x0 for the
low thresholds.

* Single-bit mode (`CONF.RNG_BIT_ENABLE` enabled): configure the
  `REPCNT_THRESHOLD`, `ADAPTP_HI_THRESHOLD` and `ADAPTP_LO_THRESHOLD`, and
  leave the `REPCNTS_THRESHOLD` and `ADAPTPS_THRESHOLD` at their reset values.
  Only the selected line is then tested, by the Repetition Count test and the
  Adaptive Proportion test.
* Symbol mode (`CONF.RNG_BIT_ENABLE` disabled): configure the
  `REPCNTS_THRESHOLD` and `ADAPTPS_THRESHOLD`, and leave the
  `REPCNT_THRESHOLD`, `ADAPTP_HI_THRESHOLD` and `ADAPTP_LO_THRESHOLD` at their
  reset values, so that the per-line Repetition Count and Adaptive Proportion
  tests are effectively disabled.

Integrators therefore need to select the window size and configure the health
test thresholds consistently with the selected operating mode.

> Important: It is important to note that the TRNG only produces a seed after
> the health tests have passed. The conditioner absorbs the samples of every
> window, but a 384 bit seed is only produced after a window has passed the
> health tests (two consecutive windows for the startup seed). If health test
> failures reach the configured alert threshold, the TRNG stops producing
> seeds and raises an alert. Therefore, the ROM may stall if the
> self-test thresholds are too aggressive or if the values are misconfigured.
> To avoid boot stall issues, it is strongly recommended to characterize
> the noise source on target silicon and select reliable test parameters.
> The ROM only needs to provide sufficient entropy for countermeasures,
> so FIPS-level checks can be performed later, in a less boot-timing-sensitive
> stage.

The following sections illustrate the self-test parameter configuration. The
`entropy_src` block provides additional tests, but Caliptra's ROM focuses
primarily on the adaptive and repetition count (REPCNT) tests. All other tests
are left with their reset value configuration, which is equivalent to running
the test with the most permissive settings.

### Test parameters

The variable names are as defined in NIST SP 800-90B.

$α = 2^{-40}$ (recommended)\
$H = 0.5$ (example, implementation specific)\
$N = 2048$ (example, bits over which the adaptive test count is taken, see
below)

### Adaptive proportion test

The ROM clears `entropy_src.CONF.THRESHOLD_SCOPE`, so the adaptive proportion
test scores the RNG lanes individually. The following example treats one lane
as a binary stream, counting the occurrences of '1's over the window. `N` is
the number of bits over which this count is taken, as defined for the
Adaptive Proportion test in the
[hardware specification](CaliptraHardwareSpecification.md#adaptive-proportion-test):
with `THRESHOLD_SCOPE` cleared, `N` is equal to the window size configured in
`CPTRA_iTRNG_ENTROPY_CONFIG_2.fips_window_size`. The
example uses a window size of 2048 samples.

> Note: The `critbinom` function (critical binomial distribution function) is
> implemented by most spreadsheet applications.

The test fails if the count of '1's is greater than or equal to the high
threshold or less than or equal to the low threshold, i.e. if either the '1's
or the '0's reach the cutoff value $C$:

$C = 1 + critbinom(N, 2^{-H}, 1 - α)$\
$C = 1 + critbinom(2048, 2^{-0.5}, 1 - 2^{-40})$\
$C = 1591$

`CPTRA_iTRNG_ENTROPY_CONFIG_0.high_threshold` =  $C$ = 1591

`CPTRA_iTRNG_ENTROPY_CONFIG_0.low_threshold` =  $N - C$ = 457

### Adaptive proportion symbol test

This version of `entropy_src` adds the Adaptive Proportion Symbol test
(`ADAPTPS`). Together with the Repetition Count Symbol test (`REPCNTS`), the
RTL supports the symbol test requirements of FIPS: both approved
continuous health tests of NIST SP 800-90B, the Repetition Count test
(Section 4.4.1) and the Adaptive Proportion test (Section 4.4.2), can be run
on 4-bit symbols.

`ADAPTPS` is the Adaptive Proportion test of NIST SP 800-90B (Section 4.4.2)
for non-binary noise sources: in multi-channel mode, the 4
lines are treated together as a single noise source producing 4-bit symbols.
The test takes the first symbol of the window and counts how often it occurs
within the window.

The window size and the cutoff are derived as follows:

* Window size: in multi-channel mode, each sample is a 4-bit symbol, so the
  window covers window size symbols (see
  [Test windows](CaliptraHardwareSpecification.md#test-windows)). The window
  size is set to the window size defined by NIST SP 800-90B for non-binary
  noise sources.
* Cutoff: $C = 1 + critbinom(W, 2^{-H}, 1 - α)$, with $W$ = window size and
  $H$ the min-entropy per 4-bit symbol. The test fails if the count reaches
  `ADAPTPS_THRESHOLD`, so `entropy_src.ADAPTPS_THRESHOLD` = $C$.

### Repetition count threshold

The repetition count test as configured in the ROM makes no FIPS compliance
claims due to the fact that counts are aggregated for each individual bit.
This results in a less restrictive threshold as the test will wait for 4x more
repetitions before failing. From an entropy quality perspective, this is
deemed acceptable for the current Caliptra release.

$$
\begin{aligned}
& RcThresh = \frac{-log_2(α)}{H} + 1 \\
& RcThresh = \frac{40}{H} + 1 \\
& RcThresh = 81
\end{aligned}
$$

`CPTRA_iTRNG_ENTROPY_CONFIG_1.repetition_count` = `RcThresh` = 81

### FIPS Compliance

Caliptra 1.x and 2.0 do not make any FIPS conformance claims on the self-tests
configured by the ROM and executed by the internal TRNG. This is due to the
test configuration. See previous sections for more details.

The `entropy_src` RTL supports the symbol test requirements of FIPS through
the Adaptive Proportion Symbol test (`ADAPTPS`) and the Repetition Count
Symbol test (`REPCNTS`), see
[Adaptive proportion symbol test](#adaptive-proportion-symbol-test).

## entropy_src register changes between Caliptra 2.1 and 2.2.0

Caliptra 2.2.0 updates `entropy_src` to a newer OpenTitan version. This changes
the `entropy_src` register map.

### Removed registers

The threshold registers of 2.1 had a `FIPS_THRESH` and a `BYPASS_THRESH`
field. In 2.2.0, each test has a single threshold register that is used in FIPS
mode and in bypass mode. The watermark registers of 2.1 are replaced by
`HT_WATERMARK`, which shows the watermark of the health test selected in
`HT_WATERMARK_NUM`.

| Register (2.1)          | Replacement in 2.2.0                       |
| :---------------------- | :----------------------------------------- |
| `REPCNT_THRESHOLDS`     | `REPCNT_THRESHOLD`                         |
| `REPCNTS_THRESHOLDS`    | `REPCNTS_THRESHOLD`                        |
| `ADAPTP_HI_THRESHOLDS`  | `ADAPTP_HI_THRESHOLD`                      |
| `ADAPTP_LO_THRESHOLDS`  | `ADAPTP_LO_THRESHOLD`                      |
| `BUCKET_THRESHOLDS`     | `BUCKET_THRESHOLD`                         |
| `MARKOV_HI_THRESHOLDS`  | `MARKOV_HI_THRESHOLD`                      |
| `MARKOV_LO_THRESHOLDS`  | `MARKOV_LO_THRESHOLD`                      |
| `EXTHT_HI_THRESHOLDS`   | `EXTHT_HI_THRESHOLD`                       |
| `EXTHT_LO_THRESHOLDS`   | `EXTHT_LO_THRESHOLD`                       |
| `REPCNT_HI_WATERMARKS`  | `HT_WATERMARK` with `HT_WATERMARK_NUM` = 0 |
| `REPCNTS_HI_WATERMARKS` | `HT_WATERMARK` with `HT_WATERMARK_NUM` = 1 |
| `ADAPTP_HI_WATERMARKS`  | `HT_WATERMARK` with `HT_WATERMARK_NUM` = 2 |
| `ADAPTP_LO_WATERMARKS`  | `HT_WATERMARK` with `HT_WATERMARK_NUM` = 3 |
| `EXTHT_HI_WATERMARKS`   | `HT_WATERMARK` with `HT_WATERMARK_NUM` = 8 |
| `EXTHT_LO_WATERMARKS`   | `HT_WATERMARK` with `HT_WATERMARK_NUM` = 9 |
| `BUCKET_HI_WATERMARKS`  | `HT_WATERMARK` with `HT_WATERMARK_NUM` = 5 |
| `MARKOV_HI_WATERMARKS`  | `HT_WATERMARK` with `HT_WATERMARK_NUM` = 6 |
| `MARKOV_LO_WATERMARKS`  | `HT_WATERMARK` with `HT_WATERMARK_NUM` = 7 |

### Added registers

| Register              | Description                                                        |
| :-------------------- | :----------------------------------------------------------------- |
| `THRESHOLD_ONEWAY`    | When set to True, the threshold registers can only be tightened.   |
| `REPCNT_THRESHOLD`    | Repetition Count test threshold                                    |
| `REPCNTS_THRESHOLD`   | Repetition Count Symbol test threshold                             |
| `ADAPTP_HI_THRESHOLD` | Adaptive Proportion test high threshold                            |
| `ADAPTP_LO_THRESHOLD` | Adaptive Proportion test low threshold                             |
| `ADAPTPS_THRESHOLD`   | Adaptive Proportion Symbol test threshold (new test)               |
| `BUCKET_THRESHOLD`    | Bucket test threshold                                              |
| `MARKOV_HI_THRESHOLD` | Markov test high threshold                                         |
| `MARKOV_LO_THRESHOLD` | Markov test low threshold                                          |
| `EXTHT_HI_THRESHOLD`  | External health test high threshold                                |
| `EXTHT_LO_THRESHOLD`  | External health test low threshold                                 |
| `HT_WATERMARK_NUM`    | Selects the health test whose watermark is shown in `HT_WATERMARK` |
| `HT_WATERMARK`        | Watermark of the selected health test                              |
| `ADAPTPS_TOTAL_FAILS` | Total failures of the Adaptive Proportion Symbol test              |

### Changed fields

| Register              | Field                          | 2.1                    | 2.2.0                                                                              |
| :-------------------- | :----------------------------- | :--------------------- | :--------------------------------------------------------------------------------- |
| `ALERT_TEST`          | `REGWEN`                       | -                      | [31], RW0C, reset 1. Once cleared, writes to `ALERT_TEST` are ignored until reset. |
| `HEALTH_TEST_WINDOWS` | `BYPASS_WINDOW`                | In symbols, reset 0x60 | In bits over all tested lines, reset 0x180                                         |
| `ALERT_FAIL_COUNTS`   | `ADAPTPS_FAIL_COUNT`           | -                      | [19:16]                                                                            |
| `RECOV_ALERT_STS`     | `THRESHOLD_ONEWAY_FIELD_ALERT` | -                      | [4]                                                                                |


### Behavioral changes

* Thresholds: one threshold per test is used in FIPS mode and in bypass mode.
  The thresholds have to be set for the window of the mode that is used.
* Threshold one-way behavior: in 2.1, the thresholds could only be tightened.
  In 2.2.0, this is only the case once `THRESHOLD_ONEWAY` is set.
* `FIPS_WINDOW` in single-bit mode: in 2.1, the window size was multiplied by
  4 in single-bit mode. In 2.2.0, it is used as is (see the note at the
  beginning of this chapter).
* Adaptive Proportion Symbol test: new test (`ADAPTPS`), see
  [Adaptive proportion symbol test](#adaptive-proportion-symbol-test).
* Repetition Count tests: the first sample after enable now counts as one
  (2.1: one too high for a stream starting with zeros).
* Adaptive Proportion test: fails if the count of '1's is greater than or
  equal to `ADAPTP_HI_THRESHOLD` or less than or equal to
  `ADAPTP_LO_THRESHOLD` (2.1: greater than / less than), so the thresholds are
  $C$ and $N - C$ (2.1: $C - 1$ and $N - C + 1$). An `ADAPTP_LO_THRESHOLD` of 0
  disables the low check.

# SRAM implementation

## Overview

SRAMs are instantiated at the SoC level. Caliptra provides the interface to export SRAMs from internal components.

SRAM repair logic (for example, BIST) and its associated fuses, which are proprietary to companies and their methodologies, is implemented external to the Caliptra boundary.

SRAMs must NOT go through BIST or repair flows across a “warm reset”. SoC shall perform SRAM repair during a powergood cycling event ("cold reset") and only prior to deasserting cptra\_rst\_b. During powergood cycling events, SoC shall also initialize all entries in the SRAM to a 0 value, prior to deasserting caliptra\_rst\_b.

Mailbox SRAM is implemented with ECC protection. Data width for the mailbox is 32-bits, with 7 parity bits for a Hamming-based SECDED (single-bit error correction and double-bit error detection).

## RISC-V internal memory export

To support synthesis flexibility and ease memory integration to various fabrication processes, all SRAM blocks inside the RISC-V core are exported to an external location in the testbench. A single unified interface connects these memory blocks to their parent logic within the RISC-V core. Any memory implementation may be used to provide SRAM functionality in the external location in the testbench, provided the implementation adheres to the interface requirements connected to control logic inside the processor. Memories behind the interface are expected to be implemented as multiple banks of SRAM, from which the RISC-V processor selects the target using an enable vector. The I-Cache has multiple ways, each containing multiple banks of memory, but I-Cache is disabled in Caliptra and this may be removed for synthesis.

The following memories are exported:
* Instruction Closely-Coupled Memory (ICCM)
* Data Closely Coupled Memory (DCCM)

Table 7 indicates the signals contained in the memory interface. Direction is relative to the exported memory wrapper that is instantiated outside of the Caliptra subsystem (that is, from the testbench perspective).

## SRAM timing behavior
* [Writes] Input wren signal is asserted simultaneously with input data and address. Input data is stored at the input address 1 clock cycle later.
* [Reads] Input clock enable signal is asserted simultaneously with input address. Output data is available 1 clock cycle later from a flip-flop register stage.
* [Writes] Input wren signal is asserted simultaneously with input data and address. Data is stored at the input address 1 clock cycle later.

The following figure shows the SRAM interface timing.

*Figure: SRAM interface timing*

![](./images/Caliptra_SRAM_interface_timing.png)

## SRAM parameterization

Parameterization for ICCM/DCCM memories is derived from the configuration of the VeeR RISC-V core that has been selected for Caliptra integration. Parameters defined in the VeeR core determine signal dimensions at the Caliptra top-level interface and drive requirements for SRAM layout. For details about interface parameterization, see the [Interface](#interface) section. Complete configuration parameters of the RISC-V Core may be found in [common_defines.sv](../src/riscv_core/veer_el2/rtl/common_defines.sv). The following table explains some parameters that are used to derive interface signal widths for exported RISC-V SRAM signals.

*Table 18: SRAM parameterization*

| Parameter       | Description |
| :--------- | :--------- |
| ICCM_ENABLE     | Configures ICCM to be present in VeeR core.                                                                               |
| ICCM_NUM_BANKS  | Determines the number of physical 39-bit (32-bit data + 7-bit ECC) SRAM blocks that are instantiated in the ICCM.         |
| ICCM_INDEX_BITS | Address bit width for each ICCM Bank that is instantiated.                                                                |
| ICCM_SIZE       | Capacity of the ICCM in KiB. Total ICCM capacity in bytes is given by 4 \* ICCM_NUM_BANKS \* 2<sup>ICCM_INDEX_BITS</sup>. |
| DCCM_ENABLE     | Configures DCCM to be present in VeeR core.                                                                               |
| DCCM_NUM_BANKS  | Determines the number of physical 39-bit (32-bit data + 7-bit ECC) SRAM blocks that are instantiated in the DCCM.         |
| DCCM_INDEX_BITS | Address bit width for each DCCM Bank that is instantiated.                                                                |
| DCCM_SIZE       | Capacity of the DCCM in KiB. Total DCCM capacity in bytes is given by 4 \* DCCM_NUM_BANKS \* 2<sup>DCCM_INDEX_BITS</sup>. |

## Example SRAM machine check reliability integration

This section describes an example implementation of integrator machine check reliability.

This example is applicable to scenarios where an integrator may need control of or visibility into SRAM errors for purposes of reliability or functional safety. In such cases, integrators may introduce additional layers of error injection, detection, and correction logic surrounding SRAMs. The addition of such logic is transparent to the correct function of Caliptra, and removes integrator dependency on Caliptra for error logging or injection.

Note that the example assumes that data and ECC codes are in non-deterministic bit-position in the exposed SRAM interface bus. Accordingly, redundant correction coding is shown in the integrator level logic (i.e., integrator\_ecc(caliptra\_data, caliptra\_ecc)). If the Caliptra data and ECC are deterministically separable at the Caliptra interface, the integrator would have discretion to store the ECC codes directly and calculate integrator ECC codes for the data alone.

*Figure: Example machine check reliability implementation*

![](./images/Caliptra_machine_reliability.png)

### Error detection and logging

1. Caliptra IP shall interface to ECC protected memories.
2. Caliptra IP calculates and applies its own ECC code, which produces a total of 39-bit data written to external or INTEGRATOR instantiated SRAMs.
3. Each 39-bit bank memory internally calculates 8-bit ECC on a write and stores 47 bits of data with ECC into SRAM.
4. On read access syndrome is calculated based on 39-bit data.
5. If parity error is detected and syndrome is valid, then the error is deemed single-bit and correctable.
6. If no parity error is detected but syndrome == 0 or the syndrome is invalid, the error is deemed uncorrectable.
7. On both single and double errors, the read data is modified before being returned to Caliptra.
8. Since single-bit errors shall be corrected through INTEGRATOR instantiated logic, Caliptra never sees single-bit errors from SRAM.
9. Double-bit or uncorrectable errors would cause unpredictable data to be returned to Caliptra. Since this condition shall be detected and reported to MCRIP, there is no expectation that Caliptra will operate correctly after a double error.
10. On detection, single errors are reported as transparent to MCRIP, double errors are reported as fatal.
11. Along with error severity, MCRIP logs physical location of the error.
12. After MCRIP logs an error, it has a choice to send out in-band notification to an external agent.
13. MCRIP logs can be queried by SoC software.

### Error injection

1. MCRIP supports two error injection modes: intrusive and non-intrusive.
2. Intrusive error injection:
    1. Can force a single or double error to be injected, which would result in incorrect data to be returned on read access.
    2. The intrusive error injection mode is disabled in Production fused parts via Security State signal.
3. Non-intrusive error injection:
    1. Allows external software to write into MCRIP error log registers.
    2. The non-intrusive error injection does not interfere with the operation of memories.
    3. The non-intrusive error injection is functional in Production fused parts.

### Caliptra error handling flow

1. Any implementation of error and recovery flows must adhere to the error handling requirements specified in [Caliptra.md](https://github.com/chipsalliance/Caliptra/blob/main/doc/Caliptra.md#error-reporting-and-handling)
2. SoC level reporting and handling of fatal & non-fatal errors is product-specific architecture, outside the scope of Caliptra core definition. For example, a CPU and a PCIe device may handle fatal and non-fatal errors differently.

# SoC integration requirements

The following table describes SoC integration requirements.

For additional information, see [Caliptra assets and threats](https://github.com/chipsalliance/Caliptra/blob/main/doc/Caliptra.md#caliptra-assets-and-threats).

*Table 19: SoC integration requirements*

| Category | Requirement | Rationale |
| :--------- | :--------- | :--------- |
| Dev-Keys-1                      | SoC backend flows shall generate obfuscation and CSR HMAC key with appropriate NIST compliance as dictated in the Caliptra RoT specification.                                                                                                                                                                        | Required by Caliptra threat model |
| Dev-Keys-2                      | SoC backend flows shall ECO the CSR HMAC signing key before tapeout. If not driven through PUF, SoC backend flows shall ECO the obfuscation key before tapeout.                                                                                                                                                      | Required by Caliptra threat model |
| Dev-Keys-3*                     | SoC backend flows should rotate obfuscation and CSR HMAC signing keys for each project.                                                                                                                                                                                                                              | Required by Caliptra threat model |
| Dev-Keys-4                      | The obfuscation and CSR HMAC keys shall not be accessible (readable or modifiable) to firmware or any on-chip non-Caliptra entities, including preventing oracle attacks. The keys shall not be on any scannable path.                                                                                               | Required by Caliptra threat model |
| Dev-Keys-5*                     | SoC backend flows shall not insert obfuscation and CSR HMAC key flops into the scan chain.                                                                                                                                                                                                                           | Required by Caliptra threat model |
| Dev-Keys-6*                     | For defense in depth, obfuscation and CSR HMAC key flops must not be on the scan chain. <br> Remove the following signals from the scan chain: <br> cptra\_scan\_mode\_Latched\_d <br> cptra\_scan\_mode\_Latched\_f <br> field\_storage.internal\_obf\_key <br> cptra_csr_hmac_key_reg                              | Required by Caliptra threat model |
| Dev-Keys-7                      | SoC shall implement protections for obfuscation and CSR HMAC key generation logic and protect against debug/sw/scandump visibility.<br>1. Any flops outside of Caliptra that store keys or parts of the keys must be excluded from scandump.<br>2. SoC shall ensure that the obfuscation key is sent only to Caliptra through HW wires, and it is not visible anywhere outside of Caliptra. | Required by Caliptra threat model |
| Obf-Key-1                       | The obfuscation key shall be generated using a method that ensures 256 bits of entropy, such as an ESV certified entropy source or an on-die Physically Unclonable Function (PUF) that is compliant with industry standards.                                                                                         | Required by Caliptra threat model |
| Obf-Key-2                       | SoC shall ensure that obfuscation key is available (and wires are stable) before Caliptra reset is de-asserted.                                                                                                                                                                                                      | Required by Caliptra threat model and Functional Requirement |
| Obf-Key-3                       | Rotation of the obfuscation key (if not driven through PUF) between silicon steppings of a given product (for example, A0 vs. B0 vs. PRQ stepping) is dependent on company-specific policies.                                                                                                                        | Required by Caliptra threat model |
| DFT-1                           | Before scan is enabled (separate signal that SoC implements on scan insertion), SoC shall set Caliptra's scan\_mode indication to '1 for 5,000 clocks to allow secrets/assets to be flushed.                                                                                                                         | Required by Caliptra threat model                |
| DFT-2*                          | If connected, Caliptra’s TAP should be a TAP endpoint.                                                                                                                                                                                                                                                               | Functional Requirement                           |
| DFD-1                           | Integrators shall not connect Caliptra's exposed RISC-V trace ports to any SoC logic. These ports are unvalidated and any implications to the SoC logic due to connecting these signals have not been analyzed.                                                                                                      | Required by Caliptra threat model                |
| Mbox-1                          | SoC should provide an access path between the mailbox and the application CPU complex on SoCs with such complexes (for example, Host CPUs and Smart NICs).                                                                                                                                                           | Required for Project Kirkland and TDISP TSM      |
| Fuses-1                         | SoC shall burn non-field fuses during manufacturing. All *Caliptra Core* fuses must be implemented as described in the [fuse map table](https://github.com/chipsalliance/Caliptra/blob/main/doc/Caliptra.md#fuse-map). Fuses used for *Subsystem* are optional outside of the subsystem context.                     | Required by Caliptra threat model                |
| Fuses-2                         | SoC shall expose an interface for burning field fuses. Protection of this interface is the SoC vendor’s responsibility.                                                                                                                                                                                              | Required by Caliptra threat model                |
| Fuses-3                         | SoC shall write fuse registers and fuse done via immutable logic or ROM code.                                                                                                                                                                                                                                        | Required by Caliptra threat model                |
| Fuses-4                         | SoC shall expose an API for programming Field Entropy as described in the architecture documentation. SoC shall ensure that Field Entropy can only be programmed via this API and shall explicitly prohibit burning of discrete Field Entropy bits and re-burning of already burned Field Entropy entries.           | Required by Caliptra threat model                |
| Fuses-5                         | SoC shall ensure that any debug read paths for fuses are disabled in PRODUCTION lifecycle state.                                                                                                                                                                                                                     | Required by Caliptra threat model                |
| Fuses-6                         | SoC shall ensure that UDS\_SEED and Field Entropy supplied to Caliptra come directly from OTP fuses and there are no debug paths to inject new values.                                                                                                                                                               | Required by Caliptra threat model                |
| Fuses-7                         | SoC shall add integrity checks for Caliptra fuses as per SoC policy.                                                                                                                                                                                                                                                 | Functional Requirement                           |
| Fuses-8                         | SoCs that intend to undergo FIPS 140-3 zeroization shall expose zeroization API as described in zeroization requirements in architecture specification. SoC shall apply appropriate authentication for this API to protect against denial of service.                                                                | FIPS 140-3 certification                         |
| Sec-State-1                     | SoC shall drive security state wires in accordance with the SoC's security state.                                                                                                                                                                                                                                    | Required by Caliptra threat model                |
| Sec-State-2                     | If SoC is under debug, then SoC shall drive debug security state to Caliptra.                                                                                                                                                                                                                                        | Required by Caliptra threat model                |
| Rst-and-clk-1                   | SoC shall start input clock before cptra\_pwrgood assertion. The clock must operate for a minimum of 10 clock cycles before SoC asserts cptra\_pwrgood.                                                                                                                                                              | Functional Requirement                           |
| Rst-and-clk-2                   | After asserting cptra\_pwrgood, SoC shall wait for a minimum of 10 clock cycles before deasserting cptra\_rst\_b.                                                                                                                                                                                                    | Functional Requirement                           |
| Rst-and-clk-3                   | SoC reset logic shall drive `cptra_pwrgood` and `cptra_rst_b` synchronously to `clk` (both assertion and deassertion) with `clk` running while reset is asserted. Only JTAG TAP `jtag_trst_n` remains asynchronous assertion / synchronous deassertion to `jtag_tck`. | Functional Requirement                           |
| Rst-and-clk-4                   | SoC shall ensure Caliptra's powergood is tied to SoC’s own powergood or any other reset that triggers SoC’s cold boot flow.                                                                                                                                                                                          | Required by Caliptra threat model                |
| Rst-and-clk-5                   | SoC shall ensure Caliptra's clock is driven by an on-die source such as an internal oscillator, PLL, or other clock generation circuit. This is to protect against clock fault injection or clock stretching attacks.                                                                                                | Required by Caliptra threat model                |
| Rst-and-clk-6                   | SoC shall ensure that any programmable Caliptra clock controls are restricted to the SoC Manager.                                                                                                                                                                                                                    | Required by Caliptra threat model                |
| Rst-and-clk-7                   | SoC should employ reasonable countermeasures to defend against advanced physical attacks like clock glitching. These countermeasures may be guided by common best practices as well as specific customer requirements.                                                                                               | Required by Caliptra threat model                |
| TRNG-1                          | SoC shall provision the Caliptra embedded TRNG with an entropy source if that is used (vs. SoC-shared TRNG API support).                                                                                                                                                                                             | Functional Requirement                           |
| TRNG-2                          | If the TRNG is shared, then upon TRNG\_REQ, SoC shall use immutable logic or code to program Caliptra's TRNG registers.                                                                                                                                                                                              | Required by Caliptra threat model and Functional Requirement |
| TRNG-3*                         | SoC shall either provision Caliptra with a dedicated TRNG or shared TRNG. It is highly recommended to use dedicated ITRNG. When using Caliptra Subsystem, dedicated internal TRNG is required for Caliptra.                                                                                                          | Required by Caliptra threat model and Functional Requirement |
| SRAMs-1                         | SoC shall ensure timing convergence with 1-cycle read path for SRAMs.                                                                                                                                                                                                                                                | Functional Requirement                           |
| SRAMs-2                         | SoC shall size SRAMs to account for SECDED. Exception for Adams-Bridge SRAMs that do not utilize SECDED.                                                                                                                                                                                                             | Functional Requirement                           |
| SRAMs-3                         | SoC shall write-protect fuses that characterize the SRAM.                                                                                                                                                                                                                                                            | Required by Caliptra threat model |
| SRAMs-4                         | SoC shall ensure SRAM content is only destroyed on powergood cycling to accommodate warm resets and hitless updates.                                                                                                                                                                                                 | Functional Requirement                           |
| SRAMs-5                         | SoC shall only perform SRAM repair on powergood events and prior to caliptra\_rst\_b deassertion. SoC shall also ensure that SRAMs are initialized with all 0 data during powergood events, and prior to caliptra\_rst\_b deassertion. Necessary for warm resets and hitless updates.                                | Functional Requirement                           |
| Backend-convergence-1           | Caliptra supports frequencies up to 400MHz 0.72V using an industry standard, advanced technology node as of 2025 April. Integrator designs must also achieve backend convergence.                                                                                                                                    | Functional Requirement                           |
| Power-saving-1                  | Caliptra clock gating shall be controlled by Caliptra firmware alone. SoC is provided a global clock gating enable signal (and a register) to control.                                                                                                                                                               | Required by Caliptra threat model                |
| Power-saving-2                  | SoC shall not power-gate Caliptra independently of the entire SoC.                                                                                                                                                                                                                                                   | Required by Caliptra threat model                |
| AXI-USER-1                      | SoC shall drive AXI USER input for all AXI requests that have a route to Caliptra (e.g. through the AXI interconnect). CANNOT use value 0xFFFFFFFF. This is reserved for Caliptra-internal usage.                                                                                                                    | Required by Caliptra threat model                |
| AXI-USER-2                      | Assigned AXI USER values must be unique for each agent on the interconnect. All SoC AXI agents that have an access path to Caliptra AXI subordinate (or any Caliptra Subsystem components, when using the Subsystem mode) via AXI must either (a) generate AXI transactions using an AXI_USER value that is unique from that used by all other AXI agents on the interconnect or (b) generate AXI transactions using an AXI_USER value that will never overlap with the configured valid AXI users, if the agent is not a valid mailbox user, valid fuse user, or valid trng user. For example, if any AXI agents utilize the AxUSER field for any type of dynamic metadata and are on the same AXI interconnect as Caliptra, all possible AxUSER values from those agents should be avoided for assigning Caliptra VALID AXI USER values. Because AXI AxUSER signals are used to identify accessing agents and enforce access rules, this rule ensures that no single agent may ever generate an AXI transaction that identifies it as originating from a different agent.  | Required by Caliptra threat model                |
| Error-rpt-1                     | SoC shall report Caliptra error outputs.                                                                                                                                                                                                                                                                             | Functional Requirement                           |
| Error-rpt-2                     | SoC shall only recover Caliptra fatal errors via SoC power-good reset.                                                                                                                                                                                                                                               | Required by Caliptra threat model                |
| TRNG-AXI-USER-1                 | If integrating Caliptra in passive mode with an external TRNG, SoC integrators must assign an SoC agent that is permitted to access Caliptra's TRNG REQ HW API via AXI. All other AXI agents must be excluded from such access. SoC integrators must enforce this exclusivity either by using the access restriction features described in [TRNG REQ HW API](#TRNG-REQ-HW-API) or by implementing an alternative mechanism. For example, restricting the hardware paths to Caliptra through an AXI interconnect to only the agent that is allowed access also satisfies this requirement. | Required by Caliptra threat model                |
| TRNG-AXI-USER-2*                | It is strongly recommended that the TRNG AXI USER register be programmed by the SoC ROM before any mutable FW or ROM patches are absorbed.                                                                                                                                                                           | Required by Caliptra threat model                |
| TRNG-AXI-USER-3*                | It is strongly recommended that integrators set the TRNG valid AXI_USER to a non-zero value, due to the AXI USER uniqueness requirement.                                                                                                                                                                             | Required by Caliptra threat model                |
| MBOX-AXI-USER-1                 | SoC logic (ROM, HW) that uses the Caliptra mailbox right out of cold reset, without first configuring the programmable mailbox AXI USER registers, must send the mailbox accesses with the default AXI USER, CPTRA\_DEF\_MBOX\_VALID\_AXI\_USER.                                                                     | Required by Caliptra threat model                |
| MBOX-AXI-USER-2                 | SoC integrators must assign a subset of SoC agents that are permitted to access Caliptra's mailbox via AXI. All other AXI agents must be excluded from such access. SoC integrators must enforce this exclusivity either by using the access restriction features described in [MAILBOX AXI USER attribute register](#MAILBOX-AXI-USER-attribute-register) or by implementing an alternative mechanism. For example, restricting the hardware paths to Caliptra through an AXI interconnect to only those agents that are allowed access also satisfies this requirement.  | Required by Caliptra threat model                |
| MBOX-AXI-USER-3*                | It is strongly recommended that mailbox AXI USER registers are either set at integration time through integration parameters or are programmed by the SoC ROM before any mutable FW or ROM patches are applied.                                                                                                      | Required by Caliptra threat model                |
| MBOX-AXI-USER-4*                | It is strongly recommended that integrators set the MAILBOX valid AXI_USER to non-zero values, due to the AXI USER uniqueness requirement.                                                                                                                                                                           | Required by Caliptra threat model                |
| FUSE-AXI-USER-1                 | SoC integrators must assign a single SoC agent that is permitted to access Caliptra's fuse registers via AXI. All other AXI agents must be excluded from such access. SoC integrators must enforce this exclusivity either by using the access restriction features described in [FUSE AXI USER attribute](#FUSE-AXI-USER-attribute) or by implementing an alternative mechanism. For example, restricting the hardware paths to Caliptra through an AXI interconnect to only the agent that is allowed access to fuse registers also satisfies this requirement.  | Required by Caliptra threat model                |
| FUSE-AXI-USER-2*                | It is strongly recommended that fuse AXI USER register is either set at integration time through the integration parameter or is programmed by the SoC ROM before any mutable FW or ROM patches are applied.                                                                                                         | Required by Caliptra threat model                |
| FUSE-AXI-USER-3*                | It is strongly recommended that integrators set the FUSE valid AXI_USER to a non-zero value, due to the AXI USER uniqueness requirement.                                                                                                                                                                             | Required by Caliptra threat model                |
| Mfg-1                           | SoC shall provision an IDevID certificate with fields that conform to the requirements described in [Provisioning IDevID during manufacturing](https://github.com/chipsalliance/Caliptra/blob/main/doc/Caliptra.md#provisioning-idevid-during-manufacturing).                                                        | Functional Requirement                           |
| Mfg-2                           | Caliptra relies on obfuscation for confidentiality of UDS\_SEED. It is strongly advised to implement manufacturing policies to protect UDS\_SEED as defense in depth measures. <br>1. Prevent leakage of UDS\_SEED on manufacturing floor.<br>2. Implement policies to prevent cloning (programming same UDS\_SEED into multiple devices).<br>3. Implement policies to prevent signing of spurious IDEVID certs. | Required by Caliptra threat model |
| Chain-of-trust-1                | SoC shall ensure all mutable code and configuration measurements are stashed into Caliptra. A statement of conformance lists what is considered mutable code and configuration vs. what is not. The statement also describes the start of the boot sequence of the SoC and how Caliptra is incorporated into it.     | Required by Caliptra threat model                |
| Chain-of-trust-2                | SoC shall limit the mutable code and configuration that persists across the Caliptra powergood reset. A statement of conformance lists what persists and why this persistence is necessary.                                                                                                                          | Required by Caliptra threat model                |
| Implementation-1                | Integrators shall follow the [Primitive Instantiation Process](#primitive-instantiation) to ensure that process-specific library cells are used and appropriately named. Integrators shall apply size-only constraints on the resulting cells tagged with the "u\_\_size\_only\_\_" string. Integrators shall review results from synthesis and PNR to ensure that these are not optimized away.                 | Required by Caliptra threat model                |
| GLS-FEV-1                       | GLS FEV must be run to make sure netlist and RTL match. See the following table for example warnings from synthesis runs to resolve through FEV.                                                                                                                                                                     | Functional Requirement                |

\* **Note: Deviation or exemption from requirements marked with * may be permitted if documented justification is provided and approved by the SRP and TAC.**

*Table 20: Caliptra synthesis warnings for FEV evaluation*

| Module                    | Warning | Line No. | Description |
| :--------- | :--------- | :--------- | :--------- |
| sha512_acc_top            | Empty netlist for always_comb                                                             | 417      |Unused logic (no load)|
| ecc_scalar_blinding       | Netlist for always_ff block does not contain flip flop                                    | 301      |Output width is smaller than internal signals, synthesis optimizes away the extra internal flops with no loads|
| sha512_masked_core        | "masked_carry" is read before being assigned. Synthesized result may not match simulation | 295, 312 ||
| ecc_montgomerymultiplier  | Netlist for always_ff block does not contain flip flop                                    | 274, 326 |Output width is smaller than internal signals, synthesis optimizes away the extra internal flops with no loads|
| Multiple modules          | Signed to unsigned conversion occurs                                                      |          ||

## OCP LOCK Caliptra ROM & Firmware Requirements

The following rules outline additional steps that are divided between Caliptra ROM and Caliptra Runtime firmware to ensure secure operation protocol compliance to OCP L.O.C.K.
As described in the Caliptra Hardware Specification, when operating in OCP LOCK mode Key Vault slot 16 (KV16) is designated for holding the MDK and Key Vault slot 23 (KV23) is designated for holding the MEK.

- **DOE error status (KV write failure):**  
  Introduce a new status bit; ROM must check it after any DOE flow to ensure the KV write succeeded.
- **HEK DOE flow**:  
  Must be locked after execution (like other DOE flows). ROM must run the HEK DOE flow even in non-LOCK contexts to lock it. Reset only by hard reset.
- **Derivations & locking**:
  - Derive the MDK to **KV16**, then set the **lock_wr** control bit of KV16.
  - If OCP LOCK is enabled, derive **HEK** to **KV22**, then set the **lock_wr** control bit of KV23.
    - Perform this **before** setting `OCP_LOCK_IN_PROGRESS` since HEK derivation depends on the **HEK seed** and **standard CDI derivatives** (from standard KV slots).
- **Setting lock state:**  
  If OCP LOCK is enabled, ROM **MUST** set `OCP_LOCK_IN_PROGRESS` before transitioning to the First Mutable Code (FMC) image.
- **KV23 usage constraints:**  
  Never attempt to write anything to **KV23** except **MEK** (produced by AES).
  - DOE will flag an error and **stall** if a write to **KV23** is attempted while OCP LOCK is enabled. Note that this differs from other cryptographic engines, which use the SS_OCP_LOCK_CTRL.LOCK_IN_PROGRESS bit to enforce the respective ruleset. This is because HEK seed deobfuscation is performed by the ROM prior to setting LOCK_IN_PROGRESS.
- **DMA programming with KV:**  
  The programmed byte count must match the value on the input strap_ss_key_release_key_size strap.  The programmed destination address must match the value on the input strap_ss_key_release_base_addr. Violation of either of these rules will trigger a command decode error in the DMA.
- **KV filtering rules:**  
  Cryptographic operations attempting to read from a Standard Key Vault slot and write a result to a LOCK Key Vault slot will fail (the same rule holds for the LOCK Key Vault slot → Standard Key Vault slot path). The error status is reported as a Key Vault Write failure in the respective cryptographic engine's register block.
- **AES API updates:**  
  - Similar to all cryptographic core operations in Caliptra, firmware must set both the Key Vault Read Control and Key Vault Write Control registers prior to beginning the AES operation.
  - When AES operation parameters match the configuration for which output data is written to KV23, result data is masked from being presented on the `dataout` register. Also, the STATUS.OUTPUT_LOST register bit will be asserted to reflect that output data has been blocked.
  - AES operations used to decrypt Key Content into KV23 must be performed using automatic mode; manual operation is not supported for this process.
  - Firmware shall execute the clear operation after any AES operation used to generate or load the MEK.
- **Strap validation:**  
  Read and confirm valid values for:
  - [SS_KEY_RELEASE_BASE_ADDR](https://chipsalliance.github.io/caliptra-rtl/v2_2/internal-regs/?p=clp.soc_ifc_reg.SS_KEY_RELEASE_BASE_ADDR_L)
  - [KEY_RELEASE_KEY_SIZE](https://chipsalliance.github.io/caliptra-rtl/v2_2/internal-regs/?p=clp.soc_ifc_reg.SS_KEY_RELEASE_SIZE)
- **Firmware must clear any obfuscated MEK from memory immediately after use.**

## Integrator RTL modification requirements

### Permitted RTL modifications
Several files contain code that may be specific to an integrator's implementation and should be overridden. This overridable code is either configuration parameters with integrator-specific values or modules that implement process-specific functionality. Code in these files should be modified or replaced by integrators using components from the cell library of their fabrication vendor. The following table describes recommended modifications for each file.

*Table 21: Caliptra integrator custom RTL file list*

| File                                                                                   | Description                                                            |
| :------------------------------------------------------------------------------------- | :--------------------------------------------------------------------- |
| [config_defines.svh](../src/integration/rtl/config_defines.svh)                        | Enable Caliptra internal TRNG (if applicable).<br>Declare name of custom clock gate module by defining USER_ICG.<br>Enable custom clock gate by defining TECH_SPECIFIC_ICG.                |
| [soc_ifc_pkg.sv](../src/soc_ifc/rtl/soc_ifc_pkg.sv)                                    | Define AXI USER default behavior and (if applicable) override values. See [Integration Parameters](#integration-parameters). |
| [caliptra_icg.sv](../src/libs/rtl/caliptra_icg.sv)                                     | Replace with a technology-specific clock gater.<br>Modifying this file is not necessary if integrators override the clock gate module that is used by setting TECH_SPECIFIC_ICG. |
| [beh_lib.sv](../src/riscv_core/veer_el2/rtl/lib/beh_lib.sv)                            | Replace rvclkhdr/rvoclkhdr with a technology-specific clock gater.<br>Modifying this file may not be necessary if integrators override the clock gate module that is used by setting TECH_SPECIFIC_EC_RV_ICG. |
| [beh_lib.sv](../src/riscv_core/veer_el2/rtl/lib/beh_lib.sv)                            | Replace rvsyncss (and rvsyncss_fpga if the design will be implemented on an FPGA) with a technology-specific sync cell. See [Synchronizers and dual-core lockstep](#synchronizers-and-dual-core-lockstep) for where these cells are placed relative to dual-core lockstep. |
| [caliptra_prim_flop_2sync.sv](../src/caliptra_prim/rtl/caliptra_prim_flop_2sync.sv)    | Replace with a technology-specific sync cell.                            |
| [dmi_jtag_to_core_sync.v](../src/riscv_core/veer_el2/rtl/dmi/dmi_jtag_to_core_sync.v)  | Replace with a technology-specific sync cell. This synchronizer implements edge detection logic using a delayed flip flop on the output domain to produce a pulse output. Integrators must take care to ensure logical equivalence when replacing this logic with custom cells. |

### Prohibited RTL modifications
All other modifications to Caliptra RTL are prohibited. Caliptra RTL must be integrated with the code as-is. In case any filename collisions are encountered, integrators are advised to use a synthesis flow that permits standalone or out-of-context synthesis flows on Caliptra. Integrators must not modify Caliptra RTL filenames, module references, function names, or any other applicable code to resolve filename collisions.

### Synchronizers and dual-core lockstep

The RISC-V core is instantiated in a dual-core lockstep (DCLS) configuration. A shadow core runs a fixed number of cycles behind the main core, and their outputs are compared. Both cores must therefore observe the same input history, shifted only by that fixed delay.

To guarantee this, the asynchronous inputs of the core are synchronized once in [el2_veer_wrapper.sv](../src/riscv_core/veer_el2/rtl/el2_veer_wrapper.sv), before the main/shadow split:
- `syncro_ff`: `nmi_int`, `timer_int`, `soft_int`, `i_cpu_halt_req`, `i_cpu_run_req`, `mpc_debug_halt_req`, `mpc_debug_run_req`
- `extint_syncro_ff`: `extintsrc_req`
- `rstl_syncff`: the core reset `rst_l`, as sampled by the debug module (`dmstatus`)

Both cores consume the synchronized signals. No synchronizer cell remains inside the cores, so lockstep places no additional requirement on the replacement sync cell or its simulation model.

## Synthesis Constraints

To ensure the integrity of security countermeasures, silicon integrators **must** apply `size_only` (or an equivalent) constraint to all cells whose instance names contain the `u__size_only__` tag. This prevents synthesis and Place-and-Route (PNR) tools from optimizing away critical redundant logic.

### Primitive Instantiation

Caliptra uses redundant logic to counteract Fault Injection (FI) and Side Channel Analysis (SCA). This logic is built using generic primitive modules, which act as placeholders. Integrators must replace these generic primitives with corresponding technology-specific cells from their standard cell library. This abstraction allows for applying the necessary constraints directly to the technology cells.

The following Caliptra generic primitives require replacement with technology-specific cells. Ensure the instance names for these replacement cells include the `u__size_only__` tag, as shown in the example below.

*   `caliptra_prim_generic_and2`
*   `caliptra_prim_generic_buf`
*   `caliptra_prim_generic_clock_mux2`
*   `caliptra_prim_generic_rst_mux2`
*   `caliptra_prim_generic_xnor2`
*   `caliptra_prim_generic_xor2`
*   `caliptra_prim_generic_flop`
*   `caliptra_prim_generic_flop_en`

The Adams Bridge accelerator shares this same primitive swap mechanism automatically: when compiled as part of Caliptra, Adams Bridge's `buf`/`flop`/`flop_en`/`xor2` primitives resolve to the identical `CALIPTRA_PRIM_MODULE_PREFIX`-named files listed above, so the technology-specific replacements above cover Adams Bridge too -- no separate Adams Bridge-specific primitives, path variables, or renaming are required. See [AdamsBridgeIntegrationSpecification.md](https://github.com/chipsalliance/adams-bridge/blob/main/docs/AdamsBridgeIntegrationSpecification.md) for how this automatic resolution works.

The VeeR EL2 core also reuses these primitives. Because VeeR does not depend on Caliptra RTL, its dual-core lockstep logic in [el2_veer_lockstep.sv](../src/riscv_core/veer_el2/rtl/el2_veer_lockstep.sv) instantiates VeeR-local wrappers whose implementation is selected by a define: `el2_prim_buf` (optimization barrier, selected by `RV_PRIM_BUF_IMPL`) and `el2_prim_rst_mux2` (shadow core reset mux, selected by `RV_PRIM_RST_MUX2_IMPL`). Standalone VeeR defaults these to `el2_prim_generic_buf` and `el2_prim_generic_rst_mux2`. [config_defines.svh](../src/integration/rtl/config_defines.svh) redirects them to `caliptra_prim_buf` and `caliptra_prim_rst_mux2`, so the technology-specific replacements above cover VeeR too. Integrators must not replace the `el2_prim_generic_*` modules or override the `RV_PRIM_*_IMPL` defines when integrating Caliptra.

For details on how `CALIPTRA_PRIM_MODULE_PREFIX` selects between generic and
technology-specific Caliptra modules, see
[`caliptra_prim_module_name_macros.svh`](../src/caliptra_prim/rtl/caliptra_prim_module_name_macros.svh).

**Example: Technology-Specific Buffer**

The following example shows how to create a technology-specific wrapper for the `caliptra_prim_generic_buf` primitive.

```sv
// In this example:
// - `CALIPTRA_PRIM_MODULE_PREFIX` is assumed to be `caliptra_prim_tech_name`.
// - `TECH_DEPENDENT_BUF` is the name of the technology-specific buffer cell.
// - `PORT_NAME_IN` and `PORT_NAME_OUT` are its input and output ports.

module caliptra_prim_tech_name_buf #(
  parameter int Width = 1
) (
  input  logic [Width-1:0] in_i,
  output logic [Width-1:0] out_o
);

  for (genvar k = 0; k < Width; k++) begin : gen_bufs
    // The instance name "u__size_only__buf" contains the required tag.
    // Synthesis tools must be configured to apply "size_only"
    // constraints to any instance whose name includes "u__size_only__".
    // This naming convention should be used for all replaced primitives.

    TECH_DEPENDENT_BUF u__size_only__buf (
      .<PORT_NAME_IN>(in_i[k]),
      .<PORT_NAME_OUT>(out_o[k])
    );
  end

endmodule : caliptra_prim_tech_name_buf
```

### Reset Multiplexor Instantiation

Integrators must map `caliptra_prim_generic_rst_mux2` to a technology-specific library cell that implements a glitchless reset multiplexor. The generic implementation, `caliptra_prim_generic_rst_mux2`, uses combinational AND/OR logic and does not guarantee glitchless behavior after synthesis. Its assertions check that the select signal is known, not that the output is glitchless. A mapped AND/OR implementation can generate an unintended reset pulse when its select signal changes, even when both active-low reset inputs remain deasserted. This can cause a spurious reset when switching between functional and scan resets.

`caliptra_prim_rst_mux2` is instantiated in [soc_ifc_boot_fsm.sv](../src/soc_ifc/rtl/soc_ifc_boot_fsm.sv) for the `cptra_noncore_rst_b` and `cptra_uc_rst_b` scan-mode muxes, and in [el2_veer_lockstep.sv](../src/riscv_core/veer_el2/rtl/el2_veer_lockstep.sv) for the dual-core lockstep shadow core reset muxes (`rst_shadow` and `rst_dbg_shadow`). The VeeR instances reach `caliptra_prim_rst_mux2` through the `el2_prim_rst_mux2` wrapper (see [Primitive Instantiation](#primitive-instantiation)), so a single replacement of `caliptra_prim_generic_rst_mux2` covers all of them.

Use the same replacement mechanism described in [Primitive Instantiation](#primitive-instantiation):

1. Provide a technology-specific replacement for `caliptra_prim_generic_rst_mux2`. Preserve the `rst0_i`, `rst1_i`, `sel_i`, and `rst_o` ports. A low `sel_i` must select `rst0_i`; a high `sel_i` must select `rst1_i`. The replacement must explicitly instantiate a library cell qualified for glitchless reset multiplexing, rather than infer a multiplexor from behavioral RTL. Ensure the cell supports reset inputs that can remain static; a glitchless clock multiplexor that requires toggling inputs is not sufficient.
2. Place the replacement in `${CALIPTRA_PRIM_ROOT}/rtl/${CALIPTRA_PRIM_MODULE_PREFIX}_rst_mux2.sv`, with a matching module name. For example, setting `CALIPTRA_PRIM_MODULE_PREFIX` to `caliptra_prim_tech_name` selects the module `caliptra_prim_tech_name_rst_mux2` in `rtl/caliptra_prim_tech_name_rst_mux2.sv`. Set `CALIPTRA_PRIM_ROOT` and `CALIPTRA_PRIM_MODULE_PREFIX` consistently with the other technology-specific primitive replacements; the `caliptra_prim_rst_mux2` instantiations in Caliptra RTL remain unchanged.
3. Include the `u__size_only__` tag in the library cell instance name, such as `u__size_only__rst_mux2`, and apply the `size_only` or equivalent constraints described above. Ensure synthesis and PNR preserve the intended glitchless cell rather than replace it with ordinary combinational logic.

Integrators must verify the mapped implementation against the library cell's reset and select timing requirements, including transitions between functional and scan modes. Review the mapped netlist and verify these transitions using gate-level simulation with timing delays. In particular, changing the select signal while both reset inputs are deasserted must not produce an assertion pulse on the reset output. RDC analysis with the select constrained to a constant does not verify glitchless behavior during these transitions.


# CDC analysis and constraints

Clock Domain Crossing (CDC) analysis is performed on the Caliptra core IP. The following are the results and recommended constraints for Caliptra integrators using standard CDC analysis EDA tools.

In an unconstrained environment, several CDC violations are anticipated. CDC analysis requires the addition of constraints to identify valid synchronization mechanisms and/or static/pseudo-static signals.

## Analysis of missing synchronizers
* All of the signals, whether single-bit or multi-bit, originate from the CaliptraClockDomain clock and their endpoint is the JTAG clock domain.
* The violations occur on the read path to the JTAG.
* We only need to synchronize the controlling signal for this interface.
* Inside the dmi\_wrapper, the dmi\_reg\_en and dmi\_reg\_rd\_en comes from dmi\_jtag\_to\_core\_sync, which is a 2FF synchronizer.

The following code snippets and schematic diagrams illustrate the CDC violations that end at the JTAG interface.

*Figure: Schematic diagram and code snippet showing JTAG-originating CDC violations*

![](./images/caliptra2.0_riscv_code_snippet.png)

![](./images/caliptra2.0_socifc_code_snippet.png)

![](./images/caliptra2.0_dmimux_code_snippet.png)

![](./images/caliptra_cdc_violation_path1.png)

![](./images/caliptra_cdc_violation_path2.png)

## CDC analysis conclusions
* Missing synchronizers appear to be the result of “inferred” and/or only 2-FF instantiated synchronizers.
    * dmi\_jtag\_to\_core\_sync.v contains inferred 2FF synchronizers on the control signals “dmi\_reg\_wr\_en” and “dmi\_reg\_rd\_en”.
    * 2FF synchronizer inferences are considered non-compliant and should be replaced by an explicitly instantiated synchronization module, which is intended to be substituted on a per-integrator basis.
        * cdc report scheme two\_dff -severity violation
* Multi-bit signals are effectively pseudo-static and are qualified by synchronized control qualifiers.
    * Pseudo-static: wr\_data, wr\_addr
        * cdc signal reg\_wr\_data  -module dmi\_wrapper -stable
        * cdc signal reg\_wr\_addr  -module dmi\_wrapper -stable
* The core clock frequency must be at least twice the TCK clock frequency for the JTAG data to pass correctly through the synchronizers.

## CDC constraints
* cdc report scheme two\_dff -severity violation
* cdc signal reg\_wr\_data  -module dmi\_wrapper -stable
* cdc signal reg\_wr\_addr  -module dmi\_wrapper -stable
* cdc signal rd\_data       -module dmi\_wrapper -stable

# Synchronous Reset Architecture and RDC Notes

All Caliptra Core functional flip-flops (including CSRs, primitives, crypto blocks, and VeeR EL2 configured with `RV_SYNC_RESET`) use active-low synchronous resets sampled on `posedge clk`. Only JTAG TAP flip-flops (`rvjtag_tap`) on `jtag_tck`/`jtag_trst_n` remain asynchronously reset.

Because all `clk`-domain flip-flops reset synchronously on the clock edge, asynchronous Reset Domain Crossing (RDC) metastability paths between `cptra_pwrgood`, `cptra_rst_b`, `cptra_noncore_rst_b`, and `cptra_uc_rst_b` are eliminated:
- `clk_gate` no longer gates clocks during reset (`rdc_clk_dis`, `rdc_clk_cg`, and `uc_clk_cg` are removed). Instead, `clk_gate` and VeeR internal clock headers (`rvclkhdr` / `rvoclkhdr`) force clocks enabled whenever any reset is asserted so every synchronous-reset flip-flop receives active clock edges during reset.
- `soc_ifc_boot_fsm` samples `cptra_rst_b` synchronously without an asynchronous reset-window synchronizer (`cptra_rst_window*`) or multi-stage RDC delay.
- `fw_update_rst_window` is retained solely to quiesce AHB interfaces (`force_bus_idle`) and mask spurious fatal-error writes during firmware-update reset, not to gate clocks.
- SoC integrators must synchronize `cptra_pwrgood` and `cptra_rst_b` to `clk` and keep `clk` running for at least 2 active cycles while reset is asserted (to cover lockstep shadow-core reset propagation).

## Constraining reset domains

### Reset domains
The following table identifies the major reset domains in Caliptra core IP design.

*Table 22: Reset definitions (functional resets are marked in **bold**)*

| Reset name | Reset type | Reset polarity | Definition point | Reset generated by |
| ---------- | ---------- | -------------- | ---------------- | ------------------ |
| **CPTRA_PWRGD**        | Sync  | Active Low | cptra_pwrgood                                                    | Primary Input                                                                                    |
| **CPTRA_RST**          | Sync  | Active Low | cptra_rst_b                                                      | Primary Input                                                                                    |
| **CPTRA_UC_RST**       | Sync  | Active Low | caliptra_top.soc_ifc_top1.i_soc_ifc_boot_fsm.cptra_uc_rst_b      | Generated by Boot FSM                                                                            |
| **CPTRA_NON_CORE_RST** | Sync  | Active Low | caliptra_top.soc_ifc_top1.i_soc_ifc_boot_fsm.cptra_noncore_rst_b | Generated by Boot FSM                                                                            |
| RISCV_VEER_CORE_RST    | Sync  | Active Low | caliptra_top.rvtop.veer.core_rst_l                               | AND of BOOT_FSM_CPTRA_UC_RST and RISCV_VEER_DBG_CORE_RST<br>*Functionally same as CPTRA_UC_RST*  |
| RISCV_VEER_DBG_DM_RST  | Sync  | Active Low | caliptra_top.rvtop.veer.dbg.dbg_dm_rst_l                         | AND of CPTRA_PWRGD and a bit controlled from JTAG TAP<br>*Functionally same as CPTRA_PWRGD*      |
| CPTRA_JTAG_RST         | Async | Active Low | jtag_trst_n                                                      | Primary Input                                                                                    |

### Reset structure

The reset definitions can be visually represented as shown in the following diagram.

*Figure: Reset tree for Caliptra*

![](./images/Reset_structure.png)


## RDC false paths

The following table shows the false paths between various reset groups.

*Table 23: Reset domain crossing false paths*

| Launch flop reset | Capture flop reset | Comment |
| ------------------| ------------------ | ------- |
| CPTRA_PWRGD        | all other groups   | CPTRA_PWRGD is the deepest reset domain, so all RDC paths from CPTRA_PWRGD can be set as false paths                      |
| CPTRA_RST          | CPTRA_UC_RST       | Boot FSM is reset by CPTRA_RST                                                                                            |
| CPTRA_RST          | CPTRA_NON_CORE_RST | Boot FSM is reset by CPTRA_RST                                                                                            |
| CPTRA_NON_CORE_RST | CPTRA_RST          | CPTRA_NON_CORE_RST can be asserted only by asserting CPTRA_RST                                                            |
| CPTRA_NON_CORE_RST | CPTRA_UC_RST       | CPTRA_NON_CORE_RST can be asserted only by asserting CPTRA_RST<br>Asserting CPTRA_RST means CPTRA_UC_RST will be asserted |                                       |


## Reset sequencing scenarios

The resets defined in *Table 22* have the following sequencing phases, which are applicable for different reset scenarios: cold boot, cold reset, warm reset and firmware reset.

The reset sequencing is illustrated in the following waveform.

*Figure: Reset sequencing waveform for Caliptra*

![](./images/reset_sequencing.png)

## Reset ordering

The following table defines the order in which resets can get asserted. A ">>" in a cell at row X and column Y indicates that if the reset in row X is asserted, the reset in row Y is also asserted. For rest of the cells (in which symbol ">>" is not present) the preceding assumption is not true and so the paths between those resets are potential RDC violations. The black cells are ignored because they are between the same resets.

*Table 24: Reset sequence ordering constraints*

![](./images/reset_ordering.png)

## Reset constraints and assumptions

The following set of constraints and assumptions must be provided before running RDC structural analysis of Caliptra Core IP.

1. Caliptra Core IP assumes the primary reset inputs are already synchronized to their respective clocks. The integrator must add external reset synchronizers to achieve the same.
    - *cptra_pwrgood* and *cptra_rst_b* resets must be synchronized to *cptra_clk*
    - Deassertion of *jtag_trst_n* reset must be synchronized to *jtag_clk*. The signal can be asserted asynchronously.
2. The following debug register, which is driven from JTAG, is not toggled during functional flow.
    - u_caliptra.rvtop.veer.dbg.dmcontrol_reg[0] = 0
    - If the lockstep shadow core is present: u_caliptra.rvtop.lockstep.xshadow_core.dbg.dmcontrol_reg[0] = 0
3. Set *scan_mode* to 0 for functional analysis.
4. Stamp or create functional resets for *cptra_noncore_rst_b* and *cptra_uc_rst_b* at the definition points, as mentioned in *Table 22*.
5. Create functional reset grouping - This step must be customized as per the EDA tool, which is being used for RDC analysis. The goal of this customization is to achieve the following three sequencing requirements/constraints.
    - Gate all clocks when *cptra_noncore_rst_b* is asserted. This ensures that the capture flop clock is gated while the source flop's reset is getting asserted, thereby preventing the capture flop from becoming metastable. The result is when *cptra_noncore_rst_b* is going to be asserted, the following signals are constrained to be at 1 at around that time.
        - soc_ifc_top1.i_soc_ifc_boot_fsm.rdc_clk_dis
        - soc_ifc_top1.i_soc_ifc_boot_fsm.arc_IDLE
    - Ensure there are no outstanding AXI transactions when *cptra_rst_b* or *cptra_noncore_rst_b* is asserted. The outstanding-transaction counter is constrained to be 0 at around that time.
        - s_axi_active[2:0] = 3'b000
    - Gate Veer core clock when *cptra_uc_rst_b* is asserted. This ensures that the capture flop clock is gated while the source flop's reset is getting asserted, thereby preventing the capture flop from becoming metastable. The result is when *cptra_uc_rst_b* is going to be asserted, the following signal is constrained to be at 1 at around that time.
        - soc_ifc_top1.i_soc_ifc_boot_fsm.fw_update_rst_window
    - Quiesce the AHB bus before *cptra_uc_rst_b* is asserted. Since the firmware reset request is triggered by software, it can ensure that all AHB transactions are flushed out before initiating a reset request. This is done by generating a signal, *fw_update_rst_window*, which is asserted (driven to 1) around the firmware reset assertion edge. When *fw_update_rst_window* is asserted, the *force_bus_idle* signal of the AHB decoder is driven to 1, which ensures that all AHB requests are driven low. So when *cptra_uc_rst_b* is going to get asserted, the following signals are constrained to be at 0 at around that time.
        - doe.doe_inst.i_doe_reg.s_cpuif_req
        - ecc_top1.ecc_reg1.s_cpuif_req
        - hmac.hmac_inst.i_hmac_reg.s_cpuif_req
        - key_vault1.kv_reg1.s_cpuif_req
        - pcr_vault1.pv_reg1.s_cpuif_req
        - data_vault1.dv_reg1.s_cpuif_req
        - sha512.sha512_inst.i_sha512_reg.s_cpuif_req
        - soc_ifc_top1.i_ahb_slv_sif_soc_ifc.dv
        - sha256.sha256_inst.i_sha256_reg.s_cpuif_req
        - csrng.u_reg.u_ahb_slv_sif.dv
        - entropy_src.u_reg.u_ahb_slv_sif.dv
        - aes_inst.ahb_slv_sif_inst.dv
        - aes_inst.aes_clp_reg_inst.s_cpuif_req
        - sha3.hsel_i
        - aes_inst.aes_cif_req_dv
    - The AES Core State Machine is assumed to be in the IDLE state
        - aes_inst.aes_inst.u_aes_core.u_aes_control.gen_fsm[0].gen_fsm_p.u_aes_control_fsm_i.u_aes_control_fsm.aes_ctrl_cs[5:0] = 6'b1001
6. Constrain the RDC false paths as per *Table 23*.
7. Recognize the two-stage synchronizers implemented by *caliptra_prim_flop_2sync* as valid synchronizers for data crossings.


## RDC violations and waivers

Considering the given constraints, the crossings listed in *Table 25* and the lockstep shadow-core reset described below were identified as RDC violations. All of them can be waived as explained in this section. Note that the report may differ across EDA tools due to variations in structural analysis, which can be influenced by a range of settings.

*Table 25: Reset domain crossing violations*

| Sl no | Launch reset | Launch flop | Capture reset | Capture flop |
| ------| ------------ | ----------- | ------------- | ------------ |
| 1 | cptra_uc_rst_b | rvtop.veer.dec.tlu.exthaltff.genblock.dff.dout[7] | cptra_noncore_rst_b | cg.user_soc_ifc_icg.clk_slcg_0_generated_icg.p_clkgate.vudpi0.q           |
| 2 | cptra_uc_rst_b | rvtop.veer.dec.tlu.exthaltff.genblock.dff.dout[7] | cptra_noncore_rst_b | cg.user_icg.clk_slcg_0_generated_icg.p_clkgate.vudpi0.q                   |
| 3 | cptra_uc_rst_b | rvtop.veer.Gen_AXI_To_AHB.lsu_axi4_to_ahb*        | cptra_noncore_rst_b | entropy_src.u_entropy_src_core.u_caliptra_prim_packer_fifo_bypass.data_q* |
| 4 | cptra_uc_rst_b | rvtop.veer.Gen_AXI_To_AHB.lsu_axi4_to_ahb*        | cptra_noncore_rst_b | entropy_src.u_entropy_src_core.u_caliptra_prim_packer_fifo_precon.data_q* |
| 5 | cptra_rst_b | s_axi_active        | cptra_pwrgood | cg.user_soc_ifc_icg.clk_slcg_0_generated_icg.p_clkgate.vudpi0.q |
| 6 | cptra_uc_rst_b | rvtop.veer.Gen_AXI_To_AHB.lsu_axi4_to_ahb*        | cptra_noncore_rst_b | aes_inst.aes_inst.u_aes_core.key_init_q*                                  |

<br>

For violations in Sl No 1 and 2, the schematic for the crossing is shown in the following figure.

*Figure: Schematic for RDC violations #1 and #2*

![](./images/halt_status_rdc.png)

This violation can be waived because if the CPU is halted, there is no way to trigger a firmware update reset as it is initiated by the microcontroller itself. Thus, it can be ensured that on *cptra_uc_rst_b*, *cpu_halt_status* will be at the reset value already, which in turn ensures that there are no glitches on the output clock of CG.

For violations in Sl No 3 and 4, the schematic for the crossing is shown in the following figure.

*Figure: Schematic for RDC violations #3 and #4*

![](./images/entropy_RDC.png)

In the preceding schematic, an RDC crossing violation is identified at the *data_q* flop, which is located on the right-hand side of the figure. The analysis for *prim_packer_fifo_bypass* is elaborated here, with the same scenario applying to *prim_packer_fifo_precon*.

The fifo load and wr_data equations are as follows:

<span style="font-family: Consolas;">
  assign pfifo_bypass_push = !es_bypass_mode ? 1'b0 :
                             fw_ov_mode_entropy_insert ? fw_ov_fifo_wr_pulse :
                             pfifo_postht_not_empty;
  assign pfifo_bypass_wdata = fw_ov_mode_entropy_insert ? fw_ov_wr_data :
                              pfifo_postht_rdata;
</span>

<br>
The following scenarios can occur.

<br>

*Table 26: Reset domain crossing scenarios for #3 and #4 crossing*

| #Case | *es_bypass_mode* | *fw_ov_mode_entropy_insert* | *pfifo_bypass_push* | *pfifo_bypass_wdata* | Comment |
| ------| ---------------- | --------------------------- | ------------------- | -------------------- | ------- |
| 1 | 0 | don't care | 0                     | don't care           | No RDC violations, since the recirculation mux on data_q (pink on lower right side) prevents the flop from loading.                                              |
| 2 | 1 | 0          | *pfifo_postht_rdata*  | *pfifo_postht_rdata* | No RDC violations, since recirculation mux switches to the leg that is on the same reset domain (shown in purple on left side)                                   |
| 3 | 0 | 1          | *fw_ov_fifo_wr_pulse* | *fw_ov_wr_data*      | RDC violations are suppressed because *fw_ov_fifo_wr_pulse* = 0 (the red data lines on *cptra_uc_rst_b* are not able to reach *data_q* because *load_data* is 0) |

Referring to the preceding table, if it can be ensured that *fw_ov_fifo_wr_pulse* is 0 when *cptra_uc_rst_b* is asserted, RDC crossings (Case #3) can be avoided. This condition is described in the preceding Constraints section.

For violation in Sl No 5, SOC should ensure that there are no active transactions on the AXI interface while asserting *cptra_rst_b*.

For violation in Sl No 6, bus data reaches the AES initial-key storage (*key_init_q*) only through a firmware write to the AES key-share registers while the AES Core State Machine is in the IDLE state. The storage also loads in the IDLE state on a sideloaded key from the key vault, and in the input-clear state with the clearing value; neither case loads bus data. When *cptra_uc_rst_b* is asserted, *fw_update_rst_window* is 1 and forces the AHB bus idle, so no AES register write can occur and the AES Core State Machine is in the IDLE state, as described in the preceding Constraints section. A change in the LSU bridge storage on reset therefore cannot be captured as a key. This waiver relies on any accepted write completing before *fw_update_rst_window* is asserted. It does not cover other AES storage, such as the IV or data registers.

### Lockstep shadow-core reset

When the lockstep shadow core is present with a non-zero delay, the following reset generated through combinational logic is reported:

| Reset source | Reset destination |
| ------------ | ----------------- |
| rvtop.lockstep.delayed_input.rst_shadow_sr*<br>rvtop.lockstep.delayed_input.rst_dbg_shadow_sr* | rvtop.lockstep.xshadow_core.* |

This violation can be waived because each shadow-core reset is the AND of a shift register whose length is the configured lockstep delay. The main-core reset (or the debug reset, for the debug shift register) clears the shift register asynchronously, and the register then fills with ones on the core clock, one bit per cycle. On assertion, all bits clear together, so the AND falls once. On release, only the last bit changes the AND, so the reset rises once, synchronously, a lockstep delay after the main core. In scan mode, a reset multiplexer selected by *scan_mode* passes the main-core reset directly. The mapped reset multiplexer must also be glitch-free when *scan_mode* changes; this waiver does not verify that.

### Memory wrappers

Integration-level analysis may also report findings whose source lies inside the implementation-specific SRAM wrappers. These wrappers are outside *caliptra_top*, so such findings are not covered by this section and must be reviewed against the actual memory implementation.

# Synthesis findings

Synthesis has been performed at CALIPTRA_WRAPPER level which encompasses the following :-
* *caliptra_top*
* Memories instantiated outside using tech specific macros

Design converges at 400MHz 0.72V using an industry standard, advanced technology node as of 2025 April.

Note: Any synthesis warnings of logic optimization must be reviewed and accounted for.

# Netlist synthesis data

The following table illustrates representative netlist synthesis results using industry standard EDA synthesis tools and tool configurations.

These metrics are inclusive of VeeR core, Caliptra logic, imem/dmem RAM, ROM.

The area is expressed in units of square microns.

The target foundry technology node is an industry standard, advanced technology node as of 2025 April.

*Table 27: Netlist synthesis data*

| **IP Name** | **Combinational Area** | **Sequential Area** | **Memory Area** | **Total Area** | **Instance Count** |
| :--------- |  :--------- | :--------- | :--------- | :--------- | :--------- |
| CALIPTRA_WRAPPER | 59934 | 430763 | 319147 | 491159 | 1559238 |

*ROM area is not accounted for in the above table.*

NOTE: RTL2Syn formality is not run as of now, we will update the results once we have run the flow.

# Recommended LINT rules

A standardized set of lint rules is used to sign off on each release. The lint policy may be provided directly to integrators upon request to ensure lint is clean in the SoC.

# Terminology

The following terminology is used in this document.

*Table 28: Terminology*

| Abbreviation | Description                                                                                      |
| :--------- | :--------- |
| AHB          | AMBA Advanced High-Performance Bus                                                               |
| AXI          | AMBA Advanced eXtensible Interface                                                               |
| AES          | Advanced Encryption Standard                                                                     |
| BMD          | Boot Media Dependent                                                                             |
| BMI          | Boot Media Integrated                                                                            |
| ECC          | Elliptic Curve Cryptography                                                                      |
| ECO          | Engineering Change Order (used to implement logic changes to a hardware design post-synthesis)   |
| RISC         | Reduced Instruction Set Computer                                                                 |
| SHA          | Secure Hashing Algorithm                                                                         |
| UC           | Microcontroller, referring to Caliptra's internal RISC-V processor core                          |
