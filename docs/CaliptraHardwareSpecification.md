![OCP Logo](./images/OCP_logo.png)

<p style="text-align: center;">Caliptra Hardware Specification</p>

<p style="text-align: center;">Revision 2.2.0</p>

<div style="page-break-after: always"></div>

# Scope

This document defines technical specifications for a Caliptra RoT for Measurement (RTM)<sup>[1]</sup> cryptographic subsystem used in the Open Compute Project (OCP). This document, along with [Caliptra: A Datacenter System on a Chip (SoC) Root of Trust (RoT)](https://chipsalliance.github.io/Caliptra/doc/Caliptra.html), shall comprise the Caliptra technical specification.

# Overview

This document provides definitions and requirements for a Caliptra cryptographic subsystem. The document then relates these definitions to existing technologies, enabling device and platform vendors to better understand those technologies in trusted computing terms.

# Caliptra Core

For information on the Caliptra Core, see the [High level architecture](https://chipsalliance.github.io/Caliptra/doc/Caliptra.html#high-level-architecture) section of [Caliptra: A Datacenter System on a Chip (SoC) Root of Trust (RoT)](https://chipsalliance.github.io/Caliptra/doc/Caliptra.html).

## Key Caliptra Core 2.0 Changes
* AXI subordinate replaces APB interface of Caliptra 1.x hardware
* SHA Accelerator functionality now available exclusively to Caliptra
    * Caliptra uC may use internally in mailbox mode or via the Caliptra AXI DMA assist engine in streaming mode
    * SHA Accelerator adds new SHA save/restore functionality
* Adams Bridge Dilithium/ML-DSA (refer to [Adams bridge spec](https://github.com/chipsalliance/adams-bridge/blob/main/docs/AdamsBridgeHardwareSpecification.md))
* Subsystem mode support (refer to [Subsystem Specification](https://github.com/chipsalliance/caliptra-ss/blob/main/docs/CaliptraSSIntegrationSpecification.md) for details)
    * ECDH hardware support
    * HMAC512 hardware support
    * AXI Manager with DMA support (refer to [DMA Specification](https://github.com/chipsalliance/caliptra-ss/blob/main/docs/CaliptraSSHardwareSpecification.md#caliptra-core-axi-manager--dma-assist))
    * Manufacturing and Debug Unlock
    * UDS programming
    * Read logic for Secret Fuses
    * Streaming Boot Support
* RISC-V core PMP support
* CSR HMAC key for manufacturing flow

## Key Caliptra 2.1 Changes
* AXI Manager DMA AES feature for OCP L.O.C.K. support (refer to [DMA Specification](https://github.com/chipsalliance/caliptra-ss/blob/main/docs/CaliptraSSHardwareSpecification.md#caliptra-core-axi-manager--dma-assist))
* [AES Big Endian mode](#aes-endian)
* [External Staging Area](./CaliptraIntegrationSpecification.md#external-staging-area)
* [OCP LOCK Support](#ocp-lock-hardware-architecture)
* [SHA3](#sha3)
* [ML-KEM](#adams-bridge-kyber-ml-kem)

## Key Caliptra 2.2.0 Changes
* [Dual-core lockstep (DCLS)](#dual-core-lockstep-dcls)
* [Key Vault Boot Flow Transition Enforcement](#key-vault-boot-flow-transition-enforcement) (disabled for the v2.2.0 release; reference only)
* [ICCM write hash measurement](#iccm-write-hash-measurement-pcr4pcr5)
* [Dual iTRNG entropy combiner](#dual-itrng-entropy-combiner)
* HMAC area optimization and multi-block interface updates
* ECC area optimization
* Adams Bridge v3.0 area optimizations and security hardening
* Fault injection countermeasures for FSMs and debug controls
* CSR HMAC key lock
* SoC-side stash-measurement register bank

## Boot FSM

The Boot FSM detects that the SoC is bringing Caliptra out of reset. Part of this flow involves signaling to the SoC that Caliptra is awake and ready for fuses. After fuses are populated and the SoC indicates that it is done downloading fuses, Caliptra can wake up the rest of the IP by de-asserting the internal reset.

The following figure shows the state transitions and associated actions in Caliptra's boot state machine.

*Figure: Caliptra Boot FSM state diagram*

![](./images/Caliptra_boot_fsm.png)

The Boot FSM first waits for the SoC to assert cptra\_pwrgood and de-assert cptra\_rst\_b. In the BOOT\_FUSE state, Caliptra signals to the SoC that it is ready for fuses. After the SoC is done writing fuses, it sets the fuse done register and the FSM advances to BOOT\_DONE.

Once in the BOOT\_DONE state, Caliptra de-asserts resets through a two flip-flop synchronizer.

### FW update reset (Impactless FW update)

When a firmware update is initiated, Runtime FW writes to fw\_update\_reset register to trigger the FW update reset. When this register is written, only the RISC-V core is reset using cptra\_uc\_rst\_b pin and all AHB targets are still active. All registers within the targets and ICCM/DCCM memories are intact after the reset. Reset is deasserted synchronously after a programmable number of cycles; the minimum allowed number of wait cycles is 5, which is also the default configured value. Reset de-assertion is done through a two flip-flop synchronizer. Since ICCM is locked during runtime, the boot FSM unlocks it when the RISC-V reset is asserted. Following FW update reset deassertion, normal boot flow updates the ICCM with the new FW from the mailbox SRAM.

Impactless firmware updates may be initiated by writing to the fw\_update\_reset register after Caliptra comes out of global reset and enters the BOOT\_DONE state. In the BOOT\_FWRST state, only the reset to the RISC-V core is asserted and the wait timer is initialized. After the timer expires, the FSM advances from the BOOT\_WAIT to BOOT\_DONE state where the reset is deasserted and ICCM is unlocked.

### Breakpoints for Debug

Integrators may connect a breakpoint input to Caliptra, which is intended to connect to a chip GPIO pin. When asserted, this pin causes the Caliptra boot FSM to follow a modified arc. Instead of transitioning immediately to the BOOT_DONE state upon completion of fuse programming, the state machine transitions from BOOT_FUSE to BOOT_WAIT. Here, the state machine halts until the Caliptra register [CPTRA_BOOTFSM_GO](https://chipsalliance.github.io/caliptra-rtl/main/internal-regs/?p=clp.soc_ifc_reg.CPTRA_BOOTFSM_GO) is set, either by AXI or TAP access.

## RISC-V core

The RISC-V core is VeeR EL2 from CHIPS Alliance. It is a 32-bit CPU core that contains a 4-stage, scalar, in-order pipeline. The core supports RISC-V’s integer(I), compressed instruction(C), multiplication and division (M), instruction-fetch fence, CSR, and subset of bit manipulation instructions (Z) extensions. A link to the RISC-V VeeR EL2 Programmer’s Reference Manual is provided in the [References](#references) section.

### Configuration

The RISC-V core is highly configurable and has the following settings.

| Parameter               | Configuration |
| :---------------------- | :------------ |
| Interface               | AHB-Lite      |
| DCCM                    | 256 KiB       |
| ICCM                    | 256 KiB       |
| I-Cache                 | Disabled      |
| Reset Vector            | 0x00000000    |
| Fast Interrupt Redirect | Enabled       |
| External Interrupts     | 31            |
| PMP                     | Enabled       |
| Dual-Core Lockstep      | Enabled       |
| RF Read Port Comparison | Enabled       |
| DCCM Write-Readback     | Disabled      |
| DCCM Address Infection  | Disabled      |
| ICCM Address Infection  | Disabled      |

### Embedded memory export

Internal RISC-V SRAM memory components are exported from the Caliptra subsystem to support adaptation to various fabrication processes. For more information, see the [Caliptra Integration Specification](./CaliptraIntegrationSpecification.md).

### Memory map address regions

The 32-bit address space is subdivided into 16 fixed-sized, contiguous 256 MiB architectural regions, selected by address bits [31:28]. Devices occupy smaller address windows within these regions. The following table lists their address windows and enclosing subsystem allocations; all end addresses are inclusive. Enclosing allocations such as Cryptographic and Peripherals include reserved or unmapped gaps and do not imply continuously implemented storage or registers.

| Subsystem           | Address size | Start address | End address |
| :------------------ | :----------- | :------------ | :---------- |
| ROM                 | 96 KiB       | 0x0000_0000   | 0x0001_7FFF |
| Cryptographic       | 512 KiB      | 0x1000_0000   | 0x1007_FFFF |
| Peripherals         | 32 KiB       | 0x2000_0000   | 0x2000_7FFF |
| SoC IFC             | 512 KiB      | 0x3000_0000   | 0x3007_FFFF |
| RISC-V Core ICCM    | 256 KiB      | 0x4000_0000   | 0x4003_FFFF |
| RISC-V Core DCCM    | 256 KiB      | 0x5000_0000   | 0x5003_FFFF |
| RISC-V MM CSR (PIC) | 32 KiB       | 0x6000_0000   | 0x6000_7FFF |

AHB target numbers and decode windows are defined in the [AHB address map](../src/integration/rtl/config_defines.svh). The PIC is core-local, not an AHB responder: its configured 32 KiB window occupies only part of architectural region `0x6000_0000` through `0x6FFF_FFFF`. See the [VeeR configuration](../src/riscv_core/veer_el2/rtl/common_defines.sv) for its base address and size.

#### Cryptographic subsystem

The following table shows the memory map address ranges for each of the IP blocks in the cryptographic subsystem.

| IP/Peripheral                       | Target \# | Address size | Start address | End address |
| :---------------------------------- | :-------- | :----------- | :------------ | :---------- |
| Cryptographic Initialization Engine | 0         | 32 KiB       | 0x1000_0000   | 0x1000_7FFF |
| ECC Secp384                         | 1         | 32 KiB       | 0x1000_8000   | 0x1000_FFFF |
| HMAC512                             | 2         | 4 KiB        | 0x1001_0000   | 0x1001_0FFF |
| Key Vault                           | 3         | 8 KiB        | 0x1001_8000   | 0x1001_9FFF |
| PCR Vault                           | 4         | 8 KiB        | 0x1001_A000   | 0x1001_BFFF |
| Data Vault                          | 5         | 8 KiB        | 0x1001_C000   | 0x1001_DFFF |
| SHA512                              | 6         | 32 KiB       | 0x1002_0000   | 0x1002_7FFF |
| SHA256                              | 10        | 32 KiB       | 0x1002_8000   | 0x1002_FFFF |
| ABR (MLDSA/MLKEM)                   | 14        | 64 KiB       | 0x1003_0000   | 0x1003_FFFF |
| AES                                 | 15        | 4 KiB        | 0x1001_1000   | 0x1001_1FFF |
| SHA3                                | 16        | 8 KiB        | 0x1004_0000   | 0x1004_1FFF |
| HMAC256                             | 19        | 4 KiB        | 0x1004_2000   | 0x1004_2FFF |

#### Peripherals subsystem

The following table shows the memory map address ranges for each of the IP blocks in the peripherals’ subsystem.

| IP/Peripheral      | Target \# | Address size | Start address | End address |
| :----------------- | :-------- | :----------- | :------------ | :---------- |
| CSRNG              | 12        | 4 KiB        | 0x2000_2000   | 0x2000_2FFF |
| ENTROPY SRC (ES0)  | 13        | 4 KiB        | 0x2000_3000   | 0x2000_3FFF |
| ENTROPY SRC1 (ES1) | 17        | 4 KiB        | 0x2000_4000   | 0x2000_4FFF |
| ENTROPY COMBINER   | 18        | 4 KiB        | 0x2000_5000   | 0x2000_5FFF |

These peripherals are instantiated only when `CALIPTRA_INTERNAL_TRNG` is defined. Their address-map entries do not imply that the blocks are present in external-TRNG builds.

#### SoC interface subsystem

The following table shows the memory map address ranges for each of the IP blocks in the SoC interface subsystem. All entries are subdecoded within AHB target 7. Register-window sizes describe decode apertures, not necessarily fully populated registers.

| IP/Peripheral              | Mode      | Target \# | Address size | Start address | End address |
| :------------------------- | :-------- | :-------- | :----------- | :------------ | :---------- |
| Mailbox CSR                | Both      | 7         | 4 KiB        | 0x3002_0000   | 0x3002_0FFF |
| SHA512 Accelerator         | Both      | 7         | 4 KiB        | 0x3002_1000   | 0x3002_1FFF |
| AXI DMA                    | Both      | 7         | 4 KiB        | 0x3002_2000   | 0x3002_2FFF |
| SOC IFC CSR                | Both      | 7         | 64 KiB       | 0x3003_0000   | 0x3003_FFFF |
| Mailbox SRAM Direct Access | Passive   | 7         | 256 KiB      | 0x3004_0000   | 0x3007_FFFF |
| Mailbox SRAM Direct Access | Subsystem | 7         | 16 KiB       | 0x3004_0000   | 0x3004_3FFF |

Subsystem mailbox sizing is selected by `CALIPTRA_MODE_SUBSYSTEM`; see the [mailbox configuration and window definitions](../src/soc_ifc/rtl/soc_ifc_pkg.sv). Mailbox SRAM direct access is restricted to the Caliptra CPU and gated by the mailbox lock and ownership/state checks. The SoC cannot directly access this SRAM window.

#### RISC-V core local memory blocks

The following table shows the memory map address ranges for each of the local memory blocks that interface with RISC-V core.

| IP/Peripheral   | Target \# | Address size | Start address | End address |
| :-------------- | :-------- | :----------- | :------------ | :---------- |
| ICCM0 (via DMA) | 9         | 256 KiB      | 0x4000_0000   | 0x4003_FFFF |
| DCCM            | 8         | 256 KiB      | 0x5000_0000   | 0x5003_FFFF |

### Interrupts

The VeeR-EL2 processor supports multiple types of interrupts, including non-maskable interrupts (NMI), software interrupts, timer interrupts, external interrupts, and local interrupts. Local interrupts are events not specified by the RISC-V standard, such as auxiliary timers and correctable errors.

Caliptra uses NMI in conjunction with a watchdog timer to support fatal error recovery and system restart. For more information, see the [Watchdog timer](#watchdog-timer) section.

Software and local interrupts are not implemented in the first generation of Caliptra. Standard RISC-V timer interrupts are implemented using the mtime and mtimecmp registers defined in the RISC-V Privileged Architecture Specification. Both mtime and mtimecmp are included in the soc\_ifc register bank, and are accessible by the internal microprocessor to facilitate precise timing tasks. Frequency for the timers is configured by the SoC using the dedicated timer configuration register, which satisfies the requirement prescribed in the RISC-V specification for such a mechanism. These timer registers drive the timer\_int pin into the internal microprocessor.

#### Non-maskable interrupts

Caliptra's RISC-V processor has access to an internal register that allows configuration of the NMI vector. When an NMI occurs, the program counter jumps to the address indicated by the contents of this register.
For more information, see [NMI Vector](https://chipsalliance.github.io/caliptra-rtl/main/internal-regs/?p=clp.soc_ifc_reg.internal_nmi_vector).

#### External interrupts

Caliptra uses the external interrupt feature to support event notification from all attached peripheral components in the subsystem. The RISC-V processor supports multiple priority levels (ranging from 1-15), which allows firmware to configure interrupt priority per component.

Errors and notifications are allocated as interrupt events for each component, with error interrupts assigned a higher priority and expected to be infrequent.

Notification interrupts are used to alert the processor of normal operation activity, such as completion of requested operations or arrival of SoC requests through the shared interface.

Vector 0 is reserved by the RISC-V processor and may not be used, so vector assignment begins with Vector 1. Bit 0 of the interrupt port to the processor corresponds with Vector 1. The following table shows assignment of interrupt vectors to the corresponding IP block. The illustrated interrupt priority assignment is only an example, and does not correspond with actual priorities assigned in the final Caliptra firmware. These interrupt priorities are used in the validation firmware that tests the RTL, and are defined in [caliptra_defines.h](../src/integration/test_suites/includes/caliptra_defines.h).

| IP/Peripheral                                       | Interrupt vector | Interrupt priority example<br> (Increasing, Max 15) |
| :-------------------------------------------------- | :--------------- | :---------------------------------------------- |
| Cryptographic Initialization Engine (Errors)        | 1                | 8                                               |
| Cryptographic Initialization Engine (Notifications) | 2                | 7                                               |
| ECC (Errors)                                        | 3                | 8                                               |
| ECC (Notifications)                                 | 4                | 7                                               |
| HMAC (Errors)                                       | 5                | 8                                               |
| HMAC (Notifications)                                | 6                | 7                                               |
| Key Vault (Errors)                                  | 7                | 8                                               |
| Key Vault (Notifications)                           | 8                | 7                                               |
| SHA512 (Errors)                                     | 9                | 8                                               |
| SHA512 (Notifications)                              | 10               | 7                                               |
| SHA256 (Errors)                                     | 11               | 8                                               |
| SHA256 (Notifications)                              | 12               | 7                                               |
| RESERVED                                            | 13, 15, 17       | 4                                               |
| RESERVED                                            | 14, 16, 18       | 3                                               |
| Mailbox (Errors)                                    | 19               | 8                                               |
| Mailbox (Notifications)                             | 20               | 7                                               |
| SHA512 Accelerator (Errors)                         | 23               | 8                                               |
| SHA512 Accelerator (Notifications)                  | 24               | 7                                               |
| ABR (MLDSA/MLKEM) (Errors)                          | 23               | 8                                               |
| ABR (MLDSA/MLKEM) (Notifications)                   | 24               | 7                                               |
| AXI DMA (Errors)                                    | 25               | 8                                               |
| AXI DMA (Notifications)                             | 26               | 7                                               |

### Fault tolerance and FI hardening

The Caliptra VeeR EL2 configuration provides several fault-injection (FI) hardening features. These are compile-time properties of the delivered core configuration (enabled by defines in the auto-generated [common_defines.sv](../src/riscv_core/veer_el2/rtl/common_defines.sv)), not integrator-tunable options. Dual-core lockstep (DCLS) is enabled through `dcls_en` in both passive and subsystem profiles. The **DCCM write-readback** and **DCCM / ICCM address-XOR integrity** features are **disabled in this release** until the features mature - they are compiled out of the delivered configuration and are documented below for reference. All three are described below.

#### Dual-core lockstep (DCLS)

The RISC-V core is instantiated in a dual-core lockstep (DCLS) configuration. A redundant *shadow* core is driven with the same input stream as the main core, offset by a fixed number of pipeline stages. The main core's outputs are delayed by the same offset and compared cycle-by-cycle against the shadow core's outputs; any divergence indicates a fault in one of the cores. Tying `dcls_en` low may allow synthesis to remove the shadow core and comparison logic. The shadow core is not architecturally visible and drives no system state; it exists solely for comparison.

The `dcls_en` input enables DCLS in both passive and subsystem profiles (`1` = enabled, `0` = disabled), controlling normal mismatch reporting. It is sampled once after each noncore reset release, independently of `CPTRA_FUSE_WR_DONE`, and held until the next noncore reset. The input must be stable before `cptra_rst_b` deassertion and through capture. Later input changes are ignored, and a CPU-only firmware-update reset does not resample it. The captured enable is reflected read-only to firmware and the SoC in [CPTRA_HW_CONFIG](https://chipsalliance.github.io/caliptra-rtl/main/internal-regs/?p=clp.soc_ifc_reg.CPTRA_HW_CONFIG)`.DCLS_en`. The comparison logic fails safe: an invalid multi-bit encoding on the internal disable control is treated as a detected corruption.

In scan mode (`scan_mode` = 1), the shadow core's resets are driven directly by the reset inputs so that they are controllable for scan test. The shadow core is then no longer aligned to the main core. Corruption detection is therefore suspended while `scan_mode` is set, and remains suspended until the next Caliptra reset after `scan_mode` is cleared.

While detection is enabled, a detected mismatch asserts [CPTRA_HW_ERROR_FATAL](https://chipsalliance.github.io/caliptra-rtl/main/internal-regs/?p=clp.soc_ifc_reg.CPTRA_HW_ERROR_FATAL)`.rv_dcls_err` (bit [7]; see [Error register summary](#error-register-summary)) and raises the `cptra_error_fatal` interrupt to the SoC. The status bit and the interrupt clear independently: the bit is RW1C, so Caliptra firmware or the SoC can clear it, but its reset is `cptra_pwrgood`, so it survives a warm Caliptra reset. The interrupt has no clear mechanism by design — clearing the status bit does not deassert it, and it deasserts only on a Caliptra reset.

#### DCCM write-readback

> **Disabled in this release:** the DCCM write-readback feature is compiled out of the delivered core configuration (`RV_DCCM_WR_READBACK` is not set) and is inactive until the feature matures. The description below applies when the feature is re-enabled in a future release.

The DCCM store path is protected by a write-readback check (enabled by `RV_DCCM_WR_READBACK`). After a store commits to the DCCM, the hardware reads the target location back and compares it against the data that was intended to be written; a mismatch indicates the store was corrupted (for example, by a fault injected on the write datapath) and is reported as a fault.

When compiled in, the write-readback check is *enabled out of reset*. It can be disabled at runtime through bit [7] of the microarchitectural feature-disable CSR (`MFDC`, `dec_tlu_dccm_wr_readback_disable`), which is internal to the core and accessible only to code running on the RISC-V core. The core does not take an internal trap on the mismatch; the fault is reported solely through the exported error pin described below.

A detected mismatch asserts [CPTRA_HW_ERROR_FATAL](https://chipsalliance.github.io/caliptra-rtl/main/internal-regs/?p=clp.soc_ifc_reg.CPTRA_HW_ERROR_FATAL)`.dccm_wr_readback_err` (bit [8]; see [Error register summary](#error-register-summary)) and raises the `cptra_error_fatal` interrupt to the SoC. The status bit and the interrupt clear independently: the bit is RW1C, so Caliptra firmware or the SoC can clear it, but its reset is `cptra_pwrgood`, so it survives a warm Caliptra reset. The interrupt has no clear mechanism by design — clearing the status bit does not deassert it, and it deasserts only on a Caliptra reset. The interrupt assertion can be masked by firmware via [internal_hw_error_fatal_mask](https://chipsalliance.github.io/caliptra-rtl/main/internal-regs/?p=clp.soc_ifc_reg.internal_hw_error_fatal_mask)`.mask_dccm_wr_readback_err`; masking suppresses only the interrupt output, not the sticky status bit.

#### DCCM / ICCM address-XOR integrity

> **Disabled in this release:** the DCCM/ICCM address-XOR integrity scheme is compiled out of the delivered core configuration (`RV_DCCM_ADDR_XOR` and `RV_ICCM_ADDR_XOR` are not set) and is inactive until the feature matures. The description below applies when the feature is re-enabled in a future release.

The core's tightly-coupled memories are protected by an address-XOR integrity scheme (enabled by `RV_DCCM_ADDR_XOR` and `RV_ICCM_ADDR_XOR`). On a write, the replicated word address is XOR-folded into the stored data bits before the ECC codeword is formed; on a read, the same address is XOR-ed back out before the ECC check. When the read address matches the address used at write time, the original data is recovered and the ECC check passes. If a fault causes an access to resolve to the wrong line (for example, an address-decode glitch), the recovered data is garbled and the existing ECC logic flags it as an uncorrectable error — converting a silent mis-address into a detectable fault. Such errors surface through the standard uncorrectable-ECC reporting path (`CPTRA_HW_ERROR_FATAL.dccm_ecc_unc` for DCCM, `iccm_ecc_unc` for ICCM).

> **Backdoor-access note:** while this feature is enabled, any access to DCCM/ICCM that bypasses the core's normal datapath (testbench preload, external loader, debug read/write, memory dump) must apply the address-XOR itself - XOR the data with the replicated word address on write, and de-XOR it on read.

## Watchdog timer

The primary function of Caliptra Watchdog Timer (WDT) is to reset the microcontroller (Caliptra), in the event of a software malfunction, by resetting the device if it has not been cleared in software. It is a two-stage timer, independent of the RISCV core.

### Operation

The WDT consists of two timers. When enabled in cascade mode (done by enabling Timer 1 alone), the WDT increments Timer 1 until the counter rolls over or times out. Typically, the timer is serviced at regular intervals to prevent it from overflowing or rolling over. If Timer 1 has not timed out, Timer 2 is disabled and held at its initial value. However, when Timer 1 does roll over, it triggers an error interrupt to the RISC-V core. In parallel, Timer 2 is enabled and begins counting. If the interrupt is serviced before Timer 2 times out, the timers are reset and continue to operate normally. If Timer 2 times out, it asserts an SoC fatal error and an NMI. The SoC fatal error is also captured in the CPTRA\_HW\_ERROR\_FATAL register, which can be cleared by the SoC by writing a 1. A warm reset is required by the SoC to reset the timers when Timer 2 times out.

The WDT timers can be configured to operate independent of each other. When the enable register for Timer 2 is set, the default configuration of cascaded timers is disabled and both timers count independently of each other. In this case, a timeout on Timer 2 causes an error interrupt to the RISC-V core similar to Timer 1. Disabling Timer 2 configures the timers back into the default cascaded mode.

Each timer has an enable bit, a restart bit, and a 64-bit timeout value register that can be programmed as needed. The restart bit is used to service the timers and restart counting. The timeout period registers can be configured to the desired upper bound of timers.

If the WDT timers are disabled and then re-enabled with a new timeout period, they must be restarted by setting the appropriate control register (restart bit). If the timers are temporarily disabled and re-enabled with the same timeout period, they resume counting and do not restart from 0.

For more details regarding the register interface to control the WDT, see the [register documentation](https://chipsalliance.github.io/caliptra-rtl/main/internal-regs/?p=clp.soc_ifc_reg) published in the RTL GitHub repository.

The following figure shows the two timers.

*Figure: Caliptra Watchdog Timer*

![](./images/WDT.png)

### Prescale settings

Assuming a clock source of 500 MHz, a timeout value of 32’hFFFF\_FFFF results in a timeout period of ~8.5 seconds. Two 32-bit registers are provided for each timer, allowing a 64-bit timeout period to be programmed for each timer. This accommodates a maximum timeout value of over 1000 years for the same 500 Mhz clock source.

## Microcontroller interface

The Caliptra microcontroller communicates with the mailbox through its internal AHB-Lite fabric.

### AHB-lite interface

AHB-lite is a subset of the full AHB specification. It is primarily used in single initiator systems. This interface connects VeeR EL2 Core (LSU initiator) to the target devices. See [Caliptra Core](#caliptra-core) for information.

The interface can be customized to support variable address and data widths, and a variable number of target devices. Each target device is assigned an address range within the 32-bit address memory map region. The interface includes address decoding logic to route data to the appropriate AHB target device based on the address specified.

The integration parameters for Caliptra’s AHB-lite interface are shown in the following table.

| Parameter     | Value |
| :------------ | :---- |
| ADDRESS_WIDTH | 32    |
| DATA_WIDTH    | 64    |
| NUM_OF_SLAVES | 17    |

Each IP component in the Caliptra system uses a native AHB data width of 32-bits (1 dword). The AHB responder logic in each IP component contains width conversion logic that transforms from the fabric data width of 64-bits to this native 32-bit width. The conversion involves calculating the dword offset (either 0 or 1) relative to the native 64-bit width by evaluating bit [2] of the address line. This information is used to extract the correct 32-bits from the native write data line. If there is a data offset, data is shifted down by 32-bits; otherwise, the upper 32-bits are simply truncated. This new dword-address is passed to the internal register interface along with the dword-sized data. A similar conversion works in reverse to correctly place read data in the response data line from the responder.

As a result of this implementation, 64-bit data transfers are not supported on the Caliptra AHB fabric. Firmware running on the internal microprocessor may only access memory and registers using a 32-bit or smaller request size, as 64-bit transfer requests will be corrupted.

Except for the accesses described below, AHB requests internal to Caliptra must use an address aligned to the native data width of 4 bytes and the native transfer size of 4 bytes (`hsize = 2`). Behavior of unsupported accesses is target-dependent; firmware must not rely on a particular readback value, error response, or absence of side effects.

The supported exceptions are:

- **Mailbox SRAM direct-access reads:** The RISC-V processor may perform byte-aligned, single-byte reads using the direct-access mechanism described in [SoC Mailbox](#SoC-mailbox). A byte-aligned address must be accompanied by the single-byte size indicator (`hsize = 0`). Hardware aligns the read address to the 4-byte boundary, and the processor selects the data at the requested byte offset.
- **SHA3 message-FIFO writes:** SHA3 message input uses the KMAC [`MSG_FIFO`](#message-fifo) window (`CLP_KMAC_MSG_FIFO_BASE_ADDR`), not the duplicate `CLP_SHA3_MSG_FIFO_BASE_ADDR` window, which is not connected to the hash engine. The KMAC window supports 1-byte, 2-byte, and 4-byte writes (`hsize = 0`, `1`, and `2`, respectively), but the destination address must be 4-byte aligned for all three sizes. Firmware may repeatedly write to the same aligned FIFO address. Firmware must write message bytes after `Start` and before `Process`, following the [software sequence](#software-initiated-sha3-process). Writes before `Start` are discarded and record `ERR_SW_PUSHED_MSGFIFO` in KMAC `ERR_CODE`, even if the AHB transfer completes. During the message-input phase, each write appends only the requested number of message bytes, which hardware packs internally. This allows messages whose length is not a multiple of 4 bytes without adding unwanted padding bytes. This exception applies only to writes to the KMAC `MSG_FIFO`; other SHA3 register accesses must remain 4-byte transfers at 4-byte-aligned addresses, and `MSG_FIFO` is write-only.

Mailbox SRAM direct-access writes must still be 4 bytes in size and aligned to the 4-byte boundary. Hardware writes the entire dword of data to the aligned address, so attempts to write a partial word of data may result in data corruption.

## Cryptographic subsystem

For details, see the [Cryptographic subsystem architecture](#cryptographic-subsystem-architecture) section.

## SoC mailbox

For more information on the mailbox protocol, see [Mailbox](./CaliptraIntegrationSpecification.md#mailbox) in the Caliptra Integration Specification. Mailbox registers accessible to the Caliptra microcontroller are defined in [internal-regs/mbox_csr](https://chipsalliance.github.io/caliptra-rtl/main/internal-regs/?p=clp.mbox_csr).

The RISC-V processor is able to access the SoC mailbox SRAM using a direct access mode (which bypasses the defined mailbox protocol). The addresses for performing this access are described in [SoC interface subsystem](#SoC-interface-subsystem) and in [mbox_sram](https://chipsalliance.github.io/caliptra-rtl/main/internal-regs/?p=clp.mbox_sram). In this mode, firmware must first acquire the mailbox lock. Then, reads and writes to the direct access address region will go directly to the SRAM block. Firmware must release the mailbox lock by writing to the [mbox_unlock](https://chipsalliance.github.io/caliptra-rtl/main/internal-regs/?p=clp.mbox_csr.mbox_unlock) register after direct access operations are completed.


## Security state

The security state input is a packed value encoded as `{debug_locked[3:0], device_lifecycle[1:0]}`. Caliptra uses the `debug_locked` field to determine whether or not Caliptra is in debug mode.

To harden this security-critical decision against fault-injection (glitch) attacks, `debug_locked` is a multi-bit (MuBi4) encoded value rather than a single bit:

* `debug_locked` = `4'h6` (MuBi4True) &rarr; debug is **locked** (secure).
* `debug_locked` = `4'h9` (MuBi4False) &rarr; debug is **unlocked** (debug mode).

The two legal encodings are bitwise complements, so a single- or multi-bit glitch is unlikely to convert one legal value into the other. Caliptra evaluates the field with a fail-secure policy:

* The "debug unlocked" decision uses a *strict* test: only the exact `4'h9` encoding unlocks debug. Any other value (including any invalid encoding) leaves debug locked.
* The "debug locked" decision uses a *loose* test: `4'h6` and any invalid encoding are all treated as locked.

Consequently, any value other than the two legal MuBi4 encodings resolves to debug **locked**. Integrators must drive one of the two legal MuBi4 values on the external `security_state` strap; see the Caliptra Integration Specification for the strap layout.

When Caliptra is in debug mode (`debug_locked` = MuBi4False):

* Caliptra JTAG is opened for the microcontroller and HW debug.

* Device secrets (UDS, FE, key vault, csr hmac key and obfuscation key) are programmed to debug values.

If a transition to debug mode happens during ROM operation, any values computed from the use of device secrets may not match expected values.

Transitions to debug mode trigger a hardware clear of all device secrets, and also trigger an interrupt to FW to inform of the transition. FW is responsible for initiating another hardware clear of device secrets utilizing the clear secrets register, in case any derivations were in progress and stored after the transition was detected. FW may open the JTAG after all secrets are cleared.

Debug mode values may be set by integrators in the Caliptra configuration files. The default values are shown in the following table.

| Name                        | Default value |
| :-------------------------- | :------------ |
| Obfuscation Key Debug Value | All 0x1       |
| CSR HMAC Key Debug Value    | All 0x1       |
| UDS Debug Value             | All 0x1       |
| Field Entropy Debug Value   | All 0x1       |
| Key Vault Debug Value 0     | All 0xA       |
| Key Vault Debug Value 1     | All 0x5       |

Note: When entering debug or scan mode, all crypto engines are zeroized. Before starting any crypto operation in these modes, the status registers of all crypto engines must be checked to confirm they are ready. Failing to do so may trigger a fatal error caused by concurrent crypto operations.

## Clock gating

Caliptra provides a clock gating feature that turns off clocks when the microcontroller is halted. Clock gating is disabled by default, but can be globally enabled via the [CPTRA_CLK_GATING_EN](https://chipsalliance.github.io/caliptra-rtl/main/external-regs/?p=caliptra_top_reg.generic_and_fuse_reg.CPTRA_CLK_GATING_EN) register.

When enabled, halting the microcontroller turns off clocks to all of the cryptographic subsystem, the vaults (key vault, PCR vault, and data vault), mailbox SRAM, SoC interface, and peripherals subsystem. The Watchdog timer and SoC registers run on the gated RDC clock. The RV core implements its own clock gating mechanism. Halting the core automatically turns off its clock.

There are a total of 4 clocks in Caliptra: ungated clock, gated clock, gated RDC clock, and gated SoC IFC clock. The following table shows the different modules and their designated clocks.

| Module                | Clock                                   |
| :-------------------- | :-------------------------------------- |
| RV core               | Clk                                     |
| SOC IFC               | Clk; clk_cg; rdc_clk_cg; soc_ifc_clk_cg |
| Crypto subsystem      | Clk_cg                                  |
| Vaults                | Clk_cg                                  |
| Peripherals subsystem | Clk_cg                                  |
| AHB Lite IF, 2to1 Mux | Clk_cg                                  |
| TRNG                  | Clk_cg                                  |

### Wake up conditions

For details on halting the core and waking up the core from the halt state, see section 5 of the [RISC-V VeeR EL2 Programmer's Reference Manual](https://github.com/chipsalliance/Cores-VeeR-EL2/blob/main/docs/RISC-V_VeeR_EL2_PRM.pdf).

When the RV core wakes up, all clocks are enabled. However, when the core is halted, it is possible to wake up Caliptra clocks through:

* A change in generic\_input\_wires

* Cptra\_fatal\_error assertion

* Entry to debug or scan modes

* JTAG accesses

* AXI transactions

Activity on the AXI subordinate interface only wakes up the SoC IFC clock. All other clocks remain off until any other condition is met or the core exits the halt state.

| Cpu_halt_status | s_axi_active | Generic input wires <br>\|\| fatal error <br>\|\| debug/scan mode  <br> \|\|JTAG access | Expected behavior |
| :-------------- | :--- | :---------- | :-------------- |
| 0  | X    | X | All gated clocks active                                                                                                   |
| 1  | 0    | 0 | All gated clocks inactive                                                                                                 |
| 1  | 0    | 1 | All gated clocks active (as long as condition is true)                                                                    |
| 1  | 1    | 0 | Soc_ifc_clk_cg active (as long as s_axi_active = 1) <br>All other clks inactive                                                   |
| 1  | 1    | 1 | Soc_ifc_clk_cg active (as long as condition is true OR s_axi_active = 1) <br>All other clks active (as long as condition is true) |

### Usage

The following applies to the clock gating feature:

* The core should only be halted after all pending vault writes are done and cryptographic operations are complete.
* While the core is halted, any AXI transaction wakes up the SoC interface clock and leaves all other clocks disabled. If the core is still halted when the AXI transactions are done, the SoC interface clock is returned to a disabled state. .
* The RDC clock is similar to an ungated clock and is only disabled when a reset event occurs. This avoids metastability on flops. The RDC clock operates independently of core halt status.


### Timing information

The following figure shows the timing information for clock gating.

*Figure: Clock gating timing*

![](./images/clock_gating_timing.png)

## Integrated TRNG

Caliptra implements a true random number generator (TRNG) block for local use models. Firmware is able to read a random number from the TRNG core by accessing its register block over the AHB-lite interface. This is a configuration that SoC integrators enable by defining CALIPTRA\_INTERNAL\_TRNG.

This TRNG block is a combination of entropy source and CSRNG implementations. For information, see the [ENTROPY\_SRC HWIP Technical Specification](https://opentitan.org/book/hw/ip/entropy_src/index.html) and the [CSRNG HWIP Technical Specification](https://opentitan.org/book/hw/ip/csrng/). The core code (see [entropy source](https://github.com/lowRISC/opentitan/tree/master/hw/ip/entropy_src) and [csrng](https://github.com/lowRISC/opentitan/tree/master/hw/ip/csrng)) is reused from here but the interface to the module is changed to AHB-lite. This design provides an interface to an external physical random noise generator. This is also referred to as a physical true random number generator (PTRNG). The PTRNG external source is a physical true random noise source. A noise source and its relation to an entropy source are defined by [SP 800-90B](https://csrc.nist.gov/publications/detail/sp/800-90b/final).

The block is instantiated based on a design parameter chosen at integration time. This is to provide options for SoC to reuse an existing TRNG to build an optimized SoC design. For the optimized scenarios, SoC needs to follow the [External-TRNG REQ HW API](#External-TRNG-REQ-HW-API).

The following figure shows the integrated TRNG block.

*Figure: Integrated TRNG block*

![](./images/integrated_TRNG.png)

The following figure shows the CSRNG block.

*Figure: CSRNG block*

![](./images/CSRNG_block.png)

The following figure shows the entropy source block.

*Figure: Entropy source block*

![](./images/entropy_source_block.png)

### Operation

Requests for entropy bits start with [command requests](https://opentitan.org/book/hw/ip/csrng/doc/theory_of_operation.html#general-command-format) over the AHB-lite interface to the csrng [CMD\_REQ](https://chipsalliance.github.io/caliptra-rtl/main/internal-regs/?p=clp.csrng_reg.CMD_REQ) register.

The following describes the fields of the command request header:

* Application Command: Selects one of five operations to perform. The commands supported are instantiate, reseed, generate, update, and uninstantiate.

* Command Length: Number of 32-bit words that can optionally be appended to the command. A value of zero will only transfer the command header. A value of 4'hc transfers the header plus an additional twelve 32-bit words of data.

* Command Flag0: flag0 is associated with the current command. Setting this field to True (4’h6) enables flag0 to be enabled. Note that flag0 is used for the instantiate and reseed commands only; for all other commands, the flag0 value is ignored.

* Generate Length: Only defined for the generate command, this field is the total number of cryptographic entropy blocks requested. Each unit represents 128 bits of entropy returned.  A value of 8 would return a total of 1024 bits. The maximum size supported is 4096.

First an instantiate command is requested over the SW application interface to initialize an instance in the CSRNG module. Depending on the flag0 and clen fields in the command header, a request to the entropy\_src module over the entropy interface is sent to seed the csrng. This can take a few milliseconds if the seed entropy is not immediately available.

Example instantiation:

acmd = 0x1 (Instantiate)

clen/flag0 = The seed behavior is described in the following table.

glen = Not used

| flag0 | clen | Description                                                  |
| :---- | :--- | :----------------------------------------------------------- |
| F     | 0    | Only entropy source seed is used.                            |
| F     | 1-12 | Entropy source seed is xor'ed with provided additional data. |
| T     | 0    | Seed of zero is used (no entropy source seed used).          |
| T     | 1-12 | Only provided additional data is used as seed.               |

Next a generate command is used to request generation of cryptographic entropy bits. The glen field defines how many 128 bit words are to be returned to the application interface. After the generated bits are ready, they can be read out via the GENBITS register. This register must be read out glen \* 4 times for each request made.

Example generate command:

acmd = 0x3 (Generate)

clen = 0

flag0 = false (4’h9)

glen = 4 (4 \*128 = 512b)

This requires 16 reads from GENBITS to read out all of the generated entropy.

### Configuration

The HW application interfaces are not supported. Only the SW application interface should be used for this design.

### Physical true random noise source signal descriptions

These are the top level signals defined in caliptra\_top.

| Name        | Input or output | Description                                                                                             |
| :---------- | :-------------- | :------------ |
| itrng0_data  | input           | Primary physical true random noise source (ES0) data. |
| itrng0_valid | input           | Primary source valid, asserted high for one cycle when data is valid. The expected valid output rate is about 50KHz. |
| itrng1_data  | input           | Secondary physical true random noise source (ES1) data, used only when the dual iTRNG entropy combiner is enabled; tie to 0 if unused. |
| itrng1_valid | input           | Secondary source valid, asserted high for one cycle when data is valid. Used only in dual-iTRNG mode; tie to 0 if unused. |
| itrng1_en    | input           | Dual iTRNG enable strap: enables the secondary entropy source (ES1) and the SHA3-384 entropy combiner. Tie to 0 for a single iTRNG. See [Dual iTRNG entropy combiner](#dual-itrng-entropy-combiner). |

The following figure shows the top level signals defined in caliptra\_top.

*Figure: caliptra\_top signals*

![](./images/caliptra_top_signals.png)

### Entropy source signal descriptions

The following table provides descriptions of the entropy source signals.

| Name                            | Input or output | Description                                                                                                                        |
| :------------------------------ | :-------------- | :--------------------------------------------------------------------------------------------------------------------------------- |
| clk_i                           | input           | All signal timings are related to the rising edge of clk.                                                                          |
| rst_ni                          | input           | The reset signal is active LOW and resets the core.                                                                                |
| debugUnlock_or_scan_mode_switch | input           | Zeroizes entropy\_src on debug lock/unlock, scan mode and lifecycle change. See [Entropy source zeroize](#entropy-source-zeroize). |
| entropy_src_rng_enable_o        | output          | Request from the entropy_src module to the physical true random noise source to start generating data.                             |
| entropy_src_rng_valid_i         | input           | Flag indicating the TRNG data is valid. Valid is asserted high for one cycle when data is valid.                                   |
| entropy_src_rng_bits_i          | input           | The internal TRNG data. Sampled when entropy_src_rng_valid_i is asserted high.                                                     |
| entropy_src_hw_if_i             | input           | Downstream block request for entropy bits.                                                                                         |
| entropy_src_hw_if_o             | output          | 384 bits of entropy data. Valid when es_ack is asserted high.                                                                      |

While `entropy_src_rng_enable_o` is asserted, entropy\_src accepts every `entropy_src_rng_bits_i` value marked by an asserted `entropy_src_rng_valid_i`; the noise source cannot be back-pressured.
The maximum supported rate is one `entropy_src_rng_bits_i` value (i.e. one sample) every two clock cycles.

The following figure shows the entropy source signals.

*Figure: Entropy source signals*

![](./images/entropy_source_signals.png)

### Entropy source zeroize

Writing 1 to `ENTROPY_SRC_CTRL.ZEROIZE` zeroizes entropy\_src and aborts any operation in progress, in any state.
entropy\_src is also zeroized on debug lock/unlock, scan mode and lifecycle change (`debugUnlock_or_scan_mode_switch`).
While a Caliptra fatal error is asserted, entropy\_src is held in zeroize.

Zeroize clears:
- all FIFOs, including their storage: the raw entropy FIFOs, the observe FIFO and the esfinal FIFO that holds the conditioned seeds
- the main and ack state machines, which return to idle
- the health test state, the health test watermark and the alert counters
- the SHA3 conditioner (see the Zeroize section of [SHA3](#sha3))

All state is cleared synchronously at the end of the zeroize cycle, except for the data of the packer FIFOs, which is cleared one cycle later and is never output in between.
In the zeroize cycle, no seed is acknowledged on the hardware interface, and `ENTROPY_DATA` and `FW_OV_RD_DATA` read 0.
Zeroize has precedence over the Error state of the state machines. They only return to the Error state if the local escalation is still asserted.

Zeroize does not clear:
- the configuration registers
- the interrupt and alert status
- the enable of the noise source: the noise source keeps running. The sample received in the zeroize cycle is dropped.

If entropy\_src is enabled, it restarts on its own after the zeroize: it runs the boot or startup health tests again and then delivers new seeds.
No seed is delivered from the state before the zeroize, so firmware does not need to disable and re-enable entropy\_src.
A pending request from CSRNG stays asserted and is served with a seed produced after the zeroize.

### CSRNG signal descriptions

The following table provides descriptions for the CSRNG signals.

| Name                       | Input or output | Description                                                                                           |
| :------------------------- | :-------------- | :---------------------------------------------------------------------------------------------------- |
| clk_i                      | input           | All signal timings are related to the rising edge of clk.                                             |
| rst_ni                     | input           | The reset signal is active LOW and resets the core.                                                   |
| otp_en_csrng_sw_app_read_i | input           | Enable firmware to access the ctr_drbg internal state and genbits through registers.                  |
| lc_hw_debug_en_i           | input           | Lifecycle that selects which diversification value is used for xoring with the seed from entropy_src. |
| entropy_src_hw_if_i        | input           | 384 bits of entropy data. Valid when es_ack is asserted high.                                         |
| entropy_src_hw_if_o        | output          | Downstream block request for entropy bits.                                                            |

The recommended enable sequence is to first enable entropy\_src and then CSRNG.
entropy\_src can be disabled and re-enabled while CSRNG remains enabled; pending seed requests from CSRNG are served once entropy\_src is re-enabled.

### FIPS considerations

The following sections illustrate the self-test parameter configuration. The
`entropy_src` block provides additional tests, but Caliptra focuses primarily
on the adaptive and repetition count tests, which are the ones strictly
required for FIPS compliance. Additional details can be found in NIST
publication SP 800-90B.

The TRNG must be re-initialized whenever self-test parameter changes are
needed. The initialization steps are as follows:

1. Disable `entropy_src`. `csrng` can remain enabled.
2. Apply new self-test configuration.
3. Enable `entropy_src`.

### Adaptive self-test window and thresholds

This section details the configuration of the `entropy_src` health test
windows and of the adaptive self-test thresholds.

#### Test windows

The size of a sample is determined by `CONF.RNG_BIT_ENABLE`:

* In multi-channel mode (`CONF.RNG_BIT_ENABLE` disabled), a sample consists of
  one bit from each of the 4 noise source lines.
* In single-channel mode (`CONF.RNG_BIT_ENABLE` enabled), a sample is one bit
  of the line selected by `CONF.RNG_BIT_SEL`.

The window size, in samples, depends on the operating mode:

* FIPS mode (`CONF.FIPS_ENABLE` enabled): the window size is configured in
  `HEALTH_TEST_WINDOWS.FIPS_WINDOW`, in samples.
* Boot-time / bypass mode (`CONF.FIPS_ENABLE` disabled): the window is
  configured in `HEALTH_TEST_WINDOWS.BYPASS_WINDOW`, in bits over all tested
  lines, so the window size is `BYPASS_WINDOW` / 4 samples in multi-channel
  mode and `BYPASS_WINDOW` samples in single-channel mode. Only the default
  value of 384 bits is supported: without the conditioner, each window of
  tested bits is output directly as one 384-bit seed (the CSRNG seed width).

In both modes, each tested noise source line contributes one bit per sample,
i.e. window size bits per window.

#### Threshold scope

Some health tests are executed on each noise source line individually. For
example, the Adaptive Proportion test counts the number of '1's of each line
over the window. In multi-channel mode (`CONF.RNG_BIT_ENABLE` disabled),
`CONF.THRESHOLD_SCOPE` selects the scope in which the results of these tests
are compared against the thresholds and health test failures are counted:

* `CONF.THRESHOLD_SCOPE` disabled: the count of each line is compared against
  the thresholds individually. This allows detecting the failure of a single
  noise source line.
* `CONF.THRESHOLD_SCOPE` enabled: the counts of all lines are summed up and the
  sum is compared against the thresholds. This setting should not be used in
  Caliptra.

In single-channel mode (`CONF.RNG_BIT_ENABLE` enabled), `CONF.THRESHOLD_SCOPE` has no effect.

#### Configuring adaptive self-test thresholds

`entropy_src` provides two variants of the NIST SP 800-90B Adaptive Proportion
test (Section 4.4.2), which declares an error if the count reaches the cutoff
value $C = 1 + critbinom(W, 2^{-H}, 1 - α)$, where $W$ is the window size and
$H$ the min-entropy per sample:

* The Adaptive Proportion test (`ADAPTP_HI_THRESHOLD`, `ADAPTP_LO_THRESHOLD`)
  treats the noise source lines as binary sources and counts the number of
  '1's. It is used when the lines are modeled as binary noise sources.
* The Adaptive Proportion Symbol test (`ADAPTPS_THRESHOLD`) treats the 4 lines
  together as a non-binary source producing 4-bit symbols. It counts how often
  the first symbol of the window occurs within the window.

##### Adaptive Proportion test

The thresholds depend on the number of bits `N` over which the compared count
is taken:

| Mode           | `CONF.THRESHOLD_SCOPE` disabled | `CONF.THRESHOLD_SCOPE` enabled |
| :------------- | :------------------------------ | :----------------------------- |
| Multi-channel  | `N` = window size               | `N` = 4 * window size          |
| Single-channel | `N` = window size               | `N` = window size              |

`CONF.THRESHOLD_SCOPE` enabled is listed for completeness only and should not
be used in Caliptra.

The test fails if the count of '1's is greater than or equal to
`ADAPTP_HI_THRESHOLD` or less than or equal to `ADAPTP_LO_THRESHOLD`, i.e. if
either the '1's or the '0's reach the cutoff value $C$. An
`ADAPTP_LO_THRESHOLD` of 0 (reset value) disables the low check. The
thresholds can then be configured as follows:

* `ADAPTP_HI_THRESHOLD` = $C$
* `ADAPTP_LO_THRESHOLD` = `N` - $C$

with $W$ = `N` and $H$ the min-entropy per bit. See the threshold calculations
below as an example.

$α = 2^{-40}$ (recommended)\
$H = 0.5$ (example, estimated entropy measured from hardware)\
$W$ = `N`\
$C = 1 + critbinom(W, 2^{-H}, 1 - α)$

##### Adaptive Proportion Symbol test

The Adaptive Proportion Symbol test is used in multi-channel mode, where each
sample is a 4-bit symbol. The test fails if the count of the first symbol
reaches `ADAPTPS_THRESHOLD`, so the threshold can be configured as follows:

* `ADAPTPS_THRESHOLD` = $C$

with $W$ = window size and $H$ the min-entropy per 4-bit symbol.

The same threshold registers are used in FIPS mode and in bypass mode.
Since the counts are accumulated over the window, the cutoff $C$ depends on
the window size, so thresholds calculated for the FIPS window are wrong for the
much smaller bypass window and vice versa. The thresholds therefore have to be set for the window of the
mode that is used, and reprogrammed (while `entropy_src` is disabled) when
switching between bypass and FIPS mode.

> Note: The `critbinom` function (critical binomial distribution function) is
> implemented by most spreadsheet applications.

### Recommended configuration

The configuration of the health tests depends on how the 4 noise source lines
can be modeled in the sense of NIST SP 800-90B. For the window size in the
different operating modes, see [Test windows](#test-windows).

#### Four independent binary noise sources

If the 4 lines come from independent noise sources, each line can be health
tested as a separate binary noise source:

1. Set `CONF.THRESHOLD_SCOPE` to disabled, so that the Adaptive Proportion
   test evaluates each line individually. The Repetition Count test always
   evaluates each line individually.
2. Set the window size to the window size defined by NIST SP 800-90B
   for binary noise sources. Each line is then tested over window size bits.
3. Calculate the `ADAPTP_HI_THRESHOLD`, `ADAPTP_LO_THRESHOLD` and
   `REPCNT_THRESHOLD` cutoffs with `N` = window size.

`entropy_src` only supports one set of cutoff values, shared by all 4 lines.
This configuration therefore requires a justification that:

* the 4 lines can legitimately be treated as independent noise sources, and
* the common cutoff values are appropriate for every line, i.e. they are
  derived from an entropy estimate that holds for each of the 4 lines.

If this cannot be justified, this configuration must not be used. Use one of
the following configurations instead.

#### Single-lane mode

Health test and condition a single binary line:

1. Set `CONF.RNG_BIT_ENABLE` to enabled and select the line with
   `CONF.RNG_BIT_SEL`. `CONF.THRESHOLD_SCOPE` has no effect in this mode.
2. Set the window size to the window size defined by NIST SP 800-90B
   for binary noise sources. The selected line is then tested over window
   size bits.
3. Calculate the `ADAPTP_HI_THRESHOLD`, `ADAPTP_LO_THRESHOLD` and
   `REPCNT_THRESHOLD` cutoffs for the selected line with `N` = window size.

#### 4-bit symbol mode

Treat the 4 lines together as a single noise source producing 4-bit symbols:

1. Keep `CONF.RNG_BIT_ENABLE` disabled (multi-channel mode).
2. Set the window size to the window size defined by NIST SP 800-90B
   for non-binary noise sources. Each sample is a 4-bit symbol.
3. Use the symbol-based tests: calculate the `ADAPTPS_THRESHOLD` (see
   [Adaptive Proportion Symbol test](#adaptive-proportion-symbol-test)) with
   `W` = window size and the `REPCNTS_THRESHOLD` (Repetition Count Symbol
   test), both with the min-entropy `H` per 4-bit symbol.

#### Repetition count test

The methodology used for calculating the repetition count threshold in the
ROM boot phase can be directly applied in all three configurations, using
the min-entropy per bit (independent sources, single-lane mode) or per 4-bit
symbol (4-bit symbol mode).


## Dual iTRNG entropy combiner

Some integrations require a **second physical noise source** — for example, a
secondary noise-generation technology deployed alongside the primary one. To
support this, Caliptra can instantiate a **second `entropy_src` (ES1)** next to
the primary source (`ES0`) while still feeding a **single CSRNG**. A dedicated
**SHA3-384 entropy combiner** sits between the two entropy sources and the CSRNG
and merges their conditioned outputs. This feature is only available when the
integrated TRNG is instantiated (`CALIPTRA_INTERNAL_TRNG`) and, per the interface
rules, is only enabled in Subsystem mode.
The following figure shows the dual iTRNG entropy combiner block.

*Figure: Dual iTRNG entropy combiner block*

![](./images/dual_entropy.png)

The combiner presents a single `entropy_src_hw_if` interface to CSRNG
and drives one such interface to each of ES0 and ES1. It operates in one of two
modes, selected by `CPTRA_HW_CONFIG.dual_iTRNG_en`:

* **Bypass mode (`dual_iTRNG_en == 0`, default):** the combiner is transparent.
  A CSRNG entropy request is forwarded to ES0 and ES0's response is returned
  unchanged; ES1 is never requested. This is functionally identical to the
  single-iTRNG datapath, so the default behavior of existing integrations is
  unchanged.
* **Combine mode (`dual_iTRNG_en == 1`):** one CSRNG request is fanned out to
  both ES0 and ES1. The combiner waits until both 384-bit conditioned seeds are
  captured, concatenates them as `ES0 || ES1` (768 bits — one SHA3-384 block,
  because 768 < the 832-bit SHA3-384 rate), hashes them through the shared
  `ot_sha3` gates, and returns the single 384-bit digest to CSRNG with one
  acknowledge. The FIPS status returned to CSRNG follows a configurable policy
  (AND of both sources by default, ES0-only, or a firmware-programmed value).

### Enabling the feature

Combine mode is enabled by `CPTRA_HW_CONFIG.dual_iTRNG_en`, a software-readable
bit that hardware drives from a dedicated `itrng1_en` integration input. The bit
resolves to 1 only in Subsystem mode with the internal TRNG present; in any other
configuration it reads 0 and the combiner stays in bypass. The same `itrng1_en`
input also gates the secondary physical-source pins (`itrng1_data` /
`itrng1_valid`). Each entropy source has its own external request output
(`etrng0_req` for ES0, `etrng1_req` for ES1).

### Power-on known-answer test (KAT) and AHB lock

Because FIPS certification requires a power-on KAT of every cryptographic block,
the combiner exposes an AHB-lite register interface used **only** by ROM. ROM
runs a self-contained KAT by writing a fixed message into `KAT_MSG`, programming
`KAT_MSG_LEN`, and pulsing `KAT_CTRL.start`; the combiner hashes that bounded
single-block message through the same `ot_sha3` datapath used operationally and
exposes the result in `KAT_DIGEST`. After the KAT, ROM sets the write-once
multi-bit (MuBi4) `AHB_LOCK`. Once locked, the KAT registers are zeroized and
read back as 0, and the FIPS combine policy is frozen, so runtime firmware cannot
observe KAT state or weaken the combination. Entropy never appears in any
AHB-readable register — the ES0/ES1 → combiner → CSRNG path is internal only.

### Zeroize

Writing 1 to `COMBINER_CTRL.zeroize` zeroizes the combiner in the following
cycle and aborts any combine or KAT operation in progress. The field is a
single-cycle pulse and reads back as 0.

The combiner is also zeroized on debug lock/unlock, scan mode and lifecycle
change.

Zeroize clears:
- the captured ES0/ES1 seeds and the combined digest
- the KAT message, length and digest, including the `KAT_MSG` and `KAT_MSG_LEN` registers
- the combiner FSM and the `ot_sha3` core

Zeroize does not clear the configuration (`COMBINER_CTRL.es_fips_policy`,
`es_fips_cfg`, `AHB_LOCK`) or the interrupt status registers.

`zeroize` remains writable after `AHB_LOCK` is set.

Outstanding ES0/ES1 requests stay asserted until they are acknowledged, and
seeds that were already captured are discarded and requested again. A CSRNG
request that was not yet acknowledged is completed with a digest of fresh seeds
from ES0 and ES1. A CSRNG request that was already acknowledged still waits for
`es_req` to be deasserted.

### Fault handling

The combiner is fault-hardened consistently with the surrounding OpenTitan
blocks: `AHB_LOCK` uses a MuBi4 encoding that is fail-safe to *locked*, and the
datapath sequencer uses a sparse Hamming-distance-3 (HD-3) FSM encoding. A
single-bit glitch that produces an undefined FSM code is trapped to a terminal
error state and latched into the combiner's error-interrupt status (alongside the
`ot_sha3` countermeasure errors).


## External-TRNG REQ HW API

For SoCs that choose to not instantiate Caliptra’s integrated TRNG, Caliptra provides a TRNGREQ HW API.

1. Caliptra asserts TRNG\_REQ wire (FW made the request for a TRNG).
2. SoC writes the TRNG architectural registers.
3. SoC writes a done bit in the TRNG architectural registers.
4. Caliptra desserts TRNG\_REQ.

The reason to have a separate interface from the SoC mailbox is to ensure that this request is not intercepted by any SoC FW agents that communicate with the SoC mailbox. It is required for FIPS compliance that this TRNG HW API is always handled by a SoC HW gasket logic and not handled by SoC ROM/FW code.

## SoC-SHA accelerator HW API

Caliptra provides a SHA accelerator HW API for Caliptra internal FW to use via mailbox or via DMA operations through the AXI subordinate interface. The SHA accelerator HW API is restricted on AXI for use by Caliptra via the AXI DMA assist block; this access restriction is enforced by checking logic on the AXI AxUSER signal associated with the request.

Using the HW API:

* A user of the HW API first locks the accelerator by reading the LOCK register. A read that returns the value 0 indicates that the resource was locked for exclusive use by the requesting user. A write of ‘1 clears the lock.
* The USER register captures the AXI USERID value of the requestor that locked the SHA accelerator. This is the only user that is allowed to control the SHA accelerator by performing AXI register writes. Writes by any other agent on the AXI subordinate interface are dropped.
* SHA supports **Mailbox** mode: SHA is computed on LENGTH (DLEN) bytes of data stored in the mailbox beginning at START\_ADDRESS. This computation is performed when the EXECUTE register is set by the user. When the operation is completed and the result in the DIGEST register is valid, SHA accelerator sets the VALID bit of the STATUS register.
* Mailbox-mode requests with START\_ADDRESS + DLEN greater than the mailbox capacity are rejected before any mailbox reads or hashing. Exact-fit requests are accepted. A rejected request leaves STATUS.VALID clear, clears EXECUTE, and sets the sticky ERROR1\_STS bit in the SHA accelerator's ERROR\_INTERNAL\_INTR\_R register. The corresponding error interrupt is asserted if enabled. Software may clear this write-one-to-clear status bit, correct the range, and retry under the same lock without resetting the accelerator. This range check does not apply to streaming or ICCM hashing.
* Note that even though the mailbox size is fixed, due to SHA save/restore function enhancement, there is no limit on the size of the block that needs to be SHAd. SOC needs to follow FW API
* The SHA computation engine in the SHA accelerator requires big endian data, but the SHA accelerator can accommodate mailbox input data in either the little endian or big endian format. By default, input data is assumed to be little endian and is swizzled to big endian at the byte level prior to computation. For the big endian format, data is loaded into the SHA engine as-is. Users may configure the SHA accelerator to treat data as big endian by setting the ENDIAN\_TOGGLE bit appropriately.
* See the register definition for the encodings.
* SHA engine also provides a ‘zeroize’ function through its CONTROL register to clear any of the SHA internal state. This can be used when the user wants to conceal previous state for debug or security reasons.

## JTAG implementation

For specific debug flows, see the [JTAG/TAP Debug](https://chipsalliance.github.io/Caliptra/doc/Caliptra.html#jtagtap-debug) section in Caliptra: A Datacenter System on a Chip (SoC) Root of Trust (RoT).

The following figure shows the JTAG implementation within the Caliptra boundary. The output of the existing DMI wrapper is used to find the non-Core (Caliptra uncore) aperture to route the JTAG commands.

Caliptra’s JTAG/TAP should be implemented as a TAP EP. JTAG is open if the debug mode is set at the time of Caliptra reset deassertion.

Note: If the debug security state switches to debug mode anytime, the security assets and keys are still flushed even though JTAG is not open.

The following table details the alias addresses for registers in soc ifc that are accessible through JTAG.
Debug Locked registers are a subset of registers accessible when debug intent is set, when debug is unlocked, or the lifecycle state is DEVICE_MANUFACTURING.
Debug Unlocked registers are accessible when debug is unlocked, or the lifecycle state is DEVICE_MANUFACTURING.

| Register Name                             | JTAG Address | Accessibility | Debug Locked | Debug Unlocked |
|-------------------------------------------|--------------|---------------|--------------|----------------|
| mbox_lock                                 | 7’h75        | RO            | YES          | YES            |
| mbox_cmd                                  | 7’h76        | RW            | YES          | YES            |
| mbox_dlen                                 | 7’h50        | RW            | YES          | YES            |
| mbox_dataout                              | 7’h51        | RO            | YES          | YES            |
| mbox_datain                               | 7’h62        | WO            | YES          | YES            |
| mbox_status                               | 7’h52        | RW            | YES          | YES            |
| mbox_execute                              | 7’h77        | WO            | YES          | YES            |
| CPTRA_BOOT_STATUS                         | 7’h53        | RO            | YES          | YES            |
| CPTRA_HW_ERRROR_ENC                       | 7’h54        | RO            | YES          | YES            |
| CPTRA_FW_ERROR_ENC                        | 7’h55        | RO            | YES          | YES            |
| SS_UDS_SEED_BASE_ADDR_L                   | 7’h56        | RO            |              | YES            |
| SS_UDS_SEED_BASE_ADDR_H                   | 7’h57        | RO            |              | YES            |
| CPTRA_HW_ERROR_FATAL                      | 7’h58        | RO            | YES          | YES            |
| CPTRA_FW_ERROR_FATAL                      | 7’h59        | RO            | YES          | YES            |
| CPTRA_HW_ERROR_NON_FATAL                  | 7’h5a        | RO            | YES          | YES            |
| CPTRA_FW_ERROR_NON_FATAL                  | 7’h5b        | RO            | YES          | YES            |
| CPTRA_DBG_MANUF_SERVICE_REG               | 7’h60        | RW            | YES          | YES            |
| CPTRA_BOOTFSM_GO                          | 7’h61        | RW            | YES          | YES            |
| SS_DEBUG_INTENT                           | 7’h63        | RW            |              | YES            |
| SS_CALIPTRA_BASE_ADDR_L                   | 7’h64        | RW            |              | YES            |
| SS_CALIPTRA_BASE_ADDR_H                   | 7’h65        | RW            |              | YES            |
| SS_MCI_BASE_ADDR_L                        | 7’h66        | RW            |              | YES            |
| SS_MCI_BASE_ADDR_H                        | 7’h67        | RW            |              | YES            |
| SS_RECOVERY_IFC_BASE_ADDR_L               | 7’h68        | RW            |              | YES            |
| SS_RECOVERY_IFC_BASE_ADDR_H               | 7’h69        | RW            |              | YES            |
| SS_OTP_FC_BASE_ADDR_L                     | 7’h6A        | RW            |              | YES            |
| SS_OTP_FC_BASE_ADDR_H                     | 7’h6B        | RW            |              | YES            |
| SS_STRAP_GENERIC_0                        | 7’h6C        | RW            |              | YES            |
| SS_STRAP_GENERIC_1                        | 7’h6D        | RW            |              | YES            |
| SS_STRAP_GENERIC_2                        | 7’h6E        | RW            |              | YES            |
| SS_STRAP_GENERIC_3                        | 7’h6F        | RW            |              | YES            |
| SS_DBG_SERVICE_REG_REQ                    | 7’h70        | RW            | YES          | YES            |
| SS_DBG_SERVICE_REG_RSP                    | 7’h71        | RO            | YES          | YES            |
| SS_DBG_UNLOCK_LEVEL0                      | 7’h72        | RW            |              | YES            |
| SS_DBG_UNLOCK_LEVEL1                      | 7’h73        | RW            |              | YES            |
| SS_STRAP_CALIPTRA_DMA_AXI_USER            | 7’h74        | RW            |              | YES            |
| SS_EXTERNAL_STAGING_AREA_BASE_ADDR_L      | 7’h78        | RW            |              | YES            |
| SS_EXTERNAL_STAGING_AREA_BASE_ADDR_H      | 7’h79        | RW            |              | YES            |


*Figure: JTAG implementation*

![](./images/JTAG_implementation.png)

# Cryptographic subsystem architecture

The architecture of Caliptra cryptographic subsystem includes the following components:

* Symmetric cryptographic primitives
    * De-obfuscation engine
    * SHA512/384 (based on NIST FIPS 180-4 [2])
    * SHA256 (based on NIST FIPS 180-4 [2])
    * HMAC512 (based on [NIST FIPS 198-1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.198-1.pdf) [5] and [RFC 4868](https://tools.ietf.org/html/rfc4868) [6])
    * HMAC256 (based on [NIST FIPS 198-1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.198-1.pdf) [5] and [RFC 4868](https://tools.ietf.org/html/rfc4868) [6])
    * SHA3 (based on [NIST FIPS 202](https://doi.org/10.6028/NIST.FIPS.202) [17])
* Public-key cryptography
    * NIST Secp384r1 Deterministic Digital Signature Algorithm (based on FIPS-186-4 [11] and RFC 6979 [7])
* Key vault
    * Key slots
    * Key slot management

The high-level architecture of Caliptra cryptographic subsystem is shown in the following figure.

*Figure: Caliptra cryptographic subsystem*

![](./images/Crypto-2p0.png)

## SHA512/SHA384

SHA512 is a function of cryptographic hash algorithm SHA-2. The hardware implementation is based on [Secworks/SHA512](https://github.com/secworks/sha512) [1]. This implementation complies with the functionality in NIST FIPS 180-4 [2]. The implementation supports the SHA512 variants SHA-512/224, SHA-512/256, SHA384 and SHA512.

The SHA512 algorithm is described as follows:

* The message is padded by the host and broken into 1024-bit chunks
* For each chunk:
     * The message is fed to the SHA512 core
     * The core should be triggered by the host
     * The SHA512 core status is changed to ready after hash processing
* The result digest can be read after feeding all message chunks

### Operation

#### Padding

The message should be padded before feeding to the hash core. The input message is taken, and some padding bits are appended to it to get it to the desired length. The bits that are used for padding are simply ‘0’ bits with a leading ‘1’ (100000…000). The appended length of the message (before pre-processing), in bits, is a 128-bit big-endian integer.

The total size should be equal to 128 bits short of a multiple of 1024 since the goal is to have the formatted message size as a multiple of 1024 bits (N x 1024). The following figure shows the SHA512 input formatting.

*Figure: SHA512 input formatting*

![](./images/SHA512_input.png)

#### Hashing

The SHA512 core performs 80 iterative operations to process the hash value of the given message. The algorithm processes each block of 1024 bits from the message using the result from the previous block. For the first block, the initial vectors (IV) are used for starting the chain processing of each 1024-bit block.

### FSM

The SHA512 architecture has the finite-state machine as shown in the following figure.

*Figure: SHA512 FSM*

![](./images/SHA512_fsm.png)

### Signal descriptions

The SHA512 architecture inputs and outputs are described in the following table.

| Name            | Inputs and outputs | Description                                                                                       |
|-----------------|--------------------|---------------------------------------------------------------------------------------------------|
| clk             | input              | All signal timings are related to the rising edge of clk.                                         |
| reset_n         | input              | The reset signal is active LOW and resets the core. This is the only active LOW signal.           |
| init            | input              | The core is initialized and processes the first block of message.                                 |
| next            | input              | The core processes the rest of the message blocks using the result from the previous blocks.      |
| mode\[1:0\]     | input              | Indicates the hash type of the function. This can be: <br>- SHA512/224 <br>- SHA512/256 <br>- SHA384 <br>- SHA512 |
| zeroize         | input              | The core clears all internal registers to avoid any SCA information leakage.                      |
| block\[1023:0\] | input              | The input padded block of message.                                                                |
| ready           | output             | When HIGH, the signal indicates the core is ready.                                                |
| digest\[511:0\] | output             | The hashed value of the given block.                                                              |
| digest_valid    | output             | When HIGH, the signal indicates that the result is ready.                                         |

### Address map

The SHA512 address map is shown here: [sha512\_reg -- clp Reference (chipsalliance.github.io)](https://chipsalliance.github.io/caliptra-rtl/main/internal-regs/?p=clp.sha512_reg)

### Pseudocode

The following pseudocode demonstrates how the SHA512 interface can be implemented.

*Figure: SHA512 pseudocode*

![](./images/SHA512_pseudo.png)

### Command sequencing

Only one hash operation, started by an “init” command, a “next” command (with or without “restore”), or a PCR hash generation start, is accepted between zeroize commands. FW must send a zeroize after each hash operation completes (and after reading the digest) before starting a new one; the first operation after reset does not require a prior zeroize. A zeroize also clears the PCR hash used for PCR signing, so after a PCR hash generation, FW must complete all PCR signing operations that use it before sending the zeroize (see [PCR signing](#pcr-signing)). An “init” sent without an intervening zeroize is ignored: the digest registers are cleared, and the VALID status bit stays low and “next” and “restore” commands are ignored until the next zeroize. The PCR hash generation VALID status bit is cleared by a zeroize and by every PCR hash generation start command written while the engine is ready, including one that is ignored because no zeroize preceded it. FW must poll READY before sending each command; commands other than zeroize are ignored while the engine is not ready.

### SCA countermeasure

We do not propose any countermeasure to protect the hash functions. Inherently, hash functions do not work like other cryptographic engines. Hash functions target integrity without requiring a secret key. Hence, the attacker can target only messages. Also, the attacker cannot build a CPA or DPA platform on the hash function because the same message ideally gives the same side-channel behavior.

If the attacker works on the multi-message mechanism, the attacker then needs to work with single trace attacks, which are very unlikely in ASIC/FPGA implementations. Also, our hash implementation is a noisy platform. As a result, we do not propose any SCA implementation countermeasure on the hash functions.

### Performance

The SHA512 core performance is reported considering two different architectures: pure hardware architecture, and hardware/software architecture. These are described next.

#### Pure hardware architecture

In this architecture, the SHA512 interface and controller are implemented in hardware. The performance specification of the SHA512 architecture is shown in the following table.

| Operation             | Cycle count \[CCs\] | Time \[us\] @ 400 MHz | Throughput \[op/s\] |
| :-------------------- | :------------------ | :-------------------- | :------------------ |
| Data_In transmission  |                     | 0.08                  |                     |
| Process               | 87                  | 0.22                  |                     |
| Data_Out transmission | 16                  | 0.04                  |                     |
| Single block          | 136                 | 0.34                  | 2,941,176           |
| Double block          | 224                 | 0.56                  | 1,785,714           |
| 1 KiB message         | 840                 | 2.10                  | 476,190             |
| 128 KiB message       | 17,632              | 44.08                 | 22,686              |

#### Hardware/software architecture

In this architecture, the SHA512 interface and controller are implemented in RISC-V core. The performance specification of the SHA512 architecture is shown in the following table.

| Operation             | Cycle count \[CCs\] | Time \[us\]\] @ 400 MHz | Throughput \[op/s\] |
| :-------------------- | :------------------ | :---------------------- | :------------------ |
| Data_In transmission  | 990                 | 2.48                    |                     |
| Process               | 139                 | 0.35                    |                     |
| Data_Out transmission | 387                 | 0.97                    |                     |
| Single block          | 1,516               | 3.79                    | 263,852             |
| Double block          | 2,506               | 6.27                    | 159,617             |
| 1 KiB message         | 9,436               | 23.59                   | 42,391              |
| 128 KiB message       | 1,015,276           | 2,538.19                | 394                 |

#### Pure software architecture

In this architecture, the SHA512 algorithm is implemented fully in software. The implementation is derived from the [OpenSSL](https://www.openssl.org/docs/man3.0/man3/SHA512.html) SHA512 implementation [3]. The performance numbers for this architecture are shown in the following table.

| Data size |  Cycle count |
| :------------ | :-------------- |
| 1 KiB         | 147,002         |
| 4 KiB         | 532,615         |
| 8 KiB         | 1,046,727       |
| 12 KiB        | 1,560,839       |
| 128 KiB       | 16,470,055      |

## SHA256

SHA256 is a function of the SHA-2 cryptographic hash algorithm. The hardware implementation is based on [Secworks/SHA256](https://github.com/secworks/sha256) [1]. The implementation supports the two variants: SHA256/224 and SHA256.

The SHA256 algorithm is described as follows:

* The message is padded by the host and broken into 512-bit chunks
* For each chunk:
     * The message is fed to the sha256 core
     * The core should be triggered by the host
     * The sha256 core status is changed to ready after hash processing
* The result digest can be read after feeding all message chunks


### Operation

#### Padding

The message should be padded before feeding to the hash core. The input message is taken, and some padding bits are appended to the message to get it to the desired length. The bits that are used for padding are simply ‘0’ bits with a leading ‘1’ (100000…000). The appended length of the message (before pre-processing), in bits, is a 64-bit big-endian integer.

The total size should be equal to 64 bits, short of a multiple of 512 because the goal is to have the formatted message size as a multiple of 512 bits (N x 512).

The following figure shows SHA256 input formatting.

*Figure: SHA256 input formatting*

![](./images/SHA256_input.png)

#### Hashing

The SHA256 core performs 64 iterative operations to process the hash value of the given message. The algorithm processes each block of 512 bits from the message using the result from the previous block. For the first block, the initial vectors (IV) are used to start the chain processing of each 512-bit block.

### FSM

The SHA256 architecture has the finite-state machine as shown in the following figure.

*Figure: SHA256 FSM*

![](./images/SHA256_fsm.png)

### Signal descriptions

The SHA256 architecture inputs and outputs are described as follows.

| Name            | Input or output | Description                                                                                  |
| :-------------- | :-------------- | :------------------------------------------------------------------------------------------- |
| clk             | input           | All signal timings are related to the rising edge of clk.                                    |
| reset_n         | input           | The reset signal is active LOW and resets the core. This is the only active LOW signal.      |
| init            | input           | The core is initialized and processes the first block of message.                            |
| next            | input           | The core processes the rest of the message blocks using the result from the previous blocks. |
| mode            | input           | Indicates the hash type of the function. This can be: <br> - SHA256/224 <br> - SHA256        |
| zeroize         | input           | The core clears all internal registers to avoid any SCA information leakage.                 |
| WNTZ_MODE*      | input           | SHA256 core is configured in Winternitz verification mode.                                   |
| WNTZ_W\[3:0\]*  | input           | Winternitz W value.                                                                          |
| WNTZ_N_MODE*    | input           | Winternitz n value(SHA192/SHA256 --> n = 24/32)                                              |
| block\[511:0\]  | input           | The input padded block of message.                                                           |
| ready           | output          | When HIGH, the signal indicates the core is ready.                                           |
| digest\[255:0\] | output          | The hashed value of the given block.                                                         |
| digest_valid    | output          | When HIGH, the signal indicates the result is ready.                                         |

\* For more information about these inputs, please refer to LMS accelerator section.

### Address map

The SHA256 address map is shown here: [sha256\_reg -- clp Reference (chipsalliance.github.io)](https://chipsalliance.github.io/caliptra-rtl/main/internal-regs/?p=clp.sha256_reg).

### Pseudocode

The following pseudocode demonstrates how the SHA256 interface can be implemented.

*Figure: SHA256 pseudocode*

![](./images/SHA256_pseudo.png)

### SCA countermeasure

We do not propose any countermeasure to protect the hash functions. For more information, see SCA countermeasure in the [SHA512/SHA384](#sha512sha384) section.

### Performance

The SHA256 core performance is reported considering two different architectures: pure hardware architecture, and hardware/software architecture. These are described next.

#### Pure hardware architecture

In this architecture, the SHA256 interface and controller are implemented in hardware. The performance specification of the SHA256 architecture is reported as shown in the following table.

| Operation             | Cycle count \[CCs\] | Time \[us\] @ 400 MHz | Throughput \[op/s\] |
| :-------------------- | :------------------ | :-------------------- | :------------------ |
| Data_In transmission  | 17                  | 0.04                  |                     |
| Process               | 66                  | 0.17                  |                     |
| Data_Out transmission | 8                   | 0.02                  |                     |
| Single block          | 91                  | 0.23                  | 4,395,604           |
| Double block          | 158                 | 0.40                  | 2,531,646           |
| 1 KiB message         | 1163                | 2.91                  | 343,938             |

#### Hardware/software architecture

In this architecture, the SHA256 interface and controller are implemented in RISC-V core. The performance specification of the SHA256 architecture is reported as shown in the following table.

| Operation             | Cycle count \[CCs\] | Time \[us\] @ 400 MHz | Throughput \[op/s\] |
| :-------------------- | :------------------ | :-------------------- | :------------------ |
| Data_In transmission  | 500                 | 1.25                  |                     |
| Process               | 66                  | 0.17                  |                     |
| Data_Out transmission | 195                 | 0.49                  |                     |
| Single block          | 761                 | 1.90                  | 525,624             |
| Double block          | 1355                | 3.39                  | 295,203             |
| 1 KiB message         | 8761                | 21.90                 | 45,657              |

## SHA3

The SHA3 HWIP performs the hash functions, whose purpose is to check the integrity of the received message.
It supports various SHA3 hashing functions including SHA3 Extended Output Function (XOF) known as SHAKE functions.
The details of the operation are described in the [SHA3 specification, FIPS 202](https://csrc.nist.gov/publications/detail/fips/202/final) known as _sponge construction_.
It has been adapted from OpenTitan and you can find documentation describing the functionality of the KMAC block it was derived from [here](https://opentitan.org/book/hw/ip/kmac/index.html).
In the current use cases of the SHA3 HW IP, either (a) messages are not considered secret (External Mu), or (b) SCA hardening would not be meaningful (HPKE in OCP L.O.C.K.), hence there are no SCA requirements.

### Features
- Support for SHA3-224, 256, 384, 512, SHAKE[128, 256] and cSHAKE[128, 256]
- Support byte-granularity on input message
- Support arbitrary output length for SHAKE, cSHAKE
- Support customization input string S, and function-name N up to 36 bytes total
- 64b x 10 depth Message FIFO
- Zeroize through the `SHA3_CTRL.ZEROIZE` register and on debug/scan mode switch
- Performance (at 100 MHz):
  - SHA3-224: 2.93 B/cycle, 2.34 Gbit/s - 1.19 B/cycle, 952 Mbit/s (DOM)
  - SHA3-512: 1.47 B/cycle, 1.18 Gbit/s - 0.59 B/cycle, 472 Mbit/s (DOM)

### Design Details

#### Keccak Round

A Keccak round implements the Keccak_f function described in the SHA3 specification.
Keccak round logic in SHA3 HWIP not only supports 1600 bit internal states but also all possible values {25, 50, 100, 200, 400, 800, 1600} based on a parameter `Width`.
Keccak permutations in the specification allow arbitrary number of rounds.
This module, however, supports Keccak_f which always runs `12 + 2*L` rounds, where $$ L = log_2 {( {Width \over 25} )} $$ .
For instance, 200 bits of internal state run 18 rounds.
SHA3 instantiates the Keccak round module with 1600 bit.

![](./images/sha3-keccak-round.svg)

Keccak round logic has two phases inside.
Theta, Rho, Pi functions are executed at the 1st phase.
Chi and Iota functions run at the 2nd phase.
The first phase and the second phase run in the same cycle.

To save circuit area, the Chi function uses 800 instead 1600 DOM multipliers but the multipliers are fully pipelined.
The Chi and Iota functions are thus separately applied to the two halves of the state and the 2nd phase takes in total three clock cycles to complete.
In the first clock cycle of the 2nd phase, the first stage of Chi is computed for the first lane halves of the state.
In the second clock cycle, the new first lane halves are output and written to state register.
At the same time, the first stage of Chi is computed for the second lane halves.
In the third clock cycle, the new second lane halves are output and written to the state register.

#### Padding for Keccak

Padding logic supports SHA3/SHAKE/cSHAKE algorithms.
cSHAKE needs the extra inputs for the Function-name `N` and the Customization string `S`.
Other than that, SHA3, SHAKE, and cSHAKE share similar datapath inside the padding module except the last part added next to the end of the message.
SHA3 adds `2'b 10`, SHAKE adds `4'b 1111`, cSHAKE adds `2'b00` then `pad10*1()` follows.
All are little-endian values.

Interface between this padding logic and the MSG_FIFO follows the conventional FIFO interface.
So `caliptra_prim_fifo_*` can talk to the padding logic directly.
This module talks to Keccak round logic with a more memory-like interface.
The interface has an additional address signal on top of the valid, ready, and data signals.

![](./images/sha3-padding.svg)

The hashing process begins when the software issues the start command to `CMD` .
If cSHAKE is enabled, the padding logic expands the prefix value (`N || S` above) into a block size.
The block size is determined by the `CFG_SHADOWED.kstrength`.
If the value is 128, the block size will be 168 bytes.
If it is 256, the block size will be 136 bytes.
The expanded prefix value is transmitted to the Keccak round logic.
After sending the block size, the padding logic triggers the Keccak round logic to run a full 24 rounds.

If the mode is not cSHAKE, or cSHAKE mode and the prefix block has been processed, the padding logic accepts the incoming message bitstream and forward the data to the Keccak round logic in a block granularity.
The padding logic controls the data flow and makes the Keccak logic to run after sending a block size.

After the software writes the message bitstream, it should issue the Process command into `CMD` register.
The padding logic, after receiving the Process command, appends proper ending bits with respect to the `CFG_SHADOWED.mode` value.
The logic writes 0 up to the block size to the Keccak round logic then ends with 1 at the end of the block.

![](./images/sha3-padding-fsm.svg)

After the Keccak round completes the last block, the padding logic asserts an `absorbed` signal to notify the software.
At this point, the software is able to read the digest in `STATE` memory region.
If the output length is greater than the Keccak block rate in SHAKE and cSHAKE mode, the software may run the Keccak round manually by issuing Run command to `CMD` register.

The software completes the operation by issuing Done command after reading the digest.
The padding logic clears internal variables and goes back to Idle state.

#### Message FIFO

The SHA3 HWIP has a compile-time configurable depth message FIFO inside.
The message FIFO receives incoming message bitstream regardless of its byte position in a word.
Then it packs the partial message bytes into the internal 64 bit data width.
After packing the data, the logic stores the data into the FIFO until the internal SHA3 engine consumes the data.

##### FIFO Depth calculation

The depth of the message FIFO is chosen to cover the throughput of the software or other producers such as DMA engine.
The size of the message FIFO is enough to hold the incoming data while the SHA3 engine is processing the previous block.
Default design parameters assume the system characteristics as below:

- `kmac_pkg::RegLatency`: The register write takes 5 cycles.
- `kmac_pkg::Sha3Latency`: Keccak round latency takes 24 cycles.

##### Empty and Full status

Under normal operating conditions, the SHA3 engine will process data a lot faster than software can push it to the Message FIFO.
The Message FIFO depth observable from `STATUS.fifo_depth` will remain **0** while the `STATUS.fifo_empty` status bit is lowered for one clock cycle whenever software provides new data.

After the SHA3 engine starts popping the data again, the Message FIFO will eventually run empty again and the `fifo_empty` status interrupt will fire.
Note that the `fifo_empty` status interrupt will not fire if i) one of the hardware application interfaces is using the SHA3 block, ii) the SHA3 core is not in the `Absorb` state, or iii) after software has written the `Process` command.

If software pushes data to the Message FIFO while it is full, the write operation is blocked until there is again space in the FIFO.
This means the processor is effectively stalled.
If the SHA3 engine is currently running and software fills up the Message FIFO, the resulting stall won't take more than 100 clock cycles.
The stall mechanism prevents data loss and the upper bound on the wait time avoids software needing to poll the `STATUS.fifo_depth` field before writing data.

### Programmer's guide

The software can update the SHA3 configurations only when the IP is in the idle state.
The software should check `STATUS.sha3_idle` before updating the configurations.
The software must first program `CFG_SHADOWED.msg_endianness` and `CFG_SHADOWED.state_endianness` at the initialization stage.
These determine the byte order of incoming messages (msg_endianness) and the Keccak state output (state_endianness).

#### Software Initiated SHA3 process

This section describes the expected software process to run the SHA3 HWIP.
At first, the software configures `CFG_SHADOWED.kmac_en` for the operation.
If SHA3 is enabled, the software should configure `CFG_SHADOWED.mode` to cSHAKE and `CFG_SHADOWED.kstrength` to 128 or 256 bit security strength.
The software also updates `PREFIX` registers if cSHAKE mode is used.
Current design does not convert cSHAKE mode to SHAKE even if `PREFIX` is empty string.
It is the software's responsibility to change the `CFG_SHADOWED.mode` to SHAKE in case of empty `PREFIX`.
The SHA3 HWIP uses `PREFIX` registers as it is.
It means that the software should update `PREFIX` with encoded values.

After configuring, the software notifies the SHA3 engine to accept incoming messages by issuing Start command into `CMD`.
If Start command is not issued, the incoming message is discarded.

After the software pushes all messages, it issues Process command to `CMD` for SHA3 engine to complete the sponge absorbing process.
SHA3 hashing engine pads the incoming message as defined in the SHA3 specification.

After the SHA3 engine completes the sponge absorbing step, it generates `kmac_done` interrupt.
Or the software can poll the `STATUS.squeeze` bit until it becomes 1.
In this stage, the software may run the Keccak round manually.

If the desired digest length is greater than the Keccak rate, the software issues Run command for the Keccak round logic to run one full round after the software reads the current available Keccak state.
At this stage, SHA3 does not raise an interrupt when the Keccak round completes the software initiated manual run.
The software should check `STATUS.squeeze` register field for the readiness of `STATE` value.

After the software reads all the digest values, it issues Done command to `CMD` register to clear the internal states.
Done command clears the Keccak state, FSM in SHA3, and a few internal variables.

#### Zeroize

Writing 1 to `SHA3_CTRL.ZEROIZE` clears all message and digest data and aborts any operation in progress, in any state.
SHA3 is also zeroized on debug lock/unlock, scan mode and lifecycle change.
While a Caliptra fatal error is asserted, SHA3 is held in zeroize.
Each register is cleared synchronously in the zeroize cycle.

Zeroize clears:
- the Keccak state, the padding buffer and the message FIFO
- the `STATE` read data, including the copy held in the TL-UL adapter
- the SHA3 FSMs, the internal counters and any pending command, the engine returns to idle

Bus transactions in flight complete normally.
A `STATE` read in the zeroize cycle returns 0.
Zeroize has precedence over the terminal error state and returns the SHA3 FSMs to idle.
The FSMs only return to the terminal error state if the escalation signal is still asserted.

After zeroize, the software must wait for `STATUS.sha3_idle` to start a new operation with the Start command.

#### Endianness

This SHA3 HWIP operates in little-endian.
Internal SHA3 hashing engine receives in 64-bit granularity.
The data written to SHA3 is assumed to be little endian.

The software may write/read the data in big-endian order if `CFG_SHADOWED.msg_endianness` or `CFG_SHADOWED.state_endianness` is set.
If the endianness bit is 1, the data is assumed to be big-endian.
So, the internal logic byte-swap the data.
For example, when the software writes `0xDEADBEEF` with endianness as 1, the logic converts it to `0xEFBEADDE` then writes into MSG_FIFO.


## HMAC512/HMAC384

Hash-based message authentication code (HMAC) is a cryptographic authentication technique that uses a hash function and a secret key. HMAC involves a cryptographic hash function and a secret cryptographic key. This implementation supports the HMAC512 variants HMAC-SHA-512-256 and HMAC-SHA-384-192 as specified in [NIST FIPS 198-1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.198-1.pdf) [5]. The implementation is compatible with the HMAC-SHA-512-256 and HMAC-SHA-384-192 authentication and integrity functions defined in [RFC 4868](https://tools.ietf.org/html/rfc4868) [6].

Caliptra HMAC implementation uses SHA512 as the hash function, accepts a 512-bit key, and generates a 512-bit tag.

The implementation also supports PRF-HMAC-SHA-512. The PRF-HMAC-SHA-512 algorithm is identical to HMAC-SHA-512-256, except that variable-length keys are permitted, and the truncation step is not performed.

The HMAC algorithm is described as follows:
* The key is fed to the HMAC core to be padded
* The message is broken into 1024-bit chunks by the host
* For each chunk:
     * The message is fed to the HMAC core
     * The HMAC core should be triggered by the host
     * The HMAC core status is changed to ready after hash processing
* The result digest can be read after feeding all message chunks


### Operation

#### Padding

The message should be padded before feeding to the HMAC core. Internally, the i\_padded key is concatenated with the message. The input message is taken, and some padding bits are appended to the message to get it to the desired length. The bits that are used for padding are simply ‘0’ bits with a leading ‘1’ (100000…000).

The total size should be equal to 128 bits, short of a multiple of 1024 because the goal is to have the formatted message size as a multiple of 1024 bits (N x 1024).

*Figure: HMAC input formatting*

![](./images/HMAC_input.png)

The following figures show examples of input formatting for different message lengths.

*Figure: Message length of 1023 bits*

![](./images/msg_1023.png)

When the message is 1023 bits long, padding is given in the next block along with message size.

*Figure: 1 bit padding*

![](./images/1_bit.png)

When the message size is 895 bits, a padding of ‘1’ is also considered valid, followed by the message size.

*Figure: Multi block message*

![](./images/msg_multi_block.png)

Messages with a length greater than 1024 bits are broken down into N 1024-bit blocks. The last block contains padding and the size of the message.


#### Hashing

The HMAC512 core performs the sha2-512 function to process the hash value of the given message. The algorithm processes each block of the 1024 bits from the message, using the result from the previous block. This data flow is shown in the following figure.

*Figure: HMAC-SHA-512-256 data flow*

![](./images/HMAC_SHA_512_256.png)

The HMAC384 core performs the sha2-384 function to process the hash value of the given message. The algorithm processes each block of the 1024 bits from the message, using the result from the previous block. This data flow is shown in the following figure.

*Figure: HMAC-SHA-384-192 data flow*

![](./images/HMAC_SHA_384_192.png)

### FSM

The HMAC architecture has the finite-state machine as shown in the following figure.

*Figure: HMAC FSM*

![](./images/HMAC_FSM.png)

### Multi-block operations

An HMAC operation starts with `INIT` on the first block and ends with the first block that has `LAST` set (`INIT|LAST` for a single block, otherwise `NEXT|LAST`). Each block without `LAST` produces an intermediate SHA-512 chaining state, not an HMAC tag.

* `NEXT` is accepted only while an operation started by `INIT` is in flight. A `NEXT` (with or without `LAST`) issued after the final tag, after zeroize, or before any `INIT` is rejected and sets `error2_sts`.
* If the key or block was read from the key vault, or the result is routed to the key vault, no intermediate or final result is written to `TAG`. The key vault provenance and the `KEY` register lock are held until the final tag or zeroize, and the key vault write happens only on the final tag.
* In CSR mode, intermediate results are not written to `TAG`; only the final tag is.
* Key vault read controls and `CSR_MODE` cannot be changed while an operation is in flight. They must be programmed before `INIT`, or the operation must be zeroized.

### CSR Mode

When the CSR Mode register is set, the HMAC512 core uses the value latched from the cptra_csr_hmac_key interface pins in place of the API key register. These pins are latched internally after powergood assertion during DEVICE_MANUFACTURING lifecycle state. During debug mode operation this value is overridden with all 1's, and during any other lifecycle state it has a value of zero.

ROM must set `internal_csr_hmac_key_lock` (write-1-to-set) before handing off to FMC. Once the lock is set, the latched CSR HMAC key is cleared to zero, so FMC and Runtime FW can never use it. The lock is cleared only by warm or cold reset. A firmware-update (hitless) reset does not clear it, so the key stays unavailable through hitless updates.

### Signal descriptions

The HMAC architecture inputs and outputs are described in the following table.

| Name                        | Input or output | Description  |
| :-------------------------- | :-------------- | :----------- |
| clk                         | input           | All signal timings are related to the rising edge of clk.                                                                                                                   |
| reset_n                     | input           | The reset signal is active LOW and resets the core. This is the only active LOW signal.                                                                                     |
| init                        | input           | The core is initialized and processes the key and the first block of the message.                                                                                           |
| next                        | input           | The core processes the rest of the message blocks using the result from the previous blocks.                                                                                |
| zeroize                     | input           | The core clears all internal registers to avoid any SCA information leakage.                                                                                                |
| csr_mode                    | input           | When set, the key comes from the cptra_csr_hmac_key interface pins. This key is valid only during MANUFACTURING mode.                                                       |
| mode                        | input           | Indicates the hmac type of the function. This can be: <br>- HMAC384 <br>- HMAC512.                                                                                          |
| cptra_csr_hmac_key\[511:0\] | input           | The key to be used during csr mode.                                                                                                                                         |
| key\[511:0\]                | input           | The input key.                                                                                                                                                              |
| block\[1023:0\]             | input           | The input padded block of message.                                                                                                                                          |
| LFSR_seed\[383:0\]          | Input           | The input to seed PRNG to enable the masking countermeasure for SCA protection.                                                                                             |
| ready                       | output          | When HIGH, the signal indicates the core is ready.                                                                                                                          |
| tag\[511:0\]                | output          | The HMAC value of the given key or block. For PRF-HMAC-SHA-512, a 512-bit tag is required. For HMAC-SHA-512-256, the host is responsible for reading 256 bits from the MSB. |
| tag_valid                   | output          | When HIGH, the signal indicates the result is ready.                                                                                                                        |

### Address map

The HMAC address map is shown here: [hmac\_reg -- clp Reference (chipsalliance.github.io)](https://chipsalliance.github.io/caliptra-rtl/main/internal-regs/?p=clp.hmac_reg).

### Pseudocode

The following pseudocode demonstrates how the HMAC interface can be implemented.

*Figure: HMAC pseudocode*

![](./images/HMAC_pseudo.png)

### SCA countermeasure

In an attack model, an attacker can form hypotheses about the secret key value and compute the corresponding output values by using the Hamming Distance model as an appropriate leakage model. An attacker who has knowledge of the implementation for open-source architecture has an advantage. The attacker can capture the power consumption traces to verify their hypotheses, by partitioning the acquisitions or using Pearson’s correlation coefficient.

To protect the HMAC algorithm from side-channel attacks, a masking countermeasure is applied. This means that random values are added to the intermediate variables during the algorithm’s execution, so that the side-channel signals do not reveal any information about them.

The embedded countermeasures are based on "Differential Power Analysis of HMAC Based on SHA-2, and Countermeasures" by McEvoy et. al. To provide the required random values for masking intermediate values, a lightweight 74-bit LFSR is implemented. Based on “Spin Me Right Round Rotational Symmetry for FPGA-specific AES” by Wegener et. al., LFSR is sufficient for masking statistical randomness.

Each round of SHA512 execution needs 6,432 random bits, while one HMAC operation needs at least 4 rounds of SHA512 operations. However, the proposed architecture requires only 384-bit LFSR seed and provides first-order DPA attack protection at the cost of 10% latency overhead with negligible hardware resource overhead.

### Performance

The HMAC core performance is reported considering two different architectures: pure hardware architecture, and hardware/software architecture. These are described next.

#### Pure hardware architecture

In this architecture, the HMAC interface and controller are implemented in hardware. The performance specification of the HMAC architecture is reported as shown in the following table.

| Operation             | Cycle count \[CCs\] | Time \[us\] @ 400 MHz | Throughput \[op/s\] |
| :-------------------- | :------------------ | :-------------------- | :------------------ |
| Data_In transmission  | 44                  | 0.11                  | -                   |
| Process               | 254                 | 0.635                 | -                   |
| Data_Out transmission | 12                  | 0.03                  | -                   |
| Single block          | 310                 | 0.775                 | 1,290,322           |
| Double block          | 513                 | 1.282                 | 780,031             |
| 1 KiB message         | 1,731               | 4.327                 | 231,107             |
| 128 KiB message       | 207,979             | 519.947               | 1,923               |

#### Hardware/software architecture

In this architecture, the HMAC interface and controller are implemented in RISC-V core. The performance specification of the HMAC architecture is reported as shown in the following table.

| Operation             | Cycle count \[CCs\] | Time \[us\] @ 400 MHz | Throughput \[op/s\] |
| :-------------------- | :------------------ | :-------------------- | :------------------ |
| Data_In transmission  | 1389                | 3.473                 | -                   |
| Process               | 253                 | 0.633                 | -                   |
| Data_Out transmission | 290                 | 0.725                 | -                   |
| Single block          | 1932                | 4.83                  | 207,039             |
| Double block          | 3166                | 7.915                 | 136,342             |
| 1 KiB message         | 10,570              | 26.425                | 37,842              |
| 128 KiB message       | 1,264,314           | 3,160.785             | 316                 |

## HMAC256/HMAC224

Caliptra also provides an HMAC engine based on SHA-256. The implementation supports HMAC-SHA-256 and HMAC-SHA-224 as specified in [NIST FIPS 198-1](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.198-1.pdf) [5] and is compatible with the HMAC-SHA-256 and HMAC-SHA-224 authentication and integrity functions defined in [RFC 4868](https://tools.ietf.org/html/rfc4868) [6].

Caliptra HMAC256 implementation uses SHA256 as the hash function, accepts a 256-bit key, and generates a 256-bit tag. In HMAC-224 mode the tag is truncated to 224 bits and only the first 7 dwords of `HMAC256_TAG` are valid.

Unlike the HMAC512 core, HMAC256 has no Key Vault interface and no CSR mode. The key always comes from software through the register interface. This simplified attack surface removes the `HMAC256_KV_*` registers, the `csr_mode` control field, and the `cptra_csr_hmac_key` strap.

The HMAC algorithm is described as follows:
* The key is fed to the HMAC core to be padded
* The message is broken into 512-bit chunks by the host
* For each chunk:
     * The message is fed to the HMAC core
     * The HMAC core should be triggered by the host
     * The HMAC core status is changed to ready after hash processing
* The result digest can be read after feeding all message chunks


### Operation

#### Padding

The message is padded before being fed to the HMAC core, following the same scheme as HMAC512 but scaled to the SHA-256 block size. Internally, the i_padded key is concatenated with the message. The input message is taken, and some padding bits are appended to it to reach the desired length. The bits that are used for padding are simply `0` bits with a leading `1` (100000…000).

The total size must be equal to 64 bits short of a multiple of 512, because the formatted message size has to be a multiple of 512 bits (N × 512).


#### Hashing

The HMAC256 core performs the SHA-256 function to process the hash value of the given message. The algorithm processes each block of 512 bits from the message, using the result from the previous block.

The HMAC224 core performs the SHA-224 function using the same hardware, with the output truncated to 224 bits per FIPS 180-4.

### FSM

The HMAC256 architecture uses the same finite-state machine structure as HMAC512, scaled to the SHA-256 block size.

### Save and restore

The HMAC256 controller supports save/restore of the intermediate SHA-256 chaining state through the `CTRL.RESTORE` bit combined with `CTRL.NEXT` or `CTRL.LAST`. Software reads the eight `HMAC256_TAG` dwords after any non-final block to snapshot the inner hash state, then writes those dwords back into the `HMAC256_TAG` registers, re-supplies the same `CTRL.MODE` and `HMAC256_KEY`, loads the next message block into `HMAC256_BLOCK`, and pulses `CTRL.RESTORE|NEXT` (or `CTRL.RESTORE|LAST` for the final block) to continue a paused operation. This mirrors the HMAC512 save/restore mechanic and lets firmware handle long messages without holding the block busy across other operations.

### Signal descriptions

The HMAC256 architecture inputs and outputs are described in the following table.

| Name                | Input or output | Description  |
| :------------------ | :-------------- | :----------- |
| clk                 | input           | All signal timings are related to the rising edge of clk. |
| reset_n             | input           | The reset signal is active LOW and resets the core. This is the only active LOW signal. |
| init                | input           | The core is initialized and processes the key and the first block of the message. |
| next                | input           | The core processes the rest of the message blocks using the result from the previous blocks. |
| last                | input           | Marks the final block of the message so the outer hash is produced. |
| restore             | input           | Combined with `next` or `last`, resumes an operation from a previously saved intermediate SHA-256 state written into the `HMAC256_TAG` registers. |
| zeroize             | input           | The core clears all internal registers to avoid any SCA information leakage. |
| mode                | input           | Selects the hmac variant. This can be: <br>- HMAC-SHA-224 (`0`) <br>- HMAC-SHA-256 (`1`). |
| key\[255:0\]        | input           | The input key. |
| block\[511:0\]      | input           | The input padded block of message. |
| restore_digest\[255:0\] | input       | The saved intermediate SHA-256 chaining state, sourced from the `HMAC256_TAG` registers, used when `restore` is asserted. |
| LFSR_seed\[95:0\]   | input           | The input to seed PRNG to enable the masking countermeasure for SCA protection. |
| ready               | output          | When HIGH, the signal indicates the core is ready. |
| tag\[255:0\]        | output          | The HMAC value of the given key and message. In HMAC-224 mode only the upper 224 bits are meaningful. |
| tag_valid           | output          | When HIGH, the signal indicates the result is ready. |

### Address map

The HMAC256 address map is shown here: [hmac256\_reg -- clp Reference (chipsalliance.github.io)](https://chipsalliance.github.io/caliptra-rtl/main/internal-regs/?p=clp.hmac256_reg).

### SCA countermeasure

HMAC256 uses the same masking countermeasure as HMAC512, scaled to SHA-256. Random values from a lightweight LFSR mask the intermediate variables so that side-channel signals do not reveal information about them. The LFSR is seeded from a 96-bit `LFSR_SEED` input provided by software, and is reseeded each INIT by hashing the seed together with the previous entropy digest through the internal SHA-256 primitive. This produces a per-session masking stream that depends on both the software seed and prior hardware state.

### Performance

The HMAC256 core performance is reported considering two different architectures: pure hardware architecture, and hardware/software architecture. These are described next.

#### Pure hardware architecture

In this architecture, the HMAC256 interface and controller are implemented in hardware. The performance specification of the HMAC256 architecture is reported as shown in the following table.

| Operation             | Cycle count \[CCs\] | Time \[us\] @ 400 MHz | Throughput \[op/s\] |
| :-------------------- | :------------------ | :-------------------- | :------------------ |
| Data_In transmission  | 27                  | 0.068                 | -                   |
| Process               | 381                 | 0.953                 | -                   |
| Data_Out transmission | 8                   | 0.020                 | -                   |
| Single block          | 416                 | 1.040                 | 961,538             |
| Double block          | 509                 | 1.273                 | 785,855             |
| 1 KiB message         | 1,797               | 4.493                 | 222,593             |
| 128 KiB message       | 188,741             | 471.853               | 2,119               |

#### Hardware/software architecture

In this architecture, the HMAC256 interface and controller are implemented in the RISC-V core. The performance specification of the HMAC256 architecture is reported as shown in the following table.

| Operation             | Cycle count \[CCs\] | Time \[us\] @ 400 MHz | Throughput \[op/s\] |
| :-------------------- | :------------------ | :-------------------- | :------------------ |
| Data_In transmission  | 591                 | 1.478                 | -                   |
| Process               | 381                 | 0.953                 | -                   |
| Data_Out transmission | 54                  | 0.135                 | -                   |
| Single block          | 1,026               | 2.565                 | 389,864             |
| Double block          | 1,493               | 3.733                 | 267,911             |
| 1 KiB message         | 8,017               | 20.043                | 49,894              |
| 128 KiB message       | 954,929             | 2,387.323             | 419                 |

## HMAC_DRBG

Hash-based message authentication code (HMAC) deterministic random bit generator (DRBG) is a cryptographic random bit generator that uses a HMAC function. HMAC_DRBG involves a cryptographic HMAC function and a seed. This architecture is designed as specified in section 10.1.2. of NIST SP 800-90A [12]. For ECC signing operation, the implementation is compatible with section 3.1. of RFC 6979 [7].

Caliptra HMAC_DRBG implementation uses HMAC384 as the HMAC function, accepts a 384-bit seed, and generates a 384-bit random value.

The HMAC algorithm is described as follows:

* The seed is fed to HMAC_DRBG core by the host
* For each 384-bit random value
     * The core should be triggered by the host
     * The HMAC_DRBG core status is changed to ready after HMAC processing
     * The result digest can be read


### Operation

HMAC_DRBG uses a loop of HMAC(K, V) to generate the random bits. In this algorithm, two constant values of K_init and V_init are used as follows:

            1. 	Set V_init = 0x01 0x01 0x01 ... 0x01  (V has 384-bit)
            2. 	Set K_init = 0x00 0x00 0x00 ... 0x00  (K has 384-bit)
            3. 	K_tmp = HMAC(K_init, V_init || 0x00 || entropy || nonce)
            4. 	V_tmp = HMAC(K_tmp,  V_init)
            5. 	K_new = HMAC(K_tmp,  V_tmp  || 0x01 || entropy || nonce)
            6. 	V_new = HMAC(K_new,  V_tmp)
            7. 	Set T = []
            8. 	T = T || HMAC(K_new, V_new)
            9. 	Return T if T is within the [1,q-1] range, otherwise:
            10.	K_new = HMAC(K_new,  V_new || 0x00)
            11.	V_new = HMAC(K_new,  V_new)
            12.	Jump to 8

For ECC KeyGen operation, HMAC_DRBG is used to generate privkey as follows:

    Privkey = HMAC_DRBG(seed, nonce)

For ECC SIGNING operation, HMAC_DRBG is used to generate k as follows:

    K = HMAC_DRBG(privkey, hashed_msg)

### Signal descriptions

The HMAC_DRBG architecture inputs and outputs are described in the following table.

| Name                 | Input or output | Description                                                                             |
| :------------------- | :-------------- | :-------------------------------------------------------------------------------------- |
| clk                  | input           | All signal timings are related to the rising edge of clk.                               |
| reset_n              | input           | The reset signal is active LOW and resets the core. This is the only active LOW signal. |
| init                 | input           | The core is initialized with the given seed and generates a 384-bit random value.       |
| next                 | input           | The core generates a new 384-bit random value using the result from the previous run.   |
| zeroize              | input           | The core clears all internal registers to avoid any SCA information leakage.            |
| entropy \[383:0\]    | input           | The input entropy.                                                                      |
| nonce \[383:0\]      | input           | The input nonce.                                                                        |
| LFSR_seed \[147 :0\] | input           | The input to seed PRNG to enable masking countermeasure for SCA protection.             |
| ready                | output          | When HIGH, the signal indicates the core is ready.                                      |
| drbg \[383:0\]       | output          | The hmac_drbg value of the given inputs.                                                |
| valid                | output          | When HIGH, the signal indicates the result is ready.                                    |

### Address map

The HMAC_DRBG is embedded into ECC architecture, since there is no address map to access it from FW.

### SCA countermeasure

For information, see SCA countermeasure in the [HMAC512/HMAC384](#hmac512hmac384) section.

## ECC

The ECC unit includes the ECDSA (Elliptic Curve Digital Signature Algorithm) engine and the ECDH (Elliptic Curve Diffie-Hellman Key-Exchange) engine, offering a variant of the cryptographically secure Digital Signature Algorithm (DSA) and Diffie-Hellman Key-Exchange (DH), which uses elliptic curve (ECC). A digital signature is an authentication method in which a public key pair and a digital certificate are used as a signature to verify the identity of a recipient or sender of information.

The hardware implementation supports deterministic ECDSA, 384 Bits (Prime Field), also known as NIST-Secp384r1, described in RFC6979.

The hardware implementation also supports ECDH, 384 Bits (Prime Field), also known as NIST-Secp384r1, described in SP800-56A.

Secp384r1 parameters are shown in the following figure.

*Figure: Secp384r1 parameters*

![](./images/secp384r1_params.png)

### Operation

The ECDSA consists of three operations, shown in the following figure.

*Figure: ECDSA operations*

![](./images/ECDSA_ops.png)

The ECDH also consists of the sharedkey generation.

#### KeyGen

In the deterministic key generation, the paired key of (privKey, pubKey) is generated by KeyGen(seed, nonce), taking a deterministic seed and nonce. The KeyGen algorithm is as follows:

* Compute privKey = HMAC_DRBG(seed, nonce) to generate a random integer in the interval [1, n-1] where n is the group order of Secp384 curve.
* Generate pubKey(x,y) as a point on ECC calculated by pubKey=privKey × G, while G is the generator point over the curve.


#### Signing

In the signing algorithm, a signature (r, s) is generated by Sign(privKey, h), taking a privKey and hash of message m, h = hash(m), using a cryptographic hash function, SHA512. The signing algorithm includes:

* Generate a random number k in the range [1..n-1], while k = HMAC\_DRBG(privKey, h)
* Calculate the random point R = k × G
* Take r = Rx mod n, where Rx is x coordinate of R=(Rx, Ry)
* Calculate the signature proof: s = k<sup>-1 </sup>× (h + r × privKey) mod n
* Return the signature (r, s), each in the range [1..n-1]

#### Verifying

The signature (r, s) can be verified by Verify(pubKey ,h ,r, s) considering the public key pubKey and hash of message m, h=hash(m) using the same cryptographic hash function SHA512. The output is r’ value of verifying a signature. The ECDSA verify algorithm includes:

* Calculate s1 = s<sup>−1</sup> mod n
* Compute R' = (h × s1) × G + (r × s1) × pubKey
* Take r’ = R'x mod n, while R'x is x coordinate of R’=(R'x, R'y)
* Verify the signature by comparing whether r' == r

#### ECDH sharedkey

In ECDH sharedkey generation, the shared key is generated by ECDH_sharedkey(privKey_A, pubKey_B), taking an own prikey and other party pubkey. The ECDH sharedkey algorithm is as follows:

* Compute P = sharedkey(privkey_A, pubkey_b) where P(x,y) is a point on ECC.
* Output sharedkey = Px, where Px is x coordinate of P.


### Architecture

The ECC top-level architecture is shown in the following figure.

*Figure: ECC architecture*

![](./images/ECC_arch.png)

### Signal descriptions

The ECC architecture inputs and outputs are described in the following table.


| Name                       | Input or output | Description  |
| :------------------------- | :-------------- | :----------- |
| clk                        | input           | All signal timings are related to the rising edge of clk.                                                                  |
| reset_n                    | input           | The reset signal is active LOW and resets the core. This is the only active LOW signal.                                    |
| ctrl\[1:0\]                | input           | Indicates the AES type of the function. This can be: <br>− 0b00: No Operation <br>− 0b01: KeyGen <br>− 0b10: Signing <br>− 0b11: Verifying |
| zeroize                    | input           | The core clears all internal registers to avoid any SCA information leakage.                                               |
| seed \[383:0\]             | input           | The deterministic seed for HMAC_DRBG in the KeyGen operation.                                                              |
| nonce \[383:0\]            | input           | The deterministic nonce for HMAC_DRBG in the KeyGen operation.                                                             |
| privKey_in\[383:0\]        | input           | The input private key used in the signing operation.                                                                       |
| pubKey_in\[1:0\]\[383:0\]  | input           | The input public key(x,y) used in the verifying operation.                                                                 |
| hashed_msg\[383:0\]        | input           | The hash of message using SHA512.                                                                                          |
| ready                      | output          | When HIGH, the signal indicates the core is ready.                                                                         |
| privKey_out\[383:0\]       | output          | The generated private key in the KeyGen operation.                                                                         |
| pubKey_out\[1:0\]\[383:0\] | output          | The generated public key(x,y) in the KeyGen operation.                                                                     |
| r\[383:0\]                 | output          | The signature value of the given priveKey/message.                                                                         |
| s\[383:0\]                 | output          | The signature value of the given priveKey/message.                                                                         |
| r’\[383:0\]                | Output          | The signature verification result.                                                                                         |
| DH_sharedkey\[383:0\]      | output          | The generated shared key in the ECDH sharedkey operation.                                                                  |
| valid                      | output          | When HIGH, the signal indicates the result is ready.                                                                       |

### Address map

The ECC address map is shown here: [ecc\_reg -- clp Reference (chipsalliance.github.io)](https://chipsalliance.github.io/caliptra-rtl/main/internal-regs/?p=clp.ecc_reg).

### Pseudocode

The following pseudocode blocks demonstrate example implementations for KeyGen, Signing, Verifying, and ECDH sharedkey.

#### KeyGen

*Figure: KeyGen pseudocode*

![](./images/keygen_pseudo.png)

#### Signing

*Figure: Signing pseudocode*

![](./images/signing_pseudo.png)

#### Verifying

*Figure: Verifying pseudocode*

![](./images/verify_pseudo.png)

#### ECDH sharedkey

*Figure: ECDH sharedkey pseudocode*

![](./images/sharedkey_pseudo.png)

### ECC zeroize

Writing 1 to `ECC_CTRL.ZEROIZE` clears all ECC internal registers and API registers, including `ECC_PRIVKEY_IN`, `ECC_SEED`, `ECC_MSG`, and all outputs. ECC is also zeroized on debug lock/unlock and scan mode switch.

Firmware must issue zeroize:
- After every completed operation (KeyGen, Signing, Verifying, ECDH sharedkey, PCR signing), once the results have been read, before starting the next command.
- After any error, before re-issuing a command.
- After writing `ECC_CTRL.PCR_SIGN`, once the PCR signature has been read.

Hardware enforces this requirement:
- When an operation completes (`ECC_STATUS.VALID` set), when an error is detected, or when `ECC_CTRL.PCR_SIGN` loads the PCR signing key from key vault slot 7, `ECC_STATUS.READY` stays de-asserted until zeroize is issued.
- While `ECC_STATUS.READY` is de-asserted, `ECC_CTRL` commands, all API input registers, and the key vault read controls cannot be written. Results remain readable.
- After zeroize, the engine runs its internal initialization and then sets `ECC_STATUS.READY`.

In addition, hardware clears key material sourced from the key vault without waiting for zeroize:
- `ECC_PRIVKEY_IN` loaded from the key vault, including the PCR signing key loaded by `PCR_SIGN`, and `ECC_SEED` loaded from the key vault are cleared when the operation completes.
- `ECC_PRIVKEY_IN` and `ECC_SEED` are cleared when an error is detected.
- The internal copy of a generated private key or shared key destined for the key vault is cleared once the key vault write completes.
- `ECC_CTRL.PCR_SIGN` must be written together with the Signing command in `ECC_CTRL.CTRL`. Any other combination, including `PCR_SIGN` alone, is reported as an error and clears the loaded key.

This guarantees that a private key loaded into `ECC_PRIVKEY_IN`, in particular the PCR signing key that `PCR_SIGN` loads from key vault slot 7, is cleared before any subsequent firmware-controlled operation starts.

### SCA countermeasure

The described ECC has four main routines: KeyGen, Signing, Verifying, and ECDH sharedkey. Since the Verifying routine requires operation with public values rather than a secret value, our side-channel analysis does not cover this routine. Our evaluation covers the KeyGen, Signing, and ECDH sharedkey routines where the secret values are processed.

KeyGen consists of HMAC DRBG and scalar multiplication, while Signing first requires a message hashing and then follows the same operations as KeyGen (HMAC DRBG and scalar multiplication). The last step of Signing is generating “S” as the proof of signature. Since HMAC DRBG and hash operations are evaluated separately in our document, this evaluation covers scalar multiplication and modular arithmetic operations.

#### Scalar multiplication

To perform the scalar multiplication, the Montgomery ladder is implemented, which is inherently resistant to timing and single power analysis (SPA) attacks.

Implementation of complete unified addition formula for the scalar multiplication avoids information leakage and enhances architecture from security and mathematical perspectives.

To protect the architecture against horizontal power/electromagnetic (EM) and differential power analysis (DPA) attacks, several countermeasures are embedded in the design [9]. Since these countermeasures require random inputs, HMAC-DRBG is fed by IV to generate these random values.

Since HMAC-DRBG generates random value in a deterministic way, firmware MUST feed different IV to ECC engine for EACH keygen, signing, and ECDH sharedkey operation.

#### Base point randomization

This countermeasure is achieved using the randomized base point in projective coordinates. Hence, the base point G=(Gx, Gy) in affine coordinates is transformed and randomized to projective coordinates as (X, Y, Z) using a random value  as follows:

This approach does not have the performance or area overhead because the architecture is variable-base-point implemented.

#### Scalar blinding

This countermeasure is achieved by randomizing the scalar  as follows:

Based on [10], half of the bit size of  is required to prevent advanced DPA attacks. Therefore,  has 192 bits, and the blinded scalar  has 576 bits. Hence, this countermeasure extends the Montgomery ladder iterations due to extended scalar.

This approach is achieved at the cost of 50% more latency on scalar multiplication and adding one lightweight block, including one 32\*32 multiplier and an accumulator.

Note: the length of rand is configurable to have a trade-off between the required protection and performance.

#### Making countermeasures embedded into HMAC\_DRBG

In the first step of the KeyGen operation, the privkey is generated using HMAC\_DRBG by feeding the following two inputs: seed and nonce. To avoid SCA information leakage during this operation, we embed masking countermeasures into the HMAC\_DRBG architecture.

Each round of SHA512 execution needs 6,432 random bits, and one HMAC operation needs at least 4 rounds of SHA512 operations. Furthermore, each HMAC\_DRBG round needs at least 5 rounds of HMAC operations. However, the proposed architecture uses a lightweight LFSR and provides first-order DPA attack protection with negligible latency and hardware resource overhead.

#### ECDSA signing nonce leakage

Generating “S” as the proof of signature at the steps of the signing operation leaks where the hashed message is signed with private key and ephemeral key as follows:

Since the given message is known or the signature part r is known, the attacker can perform a known-plaintext attack. The attacker can sign multiple messages with the same key, or the attacker can observe part of the signature that is generated with multiple messages but the same key.

The evaluation shows that the CPA attack can be performed with a small number of traces, respectively. Thus, an arithmetic masked design for these operations is implemented.

##### Masking signature

This countermeasure is achieved by randomizing the privkey as follows:

Although computation of “S” seems the most vulnerable point in our scheme, the operation does not have a big contribution to overall latency. Hence, masking these operations has low overhead on the cost of the design.

#### Random number generator for SCA countermeasure

The ECC countermeasure requires several random vectors to randomize the intermediate values, as described in the preceding section. HMAC\_DRBG is used to take one random vector of 384-bit (i.e., ECC\_IV register) and to generate the required random vectors for different countermeasures.

The state machine of HMAC\_DRBG utilization is shown in the following figure, including three main states:

1. SCA random generator: Running HMAC\_DRBG with IV and an internal counter to generate the required random vectors.
2. KEYGEN PRIVKEY: Running HMAC\_DRBG with seed and nonce to generate the privkey in KEYGEN operation.
3. SIGNING NONCE: Running HMAC\_DRBG based on RFC6979 in SIGNING operation with privkey and hashed\_msg.

*Figure: HMAC\_DRBG utilization*

![](./images/HMAC_DRBG_util.png)

In SCA random generator state:

* This state (in KeyGen operation mode) generates 3 384-bit random vectors for the following: LFSR, base point randomization, and scalar blinding randomization.
* This state (in signing operation) generates 4 384-bit random vectors for the following: LFSR, base point randomization, scalar blinding, and masking signature randomization.
* HMAC\_DRBG is initialized with IV and an internal counter. This 64-bit counter enables after reset and zeroization and contains different values depending on when ECC is called.
* HMAC\_DRBG is enabled by the INIT command. To generate all required vectors, HMAC-DRBG is continued by the NEXT command that increments the built-in counter inside the HMAC-DRBG unit.
* To initialize the required seed for LFSR, LFSR\_INIT\_SEED is set as a constant by RTL after reset and zeroization. However, this value is updated before enabling HMAC\_DRBG as follows:
     * In the first execution of HMAC\_DRBG after reset and zeroization, hmac\_lfsr\_seed is equal to LFSR\_INIT\_SEED XORed by internal 64-bit counter.
     * In the next executions of HMAC\_DRBG, hmac\_lfsr\_seed is equal to HMAC\_DRBG output of the first execution XORed by internal 64-bit counter.

The data flow of the HMAC\_DRBG operation in keygen operation mode is shown in the following figure.

*Figure: HMAC\_DRBG data flow*

![](./images/HMAC_DRBG_data.png)

#### TVLA results

Test vector leakage assessment (TVLA) provides a robust test using a 𝑡-test. This test evaluates the differences between sets of acquisitions to determine if one set of measurement can be distinguished from the other. This technique can detect different types of leakages, providing a clear indication of leakage or lack thereof.

In practice, observing a t-value greater than a specific threshold (mainly 4.5) indicates the presence of leakage. However, in ECC, due to its latency, around 5 million samples are required to be captured. This latency leads to many false positives and the TVLA threshold can be considered a higher value than 4.5. Based on the following figure from “Side-Channel Analysis and Countermeasure Design for Implementation of Curve448 on Cortex-M4” by Bisheh-Niasar et. al., the threshold can be considered equal to 7 in our case.

*Figure: TVLA threshold as a function of the number of samples per trace*

![](./images/TVLA_threshold.png)


##### KeyGen TVLA

The TVLA results for performing seed/nonce-dependent leakage detection using 200,000 traces is shown in the following figure. Based on this figure, there is no leakage in ECC keygen by changing the seed/nonce after 200,000 operations.


*Figure: seed/nonce-dependent leakage detection using TVLA for ECC keygen after 200,000 traces*

![](./images/tvla_keygen.png)

##### Signing TVLA

The TVLA results for performing privkey-dependent leakage detection using 20,000 traces is shown in the following figure. Based on this figure, there is no leakage in ECC signing by changing the privkey after 20,000 operations.

*Figure: privkey-dependent leakage detection using TVLA for ECC signing after 20,000 traces*

![](./images/TVLA_privekey.png)

The TVLA results for performing message-dependent leakage detection using 64,000 traces is shown in the following figure. Based on this figure, there is no leakage in ECC signing by changing the message after 64,000 operations.

*Figure: Message-dependent leakage detection using TVLA for ECC signing after 64,000 traces*

![](./images/TVLA_msg_dependent.png)

The point with t-value equal to -40 is mapped to the Montgomery conversion of the message that is a publicly known value (no secret is there). By ignoring those corresponding samples, there are some sparse samples with a t-value greater than 7, as shown in the following table.

| Sample    | Duration   | Cycle     | t-value | Operation               |
| :-------- | :--------- | :-------- | :------ | :---------------------- |
| 4,746,127 | 214        | 911,381.4 | 11.2    | start of mont_conv(msg) |
| 4,746,341 |            | 911,422.5 | -40     | end of mont_conv(msg)   |
| 4,757,797 | 1          | 913,622.0 | 7.4     | inv_q                   |
| 4,768,302 | 1          | 915,639.0 | 7.8     | inv_q                   |
| 4,779,610 | 1          | 917,810.1 | -9.1    | inv_q                   |
| 4,788,120 | 1          | 919,444.0 | 7.6     | inv_q                   |
| 4,813,995 | 1          | 924,412.0 | 7.3     | inv_q                   |
| 4,822,693 | 1          | 926,082.1 | 7.5     | inv_q                   |
| 4,858,671 | to the end | 932,989.8 | -7.6    | Ended ECC signing       |

### Performance

The ECC core performance is reported in the next section.

### Pure hardware architecture

In this architecture, the ECC interface and controller are implemented in hardware. The Montgomery multiplier in the current RTL uses a **radix-48** datapath (`MULT_RADIX = 48` in `src/ecc/rtl/ecc_params_pkg.sv`), which reduces the number of PE iterations per 384-bit modular multiplication from 12 (radix-32) to 8. The performance specification of the ECC architecture is reported as shown in the following table. Cycle counts were measured on `ecc_top_tb` running the `ecc_normal_test` (radix-48 RTL).

| Operation      | Cycle count \[CCs\] | Time \[ms\] @ 400 MHz | Throughput \[op/s\] |
| :------------- | :------------------ | :-------------------- | :------------------ |
| Keygen         | 719,675             | 1.799                 | 556                 |
| Signing        | 736,978             | 1.842                 | 543                 |
| Verifying      | 960,404             | 2.401                 | 416                 |
| ECDH sharedkey | 717,421             | 1.794                 | 558                 |


## LMS Accelerator

LMS cryptography is a type of hash-based digital signature scheme that was standardized by NIST in 2020. It is based on the Leighton-Micali Signature (LMS) system, which uses a Merkle tree structure to combine many one-time signature (OTS) keys into a single public key. LMS cryptography is resistant to quantum attacks and can achieve a high level of security without relying on large integer mathematics.

Caliptra supports only LMS verification using a software/hardware co-design approach. Hence, the LMS accelerator reuses the SHA256 engine to speedup the Winternitz chain by removing software-hardware interface overhead. The LMS-OTS verification algorithm is shown in following figure:

*Figure: LMS-OTS Verification algorithm*

![](./images/LMS_verifying_alg.png)

The high-level architecture of LMS is shown in the following figure.

*Figure: LMS high-level architecture*

![](./images/LMS_high_level.png)

### LMS parameters

LMS parameters are shown in the following table:

| Parameter | Description                                                            | Value               |
| :-------- | :--------------------------------------------------------------------- | :------------------ |
| n         | The number of bytes of the output of the hash function.                | {24, 32}            |
| w         | The width (in bits) of the Winternitz coefficients.                    | {1, 2, 4, 8}        |
| p         | The number of n-byte string elements that make up the LM-OTS signature.| {265, 133, 67, 34}  |
| H         | A cryptographic hash function.                                         | SHA256              |
| h         | The height of the tree.                                                | {5, 10, 15, 20, 25} |

- SHA256 is used for n=32 and SHA256/192 is used for n=24.
- SHAKE256 is not supported in this architecture.
- Value of p is determined based on w. If w=1, p is equal to 265, and so on.

### Winternitz Chain Accelerator

The Winternitz hash chain can be accelerated in hardware to enhance the performance of the design. For that, a configurable architecture is proposed that can reuse SHA256 engine. The LMS accelerator architecture is shown in the following figure, while H is SHA256 engine.

*Figure: Winternitz chain architecture*

![](./images/LMS_wntz_arch.png)


### Signal descriptions

The LMS accelerator integrated into SHA256 architecture inputs and outputs are described as follows.

| Name            | Input or output | Description                                                                                  |
| :-------------- | :-------------- | :------------------------------------------------------------------------------------------- |
| clk             | input           | All signal timings are related to the rising edge of clk.                                    |
| reset_n         | input           | The reset signal is active LOW and resets the core. This is the only active LOW signal.      |
| init            | input           | The core is initialized and processes the first block of message.                            |
| next            | input           | The core processes the rest of the message blocks using the result from the previous blocks. |
| mode            | input           | Indicates the hash type of the function. This can be: <br> - SHA256/224 <br> - SHA256        |
| zeroize         | input           | The core clears all internal registers to avoid any SCA information leakage.                 |
| WNTZ_MODE       | input           | SHA256 core is configured in Winternitz verification mode.                                   |
| WNTZ_W\[3:0\]   | input           | Winternitz W value.                                                                          |
| WNTZ_N_MODE     | input           | Winternitz n value(SHA192/SHA256 --> n = 24/32)                                              |
| block\[511:0\]  | input           | The input padded block of message.                                                           |
| ready           | output          | When HIGH, the signal indicates the core is ready.                                           |
| digest\[255:0\] | output          | The hashed value of the given block.                                                         |
| digest_valid    | output          | When HIGH, the signal indicates the result is ready.                                         |

### Address map

The address map for LMS accelerator integrated into SHA256 is shown here: [sha256\_reg -- clp Reference (chipsalliance.github.io)](https://chipsalliance.github.io/caliptra-rtl/main/internal-regs/?p=clp.sha256_reg).

## Adams Bridge - Dilithium (ML-DSA)

Please refer to the [Adams-bridge specification](https://github.com/chipsalliance/adams-bridge/blob/main/docs/AdamsBridgeHardwareSpecification.md)

### Address map
Address map of ML-DSA accelerator is shown here:  [ML-DSA\_reg -- clp Reference (chipsalliance.github.io)](https://chipsalliance.github.io/caliptra-rtl/main/internal-regs/?p=clp.abr_reg)

## Adams Bridge Kyber ML-KEM

Please refer to the [Adams-bridge specification](https://github.com/chipsalliance/adams-bridge/blob/main/docs/AdamsBridgeHardwareSpecification.md)

### Address map
Address map of ML-KEM accelerator is shown here:  [ML-KEM\_reg -- clp Reference (chipsalliance.github.io)](https://chipsalliance.github.io/caliptra-rtl/main/internal-regs/?p=clp.abr_reg)

### Key vault usage
ML-KEM reads only the KEYGEN/KEYGEN\_DECAPS seed from the key vault and can write the shared key to the key vault. The ENCAPS message is supplied only through the MLKEM\_MSG registers; there is no key vault read path for it.

## AES

The AES unit is a cryptographic accelerator that processes requests from the processor to encrypt or decrypt 16-byte data blocks. It supports AES-128/192/256 in various modes, including Electronic Codebook (ECB), Cipher Block Chaining (CBC), Cipher Feedback (CFB) with a fixed segment size of 128 bits (CFB-128), Output Feedback (OFB), Counter (CTR), and Galois/Counter Mode (GCM).

The AES unit is reused from here, (see [aes](https://github.com/lowRISC/opentitan/tree/master/hw/ip/aes) with a shim to translate from AHB-lite to the tl-ul interface.

Additional registers have been added to support key vault integration. Keys from the key vault can be loaded into the AES unit to be used for encryption or decryption.

### Operation

For more information, see the [AES Programmer's Guide](https://github.com/vogelpi/opentitan/blob/aes-gcm-review/hw/ip/aes/doc/programmers_guide.md).

## AES Endian

The AES Core uses little endian for the DATA_IN and DATA_OUT registers. Caliptra allows a user to stream the data into and out of AES in big endian when AES_CLP.CTRL0.ENDIAN_SWAP is set to 1. This is done by swizzling the write and read data when a write targets DATA_IN or a read targets DATA_OUT. 

By default little endian is selected.

### Signal descriptions

The AES architecture inputs and outputs are described in the following table.

| Name                               | Input or output | Description  |
| :--------------------------------- | :-------------- | :----------- |
| clk                                | input           | All signal timings are related to the rising edge of clk. |
| reset_n                            | input           | The reset signal is active LOW and resets the core. This is the only active LOW signal.      |
| DATA_IN                            | input           | Input block to be encrypted or decrypted. Written in four 32-bit registers.       |
| DATA_OUT                           | output          | Output block result of encryption or decryption. Stored in four 32-bit registers.       |
| CTRL_SHADOWED.MANUAL_OPERATION     | input           | Configures the AES core to operation in manual mode.       |
| CTRL_SHADOWED.PRNG_RESEED_RATE     | input           | Configures the rate of reseeding the internal PRNG used for masking.       |
| CTRL_SHADOWED.SIDELOAD             | input           | When asserted, AES core will use the key from the key vault interface.       |
| CTRL_SHADOWED.KEY_LEN              | input           | Configures the AES key length. Supports 128, 192, and 256-bit keys.      |
| CTRL_SHADOWED.MODE                 | input           | Configures the AES block cipher mode.      |
| CTRL_SHADOWED.OPERATION            | input           | Configures the AES core to operate in encryption or decryption modes.      |
| CTRL_GCM_SHADOWED.PHASE            | input           | Configures the GCM phase.      |
| CTRL_GCM_SHADOWED.NUM_VALID_BYTES  | input           | Configures the number of valid bytes of the current input block in GCM.      |
| TRIGGER.PRNG_RESEED                | input           | Forces a PRNG reseed.      |
| TRIGGER.DATA_OUT_CLEAR             | input           | Clears the DATA_OUT registers with pseudo-random data.      |
| TRIGGER.KEY_IV_DATA_IN_CLEAR       | input           | Clears the Key, IV, and DATA_INT registers with pseudo-random data.      |
| TRIGGER.START                      | input           | Triggers the encryption/decryption of one data block if in manual operation mode.      |
| STATUS.ALERT_FATAL_FAULT           | output          | A fatal fault has occurred and the AES unit needs to be reset.      |
| STATUS.ALERT_RECOV_CTRL_UPDATE_ERR | output          | An update error has occurred in the shadowed Control Register. AES operation needs to be restarted by re-writing the Control Register.      |
| STATUS.INPUT_READY                 | output          | The AES unit is ready to receive new data input via the DATA_IN registers.      |
| STATUS.OUTPUT_VALID                | output          | The AES unit has alid output data.      |
| STATUS.OUTPUT_LOST                 | output          | All previous output data has been fully read by the processor (0) or at least one previous output data block has been lost (1). It has been overwritten by the AES unit before the processor could fully read it. Once set to 1, this flag remains set until AES operation is restarted by re-writing the Control Register. The primary use of this flag is for design verification. This flag is not meaningful if MANUAL_OPERATION=0.      |
| STATUS.STALL                       | output          | The AES unit is stalled because there is previous output data that must be read by the processor before the AES unit can overwrite this data. This flag is not meaningful if MANUAL_OPERATION=1.      |
| STATUS.IDLE                        | output          | The AES unit is idle.      |


### Address map

The AES address map is shown here: [aes\_clp\_reg -- clp Reference (chipsalliance.github.io)](https://chipsalliance.github.io/caliptra-rtl/main/internal-regs/?p=clp.aes_clp_reg).

### SCA countermeasures

The AES unit employs separate SCA countermeasures for the AES cipher core used for the encryption/decryption part and for the GHASH module used for computing the integrity tag in GCM.

### AES cipher core

A detailed specification of the SCA countermeasure employed in the AES cipher core is shown here: [AES cipher core SCA countermeasure](https://opentitan.org/book/hw/ip/aes/doc/theory_of_operation.html#1st-order-masking-of-the-cipher-core).
The most critical building block of the SCA countermeasure, i.e., the masked AES S-Box, successfully passes formal masking verification at the netlist level using [Alma: Execution-aware Masking Verification](https://github.com/IAIK/coco-alma).
The flow required for repeating the formal masking verification using Alma together with a Howto can be found [here](https://github.com/lowRISC/opentitan/blob/master/hw/ip/aes/pre_sca/alma/README.md).
The entire AES cipher core including the masked S-Boxes and as well as the PRNG generating the randomness for remasking successfully passes masking evaluation at the netlist level using [PROLEAD - A Probing-Based Leakage Detection Tool for Hardware and Software](https://github.com/ChairImpSec/PROLEAD).
The flow required for repeating the masking evaluation using PROLEAD together with a Howto can be found [here](https://github.com/lowRISC/opentitan/blob/aes-gcm-review/hw/ip/aes/pre_sca/prolead/README.md).

### GHASH module

A detailed specification of the SCA countermeasure employed in the GHASH module is shown here: [GHASH module SCA countermeasure](https://github.com/vogelpi/opentitan/blob/aes-gcm-review/hw/ip/aes/doc/theory_of_operation.md#1st-order-masking-of-the-ghash-module).

To optimize and verify this masking countermeasure, two different types of experiments have been performed for which the results are given below.
1. Formal masking verification using [Alma: Execution-aware Masking Verification](https://github.com/IAIK/coco-alma).
   These experiments led to a [series of small design optimizations](https://github.com/vogelpi/opentitan/pull/18) which have been integrated into Caliptra.
   The resulting design successfully passes formal masking verification at the netlist level.
1. [Test-vector leakage assessment (TVLA)](https://www.rambus.com/wp-content/uploads/2015/08/TVLA-DTR-with-AES.pdf) applied to power SCA traces captured on a ChipWhisperer-based FPGA setup.
   These experiments confirm the formal masking verification results:
   No 1st-order SCA can be observed during the GHASH operation.
   The leakage observed at the boundary of and outside the GHASH operation can be attributed to the evaluation methodology and the handling of unmasked and uncritical data, as well as to FPGA-specific leakage effects known from literature.
   We are confident that the optimized SCA hardening concept effectively deters SCA attacks.

#### Formal masking verification using Alma

[Alma](https://ieeexplore.ieee.org/document/9617707) is an open source, formal masking verification tool developed at TU Graz which enables formal verification of masking SCA countermeasures at the netlist level.
The main advantages of this approach compared to analyzing FPGA power traces are as follows:

* The turn-around time is much faster as it does not involve FPGA bitstream generation and capturing power traces (both can take several hours).
* Netlist-based analysis tools typically enable pinpointing sources of SCA leakage and easily allow analyzing sub parts of the masked design individually.
  As a result, individual issues can be fixed up faster.
* The analyzed netlist is closer to the targeted ASIC implementation.
  During FPGA synthesis, the netlist is mapped to the logic elements such as look-up tables (LUTs) available on the selected FPGA which are fundamentally different from more simple ASIC gates.

However, formal netlist analysis tools may not be perfect and they also have limitations in terms of what can be analyzed.
For example, the maximum supported netlist size depends on the complexity and number of the non-linear elements.
Also, random number generators and in particular pseudo-random number generators typically need to be excluded from the analysis and random number inputs need to be assumed as ideal by tools.
Thus, they don’t replace FPGA-based analysis.
We use them to increase our confidence in our SCA countermeasures and to close countermeasure verification faster by reducing the number of FPGA evaluation runs.

##### Prerequisites

The [Alma-based formal masking verification flow together with a Howto](https://github.com/vogelpi/opentitan/tree/aes-gcm-review/hw/ip/aes/pre_sca/alma#readme) (including installation instructions) as well as an [open source Yosys synthesis flow](https://github.com/vogelpi/opentitan/tree/aes-gcm-review/hw/ip/aes/pre_syn) are available open source.
The tool can both run on generic Yosys netlists or on proprietary and technology-specific netlists.
For the latter, a [slightly modified verification flow with an additional translation step](https://github.com/vogelpi/opentitan/tree/aes-gcm-review/hw/ip/aes/pre_sca/alma_post_syn#readme) is required.
To verify the GHASH SCA countermeasure, the generic flow was used with the following tool versions:

* Alma ([specific commit](https://github.com/vogelpi/coco-alma/commit/68e436f67dee7d27fb782864dc5523ceb4bd27bf))
* Yosys 0.36 (git sha1 8f07a0d84)
* sv2v v0.0.11-28-g81d8225
* Verilator 4.214 2021-10-17 rev v4.214

##### Yosys Netlist Synthesis

Setup the [open source Yosys synthesis flow](https://github.com/vogelpi/opentitan/tree/aes-gcm-review/hw/ip/aes/pre_syn) by copying the [`syn_setup.example.sh`](https://github.com/vogelpi/opentitan/blob/aes-gcm-review/hw/ip/aes/pre_syn/syn_setup.example.sh) file and renaming it to `syn_setup.sh`.
Change the `LR_SYNTH_TOP_MODULE` variable to `aes_ghash_wrap` and the `LR_SYNTH_CELL_LIBRARY_PATH` to the `NangateOpenCellLibrary_typical.lib` file in the folder where you installed the nangate45 library.

Then, start the synthesis by executing

```sh
./syn_yosys.sh
```
This should produce output similar to what is shown below:

```
8. Printing statistics.

=== aes_ghash_wrap ===

   Number of wires:             24543
   Number of wire bits:         29339
   Number of public wires:      567
   Number of public wire bits:  5363
   Number of memories:          0
   Number of memory bits:       0
   Number of processes:         0
   Number of cells:             26214
    AND2_X1                     1585
    AND3_X1                     4
    AND4_X1                     32
    AOI211_X1                   58
    AOI21_X1                    293
    AOI221_X1                   215
    AOI22_X1                    364
    DFFR_X1                     1468
    DFFS_X1                     5
    INV_X1                      584
    MUX2_X1                     1252
    NAND2_X1                    1870
    NAND3_X1                    128
    NAND4_X1                    37
    NOR2_X1                     7551
    NOR3_X1                     445
    NOR4_X1                     28
    OAI211_X1                   98
    OAI21_X1                    827
    OAI221_X1                   3
    OAI22_X1                    183
    OR2_X1                      28
    OR3_X1                      67
    OR4_X1                      2
    XNOR2_X1                    7122
    XOR2_X1                     1965

   Chip area for module '\aes_ghash_wrap': 37534.728000

====== End Yosys Stat Report ======

Warnings: 20 unique messages, 102 total

End of script. Logfile hash: 16c4d13569, CPU: user 25.11s system 0.12s, MEM: 176.29 MB peak
Yosys 0.36 (git sha1 8f07a0d84, gcc 11.4.0-1ubuntu1~22.04 -fPIC -Os)
Time spent: 66% 2x abc (47 sec), 9% 40x opt_expr (6 sec), ...
Area in kGE =  47.04
```

Note that the reported area is quite a bit bigger compared to the number reported in the [GHASH SCA countermeasure specification](https://github.com/vogelpi/opentitan/blob/aes-gcm-review/hw/ip/aes/doc/theory_of_operation.md#1st-order-masking-of-the-ghash-module)
The reasons are twofold:

1. The `aes_ghash_wrap` module synthesized is a wrapper module around the GHASH module in focus of this analysis.
   The goal of the wrapper is to separately feed in secrets (the hash subkey H and the encrypted initial counter block S) as well as randomness in a tool aware manner.
   As such, the wrapper includes some additional muxing resources and a counter to ease interpretation of results.
2. To speed up the formal analysis, the pipelined Galois-field multipliers have been instantiated with a latency of 4 instead of 32 clock cycles as on FPGA.
   While the latency or more precisely the processing parallelism does have an impact on the SNR, it does not have an impact on the formal netlist analysis which is performed in a so-to-say noise free environment.

##### Formal Netlist Analysis

After synthesizing the netlist, the following steps should be taken to perform the analysis:

1. Make sure to source the `build_consts.sh` script
   ```sh
   source util/build_consts.sh
   ```
   in order to set up some shell variables.

1. Enter the directory where you have downloaded Alma and load the virtual Python environment
   ```sh
   source dev/bin/activate
   ```

1. Launch the Alma tool to parse, trace (simulate) and formally verify the netlist.
   For simplicity, a single script is provided to launch all the required steps with a single command.
   Simply run
   ```sh
   ${REPO_TOP}/hw/ip/aes/pre_sca/alma/verify_aes_ghash.sh
   ```
   This should produce output similar to the one below:
   ```
   Verifying aes_ghash_wrap using Alma
   Starting yosys synthesis...
   | CircuitGraph | Total: 29882 | Linear: 9091 | Non-linear: 12741 | Registers: 1473 | Mux: 3538 |
   parse.py successful (47.99s)
   1: Running verilator on given netlist
   2: Compiling verilated netlist library
   3: Compiling provided verilator testbench
   4: Simulating circuit and generating VCD
   | CircuitGraph | Total: 29882 | Linear: 9091 | Non-linear: 12741 | Registers: 1473 | Mux: 3538 |
   tmp/tmp.vcd:24765: [WARNING] Entry for name alert_fatal_i already exists in namemap (alert_fatal_i -> Ce")
   tmp/tmp.vcd:24766: [WARNING] Entry for name alert_o already exists in namemap (alert_o -> De")
   tmp/tmp.vcd:24767: [WARNING] Entry for name clear_i already exists in namemap (clear_i -> Ee")
   tmp/tmp.vcd:24768: [WARNING] Entry for name clk_i already exists in namemap (clk_i -> Fe")
   tmp/tmp.vcd:24770: [WARNING] Entry for name cyc_ctr_o already exists in namemap (cyc_ctr_o -> Ge")
   tmp/tmp.vcd:24771: [WARNING] Entry for name data_in_prev_i already exists in namemap (data_in_prev_i -> He")
   tmp/tmp.vcd:24772: [WARNING] Entry for name data_out_i already exists in namemap (data_out_i -> Le")
   tmp/tmp.vcd:24773: [WARNING] Entry for name first_block_o already exists in namemap (first_block_o -> Pe")
   tmp/tmp.vcd:24774: [WARNING] Entry for name gcm_phase_i already exists in namemap (gcm_phase_i -> Qe")
   tmp/tmp.vcd:24775: [WARNING] Entry for name ghash_state_done_o already exists in namemap (ghash_state_done_o -> Re")
   tmp/tmp.vcd:24776: [WARNING] Entry for name hash_subkey_i already exists in namemap (hash_subkey_i -> Ve")
   tmp/tmp.vcd:24777: [WARNING] Entry for name in_ready_o already exists in namemap (in_ready_o -> ^e")
   tmp/tmp.vcd:24778: [WARNING] Entry for name in_valid_i already exists in namemap (in_valid_i -> _e")
   tmp/tmp.vcd:24779: [WARNING] Entry for name load_hash_subkey_i already exists in namemap (load_hash_subkey_i -> `e")
   tmp/tmp.vcd:24780: [WARNING] Entry for name num_valid_bytes_i already exists in namemap (num_valid_bytes_i -> ae")
   tmp/tmp.vcd:24781: [WARNING] Entry for name op_i already exists in namemap (op_i -> be")
   tmp/tmp.vcd:24782: [WARNING] Entry for name out_ready_i already exists in namemap (out_ready_i -> ce")
   tmp/tmp.vcd:24783: [WARNING] Entry for name out_valid_o already exists in namemap (out_valid_o -> de")
   tmp/tmp.vcd:24784: [WARNING] Entry for name prd_i already exists in namemap (prd_i -> ee")
   tmp/tmp.vcd:24785: [WARNING] Entry for name rst_ni already exists in namemap (rst_ni -> me")
   tmp/tmp.vcd:24786: [WARNING] Entry for name s_i already exists in namemap (s_i -> ne")
   0
   0
   Building formula for cycle 0: vars 0 clauses 0
   Checking cycle 0:
   Building formula for cycle 1: vars 1024 clauses 1536
   Checking cycle 1:
   Building formula for cycle 2: vars 3968 clauses 6528
   Checking cycle 2:
   Building formula for cycle 3: vars 6298 clauses 11026
   Checking cycle 3:
   Building formula for cycle 4: vars 14888 clauses 34886
   Checking cycle 4:
   Building formula for cycle 5: vars 20924 clauses 52734
   Checking cycle 5:
   Building formula for cycle 6: vars 53986 clauses 143674
   Checking cycle 6:
   Building formula for cycle 7: vars 57570 clauses 150970
   Checking cycle 7:
   Building formula for cycle 8: vars 80484 clauses 169282
   Checking cycle 8:
   Building formula for cycle 9: vars 213770 clauses 504198
   Checking cycle 9:
   Building formula for cycle 10: vars 594390 clauses 1617276
   Checking cycle 10:
   Building formula for cycle 11: vars 1024018 clauses 2881744
   Checking cycle 11:
   Building formula for cycle 12: vars 1704424 clauses 4910342
   Checking cycle 12:
   Building formula for cycle 13: vars 1713897 clauses 4915466
   Checking cycle 13:
   Building formula for cycle 14: vars 1834911 clauses 5233038
   Checking cycle 14:
   Building formula for cycle 15: vars 2258841 clauses 6492446
   Checking cycle 15:
   Building formula for cycle 16: vars 2734646 clauses 7907830
   Checking cycle 16:
   Building formula for cycle 17: vars 5868600 clauses 18374416
   Checking cycle 17:
   Building formula for cycle 18: vars 5922747 clauses 18524578
   Checking cycle 18:
   Building formula for cycle 19: vars 6100898 clauses 19061808
   Checking cycle 19:
   Building formula for cycle 20: vars 6427297 clauses 20074334
   Checking cycle 20:
   Building formula for cycle 21: vars 6949506 clauses 21693947
   Checking cycle 21:
   Building formula for cycle 22: vars 6949506 clauses 21693947
   Checking cycle 22:
   Building formula for cycle 23: vars 6949506 clauses 21693947
   Checking cycle 23:
   Building formula for cycle 24: vars 7057992 clauses 21994175
   Checking cycle 24:
   Building formula for cycle 25: vars 7407412 clauses 23047989
   Checking cycle 25:
   Building formula for cycle 26: vars 7797810 clauses 24221073
   Checking cycle 26:
   Building formula for cycle 27: vars 10939700 clauses 34732235
   Checking cycle 27:
   Building formula for cycle 28: vars 11268148 clauses 35780811
   Checking cycle 28:
   Building formula for cycle 29: vars 11268148 clauses 35780811
   Checking cycle 29:
   Building formula for cycle 30: vars 11268148 clauses 35780811
   Checking cycle 30:
   Building formula for cycle 31: vars 11376634 clauses 36081039
   Checking cycle 31:
   Building formula for cycle 32: vars 11726054 clauses 37134853
   Checking cycle 32:
   Building formula for cycle 33: vars 12116452 clauses 38307937
   Checking cycle 33:
   Building formula for cycle 34: vars 15258342 clauses 48819099
   Checking cycle 34:
   Building formula for cycle 35: vars 15586534 clauses 49867675
   Checking cycle 35:
   Building formula for cycle 36: vars 15619430 clauses 49965979
   Checking cycle 36:
   Finished in 3948.52
   The execution is secure
   ```

Notes:

* This analysis exercises the full data path of the GHASH block and comprises the following operations (controlled by a small [Verilator testbench](https://github.com/vogelpi/opentitan/blob/aes-gcm-review/hw/ip/aes/pre_sca/alma/cpp/verilator_tb_aes_ghash_wrap.cpp)):
  + Initial clearing of all internal registers.
  + Loading the hash subkey H.
  + Loading the encrypted initial counter block S including the subsequent generation of repeatedly used correction terms.
  + Processing a first AAD/ciphertext block including the generation of a correction term that is used for the first block only.
  + Processing a second AAD/ciphertext block.
  + Producing the final authentication tag.

* The [following main changes have been implemented as a result of the formal netlist analysis using Alma](https://github.com/vogelpi/opentitan/commit/ac9333116cbe65fa6b868fe02cb17344d1e2717f) (refer to the [countermeasure spec](https://github.com/vogelpi/opentitan/blob/aes-gcm-review/hw/ip/aes/doc/theory_of_operation.md#mapping-the-masked-algorithm-to-the-hardware) for details):
  + The result of the final addition of Share 1 of S and the unmasked GHASH state is no longer stored into the GHASH state register but directly forwarded to the output, and the state input to this addition is blanked.
    The input multiplexer (`ghash_in_mux`) loses one input.
  + The two 3-input multiplexers selecting the operands for the addition with the GHASH state (`add_in_mux`) are replaced by one-hot multiplexers with registered control signals.
  + The Operand B inputs of both GF multipliers are now blanked.
    The 3-input multiplexer selecting Operand B of the second GF multiplier is replaced by a one-hot multiplexer with registered control signal.
    In addition, the last input slice of Operand B for this multiplier is registered.
    This allows the switching the multiplexer during the last clock cycle of the multiplication to avoid some undesirable transient leakage occurring upon saving the result of the multiplication into the GHASH state register (and this new value propagating through the multiplexer into the multiplier again).
  + The GF multipliers are configured to output zero instead of Operand A (the hash subkey) while busy.
  + The state input for the addition required for the generation of the correction term for Share 0 is blanked.
  + Between adding the correction terms to the GHASH state for the last time and between unmasking the GHASH state, a bubble cycle is added to allow signals to fully settle thereby avoiding undesirable transient effects unmasking the uncorrected state shares.
* The overall area impact of these changes is low (+0.16 kGE in Yosys + nangate45).
* The final design successfully passes the formal masking verification.
  For details regarding tool parameters, check the [analysis script](https://github.com/vogelpi/opentitan/blob/aes-gcm-review/hw/ip/aes/pre_sca/alma/verify_aes_ghash.sh).

#### ChipWhisperer-based FPGA evaluation and TVLA

To underpin the results of the formal verification flow, the hardening of the GHASH module has been analyzed on the ChipWhisperer [CW310](https://rtfm.newae.com/Targets/CW310%20Bergen%20Board/) FPGA board.
For this analysis, power traces with the ChipWhisperer [Husky](https://rtfm.newae.com/Capture/ChipWhisperer-Husky/) scope were captured during GCM operations.
Afterwards a Test Vector Leakage Assessment (TVLA) with the [ot-sca toolset](https://github.com/lowRISC/ot-sca) has been performed.
The setup is illustrated in the following Figure.

![](./images/cw310_cwhusky.jpeg)
:--:
**Figure**: Target CW310 FPGA board (left) and the CW Husky scope (right).

##### Setup

![](./images/GHASH_TVLA_Figure2.png)
:--:
**Figure**: Measurement setup. The main components are the target board, the scope, and the SCA framework.

The prior Figure gives a detailed overview of the measurement setup that has been utilized to capture the power traces.
The SCA evaluation framework ot-sca is the central component of the measurement setup.
It is responsible for communicating with the penetration testing framework that runs on the target FPGA board and with the scope.
Initially, ot-sca configures the scope (sample rate, number of samples) and the pentest framework (which input, how many encryptions, where to trigger).

Based on the configuration, the pentest framework generates the cipher input, starts the encryption, and sends back the computed tag to ot-sca.
The trigger is automatically set and unset by the AES hardware block to achieve an accurate & constant trigger window.
In parallel, the scope waits for the trigger, captures the power consumption, and transfers the traces to the SCA evaluation framework.
The ot-sca framework stores the trace as well as the cipher configuration in a database.

![](./images/GHASH_TVLA_Figure3.png)
:--:
**Figure**: Power trace with AES encryption rounds visible (*left*). Aligned traces when zooming in (*right*).

The prior Figure depicts power traces captured during AES-GCM encryptions with the setup above.
As shown in the figure, the traces are nicely aligned, allowing to perform a sound evaluation.

##### Methodology

To detect whether the hardened GHASH implementation effectively mitigates SCA attacks, the Test Vector Leakage Assessment (TVLA) approach discussed by Rambus in a [whitepaper](https://www.rambus.com/wp-content/uploads/2015/08/TVLA-DTR-with-AES.pdf) is adapted for the GCM mode of AES.
In TVLA, Welch’s *t*-test is used to determine whether it is possible to statistically distinguish two power trace sets from each other.
This test returns a value *t* for each sample, where a value of |*t*| > 4.5 means that, with a high probability, a data dependent leakage was detected.
However, note that this test cannot provide any information whether the leakage is actually exploitable.

![](./images/GHASH_TVLA_Figure4.png)
:--
**Figure:** TVLA plot showing leakage at around sample 1000. When increasing the number of traces (from 1000 to 10000), the leakage becomes more present. Note that the traces shown in this plot are taken from an arbitrary cryptographic hardware block and not AES.

The prior Figure shows a TVLA plot that will be used throughout this document. The red lines mark the ± *t*-test border.

###### Dataset Generation for FvsR IV & Key

In TVLA, two different trace data sets need to be recorded.
As described in the [whitepaper](https://www.rambus.com/wp-content/uploads/2015/08/TVLA-DTR-with-AES.pdf), we generate these two trace data sets by using a fixed and a random AES-GCM cipher input set, *i.e.,* the fixed and the random set.

| **Input** | **Fixed Set** | **Random Set** |
| --- | --- | --- |
| **Key** | STATIC | RANDOM |
| **IV** | STATIC | RANDOM |
| **PTX** | STATIC | STATIC |
| **AAD** | STATIC | STATIC |

As shown in the table above, for our experiment we use a static cipher input for the fixed set.
For the random set, we use a PRNG to randomly generate the secrets, *i.e.,* key and IV, for each encryption.
The dataset is generated directly on the device in the pentest framework.
For each trace, ot-sca stores information to which dataset the trace belongs to.

With TVLA, the idea is to check whether we are able to distinguish power traces from the fixed and the random set.

###### Dataset Generation for FvsR PTX & AAD

For the second experiment, we use a static IV and key and calculate a FvsR PTX and AAD set:

| **Input** | **Fixed Set** | **Random Set** |
| --- | --- | --- |
| **Key** | STATIC | STATIC |
| **IV** | STATIC | STATIC |
| **PTX** | STATIC | RANDOM |
| **AAD** | STATIC | RANDOM |

##### Results – FvsR IV & Key

In the following, we discuss the analysis results for each GCM phase.
We start with the results for the FvsR IV & Key datasets.

![](./images/GHASH_TVLA_Figure5.png)
:--:
**Figure:** AES-GCM block diagram. Red lines mark the trigger windows for each analysis step.

As shown in the prior Figure, we focus on analyzing (*i*) the generation of the hash subkey H, (*ii*) the encryption of the initial counter block S, (*iii*) the processing of the AAD blocks, (*iv*) the plaintext blocks, and (*v*) the tag generation. Each measurement is conducted with (*a*) masks off and (*b*) masks on to analyze the effectiveness of the masking countermeasure.

###### i) SCA Evaluation of Generating the Hash Subkey H

![](./images/GHASH_TVLA_Figure6ab.png)
:--:
| **Figure:** Masking Off - 100k traces - **Figure:** Masking On - 1M traces |

###### Interpretation

The AES encryption is clearly visible in the form of 12 distinct peaks in the power traces shown in the prior set of Figures.
The 12 peaks correspond to first the loading of the key and the all-zero block into the AES cipher core, followed by the initial round and the 10 full AES rounds (AES-128).
They spread over approximately 470 samples which corresponds to the 56 target clock cycles a full AES-128 encryption takes.

If the masking is turned off (set of graphs), first and second-order leakage is clearly visible throughout the operation.
If the masking is on (set of graphs), there is first-order leakage 1) at the beginning as well as 2) at the end of the operation.

1. The leakage at the beginning of the operation is due to incrementing the IV/CTR value (inc32 function in GCM spec) which spreads across the first two AES rounds.
   This produces first-order leakage as the inc32 function implementation isn’t masked.
   It doesn’t need to be masked as the IV is not secret, just the encrypted initial counter block S (i.e., the encrypted IV) is secret in the context of GCM.
2. The leakage at the end of the operation happens when the masked output of the AES cipher core, i.e., the masked hash subkey H, gets loaded in shares into the GHASH block.
   When studying the RTL, one can see that there is nothing in the path between the AES cipher core and the hash subkey registers inside the GHASH block that could combine the shares and cause this leakage.
   The leakage is most likely due to how the FPGA implementation tool maps the flip flops of the hash subkey register shares to the available FPGA logic slices: if flip flops of the different shares get mapped to the same logic slice, the carry-chain and other muxing logic present in the logic slice can combine the various inputs thereby causing SCA leakage despite these logic outputs not being used.
   We’ve observed similar effects in the past and there is [research giving more insight into this and other FPGA-specific issues](https://ieeexplore.ieee.org/document/10545383).

To summarize, the observed first-order leakage if masking is on is not of concern for ASIC implementations.

###### ii) SCA Evaluation of Encrypting the Initial Counter Block

![](./images/GHASH_TVLA_Figure7ab.png)
:--:
| **Figure:** Masking Off - 100k traces - **Figure:** Masking On - 1M traces |

###### Interpretation

Again, the AES encryption is clearly visible in the form of 12 peaks in the power traces shown in the prior set of Figures.
This AES encryption corresponds to the generation of the encrypted initial counter block S.
The AES encryption is followed by another operation visible in the power trace: the computation of repeatedly used correction terms using the Galois-field multipliers inside GHASH.
This operation takes 33 target clock cycles (approximately 275 samples).

If the masking is turned off (set of graphs), first and second-order leakage is clearly visible throughout both operations while being more pronounced during the GHASH operation.
This is because the GHASH block is smaller and thus produces less noise.
If the masking is on (set of graphs), there is first-order leakage 1) at the beginning as well as 2) between the two operations.

1. As before, the leakage at the beginning of the operation is due to incrementing the IV/CTR value (inc32 function in GCM spec) which spreads across the first two AES rounds.
   This produces first-order leakage as the inc32 function implementation isn’t masked.
   It doesn’t need to be masked as the IV is not secret, just the encrypted initial counter block S (i.e., the encrypted IV) is secret in the context of GCM.
2. As before, the leakage at the end of the operation happens when the masked output of the AES cipher core, i.e., the encrypted initial counter block gets loaded in shares into the GHASH block.
   When studying the RTL, one can see that there is nothing in the path between the AES cipher core and the GHASH state registers inside the GHASH block that could combine the shares and cause this leakage.
   As before, the leakage is most likely due to how the FPGA implementation tool maps the multiplexers in front of the GHASH state registers to the available FPGA logic slices: Since the multiplexers for both shares use the same control signals, the multiplexing logic can be combined even into the same look-up tables (LUTs) thereby causing SCA leakage.
   We’ve observed similar effects in the past and there is [research giving more insight into this and other FPGA-specific issues](https://ieeexplore.ieee.org/document/10545383).

To summarize, the observed first-order leakage if masking is on is not of concern for ASIC implementations.

###### iii) SCA Evaluation of Processing the AAD Blocks

###### Processing AAD Block 0

![](./images/GHASH_TVLA_Figure8ab.png)
:--:
| **Figure:** Masking Off - 50k traces - **Figure:** Masking On - 10M traces |

###### Interpretation

For AAD blocks, the AES cipher core is not involved.
However, during the computation of the first AAD block, the GHASH block needs to compute an additional correction term which is used for the very first block only.
If the masking is turned off (first set of graphs), first- and second-order leakage is clearly visible but only for the first activity block.
The second activity block involves computing the additional correction terms which requires Share 1 of the encrypted initial counter block to be multiplied by Share 1 of the hash subkey.
But since the masking is off, both these values are zero for both the fixed and the random set and hence there is no SCA leakage.
If the masking is turned on (second set of graphs), no SCA leakage is observable which is desirable.

###### Processing AAD Block 1

![](./images/GHASH_TVLA_Figure9ab.png)
:--:
| **Figure:** Masking Off - 50k traces - **Figure:** Masking On - 10M traces |

###### Interpretation

For the second AAD block (and any subsequent AAD blocks) there is only one activity block corresponding to the Galois-field multiplication.
If masking is turned off (first set of graphs), there is both first- and second-order leakage observable.
If the masking is turned on (second set of graphs), no SCA leakage is observable which is desirable.

###### iv) SCA Evaluation of Processing the PTX Blocks

###### Processing PTX Block 0

![](./images/GHASH_TVLA_Figure10ab.png)
:--:
| **Figure:** Masking Off - 50k traces - **Figure:** Masking On - 1M traces |

###### Interpretation

Like in [ii) SCA Evaluation of Encrypting the Initial Counter Block](#ii-sca-evaluation-of-encrypting-the-initial-counter-block) there is first-order leakage 1) at the beginning and 2) between the two operations if the masking is turned on (first set of graphs).

1. As before, the leakage at the beginning of the operation is due to incrementing the IV/CTR value (inc32 function in GCM spec) which spreads across the first two AES rounds.
   This produces first-order leakage as the inc32 function implementation isn’t masked.
   It doesn’t need to be masked as the IV is not secret, just the encrypted initial counter block S (i.e., the encrypted IV) is secret in the context of GCM.
2. The leakage between the two operations is due to the unmasking of the AES cipher core output, the addition of input data to produce the ciphertext, and writing this value to the GHASH block and the output data registers.
   It’s not related to the hash subkey H or the initial counter block S (i.e. the two secrets involved in the GHASH part of GCM).
   But since the AAD and the plaintext have been chosen to be the same for all traces in the fixed and the random sets, the traces of the fixed set only produce all the same ciphertext and thus are expected to exhibit a static power signature for this step, whereas the ciphertext of the random set is randomized through the random key and IV.
   However, since the ciphertext is not secret in the context of GCM, this leakage is of no concern.

To summarize, the observed first-order leakage if masking is on (second set of graphs) is not of concern.

###### Processing PTX Block 1

![](./images/GHASH_TVLA_Figure11ab.png)
:--:
| **Figure:** Masking Off - 50k traces - **Figure:** Masking On - 1M traces |

###### Interpretation

As before (PTX Block 0), there is some first-order leakage observable when the masking is turned on.
For the same reasons as before, this leakage is not of concern.

###### v) SCA Evaluation of the Tag Generation

![](./images/GHASH_TVLA_Figure12ab.png)
:--:
| **Figure:** Masking Off - 50k traces - **Figure:** Masking On - 1M traces |

###### Interpretation

The generation of the final authentication tag consists of two operations.
1) The 128-bit block containing the AAD and ciphertext lengths is hashed and the correction terms are added.
   The GHASH state is unmasked (still masked with the encrypted initial counter block S) and Share 1 of S is added to write the final authentication tag to the data output registers readable by software.
2) In parallel to writing the final authentication tag to the data output registers, the internal state is all cleared to random values and an additional multiplication is triggered to clear the internal state of the Galois-field multipliers and the correction term registers.

If masking is turned off (first set of graphs), there is both first- and second-order leakage observable during the first activity block (tag generation) but not during the clearing operation.
If the masking is turned on (second set of graphs), some SCA leakage is observable between the two operations, i.e., when the final authentication tag is written to the output data registers.
This leakage is expected as both the fixed and the random data sets use a static AAD and plaintext.
This means, the tag for the fixed data set is fixed whereas the tags for the random set get randomized through the ciphertext (random due to the random key and IV).

To summarize, the observed first-order leakage if masking is on (second set of graphs) is not of concern.

##### Results – FvsR PTX & AAD

In the following, we discuss the analysis results for each FvsR PTX & AAD datasets.
These experiments were specifically done to investigate leakage peaks identified for the FvsR Key & IV datasets that are attributed to how the FPGA implementation tool maps flip flops and multiplexer shares to the available FPGA logic slices.

###### i) SCA Evaluation of Generating the Hash Subkey H

![](./images/GHASH_TVLA_Figure13ab.png)
:--:
| **Figure:** Masking Off - 50k traces - **Figure:** Masking On - 1M traces |

###### Interpretation

There is no SCA leakage visible in both cases without masking (first set of graphs) and with masking turned on (second set of graphs).
This is expected as the hash subkey generation doesn’t involve the plaintext and the AAD but only the key and IV.
Both the fixed and random set use the same static key and IV.

This experiment was specifically done to check whether the leakage identified in [i) SCA Evaluation of Generating the Hash Subkey H](#i-SCA-Evaluation-of-Generating-the-Hash-Subkey-H) and attributed to how the FPGA implementation tool maps the flip flops of the hash subkey register shares to the available FPGA logic slices.
As expected, the leakage peak is now gone.

###### ii) SCA Evaluation of Encrypting the Initial Counter Block

![](./images/GHASH_TVLA_Figure14ab.png)
:--:
| **Figure:** Masking Off - 50k traces - **Figure:** Masking On - 1M traces |

###### Interpretation

There is no SCA leakage visible in both cases without masking (first set of graphs) and with masking turned on (second set of graphs).
This is expected as the encryption of the initial counter block and the subsequent computation of repeatedly used correction terms doesn’t involve the plaintext and the AAD but only the key and IV.
Both the fixed and random set use the same static key and IV.

This experiment was specifically done to check whether the leakage identified in [ii) SCA Evaluation of Encrypting the Initial Counter Block](#ii-SCA-Evaluation-of-Encrypting-the-Initial-Counter-Block) and attributed to how the FPGA implementation tool maps the multiplexers in front of the GHASH state registers to the available FPGA logic slices.
As expected, the leakage peak is now gone.

###### iv) SCA Evaluation of Processing the PTX Block 0

![](./images/GHASH_TVLA_Figure15ab.png)
:--:
| **Figure:** Masking Off - 100k traces - **Figure:** Masking On - 1M traces |

###### Interpretation

With the masking turned off (first set of graphs), there is first-order leakage 1) at the beginning of the operation and 2) throughout the entire GHASH operation.

1. The leakage at the beginning of the operation is due to the input data (the plaintext) being written to an internal buffer register.
   The AES cipher is operated in counter mode, meaning it doesn’t encrypt the input data but the counter value (incremented IV).
   Because the IV is fixed for both the fixed and the random data set, no leakage is observed during the AES encryption even if the masking is off.
   At the end of the AES encryption, the output of the AES cipher core is added to the content of the buffer register to produce the ciphertext which is then forwarded to the GHASH block and to the data output registers.
2. The GHASH operation then processes this ciphertext.
   The observed leakage when the masking is off is expected.

With the masking turned on (second set of graphs), the first-order leakage at the beginning of the operation remains visible. The reason for this is that the internal register buffering the previous input data is not masked.
This is of no concern as the leakage is not related to key or IV.

Another first-order leakage peak is visible between the AES encryption and the GHASH operation.
This leakage is due to the unmasked AES cipher core output being added to the input data (coming from the internal buffer register) and the result being stored to the output data register.
As key and IV are static and identical for both the fixed and the random data set, the cipher core output is the same for both sets.
Any difference in the power signature between the two sets is due to the different plaintext / ciphertext.
Again, this is to be expected and of no concern as the ciphertext is not secret in the context of GCM.

#### Reproducing the FPGA Experiments

##### Prerequisites

###### (i) Setting up the CW310 and CW Husky

Please follow the guide [here](https://github.com/lowRISC/ot-sca/blob/master/doc/getting_started.md#cw310) to prepare the CW310 and CW Husky for the SCA measurements.

###### (ii) Generating the FPGA Bitstream

Follow the guide [here](https://opentitan.org/book/doc/getting_started/install_vivado/index.html) to install Xilinx Vivado. Please note that a valid license is needed to generate bitstreams for the CW310 FPGA board.

Then, build the bitstream from the [aes-gcm-sca-bitstream](https://github.com/vogelpi/opentitan/tree/aes-gcm-sca-bitstream) branch.
This branch includes the AES-GCM and applies several optimizations (disabling certain features to reduce the area utilization) to improve the SCA measurements.
```sh
git clone https://github.com/vogelpi/opentitan.git
cd opentitan
git checkout aes-gcm-sca-bitstream
./bazelisk.sh build //hw/bitstream/vivado:fpga_cw310_test_rom
cp bazel-bin/hw/bitstream/vivado/build.fpga_cw310/synth-vivado/lowrisc_systems_chip_earlgrey_cw310_0.1.bit .
```

The resulting bitstream is `lowrisc_systems_chip_earlgrey_cw310_0.1.bit`.

###### (iii) Compiling the Penetration Testing Binary

The penetration testing binary that is running on the target is the framework that receives commands from the side-channel evaluation framework and triggers the AES-GCM operations.
```sh
git clone <https://github.com/vogelpi/opentitan.git>
cd opentitan
git checkout aes-gcm-review
./bazelisk.sh build //sw/device/tests/penetrationtests/firmware:firmware_fpga_cw310_test_rom
cp bazel-bin/sw/device/tests/penetrationtests/firmware/firmware_fpga_cw310_test_rom_fpga_cw310_test_rom.bin sca_ujson_fpga_cw310.bin
```

The resulting penetration testing binary is `sca_ujson_fpga_cw310.bin`.

###### (iv) Setting up the Side-Channel Evaluation Framework

Clone the ot-sca repository and switch to the dedicated AES-GCM branch:
```sh
git clone <https://github.com/lowRISC/ot-sca.git>
cd ot-sca
git checkout ot-sca-aes-gcm
```

Then, follow [this](https://github.com/lowRISC/ot-sca/blob/master/doc/getting_started.md#installing-on-a-machine) guideline to prepare your machine for the measurements.

Afterwards, copy the bitstream to `ot-sca/objs/lowrisc_systems_chip_earlgrey_cw310_0.1.bit` and the binary to `ot-sca/objs/sca_ujson_fpga_cw310.bin`.

Finally, determine the port the CW310 opened on your machine (e.g., `/dev/ttyACM2`) and set it accordingly in the `port` field of the `ot-sca/capture/configs/aes_gcm_sca_cw310.yaml` configuration file.

##### Capturing Traces

After fulfilling the prerequisites, traces can be captured using ot-sca.
To configure the measurement, adapt the script located in `ot-sca/capture/configs/aes_gcm_sca_cw310.yaml`.
The following parameters can be changed:
```yml
husky:
  # Number of encryptions performed in one batch.
  num_segments: 35
  # Number of cycles that are captured by the CW Husky.
  num_cycles: 320
capture:
  # Number of traces to capture.
  num_traces: 100000
  # Number of traces to keep in memory before flushing to the disk.
  trace_threshold: 50000
test:
  # Values used for the fixed set.
  iv_fixed: [0xDE, 0xAD, 0xBE, 0xEF, 0xCA, 0xFE, 0xBA, 0xAD, 0xF0, 0xCA,
             0xCC, 0x1A, 0x00, 0x00, 0x00, 0x00]
  key_fixed: [0x81, 0x1E, 0x37, 0x31, 0xB0, 0x12, 0x0A, 0x78, 0x42, 0x78,
              0x1E, 0x22, 0xB2, 0x5C, 0xDD, 0xF9]
  # Static values that are used by the fixed and the random set.
  ptx_blocks: 2
  ptx_static: [[0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA,
                0xAA, 0xAA, 0xAA, 0xAA, 0xAA, 0xAA], [0xBB, 0xBB, 0xBB,
                0xBB, 0xBB, 0xBB, 0xBB, 0xBB, 0xBB, 0xBB, 0xBB, 0xBB, 0xBB,
                0xBB, 0xBB, 0xBB]]
  ptx_last_block_len_bytes: 16
  aad_blocks: 2
  aad_static: [[0xCC, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC,
                 0xCC, 0xCC, 0xCC, 0xCC, 0xCC, 0xCC], [0xDD, 0xDD, 0xDD,
                 0xDD, 0xDD, 0xDD, 0xDD, 0xDD, 0xDD, 0xDD, 0xDD, 0xDD,
                 0xDD, 0xDD, 0xDD, 0xDD]]
  aad_last_block_len_bytes: 16
  # Trigger configuration (select only one).
  # [Hash sub key, Init. block, AAD block, PTX block, TAG block]
  triggers: [False, False, False, False, True]
  # Which AAD or PTX block.  0 = first block.
  trigger_block: 0
  # 32-bit seed for masking on device. To switch off the masking, use 0
  # as an LFSR seed.
  lfsr_seed: 0x00000000
  #lfsr_seed: 0xdeadbeef
```

After tweaking the configuration, the traces can be captured by executing:

```sh
cd capture
./capture_aes_gcm.py -c configs/aes_gcm_sca_cw310.yaml -p aes_gcm_sca
```

Where the `-c` parameter is the config and `-p` the database where the traces are stored.

##### Performing the TVLA

After capturing the traces, the TVLA can be performed by switching into the `ot-sca/analysis` folder, copying the `ot-sca/analysis/configs/tvla_cfg_kmac.yaml` file to `ot-sca/analysis/configs/tvla_cfg_aes_gcm.yaml`, and modifying the configuration file:
```yml
project_file: ../capture/projects/aes_gcm_sca
trace_file: null
trace_start: null
trace_end: null
leakage_file: null
save_to_disk: null
save_to_disk_ttest: null
round_select: null
byte_select: null
input_histogram_file: null
output_histogram_file: null
number_of_steps: 1
ttest_step_file: null
plot_figures: true
test_type: "GENERAL_KEY"
mode: aes
filter_traces: true
trace_threshold: 50000
trace_db: ot_trace_library
```

By calling
```sh
./tvla.py --cfg-file tvla_cfg_aes_gcm.yaml run-tvla
```
the TVLA plot is generated.

## PCR vault

* Platform Configuration Register (PCR) vault is a register file that stores measurements to be used by the microcontroller.
* PCR entries are read-only registers of 512 bits each.
* Control bits allow for entries to be cleared by FW, which sets their values back to 0.
* A lock bit can be set by FW to prevent the entry from being cleared. The lock bit is sticky and only resets on a powergood cycle.

| PCRV register                     | Address Offset | Description                    |
| :---------------------------------| :------------- | :----------------------------- |
| PCR Control\[31:0\]               | 0x1001a000         | 32 Control registers, 32 bits each |
| PCR Entry\[31:0\]\[11:0\]\[31:0\] | 0x1001a600         | 32 PCR entries, 384 bits each      |

### PCR vault functional block

PCR entries are hash extended using a hash extension function. The hash extension function takes the data currently in the PCR entry specified, concatenates data provided by the FW, and performs a SHA384 function on that data, storing the result back into the same PCR entry.

### PCR hash extend function

FW provides the PCR entry to use as source and destination of the hash extend. HW copies the PCR into the start of the SHA block and locks those dwords from FW access. FW then provides the new data, and runs the SHA function as usual. After initialization, the locked dwords are unlocked.

FW must set a last cycle flag before running the last iteration of the SHA engine. This could be the first “init” cycle, or the Nth “next” cycle. This flag allows HW to copy the final resulting hash output back to the source PCR.

While a hash extend is in progress, HW accepts “next” commands only after the “init” command and ignores any command after the last cycle has been sent. “Restore” and the PCR hash generation start command are ignored until the hash extend completes. To abandon a hash extend before completion, FW must send a zeroize. The SHA512 key vault read controls cannot be written while the core, the key vault read, or the key vault write is busy, so the hash extend target cannot change while the result is written back. As for any SHA512 operation, a zeroize is required before a new “init” is accepted.

### PCR signing

* PCR signing uses the key in key slot index 7 for PCR signing
* HW implements a HW function called GEN\_PCR\_HASH
     * HW reads all the PCRs from all the PCR slots and hash extends them along with the NONCE that Caliptra FW provides
     * PCR Hash = Hash(PCR[0], …, PCR[31], Nonce)
     * The PCR hash is held in the SHA512 engine and is used directly by the ECC and ML-DSA PCR signing functions. A SHA512 zeroize clears it. FW must complete all ECC and ML-DSA PCR signing operations before sending the SHA512 zeroize. Because a zeroize is required before the next SHA512 operation (see [Command sequencing](#command-sequencing)), PCR signing must also complete before any other SHA512 operation is started. The required order is: GEN\_PCR\_HASH, then ECC and/or ML-DSA PCR signing, then SHA512 zeroize.
* HW also implements a HW function called SIGN\_PCR. This function takes the PCR digest that was generated by the previous routine and signs it using the key in key slot 7, following the same ECC sign flow defined in the [ECC](#ecc) section.
     * The generated PCR digest may be used for multiple ECC and/or ML-DSA PCR signing operations before the SHA512 zeroize. Signing does not consume or invalidate the digest. The mandatory zeroize of each signing engine is separate from the SHA512 zeroize and does not clear the digest held in SHA512.
     * The digest is a snapshot of the PCR values and nonce used by GEN\_PCR\_HASH; subsequent PCR or nonce changes do not update it. To sign a fresh snapshot, FW must send a SHA512 zeroize and rerun GEN\_PCR\_HASH with the required nonce before signing.
     * The generated digest is retained across FW-update reset. FW-update reset does not establish freshness: a quote requiring post-reset PCR values or a new nonce requires a SHA512 zeroize followed by a new GEN\_PCR\_HASH.
     * `ECC_CTRL.PCR_SIGN` must be written in the same write as the Signing command; otherwise ECC reports an error. Hardware clears the key loaded from key slot 7 when the PCR signing completes or fails.
     * Writing `ECC_CTRL.PCR_SIGN` locks the ECC engine (`ECC_STATUS.READY` de-asserted) until firmware issues zeroize, so the key loaded from key slot 7 can only be used to sign the hardware-generated PCR digest. See [ECC zeroize](#ecc-zeroize).

### ICCM write hash measurement (PCR4/PCR5)

The SHA-512 accelerator (`sha512_acc_top`) includes an ICCM hash mode that provides hardware-only measurement of all data written to ICCM during firmware loading. This creates a tamper-evident record of what code actually landed in instruction memory, closing the gap between "firmware image was verified" and "firmware image was correctly copied."

#### Overview

Two dedicated PCR entries are used:

| PCR | Name | Reset | Behavior |
| :-- | :--- | :---- | :------- |
| PCR4 | ICCM Current | Cleared on `fw_update_reset` (`iccm_unlock`) | Extended from zero on each firmware load — reflects only the currently running image |
| PCR5 | ICCM Journey | Cleared only on cold reset (`cptra_pwrgood`) | Extended from previous value on each firmware load — accumulates a chain of all images ever loaded |

Both PCR entries are write-protected: only the ICCM hash engine (`pv_write[1]`) can write nonzero values to PCR4 and PCR5. The normal SHA512/crypto PCR extend path (`pv_write[0]`) and firmware AHB writes are blocked from targeting these entries. Firmware may clear PCR4 or PCR5 to zero via `PCR_CTRL[n].clear` as a field escape hatch, but cannot write arbitrary values.

#### Operation

1. **Autonomous arming**: HW measures the ICCM region automatically. The existing per-bank ICCM-write snoop sets a sticky internal `iccm_armed` flag on the very first write it sees after reset (or after `fw_update_reset` releases the `iccm_unlock`-driven clear). On the same cycle, HW acquires the SHA accelerator lock via the LOCK register's `hwset` path, blocking any concurrent SOC access for the duration of the measurement. Firmware does not need to take any action to enable the feature; ROM simply performs the memcpy as normal.

2. **ICCM write capture**: As ROM copies firmware from the mailbox to ICCM via CPU store instructions, each ICCM bank write is captured by the SHA accelerator and accumulated into a SHA-384 hash. The hash runs in parallel with the copy — no backpressure or stall. Data is hashed as little-endian 32-bit words (native CPU byte order). The combinational OR of the live snoop into the `iccm_mode` enable guarantees the very first dword is captured in the same cycle, before `iccm_armed` itself updates on the next clock edge.

3. **Finalization on ICCM lock**: When ROM sets `INTERNAL_ICCM_LOCK`, the SHA accelerator finalizes the hash (padding and last compression), producing a 384-bit ICCM digest.

4. **PCR extend**: An internal FSM then performs proper PCR extend operations:
   - Reads PCR4 current value (zeros after clear), computes `SHA-384(PCR4 || ICCM_digest)`, writes result to PCR4
   - Reads PCR5 current value, computes `SHA-384(PCR5 || ICCM_digest)`, writes result to PCR5
   - The extend uses the same `sha512_core` instance with the same byte ordering as the normal PCR hash extend path, ensuring consistent results

5. **Lock release**: After both PCR extends complete, the sticky `iccm_mode_done` flag latches (blocking re-trigger until the next `iccm_unlock`) and the SHA accelerator lock is released for normal firmware use.

#### Security properties

- HW-autonomous arming closes the bypass window where firmware could "forget" to enable the feature — the hash starts unconditionally on the first ICCM write the snoop sees
- ICCM measurement is single-shot per boot cycle: once `iccm_mode_done` latches, firmware cannot re-trigger it to overwrite PCR4/PCR5
- The hash captures the ground truth of ICCM write data at the memory bank interface — eliminating TOCTOU gaps between verification and copy
- Skipping any step (trigger, copy, or lock) results in empty PCRs, causing attestation failure
- The feature operates correctly regardless of `boot_flow_monitor_en` — if debug-unlocked tests skip ICCM mode, PCRs stay empty and attestation fails (no security bypass)
- PCR4 clear mechanism (`pcr4_hwclr`) is tied to `iccm_unlock` (fires on `fw_update_reset`), ensuring fresh measurement on each firmware update

#### Timing impact

The SHA-384 computation runs in parallel with ROM's ICCM copy. Only finalization (~80 cycles) and the two PCR extend operations (~210 cycles total) occur after `ICCM_LOCK` is set. Total added latency: ~290 cycles, invisible to boot time.

## Key vault

Key Vault (KV) is a register file that stores the keys to be used by the microcontroller, but this register file is not observed by the microcontroller. Each cryptographic function has a control register and functional block designed to read from and write to the KV. 

| KV register                       | Description                                               |
| :-------------------------------- | :-------------------------------------------------------- |
| Key Control\[23:0\]               | 24 Control registers, 32 bits each                        |
| Key Entry\[23:0\]\[15:0\]\[31:0\] | 24 Key entries, 512 bits each <br>No read or write access |

### Key vault functional block

Keys and measurements are stored in 512b register files. These have no read or write path from the microcontroller. The entries are read through a passive read mux driven by each cryptographic block. Locked entries return zeroes. 

Entries in the KV must be cleared via control register, or by de-assertion of pwrgood.  

Each entry has a control register that is writable by the microcontroller. 

The destination valid field is programmed by FW in the cryptographic block generating the key, and it is passed here at generation time. This field cannot be modified after the key is generated and stored in the KV. 

| KV Entry Ctrl Fields      | Reset             | Description            |
|---------------------------|-------------------|------------------------|
| Lock wr\[0\]              | core_only_rst_b   | Setting the lock wr field prevents the entry from being written by the microcontroller. Keys are always locked. After a lock is set, it cannot be reset until cptra_rst_b is de-asserted.               |
| Lock use\[1\]             | core_only_rst_b   | Setting the lock use field prevents the entry from being used in any cryptographic blocks. After the lock is set, it cannot be reset until cptra_rst_b is de-asserted.                                  |
| Clear\[2\]                | cptra_rst_b       | If unlocked, setting the clear bit causes KV to clear the associated entry. The clear bit is reset after entry is cleared.                                                                              |
| rsvd0\[3\]                 |       |                                                                                                     |
| rsvd1\[8:4\]          |       |                                                                                                                                                    |
| Dest_valid\[16:9\]        | hard_reset_b      | KV entry can be used with the associated cryptographic block if the appropriate index is set.  <br>\[0\] - HMAC KEY  <br>\[1\] - HMAC BLOCK  <br>\[2\] - MLDSA SEED  <br>\[3\] - ECC PRIVKEY  <br>\[4\] - ECC SEED  <br>\[5\] - AES KEY <br>\[6\] - MLKEM SEED <br>\[7\] - Reserved (no read client) <br>\[8\] - AXI DMA DATA |
| last_dword\[20:19\] | hard_reset_b      | Store the offset of the last valid dword, used to indicate the last cycle for read operations.                                                                                                          |

### Key vault cryptographic functional block 

A generic block is instantiated in each cryptographic block to enable access to KV. 

Each input to a cryptographic engine can have a key vault read block associated with it. The KV read block takes in a key vault read control register that drives an FSM to copy an entry from the key vault into the appropriate input register of the cryptographic engine.

Each output generated by a cryptographic engine can have its result copied to a slot in the key vault. The KV write block takes in a key vault write control register. This register drives an FSM to copy the result from the cryptographic engine into the appropriate key vault entry. It also programs a control field for that entry to indicate where that entry can be used.

After programming the key vault read control, FW needs to query the associated key vault read status to confirm that the requested key was copied successfully. After valid is set and the error field reports success, the key is ready to be used.

Similarly, after programming the key vault write control and initiating the cryptographic function that generates the key to be written, FW needs to query the associated key vault write status to confirm that the requested key was generated and written successfully.

While the crypto engine, key vault read, or key vault write blocks are active, the read and write control registers are locked. After reading the status register and confirming that the operation was successful, the next key vault control can be programmed.

When a key is read from the key vault, the API register is locked and any result generated from the cryptographic block is not readable by firmware. The digest can only be sent to the key vault by appropriately programming the key vault write controls. After the cryptographic block completes its operation, the lock is cleared and the key is cleared from the API registers.

Key vault read errors will prevent the crypto engine from accepting new commands. The engine will require zeroization in order to clear the error and resume normal operation.

### Key vault key-length-mismatch detection

Each cryptographic consumer that reads from KV performs a length check
between the KV entry's stored `last_dword` and the consumer's
`expected_key_size` port (derived from mode, e.g., HMAC-384 vs HMAC-512,
or fixed by the consumer, e.g., ECC P-384, MLDSA/MLKEM seed, OCP LOCK
MEK). The KV read-mux broadcasts each addressed entry's stored
`last_dword` on `kv_rd_resp_t.entry_last_dword`, and every
`kv_read_client` latches that value into a local `stored_last_dword`
register.
A stored entry *larger* than the
consumer's expected size is accepted. A stored entry *smaller* than the
consumer's expected size triggers `KV_RD_LEN_MISMATCH`. Access-control
(`dest_valid` + `kv_read_rule_check`) still gates which slots each
consumer may touch, so prefix use of an oversized entry does not
widen attack surface.

When mismatch fires, `error_code` is registered to `KV_RD_LEN_MISMATCH`
and self-holds via the existing mux fall-through (cleared only by
`rst_b` or `zeroize`). The length check enforces *how much of
the slot is meaningful* and closes a key-substitution class where a
shorter stored key would otherwise be silently zero-padded (or worse,
consumed with undefined-tail bits) by a wider engine.

**Two check-time modes**, selected by parameter `LEN_CHECK_AT_KEY_USE`:
- `LEN_CHECK_AT_KEY_USE=0` (default) — check fires on `read_done` (KV
  FSM's `KV_DONE` state), comparing `stored_last_dword` to the fixed
  `expected_key_size` the consumer wires. Used by consumers whose
  expected size is stable at KV-read time (ECC privkey/seed, AXI-DMA
  MEK, MLDSA/MLKEM seeds).
- `LEN_CHECK_AT_KEY_USE=1` — check fires on the consumer's
  `check_key_size` strobe (typically at `INIT`/`START`/op-commit).
  Used by consumers whose expected size is not stable until the op
  commits (HMAC and AES, whose mode/key_len may be programmed after
  the KV read completes).

**HMAC** enables the check on the key path only. `hmac_key_kv_read`
uses `LEN_CHECK_AT_KEY_USE=1` with `check_key_size = (init_reg |
next_reg) & kv_key_data_present` and `expected_key_size =
hmac_expected_key_size` (11 for HMAC-384, 15 for HMAC-512). The HMAC
block is a message chunk, not a security-sized key, and legitimate
consumers (notably the OCP LOCK HEK seed at `OCP_LOCK_HEK_NUM_DWORDS=8`
dwords routed to `KV_DEST_IDX_HMAC_BLOCK`) may supply KV entries
shorter than the mode's key size.

**AES** derives `expected_key_size` from the runtime-selectable
`CTRL_SHADOWED.key_len` (128/192/256 → 3/5/7), exposed to the CLP
wrapper via `aes2caliptra.key_len`. The check is armed at
`kv_key_done | keymgr_key.valid`, so any FW re-program of `key_len`
that would create an entry-too-small condition is caught before AES
samples the key. AES does not raise an interrupt on KV errors; FW
must observe `AES_KV_RD_KEY_STATUS.ERROR` after the status VALID bit
sets. The `AES_KV_RD_KEY_STATUS.ERROR` field encodes the KV error
code (`KV_SUCCESS=0`, `KV_READ_FAIL=1`, `KV_RD_LEN_MISMATCH=3`).

If multiple iterations of the cryptographic function are required, the key vault read and write controls must be programmed for each iteration. This ensures that the lock is set and the digest is not readable. For HMAC, an iteration is a complete `INIT` ... `LAST` operation: the lock is held across all of its blocks, the key vault read controls cannot be reprogrammed until it ends, and the key vault write status becomes valid only after the final block (see [Multi-block operations](#multi-block-operations)).

The following tables describe read, write, and status values for key vault blocks.

| KV Read Ctrl Reg     | Description                                                                                                                            |
| :------------------- | :------------------------------------------------------------------------------------------------------------------------------------- |
| read_en\[0\]         | Indicates that the read data is to come from the key vault. Setting this bit to 1 initiates copying of data from the key vault.        |
| read_entry\[5:1\]    | Key vault entry to retrieve the read data from the engine.                                                                             |
| pcr_hash_extend\[6\] | Requested entry is a PCR. This is used only for the SHA engine to hash extend. It is not functional in any other cryptographic engine. |
| rsvd\[31:7\]         | Reserved field                                                                                                                         |

| KV Write Ctrl Reg          | Description                                                                                                                            |
| :------------------------- | :------------------------------------------------------------------------------------------------------------------------------------- |
| write_en\[0\]              | Indicates that the result is to be stored in the key vault. Setting this bit to 1 copies the result to the key vault when it is ready. |
| write_entry\[5:1\]         | Key vault entry to store the result. |
| hmac_key_dest_valid\[6\]   | HMAC KEY is a valid destination. |
| hmac_block_dest_valid\[7\] | HMAC BLOCK is a valid destination. |
| mldsa_seed_dest_valid\[8\] | MLDSA SEED is a valid destination. |
| ecc_pkey_dest_valid\[9\]   | ECC PKEY is a valid destination. |
| ecc_seed_dest_valid\[10\]  | ECC SEED is a valid destination. |
| aes_key_dest_valid\[11\]   | AES KEY is a valid destination. |
| mlkem_seed_dest_valid\[12\]| MLKEM SEED is a valid destination. |
| rsvd0\[13\]                | Reserved field |
| dma_data_dest_valid\[14\]  | DMA DATA is a valid destination. |
| rsvd\[31:15\]              | Reserved field |

| KV Status Reg | Description |
| :------------ | :---------------------------------------------------------------------------------------------------------------------------------------------- |
| ready\[0\]    | Key vault control is idle and ready for a command.                                                                                              |
| valid\[1\]    | Requested flow is done.                                                                                                                         |
| error\[9:2\]  | SUCCESS - 0x0 - Key Vault flow was successful <br>KV_READ_FAIL - 0x1 - Key Vault Read flow failed <br>KV_WRITE_FAIL - 0x2 - Key Vault Write flow failed |

### Key vault endianness and byte ordering

The Key Vault stores each entry as an array of 16 DWORDs (32-bit words), indexed KV\[0\] through KV\[15\]. The KV read and write clients perform byte and DWORD ordering transformations so that data written by one engine can be correctly consumed by another.

The KV write client has a configurable parameter, `KV_WRITE_SWAP_DWORDS`, that controls DWORD ordering when writing result data into a KV entry. When set to 1 (default), the write client reverses DWORD order so that KV\[0\] holds the most-significant DWORD: KV\[offset\] = data\[N−1−offset\]. When set to 0, DWORDs are stored sequentially: KV\[offset\] = data\[offset\]. The KV read client always reads sequentially from KV\[0\] through KV\[15\]; each engine applies its own register-level mapping.

#### Per-engine endianness conventions

| Engine | Native endianness | KV write SWAP\_DWORDS | KV read register mapping | Notes |
| :----- | :---------------- | :-------------------- | :----------------------- | :---- |
| HMAC-512 | Big-endian | 1 (default) | Sequential: BLOCK\[d\] = KV\[d\], KEY\[d\] = KV\[d\] | Block read supports PAD and HMAC auto-padding. |
| SHA-512 | Big-endian | 1 (default) | Sequential: BLOCK\[d\] = KV\[d\] | Block read supports PAD. |
| ECC (P-384) | Big-endian | 1 (default) | Sequential: PRIVKEY\[d\] = KV\[d\], SEED\[d\] = KV\[d\] | -- |
| AES | Little-endian | 0 | Byte swap per DWORD: key\_reg\[d\]\[b\] = KV\_data\[3−b\] | CTRL0.ENDIAN\_SWAP optionally swaps bytes in FW DATA\_IN/DATA\_OUT registers. |
| ML-KEM | Little-endian | 0 | DWORD-reversed: SEED\_D\[d\] = KV\[N−1−d\], SEED\_Z\[i\] = KV\[2N−1−i\] | Shared key undergoes DWORD reversal in the ABR controller before the write client. |
| ML-DSA | Little-endian | N/A (no KV write) | DWORD-reversed: SEED\[d\] = KV\[N−1−d\] | -- |

**Write path:** HMAC, SHA-512, and ECC produce results with the most-significant DWORD at the highest internal index; the write client reversal (SWAP\_DWORDS=1) places the most-significant DWORD at KV\[0\]. AES stores its 128-bit (4 DWORD) output sequentially. The ML-KEM shared key is pre-reversed in the ABR controller (`mlkem_sharedkey_data[d] = shared_key[SHAREDKEY_NUM_DWORDS-1-d]`), producing the same KV layout as the big-endian engines despite using SWAP\_DWORDS=0.

**Read path:** Big-endian engines (HMAC, SHA-512, ECC) use sequential mapping; register\[d\] receives KV\[d\]. AES applies a per-DWORD byte swap to convert from big-endian to its little-endian internal format. ML-KEM and ML-DSA reverse the DWORD index (`SEED[d]` is written when `kv_read_offset == N-1-d`), producing a full byte reversal of the original data.

#### Firmware byte-ordering rules

When firmware passes data between engines via software registers (without using KV), it must perform the following transformations. In this table, "big-endian" means the lowest-addressed register (index 0) holds the most-significant DWORD; "little-endian" means index 0 holds the least-significant DWORD. AES is little-endian but additionally byte-swaps each DWORD on the KV read path, so firmware must apply `BSWAP32` per DWORD when writing AES key registers directly.

| Source → Destination | Transformation | Example |
| :--- | :--- | :--- |
| Big-endian → big-endian | Copy DWORDs directly | HMAC tag → ECC seed |
| Big-endian → little-endian | Reverse DWORD order: DEST\[i\] = SRC\[N−1−i\] | HMAC tag → ML-KEM seed |
| Big-endian → AES | Byte-swap each DWORD: AES\_KEY\[i\] = BSWAP32(src\[i\]) | HMAC tag → AES key |
| Little-endian → AES | Reverse DWORDs and byte-swap each: AES\_KEY\[i\] = BSWAP32(src\[N−1−i\]) | ML-KEM shared key → AES key |
| Little-endian → big-endian (non-AES) | Reverse DWORD order only: DEST\[i\] = src\[N−1−i\] | ML-KEM shared key → HMAC block |

### De-obfuscation engine

To protect software intellectual property from different attacks and, particularly, for thwarting an array of supply chain threats, code obfuscation is employed. Hence, the de-obfuscation engine is implemented to decrypt the code.

Advanced Encryption Standard (AES) is used as a de-obfuscation function to encrypt and decrypt data [4]. The hardware implementation is based on[ Secworks/aes](https://github.com/secworks/aes) [1]. The implementation supports the two variants: 128- and 256-bit keys with a block/chunk size of 128 bits.

The AES algorithm is described as follows:

* The key is fed to an AES core to compute and initialize the round key
* The message is broken into 128-bit chunks by the host
* For each chunk:
     * The message is fed to the AES core
     * The AES core and its working mode (enc/dec) are triggered by the host
     * The AES core status is changed to ready after encryption or decryption processing
* The result digest can be read before processing the next message chunks


### Key vault de-obfuscation block operation

A de-obfuscation engine (DOE) is used in conjunction with AES cryptography to de-obfuscate the UDS and field entropy and HEK seed.  

1. The obfuscation key is wired to DOE engine. The data to be decrypted (either obfuscated UDS, obfuscated field entropy, or obfuscated HEK seed) is fed into the DOE data.
2. An FSM manually drives the DOE engine and writes the decrypted data back to the key vault. 
3. FW programs the DOE with the requested function (UDS, field entropy, or HEK seed de-obfuscation), and the destination for the result. 
4. After de-obfuscation is complete, FW can clear out the UDS, field entropy, and HEK seed values from any flops until cptra\_pwrgood de-assertion.  

The following tables describe DOE register and control fields.

| DOE Register | Address    | Description                                                                                                                     |
| :----------- | :--------- | :------------------------------------------------------------------------------------------------------------------------------ |
| IV           | 0x10000000 | 128 bit IV for DOE flow. Stored in big-endian representation.                                                                   |
| CTRL         | 0x10000010 | Controls for DOE flows.                                                                                                         |
| STATUS       | 0x10000014 | Valid indicates the command is done and results are stored in key vault. Ready indicates the core is ready for another command. |

| DOE Ctrl Fields  | Reset        | Description                                                                                                                                  |
| :--------------- | :----------- | :------------------------------------------------------------------------------------------------------------------------------------------- |
| CMD\[1:0\]       | Cptra_rst_b  | 2’b00 Idle <br>2’b01 Run UDS flow  <br>2’b10 Run FE flow  <br>2’b11 Clear Obf Secrets                                                            |
| DEST\[6:2\]      | Cptra_rst_b  | Destination register for the result of the de-obfuscation flow. Field entropy writes into DEST and DEST+1  <br>Key entry only, can’t go to PCR . |
| CMD_EXT\[8:7\]   | Cptra_rst_b  | 2’b00 Idle (or running a standard, non-extended command) <br>2’b01 Run OCP LOCK HEK seed flow <br>2’b10 RESERVED <br>2’b11 RESERVED              |

### Key vault de-obfuscation flow 

1. ROM loads IV into DOE. ROM writes to the DOE control register the destination for the de-obfuscated result and sets the appropriate bit to run UDS, field entropy, and/or HEK seed flow. 
2. DOE state machine takes over and loads the Caliptra obfuscation key into the key register. 
3. Next, either the obfuscated UDS or field entropy are loaded into the block register 4 DWORDS at a time. 
4. Results are written to the KV entry specified in the DEST field of the DOE control register. 
5. State machine resets the appropriate RUN bit when the de-obfuscated key is written to KV. FW can poll this register to know when the flow is complete.
6. The clear obf secrets command flushes the obfuscation key, the obfuscated UDS, and the field entropy from the internal flops. This should be done by ROM after both de-obfuscation flows are complete.

## Key vault boot flow transition enforcement

**Disabled until reworked:** the monitor instance is commented out and its KV/control/fault connections are tied inactive in all builds. Monitor-specific tests, assertions, coverage, and TB enable hooks are disabled. ICCM region CSRs remain but cannot raise feature faults. The policy below is reference only.

The Key Vault Boot Flow Transition Enforcement feature provides hardware-enforced integrity monitoring and access control for DICE key derivation across boot phase transitions (ROM->FMC->RT). It detects ICCM code execution transitions, validates key vault state at each boundary, and atomically applies lock/clear enforcement to key slots.

### Overview

The feature consists of three cooperating blocks:

1. **Boot Flow Monitor** (in `caliptra_top`): Detects ROM->FMC and FMC->RT transitions by observing ICCM memory bank read enables against programmed address regions.
2. **KV Monitor** (in `kv`): Validates dest_valid permissions and crypto write counts on DICE key slots at each transition boundary.
3. **KV Enforcement** (in `kv`): Atomically applies lock_wr, lock_use, and slot clearing at each transition.

*Figure: KV Boot Flow Transition Enforcement high-level block diagram*

![](./images/kv_monitor.png)

### Boot flow monitor

The boot flow monitor detects firmware execution phase transitions by spying the ICCM memory interface. It compares bank-level read addresses against programmed FMC and RT region boundaries.

#### ICCM region registers

Four shadow-hardened registers define the FMC and RT code regions within ICCM address space:

| Register | Address | Description |
| :------- | :------ | :---------- |
| INTERNAL_ICCM_FMC_START_ADDR | 0x30030650 | Start address of FMC region (18-bit ICCM-relative) |
| INTERNAL_ICCM_FMC_END_ADDR | 0x30030654 | End address of FMC region (inclusive) |
| INTERNAL_ICCM_RT_START_ADDR | 0x30030658 | Start address of RT region (18-bit ICCM-relative) |
| INTERNAL_ICCM_RT_END_ADDR | 0x3003065C | End address of RT region (inclusive) |
| INTERNAL_ICCM_REGION_LOCK | 0x30030660 | W1S lock -- once set, address registers cannot be modified until reset |

These registers use the `caliptra_prim_subreg_shadow` primitive for glitch hardening:
- **2-phase write protocol**: Each register must be written twice with the same value to commit. A single write updates only the shadow copy; the second matching write commits to the primary register.
- **Phase-clear-on-read**: A read operation resets the write phase to 0, preventing stale partial writes from persisting.
- **Error lockout**: If the shadow and committed copies diverge (storage fault), all further writes are blocked until reset.
- **Error reporting**: Storage faults assert `CPTRA_HW_ERROR_FATAL.shadow_storage_err[5]`. Phase-1/phase-0 mismatches assert `CPTRA_HW_ERROR_NON_FATAL.shadow_update_err[3]`.

The effective lock for the boot flow monitor is `iccm_region_lock & iccm_all_shadows_committed` -- both the lock register must be set AND all four address registers must have completed their 2-phase writes.

#### Transition detection

The monitor uses MuBi4-encoded signals for glitch resistance:

| Signal | Encoding | Meaning |
| :----- | :------- | :------ |
| `boot_flow_fmc` | MuBi4True/False | CPU has begun executing from the FMC region |
| `boot_flow_rt` | MuBi4True/False | CPU has begun executing from the RT region |
| `boot_flow_error` | MuBi4True/False | Fatal error detected in boot flow |

Transitions are one-way: once `boot_flow_fmc` becomes True, it remains True until reset. The monitor fires on the first ICCM read within the FMC region (after effective lock is set), and similarly for RT.

#### Error conditions

`boot_flow_error` is asserted (fatal) when any of the following occur:
- ICCM fetch while region lock is not set or shadow registers are not committed
- RT region fetch while `boot_flow_fmc` is False (illegal ROM->RT jump -- the RT transition is gated on FMC, so this fires the error without producing a transient `boot_flow_rt` pulse)
- ICCM fetch outside both the FMC and RT programmed regions after region lock is set (out-of-range execution)
- Any boot flow MuBi4 signal enters an invalid (non-True, non-False) encoding state

#### Simulation support

In simulation, `boot_flow_monitor_en` defaults to 0 (disabled). The testbench overrides this signal with a `force` when testing the feature. In hardware, the monitor is enabled when `debug_locked` is asserted AND `scan_mode` is deasserted. The monitor is disabled when debug is unlocked (to allow JTAG ICCM access and fake-ROM flows) and during scan mode (to prevent false transitions from clock-override activity on the ICCM banks).

### KV monitor

At each boot phase transition, the KV monitor validates that the listed DICE and PCR quote key slots are correctly populated. Optional feature keys (Stable Owner Key, OCP Lock keys) are excluded from monitoring because they are conditionally derived and do not participate in the DICE trust chain. A mismatch triggers `kv_monitor_alert`, which escalates to `CPTRA_HW_ERROR_FATAL.kv_error[4]` and flushes all key entries.

#### ROM->FMC checks (on `enter_fmc`)

| Slot | Name | Expected dest_valid |
| :--- | :--- | :------------------ |
| 0 | SI_IDEV | AES_KEY |
| 1 | SI_LDEV | AES_KEY |
| 2 | KEY_LADDER | HMAC_KEY |
| 6 | FMC_CDI | HMAC_KEY \| MLDSA_SEED \| ECC_SEED |
| 7 | PCR_ECDSA | ECC_PKEY |
| 8 | PCR_MLDSA | MLDSA_SEED |
| 13 | FMC_ECDSA | ECC_PKEY |
| 14 | FMC_MLDSA | MLDSA_SEED |

Additionally, per-slot crypto write counters verify **exact** expected derivation counts:
- Slot 6 (FMC_CDI): == 4 writes (IDevID CDI + LDevID intermediate + LDevID CDI + FMC Alias CDI)
- Slot 7 (PCR_ECDSA): == 2 writes (IDevID ECC keygen + PCR quote ECC keygen)
- Slot 8 (PCR_MLDSA): == 2 writes (IDevID MLDSA keygen + PCR quote MLDSA keygen)

The existing counters remain on accumulators 6/7/8, not the relocated FMC aliases. Slots 13/14 are checked for their final permissions and protected by phase locks; slot 14 may also hold temporary HEK material earlier in ROM. This policy requires the ROM allocation with dedicated quote keys in 7/8 and FMC aliases in 13/14.

An exact match (rather than a minimum threshold) detects both truncated DICE chains (too few writes, indicating a skipped derivation step) and glitch-replayed operations (too many writes, which could overwrite the final safe key with an earlier intermediate value such as raw UDS).

Write counters are 3-bit saturating counters that reset only on hard reset (`cptra_pwrgood`) or `flush_keyvault`, persisting across warm and FW update resets. Since ROM does not re-derive DICE keys on warm or FW update reset, the counters retain their cold-boot values and pass the exact-match check on subsequent transitions.

#### FMC->RT checks (on `enter_rt`)

| Slot | Name | Expected dest_valid |
| :--- | :--- | :------------------ |
| 4 | RT_CDI | HMAC_KEY \| MLDSA_SEED \| ECC_SEED |
| 5 | RT_ECDSA | ECC_PKEY |
| 9 | RT_MLDSA | MLDSA_SEED |

### KV enforcement

Enforcement is applied continuously based on the current boot phase and atomically at transitions.

#### Lock enforcement (continuous)

| Condition | Slots affected | Action |
| :-------- | :------------- | :----- |
| `boot_flow_fmc` = True | 0, 1, 2, 6, 7, 8, 13, 14 | `lock_wr` asserted via hwset (HW-driven, cannot be cleared by SW) |
| `boot_flow_fmc` = True | 7, 8 | `lock_use` asserted via hwset (PCR quote-only keys) |
| `boot_flow_rt` = True | 4, 5, 9 | `lock_wr` asserted via hwset |
| `boot_flow_rt` = True | 6, 13, 14 | `lock_use` asserted via hwset (FMC keys cannot be used in RT) |

PCR quote keys in slots 7/8 remain accessible through the dedicated PCR signing ports, which are unchanged. Their `lock_use` bits block ordinary KV client access from FMC onward, while the FMC aliases in 13/14 remain usable by FMC until the RT transition.

The `lock_wr` and `lock_use` fields have `hwset` property in the register definition, allowing hardware to set them without firmware intervention. Once set, they can only be cleared by `core_only_rst_b` de-assertion.

#### Slot clearing (atomic, on cold-boot transition edges)

Unused-slot clearing runs only during cold boot, identified by both read-only `CPTRA_RESET_REASON.WARM_RESET` and `CPTRA_RESET_REASON.FW_UPD_RESET` being zero. Warm-reset and firmware-update transitions do not generate `boot_flow_key_clear` requests for any slot. Their key data, `dest_valid`, and `last_dword` are not modified by transition cleanup; firmware operations and independent clear/flush paths may still change them. Monitor checks, phase tracking, and lock enforcement remain active independently of this cold-boot gate.

**DICE and runtime slots** — cold-boot transition behavior:

| Slot | Purpose | ROM→FMC | FMC→RT |
| :--- | :------ | :------ | :----- |
| 0 | SI_IDEV | Preserved | Preserved |
| 1 | SI_LDEV | Preserved | Preserved |
| 2 | KEY_LADDER | Preserved | Preserved |
| 3 | TMP | Cleared | Cleared |
| 4 | RT_CDI | Cleared | Preserved |
| 5 | RT_ECDSA | Cleared | Preserved |
| 6 | FMC_CDI | Preserved | Preserved |
| 7 | PCR_ECDSA | Preserved | Preserved |
| 8 | PCR_MLDSA | Preserved | Preserved |
| 9 | RT_MLDSA | Cleared | Preserved |
| 10–11 | DPE scratch | Cleared | Cleared |
| 12 | Exported DPE CDI | Cleared | Cleared |
| 13 | FMC_ECDSA | Preserved | Preserved |
| 14 | FMC_MLDSA | Preserved | Preserved |

**Conditionally-preserved slots** — cold-boot behavior depends on active mode:

| Slot | Purpose | Default (no optional features) | `stable_owner_key_en` | `ocp_lock_mode_en` |
| :--- | :------ | :----------------------------- | :-------------------- | :----------------- |
| 15 | Stable Owner Key | Cleared | Preserved | Cleared (mutually exclusive) |
| 16 | MDK | Cleared | Cleared | Preserved |
| 17–21 | Unused OCP range | Cleared | Cleared | Cleared |
| 22 | HEK seed | Cleared | Cleared | Preserved |
| 23 | MEK | Cleared | Cleared | Cleared (DMA-accessible) |

Clearing destroys the key data and resets `dest_valid` and `last_dword` for the affected slots.

#### Conditional slot preservation

Two optional Caliptra features populate KV slots that must survive cold-boot transitions when the feature is active, but must be cleared when inactive. These slots are **not monitored** (no dest_valid checks, no write counters) — the monitor is exclusively for DICE keys. Only the enforcement block (slot clearing) handles them conditionally. Warm and firmware-update re-entry skip unused-slot clearing regardless of these feature enables.

**Stable Owner Key (Slot 15)**

The Stable Owner Root Key is conditionally derived by ROM when all three conditions are met:

- `SUBSYSTEM_MODE_en` = 1 (Caliptra operating in subsystem mode)
- `OCP_LOCK_MODE_en` = 0 (OCP Lock feature is not active)
- `SS_FW_FEATURE_CFG.STABLE_OWNER_KEY_EN` = 1 (SoC configuration, written prior to `CPTRA_FUSE_WR_DONE`, enabling the stable owner key feature)

The combined signal `stable_owner_key_en` is computed in `soc_ifc_top` and routed to the Key Vault. When active, slot 15 is excluded from `boot_flow_key_clear` at both cold-boot ROM-to-FMC and FMC-to-RT transitions. When inactive, slot 15 is cleared at those cold-boot transitions.

**OCP Lock Keys (Slots 16 and 22)**

OCP Lock mode is supported only when `CALIPTRA_MODE_SUBSYSTEM` is defined. In Passive mode, the incoming strap is ignored and `ocp_lock_mode_en` is forced to 0.

When OCP Lock mode is enabled (`ocp_lock_mode_en` = 1 from the `ss_ocp_lock_en` strap), DOE populates slot 16 (MDK) and slot 22 (HEK seed) before ROM runs. FMC and RT firmware require these keys for EPK, VEK, and MEK derivation in OCP Lock flows.

When `ocp_lock_mode_en` is active, slots 16 and 22 are excluded from clearing at both cold-boot transitions. When inactive, they are cleared at those cold-boot transitions.

**Slot 23 (MEK) is always cleared at cold-boot transitions** regardless of `ocp_lock_mode_en`. This prevents early-stage key material from surviving in a DMA-accessible slot. Warm and firmware-update transitions do not clear it through this mechanism; runtime firmware remains responsible for its OCP Lock key lifecycle.

Only the specific slots that ROM or FMC actually derive (16 and 22) are preserved during cold boot — not the entire OCP Lock range (16–23). Slots 17–21 and 23 are cleared on cold-boot transitions.

**Mutual exclusion**: Stable Owner Key and OCP Lock are mutually exclusive by construction — `stable_owner_key_en` includes `~OCP_LOCK_MODE_en` in its definition. When OCP Lock is enabled, slot 15 is cleared at cold-boot transitions even if `SS_FW_FEATURE_CFG.STABLE_OWNER_KEY_EN` = 1.

#### Error escalation

Any of the following trigger all key entries to be flushed:
- `boot_flow_error` = MuBi4True
- `kv_monitor_alert` (dest_valid mismatch or write count violation)
- `kv_multi_write_err` (existing: multiple crypto engines writing simultaneously)

The error is reported as `CPTRA_HW_ERROR_FATAL.kv_error[4]`, which is unmasked and always triggers an interrupt.

### DOE lockdown

Once the boot flow monitor detects that execution has transitioned to FMC or RT (i.e., `boot_flow_fmc` or `boot_flow_rt` is True), the DOE command register is forcibly cleared via `doe_cmd_lock`. This prevents any new de-obfuscation commands from being issued after the DICE key derivation phase is complete, closing the window for an attacker to re-derive secrets using the obfuscation key.

### Error register summary

| Register | Bit | Field | Trigger |
| :------- | :-- | :---- | :------ |
| CPTRA_HW_ERROR_FATAL | 4 | kv_error | Boot flow error OR KV monitor alert |
| CPTRA_HW_ERROR_FATAL | 5 | shadow_storage_err | ICCM region shadow register storage fault |
| CPTRA_HW_ERROR_FATAL | 7 | rv_dcls_err | RISC-V dual-core lockstep (DCLS) mismatch; normal reporting enabled by `CPTRA_HW_CONFIG.DCLS_en` in both profiles |
| CPTRA_HW_ERROR_FATAL | 8 | dccm_wr_readback_err | DCCM write-readback mismatch detected (store corrupted); maskable via `internal_hw_error_fatal_mask` |
| CPTRA_HW_ERROR_NON_FATAL | 3 | shadow_update_err | ICCM region shadow register phase mismatch |

### DICE slot assignments

The following table documents the key vault slot assignments used by the DICE key derivation chain (defined in `kv_defines_pkg.sv`):

| Slot | Constant | Purpose |
| :--- | :------- | :------ |
| 0 | KV_SLOT_SI_IDEV | Silicon IDevID private key |
| 1 | KV_SLOT_SI_LDEV | Silicon LDevID private key |
| 2 | KV_SLOT_KEY_LADDER | Key ladder intermediate |
| 4 | KV_SLOT_RT_CDI | Runtime CDI |
| 5 | KV_SLOT_RT_ECDSA | Runtime ECDSA private key |
| 6 | KV_SLOT_FMC_CDI | FMC CDI (accumulates through DICE chain) |
| 7 | KV_SLOT_PCR_ECDSA | PCR quote ECDSA private key |
| 8 | KV_SLOT_PCR_MLDSA | PCR quote MLDSA seed |
| 9 | KV_SLOT_RT_MLDSA | Runtime MLDSA private key |
| 13 | KV_SLOT_FMC_ECDSA | FMC ECDSA private key |
| 14 | KV_SLOT_FMC_MLDSA | FMC MLDSA seed |

### Conditionally-preserved slot assignments

The following slots are populated by optional features and conditionally preserved by enforcement (but not monitored):

| Slot | Constant | Feature | Preserved when |
| :--- | :------- | :------ | :------------- |
| 15 | KV_SLOT_STABLE_OWNER | Stable Owner Root Key | `stable_owner_key_en` (subsystem mode, strap[3][0]=1, OCP Lock off) |
| 16 | OCP_LOCK_RT_OBF_KEY_KV_SLOT | MDK (runtime obfuscation key) | `ocp_lock_mode_en` |
| 22 | OCP_LOCK_HEK_SEED_KV_SLOT | HEK seed | `ocp_lock_mode_en` |
| 23 | OCP_LOCK_MEK_KV_SLOT | MEK (key release) | **Never** (always cleared — DMA-accessible, security risk) |

### ROM programming sequence

ROM must perform the following steps before jumping to FMC:

1. Complete all DICE key derivations (DOE decrypt, HMAC, ECC keygen, MLDSA keygen)
2. Program ICCM region registers with 2-phase writes:
   - Write `INTERNAL_ICCM_FMC_START_ADDR` twice with the same value
   - Write `INTERNAL_ICCM_FMC_END_ADDR` twice with the same value
   - Write `INTERNAL_ICCM_RT_START_ADDR` twice with the same value
   - Write `INTERNAL_ICCM_RT_END_ADDR` twice with the same value
3. Set `INTERNAL_ICCM_REGION_LOCK` (W1S) -- this arms the boot flow monitor
4. Jump to FMC entry point in ICCM

The first instruction fetch from the FMC region triggers the ROM->FMC transition, at which point the KV monitor validates slot state and enforcement atomically applies locks and clears.


## Data vault

Data vault is a set of generic scratch pad registers with specific lock functionality and clearable on cold and warm resets.

* 48B scratchpad registers that are lockable but cleared on cold reset (10 registers)
* 48B scratchpad registers that are lockable but cleared on warm reset (10 registers)
* 4B scratchpad registers that are lockable but cleared on cold reset (8 registers)
* 4B scratchpad registers that are lockable but cleared on warm reset (10 registers)
* 4B scratchpad registers that are cleared on warm reset (8 registers)


## OCP LOCK Hardware Architecture

### Overview
The following hardware and ROM/FW enhancements support the OCP L.O.C.K. (a.k.a. **OCP LOCK**) flows defined for SSD applications. The specification is available here:  
[OCP LOCK Spec](https://chipsalliance.github.io/Caliptra/ocp-lock/specification/HEAD)

---

### Additional Registers, Straps, and Macros for OCP LOCK

- **`SS_OCP_LOCK_CTRL.LOCK_IN_PROGRESS`**  
  A status/control bit used to enforce the new key Vvult (KV) rules required by OCP LOCK. Write-1-to-set, meaning that, once-enabled, OCP LOCK functionality will persist until the register is cleared by a cold reset. See the dedicated section below for details on the behaviors this register enables.

- **`ss_ocp_lock_en`** (constant-value input strap) with a corresponding bit in **`CPTRA_HW_CONFIG`** register named **`OCP_LOCK_MODE_en`**:
  - Enables Caliptra ROM to perform OCP LOCK operations (e.g., using DOE for HEK seed de-obfuscation, Key Release via AXI DMA).
  - Allows the ROM to set `SS_OCP_LOCK_CTRL.LOCK_IN_PROGRESS`.
  - `ss_ocp_lock_en` is a strap pin and **must be driven with a constant value by the integrator**.
  - `CPTRA_HW_CONFIG` register samples this strap and store its value in `OCP_LOCK_MODE_en` bit
  - This bit is only reflected in CPTRA_HW_CONFIG if CALIPTRA_MODE_SUBSYSTEM is defined

- **HEK seed fuse register**  
  Holds the **obfuscated HEK seed**. ROM is responsible for performing the operation to de-obfuscate the HEK seed.

- **Key release address and size straps**  
  Writable until `FUSE_WR_DONE`, then locked (same as fuses and other subsystem-mode straps).
  - **Address strap** (`strap_ss_key_release_base_addr`): full destination address for key release; in OCP LOCK this is the destination for the MEK to be written. Firmware can derive the SFR base from this value as needed.
  - **Size strap** (`strap_ss_key_release_key_size`): byte-count (dword-aligned count is required by HW) of the key to program to the destination address via the key release operation. Strap input values are forced to a dword value by hardware. If control firmware updates this value (prior to FUSE_WR_DONE being set), it must use a dword-aligned value.

Refer to the [Caliptra Integration Spec](./CaliptraIntegrationSpecification.md) for more details about macros and strap pins.

---

### `SS_OCP_LOCK_CTRL.LOCK_IN_PROGRESS` Register Bit

**When/How it is set**
- Set by **Caliptra ROM** after performing OCP LOCK-related derivations (HEK, MDK, etc.).
- Can be set **iff** (`ss_ocp_lock_en` is set to 1 **AND** `CALIPTRA_MODE_SUBSYSTEM` is defined).
 - Once set, a value of 1 persists until the register is cleared by cold reset.
 
**Enforcements/Effects**
- Reserves **key vault slots 0–15** for *standard* use-cases.
- Reserves **key vault slots 16–23** for *OCP LOCK* use-cases.
  - Key Vault slot 16 (KV16) is reserved for holding the MDK
  - Key Vault slot 23 (KV23) is reserved for holding the MEK
- Blocks interactions between *standard* slots and *LOCK* slots. This means that any crypto operation that uses a Key Vault input value (e.g. for Key, Block, Seed inputs) may not write the output to a Key Vault from a different region. E.g., When `SS_OCP_LOCK_CTRL.LOCK_IN_PROGRESS` is set, HMAC may not perform an operation that uses Key Vault slot 8 as BLOCK input and writes the output TAG to Key Vault slot 17.
- Enables **Key Release via AXI DMA**.
- Enables **AES engine to write output to Key Vault, which must use KV23**.

> **Note:** If `SS_OCP_LOCK_CTRL.LOCK_IN_PROGRESS` is `1`, it also implies `ss_ocp_lock_en` and `CALIPTRA_MODE_SUBSYSTEM` are also `1`.

---

### AES Write Path

- **MEK** is the final OCP LOCK key. It is **decrypted and stored in KV23**. After decryption, MEK may be transferred to its destination (as specified by the input strap) **via AXI DMA**.
- OCP LOCK requires both the **AES write path** and a **DMA path** to the MEK destination.
- **Hardware enforcement:** MEK is written to **KV23**. Hardware recognizes the MEK generation request if there is an **AES-ECB decrypt** operation with **KV16 (MDK)** as the AES-ECB key and routes the result accordingly. In this case, output of the decrypted plaintext via the AES dataout register API is blocked. Any Key Vault write operation requested for the AES output that does not meet these requirements results in a Key Vault write failure status.

---

### Key Vault Access Rules & Filtering (when `LOCK_IN_PROGRESS` is set)

- **KV23 (MEK destination)**: **write-restricted to AES only**.
- **KV22 (HEK)**: **locked for writes until warm reset** (ROM requirement).
- **KV16 (MDK)**: **locked for writes until warm reset** (ROM requirement).
- If OCP LOCK mode is enabled:
  - **KV23 must not be used** as input to other crypto operations—**only** as a **Key Release** source.
  - **AES-ECB decrypt** with **key = KV16** **must** have **dest = KV23**; otherwise the destination is **FW**.  
    *Rationale:* Prevents malicious FW from writing known values into other KV slots via AES.
- **Additional KV behaviors**
  - On write, hardware validates that the **destination** is legal for the **source/read**. If not valid, the Key Vault write operation returns a failing status.
  - **No parallel crypto operations** permitted for cryptographic blocks with access to Key Vault. KV does not track this; Caliptra enforces this rule by evaluating each block's busy status indicator and signaling violations through the [CPTRA_HW_ERROR_FATAL](https://chipsalliance.github.io/caliptra-rtl/main/internal-regs/?p=clp.soc_ifc_reg.CPTRA_HW_ERROR_FATAL) register and corresponding interrupt at Caliptra top level design.

---

### HEK Seed De‑obfuscation

- Executed by **Caliptra ROM**. The DOE supports a HEK deobfuscation command that may be executed only once during a boot cycle. If Caliptra ROM does not run this flow to produce the HEK seed, it should run the flow with a dummy Key Vault slot to lock against future erroneous uses.
- **Hardware-supported HEK seed Deobfuscation Path:** Ratchet Fuse Register (**obfuscated HEK seed**) → **DOE** (with `OBF_KEY`) → **KV slot 22** (de-obfuscated seed).
- Caliptra ROM shall lock **KV22** for writes immediately it has derived the **HEK** into that slot.

---

### Key Release

Caliptra's AXI DMA supports a hardware path to write **KV23 (MEK)** to the SoC via the AXI manager interface. The following rules constrain this operation:
- Allowed **only** when `SS_OCP_LOCK_CTRL.LOCK_IN_PROGRESS` (sticky **W1SET**) is set by Caliptra ROM.
- Destination and size must match the values from the straps:
  - `strap_ss_key_release_base_addr`
  - `strap_ss_key_release_key_size`

---

### Additional Security Hardening Specific to OCP LOCK Enhancements

**Scan/Debug Protections**
- Flush **DMA FIFOs** to prevent leakage of secrets via scan chain.
- Flush **AES ↔ KV** interface.

**AES/KV/DMA Robustness**
- **AES → KV write path:** The key can't be written to key vault unless key_size bytes are decrypted by AES.
- Validate **DMA `key_size`**; **error** if `key_size > 512b`.
- Avoid hangs when **`key_size` != KV read DWORD count**:
  - On KV reads, if `key_size` is **smaller** than the KV entry, **drop extra data** (do not push to FIFO).
- **DMA KV read error**: Raised on the **first transfer cycle** from KV to DMA; DMA transitions immediately to **`DMA_ERROR`** without issuing an AXI transfer.
- **KV write enable sourced from AES** (during OCP LOCK) so it **cannot** be modified mid-transfer.
- **Enable AES ↔ KV write path** only if `SS_OCP_LOCK_CTRL.LOCK_IN_PROGRESS` is set.



## Fatal hardware errors

The `CPTRA_HW_ERROR_FATAL` register aggregates all fatal hardware error conditions. Assertion of any bit drives the SoC `cptra_error_fatal` interrupt pin (unless the bit is masked by `internal_hw_error_fatal_mask`). Once the interrupt is asserted, clearing the register bit does **not** deassert the interrupt — only a Caliptra reset clears a fatal error interrupt. All fields are sticky (RW1C by Caliptra and SoC).

| Bit | Field | Maskable | Trigger |
| :-- | :---- | :------- | :------ |
| 0 | iccm_ecc_unc | Yes (`mask_iccm_ecc_unc`) | Uncorrectable double-bit ECC error in ICCM |
| 1 | dccm_ecc_unc | Yes (`mask_dccm_ecc_unc`) | Uncorrectable double-bit ECC error in DCCM |
| 2 | nmi_pin | Yes (`mask_nmi_pin`) | NMI asserted by WDT Timer2 timeout |
| 3 | crypto_err | No | Multiple concurrent cryptographic operations using the Key Vault |
| 4 | kv_error | No | Inactive: boot-flow monitoring is hard-disabled |
| 5 | shadow_storage_err | No | Inactive: ICCM boot-flow region fault reporting is disabled |
| 6 | fsm_error | No | Sparse-encoded security FSM entered an invalid/illegal state (fault-injection/glitch detection) |
| 7 | rv_dcls_err | No | RISC-V dual-core lockstep (DCLS) mismatch; normal reporting enabled by `CPTRA_HW_CONFIG.DCLS_en` in both profiles |
| 8 | dccm_wr_readback_err | Yes (`mask_dccm_wr_readback_err`) | DCCM write-readback mismatch — data read back after a store did not match what was written |
| 31:9 | rsvd | — | Reserved |

**Masking behavior:** Only `iccm_ecc_unc`, `dccm_ecc_unc`, and `nmi_pin` are maskable via the writable fields of `internal_hw_error_fatal_mask`. The remaining fields (`crypto_err`, `kv_error`, `shadow_storage_err`, `fsm_error`) are unmaskable; their corresponding mask bits are read-only zero. Firmware cannot suppress an already-triggered fatal interrupt by setting a mask bit.

**`fsm_error` — sparse-FSM glitch detection:** Security-critical FSMs (for example, the mailbox FSM) are sparse-encoded with Hamming-distance-separated state values. If a fault-injection/glitch drives an FSM into an unused encoding, the sparse-FSM guard forces the machine to its error state and asserts `fsm_error`. This is an unmaskable, reset-only fatal error.

The recoverable counterpart, `CPTRA_HW_ERROR_NON_FATAL`, aggregates non-fatal conditions including mailbox protocol violations and mailbox uncorrectable ECC; firmware may deassert `cptra_error_non_fatal` by clearing or masking all set non-fatal bits. The ICCM region `shadow_update_err` source is inactive while boot-flow monitoring is disabled.

## Cryptographic blocks fatal and non-fatal errors

The following table describes cryptographic errors.

| Errors       | Error type         | Description                                                                                                                                               |
| :----------- | :----------------- | :-------------------------------------------------------------------------------------------------------------------------------------------------------- |
| ECC_R_ZERO   | HW_ERROR_NON_FATAL | Indicates a non-fatal error in ECC signing if the computed signature R is equal to 0. FW should change the message or privkey to perform a valid signing. |
| CRYPTO_ERROR | HW_ERROR_FATAL     | Indicates a fatal error due to multiple cryptographic operations occurring simultaneously. FW must only operate one cryptographic engine at a time.       |

# Terminology

The following terminology is used in this document.

| Abbreviation | Description                                    |
| :----------- | :--------------------------------------------- |
| AES          | Advanced Encryption Standard                   |
| BMC          | Baseboard Management Controller                |
| CA           | Certificate Authority                          |
| CDI          | Composite Device Identifier                    |
| CPU          | Central Processing Unit                        |
| CRL          | Certificate Revocation List                    |
| CSR          | Certificate Signing Request                    |
| CSP          | Critical Security Parameter                    |
| DICE         | Device Identifier Composition Engine           |
| DME          | Device Manufacturer Endorsement                |
| DPA          | Differential Power Analysis                    |
| DRBG         | Deterministic Random Bit Generator             |
| DWORD        | 32-bit (4-byte) data element                   |
| ECDSA        | Elliptic Curve Digital Signature Algorithm     |
| ECDH         | Elliptic Curve Deffie-Hellman Key Exchange     |
| FMC          | FW First Mutable Code                          |
| FSM          | Finite State Machine                           |
| GPU          | Graphics Processing Unit                       |
| HMAC         | Hash-based message authentication code         |
| IDevId       | Initial Device Identifier                      |
| iRoT         | Internal RoT                                   |
| IV           | Initial Vector                                 |
| KAT          | Known Answer Test                              |
| KDF          | Key Derivation Function                        |
| LDevId       | Locally Significant Device Identifier          |
| MCTP         | Management Component Transport Protocol        |
| NIC          | Network Interface Card                         |
| NIST         | National Institute of Standards and technology |
| OCP          | Open Compute Project                           |
| OTP          | One-time programmable                          |
| PCR          | Platform Configuration Register                |
| PKI          | Public Key infrastructure                      |
| PUF          | Physically unclonable function                 |
| RNG          | Random Number Generator                        |
| RoT          | Root of Trust                                  |
| RTI          | RoT for Identity                               |
| RTM          | RoT for Measurement                            |
| RTR          | RoT for Reporting                              |
| SCA          | Side-Channel Analysis                          |
| SHA          | Secure Hash Algorithm                          |
| SoC          | System on Chip                                 |
| SPA          | Simple Power Analysis                          |
| SPDM         | Security Protocol and Data Model               |
| SSD          | Solid State Drive                              |
| TCB          | Trusted Computing Base                         |
| TCI          | TCB Component Identifier                       |
| TCG          | Trusted Computing Group                        |
| TEE          | Trusted Execution Environment                  |
| TRNG         | True Random Number Generator                   |
| UECC         | Uncorrectable Error Correction Code            |

# References

1. J. Strömbergson, "Secworks," \[Online\]. Available at https://github.com/secworks.
2. NIST, Federal Information Processing Standards Publication (FIPS PUB) 180-4 Secure Hash Standard (SHS).
3. OpenSSL \[Online\]. Available at https://www.openssl.org/docs/man3.0/man3/SHA512.html.
4. N. W. Group, RFC 3394, Advanced Encryption Standard (AES) Key Wrap Algorithm, 2002.
5. NIST, Federal Information Processing Standards Publication (FIPS) 198-1, The Keyed-Hash Message Authentication Code, 2008.
6. N. W. Group, RFC 4868, Using HMAC-SHA256, HMAC-SHA384, and HMAC-SHA512 with IPsec, 2007.
7. RFC 6979, Deterministic Usage of the Digital Signature Algorithm (DSA) and Elliptic Curve Digital Signature Algorithm (ECDSA), 2013.
8. TCG, Hardware Requirements for a Device Identifier Composition Engine, 2018.
9. Coron, J.-S.: Resistance against differential power analysis for elliptic curve cryptosystems. In: Ko¸c, C¸ .K., Paar, C. (eds.) CHES 1999. LNCS, vol. 1717, pp. 292–302.
10. Schindler, W., Wiemers, A.: Efficient side-channel attacks on scalar blinding on elliptic curves with special structure. In: NISTWorkshop on ECC Standards (2015).
11. National Institute of Standards and Technology, "Digital Signature Standard (DSS)", Federal Information Processing Standards Publication (FIPS PUB) 186-4, July 2013.
12. NIST SP 800-90A, Rev 1: "Recommendation for Random Number Generation Using Deterministic Random Bit Generators", 2012.
13. CHIPS Alliance, “RISC-V VeeR EL2 Programmer’s Reference Manual” \[Online\] Available at https://github.com/chipsalliance/Cores-VeeR-EL2/blob/main/docs/RISC-V_VeeR_EL2_PRM.pdf.
14. “The RISC-V Instruction Set Manual, Volume I: User-Level ISA, Document Version 20191213”, Editors Andrew Waterman and Krste Asanovi ́c, RISC-V Foundation, December 2019. Available at https://riscv.org/technical/specifications/.
15. “The RISC-V Instruction Set Manual, Volume II: Privileged Architecture, Document Version 20211203”, Editors Andrew Waterman, Krste Asanovi ́c, and John Hauser, RISC-V International, December 2021. Available at https://riscv.org/technical/specifications/.
16. NIST SP 800-56A, Rev 3: "Recommendation for Pair-Wise Key-Establishment Schemes Using Discrete Logarithm Cryptography", 2018.
17. NIST FIPS 202: "SHA-3 Standard: Permutation-Based Hash and Extendable-Output Functions", 2015. Available at: [https://csrc.nist.gov/pubs/fips/202/final](https://doi.org/10.6028/NIST.FIPS.202).

<sup>[1]</sup> _Caliptra.**  **Spanish for “root cap” and describes the deepest part of the root_
