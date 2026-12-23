# Tcl do file for compile of hmac interface

# pragma uvmf custom additional begin
# pragma uvmf custom additional end



vlog -sv -timescale 1ps/1ps \
  +incdir+$env(CALIPTRA_ROOT)/src/hmac/rtl \
  +incdir+$env(UVMF_VIP_LIBRARY_HOME)/environment_packages/HMAC_env_pkg \
  $env(CALIPTRA_ROOT)/src/hmac/rtl/hmac_reg_uvm.sv \
  $env(UVMF_VIP_LIBRARY_HOME)/environment_packages/HMAC_env_pkg/registers/HMAC_reg_model_top_pkg.sv \
  $env(UVMF_VIP_LIBRARY_HOME)/environment_packages/HMAC_env_pkg/HMAC_env_pkg.sv


