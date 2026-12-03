# Leave room for the fixed ROM probes; this standalone assembly uses no C libraries.
TEST_LIBS += -Wl,--gc-sections
