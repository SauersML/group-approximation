#!/bin/bash
# push.sh M1 M2 ... : upload modules then compile them in order on MSI
W=/MAC/tmp/e0e77c89-2a2c-477e-b91b-65bc2f656857/scratchpad/gq/work/bh-pal-kourovka59/lean
R=/CLUSTER/group/k1759
MSI=/MAC/home/msi-node/msi
$MSI "mkdir -p $R/src/GroupApproximation/Kourovka1759" >/dev/null
$MSI put $W/k59.sh $R/k59.sh >/dev/null
for m in "$@"; do $MSI put $W/GroupApproximation/Kourovka1759/$m.lean $R/src/GroupApproximation/Kourovka1759/$m.lean >/dev/null || { echo PUT_FAIL $m; exit 1; }; done
$MSI "bash $R/k59.sh $*"
