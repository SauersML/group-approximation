---
rg: 2
id: linear-sofic-nonsofic-via-group-rings
kind: route
title: Apply the group ring criterion to the sofic amalgam
target: linear-sofic-nonsofic-in-every-characteristic
requires:
  - sofic-group-with-a-perfect-compression-pair
  - elementary-groups-over-sofic-group-rings-nonsofic
  - linear-sofic-implies-weakly-sofic-over-every-field
---

Take `(N, C)` from `sofic-group-with-a-perfect-compression-pair`, with `N` sofic. `N` is infinite: in a finite group conditions 1 and 3 exclude each other, because a
compressor then normalizes `C`. Apply `elementary-groups-over-sofic-group-rings-nonsofic` to it, for each `m` and `k_0`. This gives all properties except weak soficity,
which is `linear-sofic-implies-weakly-sofic-over-every-field`. Groups with property (T) are finitely generated.
