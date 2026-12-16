---
rg: 2
id: soficity-survives-every-free-acting-group
kind: claim
title: "Every semidirect product of a sofic group with a free acting group is sofic (false)"
refuted_by:
  - extensions-by-free-groups-need-not-be-hyperlinear
distinct_from:
  sofic-semidirect-product-closure-fails: "That is the failure for general acting groups; this is the hope that was left for free acting groups, and it is false too."
---

**False.** For every sofic group `N` and every action of a free group `F` on `N`, the semidirect product `N x| F` would be sofic.

This was the statement that would have made the Linton shell sofic without any knowledge of the action (`linton-shell-sofic-via-generic-semidirect-closure`). It is refuted by `extensions-by-free-groups-need-not-be-hyperlinear`: there `F` is free of rank 2 and `N` is locally residually finite.

True special cases: `F` of rank 1, since then `F` is amenable; `N` finitely generated and residually finite (`fg-rf-kernel-split-extensions-preserve-soficity`); actions that are sofic in the sense of Alekseev and Bradford, arXiv:2601.18742, Theorem 1.1.
