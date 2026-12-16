---
rg: 2
id: fg-rf-kernel-split-extensions-preserve-soficity-proof
kind: route
title: Quotient by characteristic finite-index subgroups of the kernel, then pass to a finite-index direct product
target: fg-rf-kernel-split-extensions-preserve-soficity
requires:
  - amenable-quotient-preserves-metric-approximability
---

Let `C` be the class of sofic groups or the class of hyperlinear groups. Three standard facts are used.

- (a) `C` is closed under subgroups and under arbitrary direct products. A finite subset of a product injects into a
  finite subproduct, so finite products suffice. For those, take products of the permutation models, or tensor products of
  the unitary models. Normalized traces multiply under tensor products, and all of them have absolute value at most 1, so
  one small factor makes the product small.
- (b) Finite groups are in `C`.
- (c) If `H` is normal in `G`, `H` is in `C` and `G/H` is finite, then `G` is in `C`. This is the case of a finite quotient
  in `amenable-quotient-preserves-metric-approximability`.

**Step 1: finite kernel.** Let `F` be a finite group, `Q` in `C`, and `Q -> Aut(F)` an action with kernel `Q_0`. Since
`Aut(F)` is finite, `Q_0` is normal of finite index in `Q`. In `F x| Q` the subgroup `F Q_0` is the direct product
`F x Q_0`, because `Q_0` acts trivially on `F`. It is the kernel of `F x| Q -> Q/Q_0`, so it is normal of finite index. It
is in `C` by (a) and (b). By (c), `F x| Q` is in `C`.

**Step 2: general kernel.** Let `N` be finitely generated and residually finite. For each `n >= 1` let `N_n` be the
intersection of all subgroups of `N` of index at most `n`. A finitely generated group has only finitely many subgroups of
index at most `n`, so `N_n` has finite index. It is characteristic in `N`. The intersection of all `N_n` is trivial because
`N` is residually finite. So `N_n` is invariant under `Q` and normal in `G = N x| Q`, and

```
G / N_n = (N/N_n) x| Q,
```

which is in `C` by Step 1. The intersection of the `N_n` is trivial, so `G` embeds in the direct product of the groups
`G/N_n`. By (a), `G` is in `C`. QED
