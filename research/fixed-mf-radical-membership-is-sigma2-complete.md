---
rg: 2
id: fixed-mf-radical-membership-is-sigma2-complete
kind: claim
title: One fixed finitely presented group has Sigma-zero-two-complete MF-radical membership
root: true
distinct_from:
  fixed-non-mf-radical-membership-undecidable: that gives first-level undecidability through an amenable free factor; this asks for FIN-hardness.
  mf-radical-membership-has-a-sigma2-upper-bound: that supplies the upper bound for every fixed presentation but no fixed-group hardness.
---

Construct one finitely presented group `U` and a computable word map `e |-> w_e`
such that

```text
e in FIN  iff  w_e in Res_MF(U).
```

By [[mf-radical-membership-has-a-sigma2-upper-bound]], this would make
`Res_MF(U)` a `Sigma^0_2`-complete set of words.  Equivalently, because

```text
w in Res_MF(U)  iff  w=1 in Q_MF(U),
```

the word problem of the fixed universal MF quotient `Q_MF(U)` would be
`Sigma^0_2`-complete.

## Attempts

**2026-12-16: open again.** Until today this claim counted as established. Its only route said itself that a step was missing: to compress the kernel of the FIN switch into one finite presentation while the visible quotient stays MF. None of the requirements of the route supplies that step. `mf-safe-finite-presentation-compiler` gives a different group for each `e`. In that group a fixed non-MF group survives if `W_e` is finite, and the group is MF if `W_e` is infinite. This does not give one group with computable words that are invisible exactly for finite `W_e`. The step is now the open claim `fin-hard-mf-kernel-in-one-finite-presentation`, and the route requires it.

The amenable-factor retraction gives undecidability only.  The active route is
to compress the FIN stable kernel while keeping the universal quotient MF.
