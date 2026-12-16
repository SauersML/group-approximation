---
rg: 2
id: decaying-l2-cocycles-give-free-absorption
kind: claim
title: If a torsion-free Atiyah group has positive first L2-Betti number and densely many exponentially decaying l2-cocycles, then L(G) = L(G * Z)
distinct_from:
  free-group-factors-are-all-isomorphic: that is the case of free groups; this covers one-ended groups, where no non-inner finitely supported cocycle exists.
---

`G` is a finitely generated torsion-free group with word length `|.|`. A real
1-cocycle `c : G -> l^2(G)` (left regular representation) is called *decaying* if
for some `eps > 0` and every generator `s`

```text
sum_x |c(s)(x)|^2 e^{2 eps |x|} < infinity.
```

**Theorem.** Assume

1. `G` satisfies the strong Atiyah conjecture over `Q`, and `beta_1^(2)(G) > 0`;
2. decaying cocycles together with the inner ones `g -> lambda(g) xi - xi`,
   `xi` real in `l^2(G)`, are dense in the space `Z^1` of all real cocycles
   `G -> l^2(G)` (norm: `l^2` norms of the values on the generators).

Then for every `1 <= n <= infinity`, every finite `E` in `G` and `eta > 0` there is a
trace-preserving isomorphism `Phi` from `L(G)` onto `L(G * F_n) = L(G) * L(F_n)` with
`||Phi(u_g) - u_g||_2 < eta` for `g` in `E`.

**What it rests on.** The theorem that all free group factors are isomorphic is
not used, also not for `n = infinity`. For `G = F_k`, `k >= 2`, the statement contains that
theorem for integer and infinite rank; the strategy (a small cocycle, one long word, a limit) is taken from its two
proofs, see `free-group-factors-are-all-isomorphic`.

**Condition 2 follows from a spectral gap.** It holds if `G` is finitely presented
and `H^2(G; l^2(G))` is Hausdorff. Equivalently: the Fox matrix `J` of a finite
presentation, acting from `l^2(G)^n` to `l^2(G)^m`, has closed range.

**What is new.** Finitely generated groups with infinitely many ends have a finitely supported
cocycle that is not inner. A one-ended finitely generated group has only inner finitely supported ones
(`H^1(G, RG) = 0`), so there the infinitely supported cocycles of
`weighted-l2-cocycles-integrate-to-automorphisms` are needed.

**Where it is used.** `kleinian-factor-absorbs-iff-limit-set-not-sphere`.
