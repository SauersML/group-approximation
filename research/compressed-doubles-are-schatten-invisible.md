---
rg: 2
id: compressed-doubles-are-schatten-invisible
kind: claim
title: If a Kazhdan subgroup of the edge group is compressed into itself and its expansion generates the base, the double's fold kernel is invisible in every finite Schatten norm
distinct_from:
  kt-doubles-are-mf-but-not-hyperlinear: that concerns the normalized Hilbert--Schmidt norm and rests on an analytic theorem about tracial ultraproducts; this concerns unnormalized Schatten norms with finite exponent and is self-contained.
  deligne-symplectic-covers-are-not-schatten-approximated: that treats exponents at most two through Frobenius stability of a lattice; this treats every finite exponent and uses no stability.
  symmetric-double-weak-mf: that is the positive operator-norm statement for the same kind of double; this is the negative statement at every finite exponent.
---

Norms are unnormalized: `||A||_q = tr(|A|^q)^(1/q)` for `0 < q < infinity`, a quasi-norm if `q < 1`.
An `S_q`-asymptotic homomorphism of a group `D` is a sequence of maps `phi_n : D -> U(d_n)` with
`||phi_n(x)phi_n(y) - phi_n(xy)||_q -> 0` for all `x, y` in `D`. An element `x` is `S_q`-invisible if
`||phi_n(x) - 1||_q -> 0` for every such sequence. `D` is `S_q`-approximated if some `S_q`-asymptotic homomorphism has
`liminf ||phi_n(x) - 1||_q > 0` for every `x != 1`.

**Theorem.** Let `G` be a finitely generated group, `Lambda <= G` a subgroup, `Gamma <= Lambda` a subgroup with
Kazhdan's property (T), and `t` an element of `G` such that

```text
t Gamma t^(-1) <= Gamma      and      G = < Lambda, t^(-1) Gamma t >.
```

Let `D = G *_Lambda G`, write `g_1, g_2` for the two copies of `g` in `G`, and let `K` be the kernel of the fold map
`D -> G`.

1. For `1 < q < infinity` every element of `K` is `S_q`-invisible. In particular
   `||phi_n(g_1) - phi_n(g_2)||_q -> 0` for every `g` in `G`.
2. For `0 < q <= 1` and every `j >= 1` with `2^(1-j) <= q`, every element of the `j`-th derived group `K^(j)` is
   `S_q`-invisible.

`K` is free of rank `|G : Lambda| - 1`. So if `|G : Lambda| >= 3`, then `D` is not `S_q`-approximated for any
`0 < q < infinity`.

**Example.** `n >= 4`, `p` prime, `G = SL_n(Z[1/p])`, `Lambda = SL_n(Z)`, `Gamma = SL_(n-1)(Z) x| Z^(n-1)` (last column),
`t = diag(p,...,p,p^(-(n-1)))`.

**Where the exponent enters.** Property (T) gives a spectral gap on Hilbert--Schmidt space. Interpolation with the
trivial bounds on trace class and on operators carries it to every `1 < q < infinity`, and to neither endpoint. The
endpoint `q = infinity` really fails: the doubles of the example are MF (`sln-double-is-mf-in-no-finite-schatten-class`, a
remark that the proof of the theorem does not use).
