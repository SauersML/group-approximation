---
rg: 2
id: thompson-f-not-amenable-via-openai
kind: route
title: "OpenAI: a Lipschitz map of the Hilbert ball that moves every point by a fixed amount shows that F is not amenable"
target: thompson-f-is-not-amenable
requires: []
---

**By citation**, with a complete proof written out. Checked 2026-12-15.

- OpenAI, *Thompson's group F is nonamenable*, 23 September 2026, Theorem 1.1: "Thompson's group `F` is not amenable."
  https://github.com/openai/math/blob/main/preprints/Thompsons-group-F-is-nonamenable-September-23-2026/paper.pdf
  Preprint, not refereed.
- **Formalised in Lean** by the same source: `OAI.ThompsonNonamenability.thompson_F_nonamenable_composition` in
  `lean/OAI/GroupTheory/Thompson/Main.lean` of the same repository (read at commit `d8a83e95f2784780115951f4e26343f0de305676`).
  The statement says that the increasing homeomorphisms of `[0,1]` with finitely many affine pieces, dyadic breakpoints and
  slopes powers of 2 carry no left-invariant mean on bounded real functions. The checking configuration there permits only the
  axioms `propext`, `Quot.sound` and `Classical.choice`. It was read here, not rebuilt.
- S. Kim and Y. Lodha, *A note on the proof of nonamenability of F*, arXiv:2610.18360, https://arxiv.org/abs/2610.18360, a
  human exposition of OpenAI's proof. Its Theorem 0.1 is the same statement. The write-up below follows it. Preprint, not refereed. OpenAI's own proof
  colours dyadic partitions, averages over a large number `D` of intervals and uses Følner sets. The version with finite sets, two
  intervals and `L < sqrt 2` is Kim and Lodha's streamlining.

## Proof

**A map of the ball.** Let `B` be the closed unit ball of a real Hilbert space of infinite dimension. There are a map
`f : B -> B` and numbers `delta > 0`, `L < sqrt 2` with `|f(x) - f(y)| <= L |x - y|` and `|f(x) - x| >= delta` for all `x, y`.
By Benyamini and Sternfeld (Proc. AMS 88 (1983)) there is a Lipschitz retraction `r` of `B` onto its unit sphere.
(OpenAI's Proposition A.1 also gives one, for the ball of `L^2([0,1]; R^2)`: its map is `h = -G/|G|` with `G(x) = x` for `|x| >= 1/2`, so
`-h` is such a retraction.) Put
`f_0(x) = -r(2x)` for `|x| <= 1/2` and `f_0(x) = -x/|x|` for `|x| >= 1/2`. The two formulas agree when `|x| = 1/2`, so `f_0` is
Lipschitz, with some constant `K`. It moves every point by at least `1/2`. Now `f = (1-t) id + t f_0` maps `B` to `B`, has Lipschitz
constant at most `1 - t + tK`, and moves every point by at least `t/2`. Take `t > 0` small.

**A mean on finite sets.** Let `D` be the set of dyadic rationals in `[0,1]`, and `Omega` the set of finite subsets of `D`. Suppose
that `F` is amenable, with left-invariant mean `m`. Choose finite sets `S_1`, `S_2`, ..., each contained in the next, with union `D`, and let `nu` be the mean on
`Omega` that takes a bounded function to the limit of its values at `S_n` along a fixed non-principal ultrafilter on the
positive integers. Put
`E(phi) = m_g( nu( P -> phi(gP) ) )`. Then `E` is an `F`-invariant mean on `Omega`. For every finite `M` in `D`, the set of `P`
containing `M` has measure 1, because `gP` contains `M` exactly when `P` contains `g^-1 M`, which holds for `nu`-almost all `P`.

**Notation.** Fix two closed dyadic intervals `I_0`, `I_1` of the form `[k/2^n, (k+1)/2^n]` inside `(0,1)`, with `max I_0 < min I_1`. Let `s_i : [0,1] -> I_i` be the increasing affine bijection, `s_ij = s_i s_j` and `I_ij = s_ij([0,1])`. For a word `u` in
`{0, 1, 00, 01, 10, 11}` put `P_u = s_u^-1(P cap I_u)`. Then `P_ij = (P_i)_j`. Write `u < v` when `I_u` lies strictly to the left
of `I_v`; this happens when neither word is a prefix of the other and `u` comes first.

For each pair `u < v` there is `g` in `F` with `g s_u = s_0` and `g s_v = s_1`: `F` contains an element that maps one ordered pair of
disjoint dyadic intervals inside `(0,1)`, with a gap between them, affinely onto another. Indeed the two intervals leave three gaps of positive
length with dyadic endpoints. Cut each gap into intervals `[k/2^n, (k+1)/2^n]`, bisect until corresponding gaps have equally many
pieces, and map piece to piece affinely; all slopes are powers of 2 (OpenAI, Lemma 2.2). For this `g` we get `(gP)_0 = P_u` and `(gP)_1 = P_v`.

**The colouring.** Define `c : Omega -> B` by recursion on the size of `P`:

```text
c(P) = f( (c(P_0) + c(P_1)) / 2 )   if P meets both I_0 and I_1,
c(P) = 0                            otherwise.
```

In the first case `P_0` and `P_1` are both smaller than `P`, so this makes sense. Put `Y_u(P) = c(P_u)` and `Z_i = (Y_i0 + Y_i1)/2`. For
almost all `P` all four sets `P_ij` are nonempty, and then `Y_i = f(Z_i)`.

**The contradiction.** Let `q = E |Y_0 - Y_1|^2`. By invariance under the elements `g` above, `E |Y_u - Y_v|^2 = q` for all `u < v`.
The parallelogram law, used twice, gives

```text
|Z_0 - Z_1|^2 = 1/4 ( sum over i,j of |Y_0i - Y_1j|^2  -  |Y_00 - Y_01|^2  -  |Y_10 - Y_11|^2 ),
```

so `E |Z_0 - Z_1|^2 = (4q - 2q)/4 = q/2`. The Lipschitz bound gives `q = E |f(Z_0) - f(Z_1)|^2 <= L^2 q / 2`, and `L^2 < 2`, so
`q = 0`. The parallelogram law also gives `|Y_1 - Z_0|^2 <= (|Y_1 - Y_00|^2 + |Y_1 - Y_01|^2)/2`, whose mean is `q = 0`. Hence
`E |Y_1 - Z_1|^2 <= 2 E |Y_1 - Z_0|^2 + 2 E |Z_0 - Z_1|^2 = 0`. But `|Y_1 - Z_1| = |f(Z_1) - Z_1| >= delta` almost everywhere, a
contradiction. So `F` is not amenable.

## Remarks

- The proof shows more: `F` has no invariant mean on `Omega` for which the sets containing any given finite set have measure 1, so the
  action of `F` on the dyadic rationals is not extensively amenable.
- Kim and Lodha state a generalisation, Theorem 2.7: the argument needs only a set `X` with two injections `s_0`, `s_1` with disjoint
  nonempty images, and the few permutations of `X` used above. The group generated by those permutations is not amenable.
- **How far this was read.** The agent that landed this entry read Section 2 of the OpenAI paper, which has the main argument, and the
  whole of Kim--Lodha. The OpenAI appendix that builds its own map `f` was read but not checked line by line; the proof above uses
  Benyamini and Sternfeld instead, whose paper was not opened. The
  retraction is the only deep input.
