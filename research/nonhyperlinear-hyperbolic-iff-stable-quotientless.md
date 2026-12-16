---
rg: 2
id: nonhyperlinear-hyperbolic-iff-stable-quotientless
kind: claim
title: "A non-hyperlinear hyperbolic group exists iff some non-residually-finite hyperbolic group is flexibly Hilbert--Schmidt stable, and then one is Kazhdan with no nontrivial finite quotient"
distinct_from:
  hyperbolic-soficity-reduces-to-sofically-trivial-quotients: "That is the permutation version, with a Cheeger constant, and its proof ends with the hyperlinear version of the reduction, which already gives (1) <=> (2) here; only the equivalence with Hilbert--Schmidt stability, (3) and (4), is added here."
  kazhdan-hyperbolic-hs-stability-kills-hyperlinearity: "That needs a flexibly stable hyperbolic Kazhdan group with positive second Betti number, possibly residually finite, and passes to a central extension; this is an equivalence, uses the non-residually-finite group itself, and needs no Betti number."
  hyperlinear-flexibly-hs-stable-group-is-residually-finite: "That is the general principle for one group; this adds the converse inside the hyperbolic class."
---

## Definitions

Let `Q` be a finitely generated group. An **asymptotic representation** is a sequence of maps `pi_n : Q -> U(d_n)` with
`||pi_n(gh) - pi_n(g) pi_n(h)||_2 -> 0` for all `g, h in Q`, where `||x||_2 = (tr(x*x)/d_n)^(1/2)` on `d_n x d_n` matrices.

- `Q` is **strictly HS-stable** if for every asymptotic representation there are representations `rho_n : Q -> U(d_n)` with
  `||pi_n(g) - rho_n(g)||_2 -> 0` for all `g`.
- `Q` is **flexibly HS-stable** if the same holds with representations `rho_n : Q -> U(D_n)`, `D_n >= d_n`, and with `P_n rho_n(g) P_n` in place of
  `rho_n(g)`. Here `P_n` projects onto the first `d_n` coordinates and the norm is still normalized by `d_n`.

Many papers also ask that `D_n/d_n -> 1` and call the notion above *very flexible*. The theorem holds for both versions.

## Statement

The following are equivalent.

1. Some word-hyperbolic group is not hyperlinear.
2. Some infinite word-hyperbolic group with property (T) has no nontrivial homomorphism to a hyperlinear group.
3. Some infinite word-hyperbolic group with property (T) and no nontrivial finite quotient is strictly HS-stable.
4. Some word-hyperbolic group that is not residually finite is flexibly HS-stable.

## Meaning

- **What the results of autumn 2026 leave.** Hyperbolic groups that are not residually finite now exist
  (`non-residually-finite-hyperbolic-group`: OpenAI, 23 September 2026, https://github.com/openai/math), and even nonsofic ones
  (`nonsofic-hyperbolic-group`: Sandhu--Thom, arXiv:2610.24836). That does not give (1), because a nonsofic group may be hyperlinear.
  There are also infinite hyperbolic Kazhdan groups with no nontrivial finite quotient: see
  `kazhdan-hyperbolic-group-with-no-sofic-quotient`, which excludes all sofic quotients. So in (3) and (4) the algebraic part
  is available, and the missing part is stability of one such group.
- **How much this helps.** For an infinite hyperbolic Kazhdan group with no nontrivial finite quotient, stability (strict or flexible) says the
  same as (2) for that group: every asymptotic representation tends to the trivial one. So (3) is a translation of (2), not an
  easier target. Of the two stability statements, only (4) asks for formally less.
- **Contrapositive.** If every hyperbolic group is hyperlinear, then no hyperbolic group that is not residually finite is flexibly
  HS-stable.

Nothing here decides whether such a stable group exists. Not Lean-verified.
