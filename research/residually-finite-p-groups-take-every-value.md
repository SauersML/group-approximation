---
rg: 2
id: residually-finite-p-groups-take-every-value
kind: claim
title: For every prime p and every d at least 2, every real number in [0, d-1) is the first L2-Betti number of an infinite residually finite p-group with d generators
distinct_from:
  residually-finite-torsion-groups-take-every-value: there the orders of the elements have many prime factors and the proof uses hyperbolic groups; here all orders are powers of one given prime, and no hyperbolic geometry is used.
  torsion-groups-have-every-first-l2-betti-number: there finite quotients and prime factors are not controlled.
---

Write `β(G)` for the first L2-Betti number of a group `G`. A `p`-group is a group in which the order of every element is a power of the prime `p`.

**Theorem.** Let `p` be a prime, `d ≥ 2`, and let `x` be a real number with `0 ≤ x < d - 1`. There is an infinite residually finite `p`-group `T` with `d` generators and `β(T) = x`.

**What it says.** The strong Atiyah conjecture predicts that `β` is an integer for finitely generated torsion-free groups, and for groups whose finite subgroups have bounded order it restricts the denominators. If the finite subgroups are `p`-groups of unbounded order, one could expect some trace of the prime `p` in the possible values. The set of values shows none: for every prime all real numbers in the range occur.

The theorem contains `residually-finite-torsion-groups-take-every-value`, and with it the values in `torsion-groups-have-every-first-l2-betti-number` (but not the statement there that the groups are limits of hyperbolic groups). The proof is new and uses no hyperbolic geometry. It does not give simple groups: a residually finite infinite group is never simple.

**The idea.** We go down from the free group to `T` by relations `w^n = 1`, `n` a power of `p`. In every step we keep a large finite `p`-quotient. Two things have to be shown.

*A step costs at most about `1/n`.* Follow Lück and Osin: after each step pass to the largest residually-`p` quotient `Γ` of the finitely presented group `G` that we have. By a theorem of Ershov and Lück, `β(Γ)` is the limit of the normalized Betti numbers of `G` along finite `p`-quotients. So it can be computed from the finitely many relations of `G`, with coefficients in `Γ`. If a finite `p`-quotient is kept that sees enough of `Γ`, the old relations count almost as before, and the new relation costs at most `1/n`.

*Enough steps lead down to 0.* As in the older proof, infinitely many relations `(u^i g)^q = 1` with the same `q` force every cocycle that vanishes at `u` to vanish at `g`. The danger is that these relations destroy the group, or make `u` finite. For this we find a *witness*: a quotient of `Γ` that has an abelian subgroup of finite index, in which all relations `(u^i g)^q = 1` hold at once, for every integer `i`, but `u` still has infinite order. It exists because `β(Γ) > 0` and `Γ` has no nontrivial finite normal subgroup: there are then infinitely many irreducible representations of finite `p`-quotients with nonzero first cohomology on which a given nontrivial element of finite order acts nontrivially.

**What was known.** Lück and Osin (arXiv:1011.4739, Theorem 4.1): for every prime `p` and every `ε > 0` there is an infinite residually finite `p`-group with `d` generators and `β ≥ d - 1 - ε`. The passage to residually finite quotients of finitely presented groups, and the protection of finite quotients, are from Osin (arXiv:0905.1322) and Lück and Osin. Ershov and Lück (arXiv:1206.0474, Theorem 1.7): if `G` is finitely presented and `Γ` is its image in the pro-`p` completion, then `β(Γ)` is the limit of `b_1(G_i)/[G : G_i]` along chains of `p`-quotients with intersection the kernel of `G -> Γ`. This is the main tool here. Pappas (arXiv:1207.4650) shows that every positive real number is the `p`-gradient of a finitely generated residually-`p` torsion group, by a minimality argument with Zelmanov's theorem. For residually-`p` groups the `p`-gradient is at least `β` (Ershov and Lück, Theorem 1.6); we know no theorem that makes them equal for these groups, so his result does not give ours. For the `p`-gradient one relation `w^(p^k) = 1` costs at most `1/p^k` without any error (Barnea and Schlage-Puchta; Pappas); for `β` we know this only near the old group, so we argue differently. New here, as far as we found, is the exact value of `β` for `p`-groups. Searched on 2026-12-16 by topic, two short searches for this statement and two for its neighbours. This is not a priority claim.

**A limit.** For `x > 0` the group `T` is never just infinite: a finitely generated residually-`p` just infinite group has `β = 0` (Jaikin-Zapirain and Kionke, arXiv:2412.14765, Theorem 1.1).

**Not decided here.** Whether the `p`-gradient of `T` can be prescribed at the same time, and whether it can be equal to `β(T)`.

Route: `residually-finite-p-groups-take-every-value-proof`.
