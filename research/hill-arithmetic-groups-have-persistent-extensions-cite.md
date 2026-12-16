---
rg: 2
id: hill-arithmetic-groups-have-persistent-extensions-cite
kind: route
title: Import Theorem 2 of Hill's paper on non-residually finite extensions of arithmetic groups
target: hill-arithmetic-groups-have-persistent-extensions
requires: []
---

Richard M. Hill, *Non-residually finite extensions of arithmetic groups*, Research in Number Theory 5:2 (2019), https://arxiv.org/abs/1807.11449.

**Hypotheses, start of Section 2.** `G/Q` is a simple algebraic group such that (1) `G` is (algebraically) simply connected; (2) `G` has positive real rank; (3) the congruence kernel of `G/Q` is finite. Absolute simplicity is not assumed.

**Theorem 2, quoted.** "Let G/Q be as described above and let Γ be an arithmetic subgroup of G(Q). For every positive integer n there is a subgroup Υ of finite index in Γ and a central extension 1 → Z/n → Υ~ → Υ → 1, such that Υ~ is not residually finite. More precisely, every subgroup of finite index in Υ~ contains the subgroup Z/n."

This is the arXiv text; the journal version writes `Delta` for `Upsilon`. It is the statement of the target. For `n = 1` the words "not residually finite" in the printed theorem are false, since the extension is `Upsilon` itself, which is arithmetic and so residually finite; only the "more precisely" sentence holds, trivially. So the target claims that `E` is not residually finite only for `n >= 2`.

**Why all of Z/n.** Hill's Theorem 3 gives classes of order exactly `n` in the direct limit of `H^2(Upsilon, Z/n)` over the arithmetic subgroups, and his written deduction of Theorem 2 treats finite-index subgroups that meet `Z/n` trivially. The full sentence follows in the same way. Let `s` be the class of `E`, of order exactly `n` in the limit, let `H` have finite index in `E`, and suppose that `B`, the intersection of `H` and `Z/n`, is not all of `Z/n`. Let `Upsilon'` be the image of `H` in `Upsilon`. Then `H/B` splits the extension of `Upsilon'` by `(Z/n)/B`, so the restriction of `s` to `Upsilon'` comes from `H^2(Upsilon', B)` and is killed by `|B| < n`. This contradicts the order of `s`.
