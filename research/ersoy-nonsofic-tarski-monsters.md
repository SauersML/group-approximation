---
rg: 2
id: ersoy-nonsofic-tarski-monsters
kind: claim
title: "Ersoy: for every large prime p there is a non-sofic Tarski monster of exponent p, and there are continuum many torsion-free ones"
---

Statements of Kıvanç Ersoy, *Non-sofic Tarski monsters*, arXiv:2610.42140v1 (30 October 2026), https://arxiv.org/abs/2610.42140. Preprint, not
refereed. No formal proof was found (checked 2026-12-15).

- **Theorem A.** For every sufficiently large prime `p` there is a non-sofic Tarski monster of exponent `p`: an infinite group in which every
  nontrivial proper subgroup has order `p`. There is also a non-sofic torsion-free Tarski monster: a finitely generated non-cyclic group in which every
  nontrivial proper subgroup is infinite cyclic.
- **Theorem B.** There are `2^aleph_0` pairwise non-quasi-isometric torsion-free simple non-sofic Tarski monsters. (They are quotients of every non-cyclic
  torsion-free hyperbolic group, so they have property (T). The paper does not mention property (T); see `nonsofic-kazhdan-torsion-free-tarski-monster`.)
- **Theorem C.** There is `p_0` such that for every prime `p > p_0` and every `m >= 1` some non-sofic group `K` of exponent `p^m` has all proper subgroups
  cyclic, centre cyclic of order `p^(m-1)`, and central quotient a non-sofic Tarski monster of exponent `p`.

All these groups are *minimal non-sofic*: they are not sofic and all their proper subgroups are.

**Among the questions left open** in Section 6 of the paper: whether some Tarski monster is sofic; whether a minimal non-sofic group can be finitely presented; whether
a periodic minimal non-sofic group can have unbounded exponent.

**Answers found since.** There are sofic torsion-free Tarski monsters: `sofic-torsion-free-tarski-monsters-exist` (Question 6.1, second half; the case of prime exponent is open). There are periodic minimal non-sofic groups of unbounded exponent: `periodic-minimal-nonsofic-unbounded-exponent` (Question 6.3). Fournier-Facio's construction can be made such that every final quotient is ω-non-sofic: `fournier-facio-quotients-can-be-omega-nonsofic` (Question 6.4, for suitable choices; for all choices it is open). For the case of prime exponent in Question 6.1 only a weaker result is known: `lef-torsion-monsters-with-unbounded-primes`. See also `lef-groups-of-prime-exponent-criterion`. For Question 6.5 only necessary conditions for a counterexample are known: `nonsofic-hyperbolic-groups-not-omega-nonsofic`.
