---
rg: 2
id: sofic-bernoulli-shift-forces-sofic-set-action
kind: claim
title: If the generalized Bernoulli shift of G on Omega^X is sofic, then the action of G on the countable set X is sofic (the converse left open by Gao, Kunnawalkam Elayavalli and Patchell)
distinct_from:
  gkp-sofic-action-toolkit: that records permanence results for sofic actions on sets from the same paper; this answers a question the paper leaves open.
  single-lamps-recover-set-action: that recovers the set action from a sofic action by automorphisms on the lamp group; here the hypothesis is soficity of a p.m.p. action.
  coordinate-action-not-sofic: that says that one specific coset action is not sofic; this is a general implication.
  gap-subgroup-shift-not-wc-in-finite-actions: that is about weak containment of coset shifts in finite actions; item 3 here is a criterion for soficity.
---

**Definitions.** `G` is a countable group, `X` a countable set with an action of `G`, and `(Omega, mu)` a standard probability space such that `mu` is not a point mass. `G` acts on `Omega^X` with the product measure by `(g.w)(x) = w(g^(-1)x)`.

- *Sofic action on a set*: as in Gao, Kunnawalkam Elayavalli and Patchell, https://arxiv.org/abs/2401.04945, Definition 2.1. For all finite `F` in `G`, `E` in `X` and `eps > 0` there are a finite set `A`, a map `phi : G -> Sym(A)` with `phi(1) = 1` and `d(phi(gh), phi(g)phi(h)) < eps` for `g, h` in `F`, where `d` is the normalized Hamming distance, a finite set `B`, a subset `S` of `A` with `|S| > (1-eps)|A|`, and injective maps `pi_s : E -> B` for `s` in `S`, such that `pi_(phi(g)s)(x) = pi_s(g^(-1)x)` whenever `g` is in `F`, `s` and `phi(g)s` are in `S`, and `x` and `g^(-1)x` are in `E`.
- *Sofic p.m.p. action*: as in Paunescu, https://arxiv.org/abs/1002.0605, Definition 1.4, with a trace-preserving embedding. This is the convention there; it is explicit in Kun and Thom, https://arxiv.org/abs/2608.06222, Definition 2.2.
- *Sofic approximation* of `G`: maps `s_n : G -> Sym(V_n)`, `V_n` finite, with `d(s_n(gh), s_n(g)s_n(h)) -> 0` for all `g, h`, and `d(s_n(g), 1) -> 1` for `g != 1`.

**Statement.**

1. If the action of `G` on `Omega^X` is sofic, then `G` is sofic and the action of `G` on `X` is sofic.
2. If every p.m.p. action of `G` is sofic, then every action of `G` on a countable set is sofic.
3. Let `G` be sofic and `H` a subgroup. The action of `G` on `G/H` is sofic if and only if for every `m` in `G` outside `H` there are a sofic approximation `s_n` of `G` on sets `V_n` and subsets `E_n` of `V_n` such that `|s_n(h)E_n triangle E_n|/|V_n| -> 0` for every `h` in `H`, while `|s_n(m)E_n triangle E_n|/|V_n|` does not tend to `0`.
4. Let `G` be sofic and `H` a subgroup. Let `H^sof` be the sofic Mautner envelope of `H`, defined by Kun and Thom, https://arxiv.org/abs/2608.06222, Section 1: the subgroup of all `m` in `G` such that in every sofic p.m.p. action of `G` every `H`-invariant square integrable function is `m`-invariant. Then the action of `G` on `G/H` is sofic if and only if `H^sof = H`.

**With the known direction.** Proposition 4.1 of Gao, Kunnawalkam Elayavalli and Patchell says: if `G` and the action on `X` are sofic, then the action on `Omega^X` is sofic. The authors omit the proof and write that it is open whether the converse holds. Item 1 is the converse. So for sofic `G` the two kinds of soficity are equivalent.

**What it means.** For sofic `G`, by item 4, the obstruction to soficity of `G/H` is exactly an element `m` of `H^sof` outside `H`. For residually finite `G`, `H^sof` lies in the profinite closure of `H`. For a subgroup `H` of `SL(3,Z)`, an element of `H^sof` outside `H` makes the shift over `SL(3,Z)/H` a nonsofic action, by items 1 and 4. Conversely, if that shift is not sofic, there is such an element, by item 4 and Proposition 4.1 of Gao, Kunnawalkam Elayavalli and Patchell.

**What does not follow.** The authors' main open question is whether a sofic generalized wreath product forces the action on the set to be sofic. That is not answered here: in a sofic model of the wreath product the lamps are permutations and not diagonal projections, so the proof of item 1 does not apply.

**Credit and literature.** The envelope is due to Kun and Thom. The event at one coordinate, used in item 1, is also the start of their proof that the shifts over their pairs are not sofic (Corollary D). They get the nonsofic set actions separately, from their Theorem A and Theorem 3.6 of Gao, Kunnawalkam Elayavalli and Patchell. Alekseev and Thom, https://arxiv.org/abs/2512.15494, Proposition 6.2, prove that if `N` is a normal Kazhdan subgroup and the shift over `G/N` with fair base `{0,1}` is sofic, then `G/N` is sofic. With Theorem 2.14 and Proposition 2.15(1) of Gao, Kunnawalkam Elayavalli and Patchell this gives item 1 in that case. On 2026-12-15 a keyword search of nine of the ten papers that OpenAlex counts as citing Gao, Kunnawalkam Elayavalli and Patchell found no general answer to the converse. The proof is short, so it may be known to experts. This is not a priority claim.
