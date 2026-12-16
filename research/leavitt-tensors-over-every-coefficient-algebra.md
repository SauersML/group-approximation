---
rg: 2
id: leavitt-tensors-over-every-coefficient-algebra
kind: claim
title: "For every algebra B over the field with two elements, simple or not: if K_1 and K_2 of B ⊗ L vanish, then Steinberg, elementary and general linear groups over B ⊗ L agree in rank at least 5, and the units are finitely presented if B is"
distinct_from:
  leavitt-tensor-hosts-acyclic-steinberg-and-fp: "That is the same kind of conclusion for simple B, there from smaller ranks on. Simplicity was used there for one common vector and for generation by elementary matrices. Here both are proved for every B, by long words with one marked letter."
  khanh-acyclicity-and-steinberg-criteria: "That is the import of Khanh's general criteria. This verifies them for a new and larger class of rings."
---

`L` is the Leavitt algebra over the field `F_2`: generators `s_0, s_1, s_0*, s_1*`, relations `s_i* s_j = δ_ij`, `s_0 s_0* + s_1 s_1* = 1`. Let `B` be any nonzero associative `F_2`-algebra with 1, and `A = B ⊗ L`.

**Theorem.** Suppose `K_1(A) = K_2(A) = 0`.

1. `GL_m(A) = E_m(A)` for `m ≥ 3`.
2. `St_n(A) -> GL_n(A)` is an isomorphism for `n ≥ 5`.
3. If `B` is finitely presented as a ring, then the group of units of `A`, which is isomorphic to every `GL_n(A)`, is finitely presented. So is the group of all maps `x -> ux + v` from `A` to itself, with `u` a unit and `v` in `A`.

**What is new, and what is not.** The method is Khanh's ([arXiv:2609.08428](https://arxiv.org/abs/2609.08428)): his criteria are stated for general rings, and he checks them for `B = F_2`. This graph had extended them to simple `B`. The point here is that `B` may have ideals, even infinitely many central idempotents. That is what one needs for groups with many direct factors, see `fp-groups-with-infinitely-many-primes`.

**The one new step.** Let `a_1, ..., a_m` in `A` be right invertible. Then there is one `v` such that every `a_i v` is left invertible (Lemma 1 of the proof). No hypothesis on `B` is needed. The left inverses are words with a single letter 1 between long rows of 0, and different `i` have the 1 at places that are far apart, so that they do not disturb each other.

**A fact on the way.** For every `B` and `m ≥ 3`, without any assumption on K-theory, `E_m(A)` is normal in `GL_m(A)` (Lemma 3 of the proof).

**Trust.** The theorem rests on the first two degrees of the induction that proves Khanh's Theorem 2.2, on his Theorem 5.1 and Lemma 5.2, and for part 3 on a theorem of Krstic and McCool. If all `K_n(A)`, `n ≥ 1`, vanish, Theorem 2.2 applies exactly as he states it. His paper is a preprint. It was read in this project, but we have not seen a journal version. One AI reader has checked our proof; no human expert has.
