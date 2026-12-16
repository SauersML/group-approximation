---
rg: 2
id: common-quotients-of-cubulated-hyperbolic-groups
kind: claim
title: "Any finitely many torsion-free non-elementary virtually special hyperbolic groups have a common quotient of the same kind; Ol'shanskii's quotient theorem holds in this class"
---

Let `𝒞` be the class of torsion-free, non-elementary word hyperbolic groups that act properly and cocompactly on a CAT(0) cube complex. By Agol's theorem these are the torsion-free non-elementary hyperbolic groups that are virtually special. As usual for hyperbolic groups this means virtually *compact* special: a finite-index subgroup is the fundamental group of a compact special cube complex.

**Theorem.** (a) Let `G ∈ 𝒞`, let `H_1,...,H_k` be non-elementary subgroups of `G`, and `Q ⊂ G` finite. Then there is an epimorphism `φ: G -> Ḡ` with `Ḡ ∈ 𝒞`, injective on `Q`, such that `φ(H_i) = Ḡ` for all `i`.

(b) Any `G_1,...,G_k ∈ 𝒞` have a common quotient `Ḡ ∈ 𝒞`. The epimorphisms `G_i -> Ḡ` can be chosen injective on given finite subsets.

**What this answers.** P.-E. Caprace, *Finite and infinite quotients of discrete and indiscrete groups*, arXiv:1709.05949, Problem 5.19: "(ii) Is it true that any two non-elementary virtually special hyperbolic groups have a common non-elementary virtually special quotient? (iii) More generally, is Olshanskii's Theorem 5.7 valid in the virtually special framework, i.e. can one find a quotient group `G̃` with the extra property of being virtually special if the initial
group `G` is assumed virtually special?" For torsion-free groups the answer to both is yes. For groups with torsion see `virtually-special-olshanskii-quotients`. For part (i) see `torsion-free-cubulated-residually-finite-simple`.

**Earlier work.** Without the words on cube complexes this is Ol'shanskii's theorem (1993, 2000). For compact special complexes the relators of Arenas, *A cubical Rips construction* (arXiv:2202.01048, Theorem 3.2, Lemma 3.9, Corollary 3.12), are close to what is needed for (b); common quotients are not mentioned there. It was pointed out to us that for fundamental groups of compact special complexes (b) should follow in a few lines from her Theorem 3.2, if one adds free letters, two for each generator, and lets each factor produce them; we have not checked this in detail. We found no earlier answer to the problem (search of 2026-12-16).
