---
rg: 2
id: lef-groups-of-prime-exponent-criterion
kind: claim
title: "Infinite finitely generated LEF groups of prime exponent p exist if and only if some infinite group of exponent p is a limit of non-abelian finite simple groups, and if and only if finite groups with the law on short words can be larger than the restricted Burnside groups"
---

Let `F_m` be the free group of rank `m` with its standard basis, `|w|` the length of `w ∈ F_m`, and `p` a prime. *`m`-generated* means: a quotient of `F_m`. Let `R(m,p)` be the order of the largest finite `m`-generated group of exponent `p`; it is finite by Kostrikin. Let `B_L(m,p) = F_m/⟨⟨w^p : |w| ≤ L⟩⟩`. Limits are limits in the space of marked groups.

**Theorem.** (a) For given `m` and `p` the following are equivalent.
1. There is an infinite `m`-generated LEF group of exponent `p`.
2. For every `L ≥ 1` the group `B_L(m,p)` has a finite quotient of order larger than `R(m,p)`.

(b) For given `p` the following are equivalent.
1. There is an infinite finitely generated LEF group of exponent `p`.
2. There is an infinite finitely generated group of exponent `p` that is a limit of non-abelian finite simple groups.

**What this says about printed questions.** K. Ersoy, *Non-sofic Tarski monsters* (arXiv:2610.42140), Question 6.1, first part: "Does there exist a sofic Tarski monster of prime exponent?" Such a group is 2-generated. If it is even LEF, then (a) 1 holds for `m = 2`, and (b) 2 holds. So an LEF Tarski monster of exponent `p` would give a positive answer to the prime exponent case of a question in P.-E. Caprace's survey (arXiv:1709.05949, Problem 5.14 (ii)): "Can an infinite group of finite exponent be a limit of non-abelian finite simple groups?" The converse is not claimed: the conditions here do not give a Tarski monster, and a group can be sofic without being LEF. Both questions remain open.

**Remark.** The groups `B_L(m,p)` are defined by finitely many relations. So (a) 2 fails if and only if one of them has only finitely many finite quotients, all of order at most `R(m,p)`. If that group is infinite, it is not residually finite.

**Earlier work.** It is well known that residual finiteness of suitable hyperbolic groups would make free Burnside groups of large exponent limits of finite groups, and even of non-abelian finite simple groups (the text after Corollary 5.17 in Caprace's survey; Bradford, arXiv:2104.07111, Section 7; compare Pestov, arXiv:0804.3968, Question 9.4 and the remark after it, credited to Arzhantseva). Caprace says that Problem 2 of Ivanov–Ol'shanskii, *Hyperbolic groups and their quotients of bounded exponents* (Trans. AMS 348 (1996), 2091–2138), is a more precise version of his Problem 5.14 (ii). We could not read that paper; its Problem 2 may be close to the conditions here. It is not known whether infinite free Burnside groups are LEF (Bradford, loc. cit.). The proof here is a routine compactness argument.
