---
rg: 2
id: surface-groups-are-flexibly-hs-stable
kind: claim
title: The fundamental group of every closed orientable surface of genus at least two is flexibly Hilbert-Schmidt stable
---
Let g >= 2 and G = < a_1,b_1,...,a_g,b_g | [a_1,b_1]...[a_g,b_g] >. For every e > 0 there is D > 0 such that for every d >= 1 and all unitaries A_1,B_1,...,A_g,B_g in U(d) with

|| [A_1,B_1]...[A_g,B_g] - 1 ||_2 <= D

there are d' with d <= d' <= (1+e) d and a homomorphism r: G -> U(d') such that || p r(a_i) p - A_i ||_2 <= e and || p r(b_i) p - B_i ||_2 <= e for all i, where p is the projection of C^d' onto C^d and ||x||_2 = ( Tr(x^*x)/d )^(1/2). The constant D does not depend on d.

**Status in the literature (checked 2026-12-15).** Becker and Lubotzky, *Group stability and Property (T)*, https://arxiv.org/abs/1809.00632, version 2, page 13, write: "An interesting question is whether surface groups of genus g >= 2 are P-stable or HS-stable." That question is about strict stability (d' = d), and the theorem does not answer it. We found no printed question that asks for the flexible Hilbert-Schmidt version. For permutations the flexible version was proved by Lazarovich, Levit and Minsky, *Surface groups are flexibly stable*, https://arxiv.org/abs/1901.07182. For the Hilbert-Schmidt norm, Fournier-Facio and Willett, https://arxiv.org/abs/2603.18456, prove very flexible stability (no control on d'/d), and MacMahon, https://arxiv.org/abs/2610.21080 (15 October 2026), version 2, page 13, Example 6.1, says that it is unknown "at the moment whether surface groups [...] of genus g >= 2 are Hilbert-Schmidt stable", again in the strict sense. Gao, Ioana and Vigdorovich, *Characters of surface groups*, https://arxiv.org/abs/2605.02242, use the same identity [a,bu] = [a,b], for u commuting with a, to create spectral gap for representations into II_1 factors; they do not treat stability. We found no later paper that settles the flexible or the strict version.

**Status of the proof.** Written proof. Each part was checked line by line by one of two independent reviewing agents, and the whole was tested against known obstructions by a third (`research/artifacts/ga-stability/surface-groups-barrier-report-2026-12-15.md`). After these three verdicts the team lead of the project, also an AI and not an outside expert, read all parts and found no error. It has not been refereed outside this project or formalised. A plain account is in `notes/ga-stability/surface-groups-plain-account.md`.

**What it does not say.** It does not give strict stability (d' = d), and it gives no rate: the proof that D exists goes through an ultraproduct. Surface groups are residually finite, so nothing new about soficity or hyperlinearity of G itself follows.
