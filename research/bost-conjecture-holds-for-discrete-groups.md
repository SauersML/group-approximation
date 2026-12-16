---
rg: 2
id: bost-conjecture-holds-for-discrete-groups
kind: claim
title: "Reported: the Bost conjecture with C*-algebra coefficients holds for every discrete group (Gu)"
distinct_from:
  bost-fixed-two-generator-all-group-tester: that is our reduction of the conjecture for all groups to one group; this is the reported proof of the conjecture itself.
---
**Source.** Contributed by Qiyuan (Alex) Gu: *The Bost conjecture for discrete groups*, <https://hexagonmath.org/abs/2612.02514v2>, version 2, 15 December 2026; also <https://doi.org/10.5281/zenodo.25253121>. Lean files: <https://github.com/FireflySentinel/bost-conjecture>.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed. Hexagon marks the text "Primarily AI-generated text. Human understanding: no parts".

**Lean.** The README says that `Bost.bost` proves the case of coefficients `R` and `C` in every degree. We read this statement at commit `c23ebdddcc73a767c31aa596ff8f2c666df5751c`. It rests on the repository's own definitions of the assembly map and of K-theory, which we did not compare with the literature. We did not run it. The case of general coefficients is in the paper only.

**What we checked** (16 December 2026). We read Theorems 1.1 and 1.3, Corollary 1.2 and the introduction. We did not check the proof.

## Statement

For every discrete group `G`, every real or complex `G`-C*-algebra `A` and every integer `j`, the Bost assembly map from `H_j^G(E_Fin G; K_A)` to `K_j(l^1(G; A))` is an isomorphism, where `l^1(G; A)` is the crossed product with the `l^1` norm (Theorem 1.1). For countable `G` the analytic assembly map from `K_j^top(G, A)` to the same group is an isomorphism as well (Theorem 1.3).

If `G` is torsion-free, `K_j(l^1(G; C))` is the K-homology `KU_j(BG)`, and `K_j(l^1(G; R))` is `KO_j(BG)` (Corollary 1.2).

## What it gives us

- If it holds, the Baum-Connes map with coefficients in `A` is injective or surjective exactly when the comparison map from `K_j(l^1(G; A))` to `K_j` of the reduced crossed product is (stated in the paper after Theorem 1.3). A counterexample to Baum-Connes, such as `baum-connes-counterexample-group-exists`, is then a group in which `l^1` and the reduced C*-algebra have different K-theory through this map.
- Our testers `bost-fixed-two-generator-all-group-tester` and `bost-fixed-two-generator-torsion-free-tester` stay correct as reductions. If the theorem holds, their group passes the test.
- The proof uses a tool from OpenAI's paper on the `l^1`-Bass conjecture (5 October 2026), a pairing of probability measures, and not the theorem of that paper.
