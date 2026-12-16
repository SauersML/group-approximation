---
rg: 2
id: nilradical-kourovka-21-118-citation
kind: route
title: Import Nilradical's answer to Kourovka 21.118 (Lean proof recorded by them)
target: nilradical-kourovka-21-118
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K21118.kourovka_21_118` in `Kourovka/Problem21118/K21118/Theorem.lean`, github.com/alunik/kourovka-lean at commit `cddd1590dcb0baae8061bdd512e913a94aab054f`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/164b795ca63cd80551f366f3241d5007f036fe4d/Kourovka/Problem21118/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports agreeing builds, a comparison with the reference statement, the Lean kernel checks, Nanoda, and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement gives one `G : Type` and excludes, for `H` in any universe, a normal `N` with `H` residually finite, a finitely additive probability on all subsets of `N` that is invariant under left multiplication, and an isomorphism `H ⧸ N ≃* G`. Such a probability is the usual definition of amenability for a discrete group. `free_kernel` takes any surjection from a residually finite group to `Witness` and gives an injective homomorphism from `FreeGroup Bool` to its kernel.
