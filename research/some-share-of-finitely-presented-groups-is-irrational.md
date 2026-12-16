---
rg: 2
id: some-share-of-finitely-presented-groups-is-irrational
kind: claim
title: "There are finitely presented groups G and H for which the best share c(G|H) is irrational"
distinct_from:
  some-imitation-share-is-irrational: "That asks for finitely generated groups, and it is proved. This asks for finitely presented groups."
  every-number-from-0-to-1-is-an-imitation-share: "The groups there that combine infinitely many blocks are not finitely presented (proof in the review of all-imitation-shares-proof)."
---

**OPEN.** Sub-question of `minimal-nonsofic-imitation-degree-exists`, where the order `<=` and the share `c(G|H)` are defined.

**Exact statement.** There are finitely presented groups `G` and `H` with `c(G|H)` irrational.

**Known.** All rational numbers from 0 to 1 are shares of finitely presented groups (`copies-of-a-hyperbolic-group-are-logarithmically-apart`; the share 0 occurs for a nonsofic `G` and the trivial group `H`). For finitely generated groups all real numbers from 0 to 1 occur (`every-number-from-0-to-1-is-an-imitation-share`). For finitely presented groups only countably many numbers can occur, since there are only countably many such groups.

**A formula to start from** (found by the referee `ga-inclusions-ref-11`). Let `G` be finitely presented, and suppose that every homomorphism from `G` to a sofic group is trivial. For a finite set `F` of elements `!= 1` of `G` let `v(F)` be the largest number `v` in `[0,1]` such that some random homomorphism `f : G -> H` satisfies `f(g) != 1` with probability at least `v` for each `g` in `F`. (A random homomorphism is a probability measure on the set of homomorphisms; `v` of the empty set is `1`.) Then `c(G|H)` is the infimum of the numbers `v(F)`, and each `v(F)` is rational.

*Proof.* Only the set of those `g` in `F` with `f(g) != 1` matters, and there are finitely many such sets. So `v(F)` is the value of a finite game with entries 0 and 1, which is rational and attained by a random homomorphism with finitely many values and rational probabilities. Such a random homomorphism is a homomorphism from `G` to a power of `H`, so to some `H wr Sym(n)`, with share at least `v(F)` on `F`. So `c(G|H)` is at least the infimum. This holds for every `G`; the two hypotheses are used only for the other inequality. By Theorem 2 of `imitation-order-carries-the-sofic-radical`, applied to a finite set that contains `F` and enough elements to see the relators (statement (R) in `all-imitation-shares-proof`), `v(F) >= c(G|H) - eps` for each `F` and every `eps > 0`. So `v(F) >= c(G|H)`. QED

So for such `G` an irrational share is a limit of rational ones that is not reached on any finite set.

A form of this formula without the assumption of a finite presentation is part 3 of `imitation-distance-on-groups`.

**A model.** For stable commutator length the same difference between finitely generated and finitely presented groups has been studied: for recursively presented groups the values are exactly the non-negative right-computable numbers (Heuer, https://arxiv.org/abs/1909.01309), and there are finitely presented groups with elements whose value is algebraic and irrational (Fournier-Facio and Lodha, https://arxiv.org/abs/2110.06286). So for that invariant the analogue of our question has the answer yes.

**What it would mean.** In all examples that we can compute, a share counts pieces, or is a limit of such counts. An irrational share of finitely presented groups would show that one finite list of rules can force a limit of this kind.
