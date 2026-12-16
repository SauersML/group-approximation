---
rg: 2
id: minimal-nonhyperlinear-quantum-group-exists
kind: claim
title: "There is a discrete quantum group that is not hyperlinear, has no proper quotient, and whose only proper quantum subgroups are six ordinary groups with at most nine elements"
distinct_from:
  minimal-nonhyperlinear-group-structure: "that page describes ordinary groups that are minimal nonhyperlinear and does not know whether one exists; here a quantum group with this property is constructed"
  ersoy-nonsofic-tarski-monsters: "Ersoy's monsters are ordinary groups and not sofic; here the quantum group is not even hyperlinear, but it is not a group"
  non-ce-quantum-automorphism-group-of-finite-graph-exists: "there the quantum group comes from a finite graph and nothing is said about its quantum subgroups"
---

A discrete quantum group `𝚪` of Kac type is *hyperlinear* if its von Neumann algebra `L(𝚪)` with the Haar trace embeds into an ultraproduct of matrix algebras (Brannan–Collins–Vergnioux, *The Connes embedding property for quantum group von Neumann algebras*, arXiv:1412.7788, §3.2). *Quantum subgroups* of `𝚪` are the Hopf *-subalgebras of `C[𝚪]`, *quotients* are the Hopf *-algebra quotients (these are the closed quantum subgroups of the dual compact quantum group, which is the usage of that paper).

**Theorem.** Let `H` be a nontrivial countable group and `p` a prime. There is an infinite discrete quantum group `𝚪` of Kac type, neither a group nor the dual of one, such that:

1. `C[𝚪]` is, as a *-algebra with its Haar trace, the group algebra `C[G]` of a simple group `G ⊃ H`. So `L(H) ⊂ L(𝚪)` and `C*_r(H) ⊂ C*_r(𝚪)` with traces. If `H` is not hyperlinear, `𝚪` is not; if `C*_r(H)` is not MF, or not exact, neither is `C*_r(𝚪)`.
2. The proper quantum subgroups of `𝚪` are the subgroups of `A = (Z/p)²`; there are `p + 3` of them, with at most `p²` elements.
3. `𝚪` has no quotients except 1 and itself.
4. `𝚪` has `p²` irreducible representations of dimension 1; all others have dimension `p²`, and each of these generates `𝚪`.
5. A homomorphism from an ordinary group to `𝚪` has its image in `A`; one from `𝚪` to an ordinary group is trivial.
6. Every action of `𝚪` on a probability space is trivial.

**Corollary.** Take for `H` Brin's group `2V`, which is not hyperlinear, and `p = 3`. Then `𝚪` is a *minimal nonhyperlinear quantum group*: it is not hyperlinear, and every proper quantum subgroup and every proper quotient is a finite group with at most 9 elements. With `p = 2` the bound is 4, and there are five proper quantum subgroups.

So the failure of `𝚪` cannot be found in any ordinary group that is a quantum subgroup, a quotient, or a subquotient of `𝚪`. For ordinary groups the corresponding statement is known with "not sofic" (`ersoy-nonsofic-tarski-monsters`); whether there is an ordinary minimal nonhyperlinear group we do not know (`minimal-nonhyperlinear-group-structure`).

**What this does and does not say.** The reason for the failure is still an ordinary group: `L(2V)` sits inside `L(𝚪)`. The theorem says that the *quantum group structure* does not see it. The construction is short: put `H` and `A` into a simple group `G` in which `A` and any element outside it generate everything (Obraztsov), and twist the coproduct of `C[G]` by a bicharacter on the dual of `A` (Drinfeld, Enock–Vainerman). The twist leaves the algebra and the trace alone and destroys every subgroup of `G` that neither lies in `A` nor contains `A`.

**Sources.** V. N. Obraztsov, *Embedding into groups with well-described lattices of subgroups*, Bull. Austral. Math. Soc. 54 (1996), 221–240, Theorems A and C (read in the original). That `2V` is not hyperlinear: `brin-2v-is-fp-simple-with-trivial-tracial-models`. We found no earlier discrete quantum group with this combination, and no earlier "Tarski monster" among quantum groups. Searched on 2026-12-16: this repository; the web for Tarski monsters and discrete quantum groups, quantum groups without quantum subgroups, twists of infinite simple groups, minimal non-hyperlinear groups, non-hyperlinear quantum groups of Kac type.

## Attempts

- **A failure without any hidden group.** We looked for a `𝚪` of Kac type that is not hyperlinear although every group `K` with a trace preserving embedding `L(K) ⊂ L(𝚪)` is hyperlinear. We have none. The method above cannot give one, because it does not change the algebra.
- **Rooms.** Our short proofs for ordinary groups use commuting copies ("rooms") of one group. In quantum groups one would like to replace commuting copies by free ones, permuted by `S_n^+`. This gives no obstruction: free wreath products with `S_n^+` stay hyperlinear (Fima–Troupel, arXiv:2504.00596, Theorem A; see `generalized-free-wreath-hyperlinearity-permanence`). The rooms have to commute.
