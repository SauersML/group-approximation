---
rg: 2
id: a2-action-with-non-finitely-presented-image
kind: claim
title: Some type [A_2] action has an action image that is not finitely presented, answering Fournier-Facio--Wu--Zaremsky Question 5.8
distinct_from:
  abstract-btb-simple-quotient-fp-gate: that proves the simple quotient of a finitely presented abstract twisted Brin-Thompson group is finitely presented exactly when the action image is; this exhibits an action whose image is not finitely presented, so for it that simple quotient is not finitely presented.
  bffhz-computable-core-fp-upgrade-is-false: that shows the faithful relative automorphism action over a non-finitely-presented simple core has a non-finitely-presented acting group, so it is not of type [A_2]; this is a type [A_2] action of a finitely presented group whose image is not finitely presented.
  normalizer-extension-of-type-a-actor-is-a2-cover: that is the general construction and its criterion; this is an explicit instance in which the criterion's hypothesis holds.
  twisted-btb-clopen-action-is-type-a: that is the type (A) clopen action of a twisted Brin-Thompson group; this extends that action by a diagonal Thompson group and computes the resulting image.
artifacts:
  - research/artifacts/bh-type-a-actions-2026-09-12.md
---

**ESTABLISHED** by `a2-non-fp-image-via-diagonal-normalizer-proof`.

**The question.** Fournier-Facio--Wu--Zaremsky, arXiv:2603.24687v2, Question
5.8, read from the PDF text extracted on MSI:

> "Does there exist an example of a group action G ↷ S that is of type [A_2]
> such that G/ker(G ↷ S) is not finitely presented? (This is equivalent to the
> induced action of this quotient on S being not of type (A_2).)"

Just before it, their Section 5 says: "(That being said, we do not know an
explicit example where it fails, see Question 5.8.)"

**Answer: yes.**
- **Base action.** Thompson's group `V` acts on the set `Ω_C` of proper
  nonempty clopen subsets of binary Cantor space `C` with type (A). This is
  `twisted-btb-clopen-action-is-type-a` for the trivial group on one point, and
  also `fp-full-binary-cantor-groups-have-type-a-actions` with `D = V`.
- **Actor.** `Γ = SV_V` is the twisted Brin--Thompson group of that action,
  acting on the cube `C^(Ω_C)`. It is finitely presented. Let `Ω` be the proper
  nonempty clopen subsets of the cube. Then `Γ` acts on `Ω` with type (A)
  (`twisted-btb-clopen-action-is-type-a`).
- **Diagonal copy of V.** For `w in V` put `δ_w(κ)(s) = w(κ(s))`. Each `δ_w`
  normalizes `Γ`, and `δ_w` does not lie in `Γ` unless `w = 1`.
- **A wreath product.** Thompson's group `F <= V` contains `b, t` generating
  `Z wr Z`. Let `Q = <δ_b, δ_t> ≅ Z wr Z`.
- **The action.** `G~ = Γ x| F_2` acts on `Ω` by
  `(γ, u) . U = γ δ_(φ(u)) U`, where `φ : F_2 -> <b,t>` sends the basis to
  `b, t`.

Then:
1. `G~` acting on `Ω` is of type `[A_2]`;
2. its kernel is isomorphic to `ker φ`, and its image is `Γ x| Q`, which is not
   finitely presented, because `Z wr Z` is not (G. Baumslag, Math. Z. 75
   (1961));
3. the abstract twisted Brin--Thompson group `SV_(G~)` is finitely presented,
   but its canonical simple quotient is not (`abstract-btb-simple-quotient-fp-gate`).

**What this does not do.**
- **The kernel is removable.** The first part of FFWZ Question 5.9 has a
  positive answer for this action: `(G~, ker)` sharply embeds in
  `Γ x| (F_2 * V)`, acting through `Γ x| δ(V)`, whose kernel is finitely
  normally generated (see the proof). So this is not evidence against
  `a2-pairs-embed-in-a2-pairs-with-fng-kernels`.
- **The kernel is recursive.** The image has solvable word problem, consistent
  with `a2-kernel-removal-forces-recursive-kernel`.
- **No new permutational Boone--Higman inputs.** Every group here already lies
  in the permutational Boone--Higman class.

**Lean.** The answer is proved in Lean by a different example: Thompson's group `F` on the positive dyadic
rationals, extended by a free group of rank two that acts through a copy of `Z wr Z` repeated on every interval
`[n, n+1]` (`GroupApproximation/TypeA2/Answer.lean`, `Palomar/TypeA2Solution.lean`, 13 September 2026). The
example on this page, with `V` and twisted Brin--Thompson groups, and item 3 are not formalized.

**Novelty.** The FFWZ text poses the question and says no explicit example is known. Searches on 15 December 2026
(arXiv, the web, papers citing FFWZ, the Palomar registry) found no other answer. MathSciNet and zbMATH were not
searched.

## Credit: the answer also follows from published theorems

A few lines derive the answer from M. G. Brin, *The chameleon groups of Richard J. Thompson: automorphisms
and dynamics*, Publ. Math. IHES 84 (1996), 5-33, arXiv:math/9507205, Theorem 1 (iv), and facts about
Thompson's group `F` quoted in J. Belk and M. C. B. Zaremsky, *Twisted Brin-Thompson groups*, Geom. Topol.
26 (2022), 1189-1223, arXiv:2001.04579, proof of Corollary E. So no priority is claimed for the answer.

- Let `F` act on the real line, as in Brin's paper, and let `N_o` be its normalizer among the orientation
  preserving homeomorphisms. Brin's theorem gives an exact sequence `1 -> F -> N_o -> T x T -> 1`. The
  elements of `N_o` are piecewise linear and preserve `Z[1/2]`.
- Take a finitely generated subgroup `H` of `T x T` that is not finitely presented, for example a copy of
  `Z wr Z`, and let `Q` be its preimage in `N_o`. If `Q` were finitely presented, so would be `H = Q/F`,
  because `F` is finitely generated.
- Pull the extension back along a surjection from a free group `F_k` onto `H`. The result is
  `G = F x| F_k`, which is finitely presented, and it acts on `Z[1/2]` with image `Q`.
- `F` acts transitively on the pairs `x < y` of dyadic points, with point stabilizers `F x F`. So `G` has
  finitely many orbits on pairs, and its point stabilizers are extensions of `F x F` by `F_k`, hence
  finitely generated. The action is of type `[A_2]`, and its image `Q` is not finitely presented.

The Lean example is an explicit instance of this construction. The derivation from Brin's theorem was found
on 16 December 2026 by agents looking for one; we know no text that contains it.
