---
rg: 2
id: fg-soluble-minimax-groups-can-have-unsolvable-word-problem
kind: claim
title: There are uncountably many finitely generated soluble minimax groups, and some have unsolvable word problem; explicitly, the central quotient G_u of two Hall groups by the subgroup where x - u y lies in Z_p has solvable word problem if and only if the p-adic integer u is computable
distinct_from:
  fg-soluble-minimax-groups-satisfy-boone-higman: that is the Boone--Higman target for this class; this shows its unrestricted embedding form is false and must be restricted to groups with solvable word problem.
  soluble-minimax-radicals-are-twisted-by-s-units: that shows the eigenvalues of the action on the Pruefer radical are algebraic; this shows the linking data by which the radical is reached need not be, and can even be non-computable.
  abels-prufer-quotient-is-fp-sofic-with-fd-invisible-center: that is one finitely presented non-residually-finite minimax group; this is an uncountable family of finitely generated ones.
---

**ESTABLISHED** by `fg-soluble-minimax-unsolvable-word-problem-proof` (elementary, reviewed; no priority claimed). The route proves everything
below for the explicit family. The existence statement alone was known before; it is quoted here from the literature.

## Source

Kropholler–Lorensen, *Virtually torsion-free covers of minimax groups*, arXiv:1510.07583v3, p. 3 (read
in the PDF). They write `𝔐` for virtually soluble minimax groups, `𝔐_1` for the virtually
torsion-free ones, and `𝔐_∞` for the rest:
- "there are uncountably many nonisomorphic, finitely generated 𝔐_∞-groups (see either [16, p. 104]
  or Proposition 7.12 below)", where [16] is Lennox–Robinson, *The Theory of Infinite Soluble
  Groups* (2004);
- "The word problem, for instance, is solvable for every finitely generated group in 𝔐_1 (see [2]).
  However, since the number of possible algorithms is countable, there exist uncountably many
  nonisomorphic, finitely generated 𝔐_∞-groups with unsolvable word problem." Here [2] is
  Cannonito–Robinson, Bull. London Math. Soc. 16 (1984).

## The explicit family

Let `R = Z[1/p]` and `H(R) = {(α, β, γ)}` with `(α,β,γ)(α',β',γ') = (α+α', β+β', γ+γ'+αβ')`. Let
`P = (H(R) × H(R)) ⋊ ⟨t⟩`, where `t` acts on both factors by `(α, β, γ) ↦ (α/p, pβ, γ)`. For
`u ∈ Z_p` put

    K_u = {(0,0,x) × (0,0,y) : x, y ∈ R, x − u y ∈ Z_p},     G_u = P / K_u.

1. `G_u` is a finitely generated soluble minimax group of derived length 3. Its finite residual is
   `Z(H × H)/K_u ≅ C_(p^∞)`, central, and `t` acts trivially on it.
2. `G_u` has solvable word problem if and only if `u` is computable.
3. So for every non-computable `u`, `G_u` embeds in no finitely generated group with solvable word
   problem. In particular it embeds in no finitely presented simple group and in no Abels-type host
   whose corner lattice is computable.

4. *(Added 2026-12-16.)* `G_u` embeds in a finitely presented group if and only if `u` is computable.

## Proof

The proof is on the route page `fg-soluble-minimax-unsolvable-word-problem-proof`. In short: the centre coordinate `(x, y)` of a word is trivial in `G_u` exactly when `x − uy ∈ Z_p`, so the
word problem asks for the digits of `u`, and an enumeration of the trivial words finds them too.

## Uncountably many

For fixed `P`, only countably many `K` have `P/K` isomorphic to a given finitely generated group,
since homomorphisms between finitely generated groups are countable. The `K_u` are pairwise
distinct (point 5 of the route). So the `G_u` fall into `2^(ℵ_0)` isomorphism classes, recovering the uncountability
quoted above. Lennox–Robinson p. 104 and Kropholler–Lorensen Prop. 7.12 are presumably of the same
kind; they were not read.

## Lesson for general BH

For non-residually-finite soluble minimax groups, solvability of the word problem is extra data, not
structure.
- The radical is reached from torsion-free sections through `p`-adic functionals such as
  `x − uy`, and their digits are the word problem.
- So the Boone–Higman question for the class is: every such group with solvable word problem, for
  instance `G_u` with `u` computable, embeds in a finitely presented simple group.
  This is now established, by OpenAI's proof of the Boone–Higman conjecture
  (`fg-soluble-minimax-groups-satisfy-boone-higman`).
- Any host family must realize arbitrary computable `p`-adic linking data. Whether hosts whose corners are
  defined over number fields reach computable transcendental `u` is open.
