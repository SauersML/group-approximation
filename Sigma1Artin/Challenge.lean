/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.PresentedGroup

/-!
# Kochloukova's even Artin group on four vertices: the kernel is finitely generated

D. H. Kochloukova, *On the Bieri-Neumann-Strebel-Renz Σ¹-invariant of even
Artin groups*, arXiv:2009.14269v1 (29 September 2020), Section 7 ("Some
examples"), example 1; published in Pacific J. Math. 312 (2021), 149-169.
Verbatim, with the formulas typed in Unicode:

> Let Γ be a graph with vertices V ∪ W, where V = {v, s}, W = {u, w}, all
> vertices are linked by an edge and 2m_{xy} denotes the label of the edge that
> links x and y. We set
> m_{v,s} = m_{u,w} = 1, m_{u,v} = m_{v,w} = m_{w,s} = 2, m_{s,u} = 3.
> Consider the character χ : G = G_Γ → ℝ that sends V to 1 and W to -1. Let χ̄
> be the character of G/G'' induced by χ and χ₀ be the character of G/G'
> induced by χ. We will show that Ker(χ̄) is finitely generated though the
> Σ¹-Conjecture for Artin groups predicts that [χ], [-χ] ∉ Σ¹(G), hence if this
> prediction holds Ker(χ) is not finitely generated but we do not know whether
> this is the case. Justifying this by concrete calculation is surprisingly
> hard.

The theorem `kochloukova_kernel_fg` below decides the point left open there:
`Ker(χ)` **is** finitely generated.

## Vocabulary

Free groups, presented groups, kernels and finite generation of a subgroup
(`Subgroup.FG`) are Mathlib's. Three things are defined here.

* `EvenArtinGroup m` is the Artin group of a complete graph all of whose labels
  are even, the edge between `x` and `y` having the label `2 * m x y`. The Artin
  relation of an edge with label `n` says that the alternating words
  `x y x y ...` and `y x y x ...` with `n` letters are equal. For `n = 2 * m x y`
  it reads `(x y) ^ (m x y) = (y x) ^ (m x y)`.
* `Vertex` and `halfLabel q` are the graph of the example; `halfLabel q` gives
  the numbers `m_{xy}`, with `m_{s,u} = q`. The example is `q = 3`.
* `weight` is the prescribed value of the character on each vertex.

A character `G → ℝ` is a homomorphism from `G` to the additive group of the real
numbers, written `G →* Multiplicative ℝ`.

## Scope, mismatches and limitations

* A character is determined by its values on the vertices, so the character in
  the theorem is exactly the one of the example. That it exists is part of the
  conclusion.
* `kochloukova_kernel_fg_of_odd` is the same statement with the label `6`
  replaced by `2 * q` for an arbitrary odd `q`. It is not asked in the paper.
  For `q = 1` that label is `2`, the conjecture itself predicts finite
  generation, and the case was known. For even `q` the kernel is not finitely
  generated, by known results, so the hypothesis cannot be dropped.
* Consequence, **not** formalized: the example refutes the Σ¹-conjecture for
  Artin groups, which predicts `[χ], [-χ] ∉ Σ¹(G)`. By the theorem of Bieri,
  Neumann and Strebel, the kernel of a character with image `ℤ` is finitely
  generated only if `[χ]` and `[-χ]` both lie in `Σ¹(G)`. No Σ-invariant is
  defined in this file.
* `m` is not assumed symmetric in `EvenArtinGroup`; in general both the relation
  for `(x, y)` and the one for `(y, x)` are imposed. The numbers `halfLabel q`
  are symmetric, so here the two say the same. The diagonal values are never used.
* The axioms permitted in the proof are `propext`, `Classical.choice` and
  `Quot.sound`.
* No human expert has reviewed this work; see `README.md` and
  `formalization.yaml` for how it was made.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `Sigma1Artin/Challenge.lean` and `Sigma1Artin/Solution.lean`)

set_option autoImplicit false

namespace Sigma1Artin

/-- The relators of the even Artin group of the complete graph on `V` whose edge
between `x` and `y` has the label `2 * m x y`: the relation
`(x * y) ^ m x y = (y * x) ^ m x y` for every two different vertices. -/
def evenArtinRels {V : Type*} (m : V → V → ℕ) : Set (FreeGroup V) :=
  {r | ∃ x y : V, x ≠ y ∧
    r = (FreeGroup.of x * FreeGroup.of y) ^ m x y *
      ((FreeGroup.of y * FreeGroup.of x) ^ m x y)⁻¹}

/-- The even Artin group of the complete graph on `V` with the labels `2 * m x y`:
one generator for each vertex, and the Artin relation of each edge. -/
abbrev EvenArtinGroup {V : Type*} (m : V → V → ℕ) : Type _ :=
  PresentedGroup (evenArtinRels m)

/-- The four vertices of the example: `V = {v, s}` and `W = {u, w}`. -/
inductive Vertex
  | v
  | s
  | u
  | w

/-- Half the label of each edge of the example: `m_{v,s} = m_{u,w} = 1`,
`m_{s,u} = q`, and `m_{u,v} = m_{v,w} = m_{w,s} = 2`. The paper has `q = 3`.
The last line also gives the diagonal the value `2`, which is never used. -/
def halfLabel (q : ℕ) : Vertex → Vertex → ℕ
  | .v, .s => 1
  | .s, .v => 1
  | .u, .w => 1
  | .w, .u => 1
  | .s, .u => q
  | .u, .s => q
  | _, _ => 2

/-- The value of the character on each vertex: `1` on `V = {v, s}` and `-1` on
`W = {u, w}`. -/
def weight : Vertex → ℤ
  | .v => 1
  | .s => 1
  | .u => -1
  | .w => -1

-- END SHARED BLOCK

/-- **The kernel in Kochloukova's example is finitely generated.** The even Artin
group of her graph has a character `χ` to the real numbers with the value `1` on
`v` and `s` and the value `-1` on `u` and `w`, and `Ker(χ)` is finitely
generated. -/
theorem kochloukova_kernel_fg :
    ∃ χ : EvenArtinGroup (halfLabel 3) →* Multiplicative ℝ,
      (∀ x : Vertex, χ (PresentedGroup.of x) = Multiplicative.ofAdd (weight x : ℝ)) ∧
        χ.ker.FG := by
  sorry

/-- The same for the label `2 * q` in place of `6`, for every odd `q`. -/
theorem kochloukova_kernel_fg_of_odd (q : ℕ) (hq : Odd q) :
    ∃ χ : EvenArtinGroup (halfLabel q) →* Multiplicative ℝ,
      (∀ x : Vertex, χ (PresentedGroup.of x) = Multiplicative.ofAdd (weight x : ℝ)) ∧
        χ.ker.FG := by
  sorry

end Sigma1Artin
