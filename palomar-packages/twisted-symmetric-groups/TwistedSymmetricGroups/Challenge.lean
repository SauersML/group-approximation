/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Algebra.Star.TensorProduct
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.RingTheory.Coalgebra.Equiv
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# A finite quantum group that acts on finite sets only trivially

Every finite group acts on itself, so it is a group of permutations. For finite
quantum groups this can fail completely:

1. `twisted_alternatingGroup_acts_trivially`: for every `n ≥ 7` some twist of the
   alternating group `A_n` is a finite quantum group whose only actions on finite
   sets are the trivial ones.
2. `twisted_symmetricGroup_acts_through_sign`: for every `n ≥ 7` some twist of the
   symmetric group `S_n` is a finite quantum group all of whose actions on finite
   sets factor through the sign. It is not a quantum permutation group.
3. `not_banicaBichonCollinsQuestion`: so the answer to the following question is
   no. T. Banica, J. Bichon, B. Collins, *Quantum permutation groups: a survey*,
   arXiv:math/0612724 (2006), Section 15 ("Cocycle twists of the symmetric
   group"), question (2), verbatim:

> Consider a finite quantum group G obtained as a twisting of S_n. Is it true
> that G is a quantum permutation group?

## Vocabulary

Hopf algebras, tensor products, stars and `C*`-algebras are Mathlib's. A finite
quantum group `G` is given by its algebra of functions `H = C(G)`, a Hopf
algebra. For `x` in a Hopf algebra, `ℛ ℂ x` is a way to write
`Δ(x) = ∑ x₁ ⊗ x₂`; no definition below depends on the choice.
[BBC] is the survey; [BBN] is T. Banica, J. Bichon, S. Natale, *Finite quantum
groups and quantum permutation groups*, arXiv:1104.1400 (2011).

* `IsFiniteQuantumGroup`: [BBC], Section 3, "finite Hopf algebra".
* `IsFunctionAlgebra`: [BBC], Section 3, the example `C(G)` for a finite group.
  The definition fixes `C(G)` up to an isomorphism of Hopf algebras.
* `IsTwoCocycle`, `IsConvolutionInverse`, `twistedMul`, `IsTwistOf`: [BBC],
  Section 15, in words, and [BBN], Section 1, with the formula of the product.
  The cocycle identity is the usual one; it is not printed in these two papers.
* `IsMagic`, `IsAction`, `IsQuantumPermutationAlgebra`: [BBC], Sections 1 and 5,
  and [BBN], Section 1, (1.1) and (1.2).

## Scope, mismatches and limitations

* The theorems are about `n ≥ 7` and, for each `n`, about one twist of `A_n` and
  one twist of `S_n`. For `n ≤ 4` the answer to the question is yes, by [BBN],
  Remark 7.5, and [BBC], Section 16. The twist of `A_5` acts faithfully on four
  points ([BBC], Sections 15 and 16). The twists of `S_5`, `A_6` and `S_6` are not
  treated here.
* The question does not say how the star of `C(G)` is related to the twist. Here
  `H` is any finite quantum group whose Hopf algebra is a twist of `C(S_n)`. In
  the proof the star is the star of `C(S_n)` twisted by a unitary cocycle.
* In print the coefficients of an action on `m` points are the images of the
  generators `u i j` of the Hopf algebra `A_s(m)`, which has the relations of a
  magic matrix and `Δ(u i j) = ∑ k, u i k ⊗ u k j`, `ε(u i j) = δ i j`. Elements
  with these properties are the same as a homomorphism of bialgebras from
  `A_s(m)`, and it respects the antipodes by itself. A quantum permutation group
  is one for which such a homomorphism is surjective. The number `m` is free.
* In [BBC] the homomorphisms from `A_s(m)` respect the star. Here they need not,
  so the theorems are at least as strong here as with the star.
* The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* No human expert has reviewed this work; `README.md` and `formalization.yaml`
  say how it was made.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `TwistedSymmetricGroups/Challenge.lean` and `TwistedSymmetricGroups/Solution.lean`)

set_option autoImplicit false

namespace TwistedSymmetricGroups

open Coalgebra
open scoped TensorProduct

/-- `H` is the algebra `C(G)` of a finite quantum group `G`: a finite dimensional
`C*`-algebra with a Hopf algebra structure whose comultiplication `H → H ⊗ H`,
counit `H → ℂ` and antipode `H → H^op` respect the star. (That they are linear,
that the first two are multiplicative and that the antipode reverses products
holds in every Hopf algebra.) -/
structure IsFiniteQuantumGroup (H : Type) [Ring H] [StarRing H] [HopfAlgebra ℂ H]
    [StarModule ℂ H] : Prop where
  /-- the dimension is finite -/
  finite : Module.Finite ℂ H
  /-- the `*`-algebra `H` is a `C*`-algebra -/
  cstar : ∃ (B : Type) (_ : CStarAlgebra B), Nonempty (H ≃⋆ₐ[ℂ] B)
  /-- the comultiplication respects the star -/
  comul_star (a : H) : comul (R := ℂ) (star a) = star (comul (R := ℂ) a)
  /-- the counit respects the star -/
  counit_star (a : H) : counit (R := ℂ) (star a) = star (counit (R := ℂ) a)
  /-- the antipode respects the star -/
  antipode_star (a : H) :
    HopfAlgebra.antipode ℂ (star a) = star (HopfAlgebra.antipode ℂ a)

/-- `A` is the Hopf algebra `C(G)` of the finite group `G`: its elements are the
functions on `G` with the pointwise operations, and `Δ(f)(g, h) = f(g h)`,
`ε(f) = f(1)`, `S(f)(g) = f(g⁻¹)`. -/
def IsFunctionAlgebra (G : Type) [Group G] (A : Type) [Ring A] [HopfAlgebra ℂ A] : Prop :=
  ∃ e : A ≃ₐ[ℂ] (G → ℂ), ∀ f : A,
    (∀ g h, ∑ i ∈ (ℛ ℂ f).index, e ((ℛ ℂ f).left i) g * e ((ℛ ℂ f).right i) h = e f (g * h)) ∧
    counit (R := ℂ) f = e f 1 ∧
    ∀ g, e (HopfAlgebra.antipode ℂ f) g = e f g⁻¹

section Twist

variable {A : Type} [Ring A] [HopfAlgebra ℂ A]

/-- A normalized 2-cocycle `σ` on a Hopf algebra:
`σ(x₁, y₁) σ(x₂ y₂, z) = σ(y₁, z₁) σ(x, y₂ z₂)` and `σ(1, x) = ε(x) = σ(x, 1)`. -/
structure IsTwoCocycle (σ : A →ₗ[ℂ] A →ₗ[ℂ] ℂ) : Prop where
  /-- the cocycle identity -/
  cocycle (x y z : A) :
    ∑ i ∈ (ℛ ℂ x).index, ∑ j ∈ (ℛ ℂ y).index,
      σ ((ℛ ℂ x).left i) ((ℛ ℂ y).left j) * σ ((ℛ ℂ x).right i * (ℛ ℂ y).right j) z =
    ∑ j ∈ (ℛ ℂ y).index, ∑ k ∈ (ℛ ℂ z).index,
      σ ((ℛ ℂ y).left j) ((ℛ ℂ z).left k) * σ x ((ℛ ℂ y).right j * (ℛ ℂ z).right k)
  /-- normalized on the left -/
  one_left (x : A) : σ 1 x = counit (R := ℂ) x
  /-- normalized on the right -/
  one_right (x : A) : σ x 1 = counit (R := ℂ) x

/-- `τ` is the inverse `σ⁻¹` of `σ` for the convolution product:
`σ(x₁, y₁) τ(x₂, y₂) = ε(x) ε(y) = τ(x₁, y₁) σ(x₂, y₂)`. -/
structure IsConvolutionInverse (σ τ : A →ₗ[ℂ] A →ₗ[ℂ] ℂ) : Prop where
  /-- `σ` times `τ` -/
  right (x y : A) :
    ∑ i ∈ (ℛ ℂ x).index, ∑ j ∈ (ℛ ℂ y).index,
      σ ((ℛ ℂ x).left i) ((ℛ ℂ y).left j) * τ ((ℛ ℂ x).right i) ((ℛ ℂ y).right j) =
    counit (R := ℂ) x * counit (R := ℂ) y
  /-- `τ` times `σ` -/
  left (x y : A) :
    ∑ i ∈ (ℛ ℂ x).index, ∑ j ∈ (ℛ ℂ y).index,
      τ ((ℛ ℂ x).left i) ((ℛ ℂ y).left j) * σ ((ℛ ℂ x).right i) ((ℛ ℂ y).right j) =
    counit (R := ℂ) x * counit (R := ℂ) y

/-- The twisted product `σ(x₁, y₁) σ⁻¹(x₃, y₃) x₂ y₂` of `x` and `y`, with `τ`
for `σ⁻¹`. First `Δ(x) = ∑ x₁ ⊗ x'`, then `Δ(x') = ∑ x₂ ⊗ x₃`. -/
noncomputable def twistedMul (σ τ : A →ₗ[ℂ] A →ₗ[ℂ] ℂ) (x y : A) : A :=
  ∑ i ∈ (ℛ ℂ x).index, ∑ j ∈ (ℛ ℂ y).index,
    ∑ k ∈ (ℛ ℂ ((ℛ ℂ x).right i)).index, ∑ l ∈ (ℛ ℂ ((ℛ ℂ y).right j)).index,
      (σ ((ℛ ℂ x).left i) ((ℛ ℂ y).left j) *
        τ ((ℛ ℂ ((ℛ ℂ x).right i)).right k) ((ℛ ℂ ((ℛ ℂ y).right j)).right l)) •
      ((ℛ ℂ ((ℛ ℂ x).right i)).left k * (ℛ ℂ ((ℛ ℂ y).right j)).left l)

variable (A) in
/-- The Hopf algebra `H` is a twist `A^σ` of the Hopf algebra `A`: there are a
normalized 2-cocycle `σ` on `A` with a convolution inverse and an isomorphism of
coalgebras `x ↦ [x]` from `A` to `H` with `[1] = 1` and
`[x] [y] = σ(x₁, y₁) σ⁻¹(x₃, y₃) [x₂ y₂]`. -/
def IsTwistOf (H : Type) [Ring H] [HopfAlgebra ℂ H] : Prop :=
  ∃ σ τ : A →ₗ[ℂ] A →ₗ[ℂ] ℂ, IsTwoCocycle σ ∧ IsConvolutionInverse σ τ ∧
    ∃ φ : A ≃ₗc[ℂ] H, φ 1 = 1 ∧ ∀ x y : A, φ x * φ y = φ (twistedMul σ τ x y)

end Twist

/-- `H` is a twist of the Hopf algebra `C(G)` of the finite group `G`. -/
def IsTwistOfGroup (G : Type) [Group G] (H : Type) [Ring H] [HopfAlgebra ℂ H] : Prop :=
  ∃ (A : Type) (_ : Ring A) (_ : HopfAlgebra ℂ A), IsFunctionAlgebra G A ∧ IsTwistOf A H

/-- A magic matrix: the entries of each row and of each column are idempotents
with pairwise products `0` and with sum `1`. -/
structure IsMagic {m : ℕ} {B : Type} [Semiring B] (v : Fin m → Fin m → B) : Prop where
  /-- `v i j * v i k = δ j k v i j` -/
  row (i j k : Fin m) : v i j * v i k = if j = k then v i j else 0
  /-- `v i j * v k j = δ i k v i j` -/
  col (i j k : Fin m) : v i j * v k j = if i = k then v i j else 0
  /-- each row has the sum `1` -/
  row_sum (i : Fin m) : ∑ l, v i l = 1
  /-- each column has the sum `1` -/
  col_sum (i : Fin m) : ∑ l, v l i = 1

/-- An action of the finite quantum group with the algebra `H` on `m` points. It is
given by its coefficients, a magic matrix `u` of elements of `H` with
`Δ(u i j) = ∑ k, u i k ⊗ u k j` and `ε(u i j) = δ i j`. The coaction takes the
function `δ j` on the points to `∑ i, δ i ⊗ u i j`. For an ordinary group of
permutations `u i j` is the function with `u i j (g) = 1` if `g j = i` and `0`
otherwise. -/
structure IsAction {H : Type} [Ring H] [HopfAlgebra ℂ H] {m : ℕ} (u : Fin m → Fin m → H) :
    Prop where
  /-- the relations of a magic matrix -/
  magic : IsMagic u
  /-- the comultiplication -/
  comul_eq (i j : Fin m) : comul (R := ℂ) (u i j) = ∑ k, u i k ⊗ₜ[ℂ] u k j
  /-- the counit -/
  counit_eq (i j : Fin m) : counit (R := ℂ) (u i j) = if i = j then 1 else 0

/-- `H` is the algebra `C(G)` of a quantum permutation group `G`, that is, a
quotient Hopf algebra of `A_s(m)` for some `m`: the coefficients of some action on
a finite set generate `H`. -/
def IsQuantumPermutationAlgebra (H : Type) [Ring H] [HopfAlgebra ℂ H] : Prop :=
  ∃ (m : ℕ) (u : Fin m → Fin m → H), IsAction u ∧
    Algebra.adjoin ℂ (Set.range fun p : Fin m × Fin m => u p.1 p.2) = ⊤

/-- The question: is every finite quantum group that is a twist of a symmetric
group `S_n` a quantum permutation group? -/
def BanicaBichonCollinsQuestion : Prop :=
  ∀ (n : ℕ) (H : Type) [Ring H] [StarRing H] [HopfAlgebra ℂ H] [StarModule ℂ H],
    IsFiniteQuantumGroup H → IsTwistOfGroup (Equiv.Perm (Fin n)) H →
      IsQuantumPermutationAlgebra H

-- END SHARED BLOCK

/-- **A finite quantum group that acts on finite sets only trivially.** For every
`n ≥ 7` there is a finite quantum group that is a twist of the alternating group
`A_n` and all of whose actions on finite sets are trivial: the coefficient `u i j`
is `1` for `i = j` and `0` otherwise, so every point is fixed. -/
theorem twisted_alternatingGroup_acts_trivially (n : ℕ) (hn : 7 ≤ n) :
    ∃ (H : Type) (_ : Ring H) (_ : StarRing H) (_ : HopfAlgebra ℂ H) (_ : StarModule ℂ H),
      IsFiniteQuantumGroup H ∧ IsTwistOfGroup (alternatingGroup (Fin n)) H ∧
        ∀ (m : ℕ) (u : Fin m → Fin m → H), IsAction u →
          ∀ i j, u i j = if i = j then 1 else 0 := by
  sorry

/-- **A twisted symmetric group acts on finite sets only through the sign.** For every
`n ≥ 7` there is a finite quantum group that is a twist of the symmetric group `S_n`
and has a group-like element `s` with `s² = 1` such that the coefficients of every
action on a finite set are combinations of `1` and `s`. In the proof `s` is the sign,
so the even permutations act trivially, and every action comes from the group
`S_n / A_n` of order two. In particular this quantum group is not a quantum
permutation group. -/
theorem twisted_symmetricGroup_acts_through_sign (n : ℕ) (hn : 7 ≤ n) :
    ∃ (H : Type) (_ : Ring H) (_ : StarRing H) (_ : HopfAlgebra ℂ H) (_ : StarModule ℂ H),
      IsFiniteQuantumGroup H ∧ IsTwistOfGroup (Equiv.Perm (Fin n)) H ∧
        (∃ s : H, comul (R := ℂ) s = s ⊗ₜ[ℂ] s ∧ counit (R := ℂ) s = 1 ∧ s * s = 1 ∧
          ∀ (m : ℕ) (u : Fin m → Fin m → H), IsAction u →
            ∀ i j, u i j ∈ Submodule.span ℂ {1, s}) ∧
        ¬ IsQuantumPermutationAlgebra H := by
  sorry

/-- The answer to question (2) in Section 15 of Banica, Bichon and Collins (2006)
is no. -/
theorem not_banicaBichonCollinsQuestion : ¬ BanicaBichonCollinsQuestion := by
  sorry

end TwistedSymmetricGroups
