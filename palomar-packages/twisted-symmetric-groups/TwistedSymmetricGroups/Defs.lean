/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The definitions of `TwistedSymmetricGroups/Challenge.lean`

The block below repeats them byte for byte.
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

end TwistedSymmetricGroups
