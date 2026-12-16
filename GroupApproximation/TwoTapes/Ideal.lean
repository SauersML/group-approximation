import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Bounded families of matrices modulo a star ideal

* `BoundedFamilies n` is the star algebra of families `(x i)`, `x i` a square complex matrix indexed by
  the finite type `n i`, with one common bound on the operator norms.
* `StarIdeal A` is a two-sided ideal of a star ring, closed under the star.  Nothing else is asked for:
  no closure in any norm.  The improper ideal is allowed; its quotient is the zero ring.
* `J.Quot` is the quotient star ring, so that `unitary J.Quot` is the unitary group of the quotient.
* `NoImitation G` says that every homomorphism from `G` to such a unitary group is trivial.
-/

namespace GroupApproximation
namespace TwoTapes

open scoped Matrix.Norms.L2Operator

noncomputable section

universe u v

section Bounded

/-- The identity has operator norm at most one, also in size zero. -/
theorem norm_one_matrix_le {n : Type*} [Fintype n] [DecidableEq n] :
    ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by simp

/-- A unitary matrix has operator norm at most one, also in size zero. -/
theorem norm_unitary_le {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : ‖U‖ ≤ 1 := by
  have h := CStarRing.norm_mem_unitary_mul (1 : Matrix n n ℂ) hU
  rw [mul_one] at h
  rw [h]
  exact norm_one_matrix_le

variable {I : Type*} (n : I → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]

/-- The families of square complex matrices of any finite sizes which are bounded in operator norm. -/
def BoundedFamilies : StarSubalgebra ℂ (∀ i, Matrix (n i) (n i) ℂ) where
  carrier := {x | ∃ C : ℝ, ∀ i, ‖x i‖ ≤ C}
  mul_mem' := by
    rintro x y ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨|C| * |D|, fun i ↦ (norm_mul_le (x i) (y i)).trans ?_⟩
    exact mul_le_mul ((hC i).trans (le_abs_self C)) ((hD i).trans (le_abs_self D))
      (norm_nonneg _) (abs_nonneg _)
  add_mem' := by
    rintro x y ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun i ↦ (norm_add_le (x i) (y i)).trans (add_le_add (hC i) (hD i))⟩
  algebraMap_mem' := by
    intro r
    refine ⟨‖r‖, fun i ↦ ?_⟩
    rw [Pi.algebraMap_apply, Algebra.algebraMap_eq_smul_one]
    refine (norm_smul_le r (1 : Matrix (n i) (n i) ℂ)).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg r) norm_one_matrix_le
  star_mem' := by
    rintro x ⟨C, hC⟩
    refine ⟨C, fun i ↦ ?_⟩
    rw [Pi.star_apply, Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]
    exact hC i

variable {n}

theorem mem_boundedFamilies {x : ∀ i, Matrix (n i) (n i) ℂ} :
    x ∈ BoundedFamilies n ↔ ∃ C : ℝ, ∀ i, ‖x i‖ ≤ C := Iff.rfl

/-- The coordinate of a bounded family, as a ring homomorphism. -/
def coord (i : I) : BoundedFamilies n →+* Matrix (n i) (n i) ℂ :=
  (Pi.evalRingHom (fun i ↦ Matrix (n i) (n i) ℂ) i).comp
    (BoundedFamilies n).toSubalgebra.val.toRingHom

@[simp] theorem coord_apply (i : I) (x : BoundedFamilies n) : coord i x = x.1 i := rfl

theorem bounded_ext {x y : BoundedFamilies n} (h : ∀ i, x.1 i = y.1 i) : x = y :=
  Subtype.ext (funext h)

@[simp] theorem star_coord (i : I) (x : BoundedFamilies n) : (star x).1 i = star (x.1 i) := rfl

end Bounded

/-- A two-sided ideal of a star ring which is closed under the star. -/
structure StarIdeal (A : Type*) [Ring A] [StarRing A] where
  /-- The underlying left ideal. -/
  toIdeal : Ideal A
  isTwoSided : toIdeal.IsTwoSided
  star_mem : ∀ {a : A}, a ∈ toIdeal → star a ∈ toIdeal

namespace StarIdeal

attribute [instance] StarIdeal.isTwoSided

variable {A : Type*} [Ring A] [StarRing A] (J : StarIdeal A)

/-- The quotient of a star ring by a two-sided star ideal. -/
def Quot : Type _ := A ⧸ J.toIdeal

instance : Ring J.Quot := inferInstanceAs (Ring (A ⧸ J.toIdeal))

/-- The class of an element. -/
def proj : A →+* J.Quot := Ideal.Quotient.mk J.toIdeal

theorem proj_surjective : Function.Surjective J.proj := Ideal.Quotient.mk_surjective

theorem proj_eq_iff {a b : A} : J.proj a = J.proj b ↔ a - b ∈ J.toIdeal := Ideal.Quotient.eq

theorem proj_eq_zero_iff {a : A} : J.proj a = 0 ↔ a ∈ J.toIdeal := Ideal.Quotient.eq_zero_iff_mem

/-- The star of a class is the class of the star. -/
instance : Star J.Quot where
  star := Quotient.lift (fun a : A ↦ J.proj (star a)) fun a b hab ↦ by
    have h : a - b ∈ J.toIdeal := (Submodule.quotientRel_def _).mp hab
    refine J.proj_eq_iff.mpr ?_
    rw [← star_sub]
    exact J.star_mem h

@[simp] theorem star_proj (a : A) : star (J.proj a) = J.proj (star a) := rfl

instance : StarRing J.Quot where
  star_involutive := by
    intro x
    obtain ⟨a, rfl⟩ := J.proj_surjective x
    rw [star_proj, star_proj, star_star]
  star_mul := by
    intro x y
    obtain ⟨a, rfl⟩ := J.proj_surjective x
    obtain ⟨b, rfl⟩ := J.proj_surjective y
    rw [← map_mul, star_proj, star_proj, star_proj, star_mul, map_mul]
  star_add := by
    intro x y
    obtain ⟨a, rfl⟩ := J.proj_surjective x
    obtain ⟨b, rfl⟩ := J.proj_surjective y
    rw [← map_add, star_proj, star_proj, star_proj, star_add, map_add]

/-- **Asymptotic homomorphisms.**  A map from a group to unitary elements which is multiplicative
modulo the ideal gives a homomorphism to the unitary group of the quotient. -/
def homOfMulMod {G : Type*} [Group G] (Φ : G → A) (h₁ : ∀ g, star (Φ g) * Φ g = 1)
    (h₂ : ∀ g, Φ g * star (Φ g) = 1)
    (hmul : ∀ g h, Φ (g * h) - Φ g * Φ h ∈ J.toIdeal) : G →* unitary J.Quot :=
  MonoidHom.mk' (fun g ↦ ⟨J.proj (Φ g), by
    rw [Unitary.mem_iff, star_proj, ← map_mul, ← map_mul, h₁, h₂, map_one]
    exact ⟨rfl, rfl⟩⟩) fun g h ↦ Subtype.ext <| by
      show J.proj (Φ (g * h)) = J.proj (Φ g) * J.proj (Φ h)
      rw [← map_mul]
      exact J.proj_eq_iff.mpr (hmul g h)

@[simp] theorem coe_homOfMulMod {G : Type*} [Group G] (Φ : G → A)
    (h₁ : ∀ g, star (Φ g) * Φ g = 1) (h₂ : ∀ g, Φ g * star (Φ g) = 1)
    (hmul : ∀ g h, Φ (g * h) - Φ g * Φ h ∈ J.toIdeal) (g : G) :
    (J.homOfMulMod Φ h₁ h₂ hmul g : J.Quot) = J.proj (Φ g) := rfl

/-- The homomorphism of `homOfMulMod`, with its kernel read in the ideal. -/
theorem exists_hom {G : Type*} [Group G] (Φ : G → A) (h₁ : ∀ g, star (Φ g) * Φ g = 1)
    (h₂ : ∀ g, Φ g * star (Φ g) = 1) (hmul : ∀ g h, Φ (g * h) - Φ g * Φ h ∈ J.toIdeal) :
    ∃ ρ : G →* unitary J.Quot, ∀ g, ρ g = 1 → Φ g - 1 ∈ J.toIdeal := by
  refine ⟨J.homOfMulMod Φ h₁ h₂ hmul, fun g hg ↦ J.proj_eq_iff.mp ?_⟩
  rw [map_one]
  exact congrArg Subtype.val hg

end StarIdeal

/-- **No finite matrix imitation.**  Every homomorphism from `G` to the unitary group of the bounded
matrix families modulo a two-sided star ideal is trivial, for every index set, all finite sizes and
every such ideal.  Properness of the ideal is not required. -/
def NoImitation (G : Type u) [Group G] : Prop :=
  ∀ (I : Type v) (n : I → Type) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (J : StarIdeal (BoundedFamilies n)) (ρ : G →* unitary J.Quot), ρ = 1

end

end TwoTapes
end GroupApproximation
