import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# A shortest element commutes with all short elements

In a normed ring the commutator of two units close to `1` is much closer to `1` than either of them
(`exists_norm_commutator_le`). This goes back to H. Zassenhaus (1938).

Let `size` be a function on a group with this property (`IsSize`), and let `Γ` be a subgroup. If `α`
is an element of `Γ` other than `1` whose conjugate by `g` has the smallest size, and this is small,
then `α` commutes with every element of `Γ` whose conjugate by `g` is small (`exists_shortest`). For
the commutator would be shorter than `α`, so it is `1`.
-/

namespace GroupApproximation.Taut.Cusp

section Ring

variable {A : Type*} [NormedRing A]

theorem norm_inv_le {u : Aˣ} (h : ‖(u : A) - 1‖ ≤ 1 / 2) : ‖((u⁻¹ : Aˣ) : A)‖ ≤ 2 * ‖(1 : A)‖ := by
  have h1 : ((u⁻¹ : Aˣ) : A) = 1 - ((u⁻¹ : Aˣ) : A) * ((u : A) - 1) := by
    rw [mul_sub, Units.inv_mul, mul_one, sub_sub_cancel]
  have h2 : ‖((u⁻¹ : Aˣ) : A)‖ ≤ ‖(1 : A)‖ + ‖((u⁻¹ : Aˣ) : A)‖ * ‖(u : A) - 1‖ := by
    conv_lhs => rw [h1]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
  have h3 := mul_le_mul_of_nonneg_left h (norm_nonneg ((u⁻¹ : Aˣ) : A))
  linarith

theorem norm_commutator_le (u v : Aˣ) :
    ‖((u * v * u⁻¹ * v⁻¹ : Aˣ) : A) - 1‖ ≤ 2 * (‖(u : A) - 1‖ * ‖(v : A) - 1‖) *
      (‖((u⁻¹ : Aˣ) : A)‖ * ‖((v⁻¹ : Aˣ) : A)‖) := by
  have h1 : ((u * v * u⁻¹ * v⁻¹ : Aˣ) : A) - 1 =
      (((u : A) - 1) * ((v : A) - 1) - ((v : A) - 1) * ((u : A) - 1)) *
        (((u⁻¹ : Aˣ) : A) * ((v⁻¹ : Aˣ) : A)) := by
    have h2 : ((u : A) - 1) * ((v : A) - 1) - ((v : A) - 1) * ((u : A) - 1) =
        (u : A) * v - v * u := by noncomm_ring
    have h3 : (v : A) * u * (((u⁻¹ : Aˣ) : A) * ((v⁻¹ : Aˣ) : A)) = 1 := by
      rw [mul_assoc, ← mul_assoc (u : A), Units.mul_inv, one_mul, Units.mul_inv]
    rw [h2, sub_mul, h3, Units.val_mul, Units.val_mul, Units.val_mul, mul_assoc]
  rw [h1]
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ (norm_mul_le _ _) (norm_nonneg _) (by positivity))
  refine (norm_sub_le _ _).trans ?_
  have h2 := norm_mul_le ((u : A) - 1) ((v : A) - 1)
  have h3 := norm_mul_le ((v : A) - 1) ((u : A) - 1)
  linarith [mul_comm ‖(u : A) - 1‖ ‖(v : A) - 1‖]

variable (A) in
/-- **The commutator of two units close to `1`** is at most half as far from `1` as the second
one. -/
theorem exists_norm_commutator_le : ∃ ε : ℝ, 0 < ε ∧ ∀ u v : Aˣ, ‖(u : A) - 1‖ ≤ ε →
    ‖(v : A) - 1‖ ≤ ε → ‖((u * v * u⁻¹ * v⁻¹ : Aˣ) : A) - 1‖ ≤ ‖(v : A) - 1‖ / 2 := by
  obtain ⟨n, hn⟩ : ∃ n, n = ‖(1 : A)‖ := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := hn ▸ norm_nonneg _
  refine ⟨1 / (16 * (n ^ 2 + 1)), by positivity, fun u v hu hv => ?_⟩
  have h0 : 1 / (16 * (n ^ 2 + 1)) ≤ 1 / 2 := by
    refine one_div_le_one_div_of_le two_pos ?_
    linarith [sq_nonneg n]
  have h1 := norm_inv_le (hu.trans h0)
  have h2 := norm_inv_le (hv.trans h0)
  rw [← hn] at h1 h2
  have h3 : ‖((u⁻¹ : Aˣ) : A)‖ * ‖((v⁻¹ : Aˣ) : A)‖ ≤ 2 * n * (2 * n) :=
    mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  have hv0 : 0 ≤ ‖(v : A) - 1‖ := norm_nonneg _
  have h4 : 2 * (‖(u : A) - 1‖ * ‖(v : A) - 1‖) ≤
      2 * (1 / (16 * (n ^ 2 + 1)) * ‖(v : A) - 1‖) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu hv0) two_pos.le
  refine (norm_commutator_le u v).trans
    ((mul_le_mul h4 h3 (by positivity) (by positivity)).trans ?_)
  have h5 : 2 * (1 / (16 * (n ^ 2 + 1)) * ‖(v : A) - 1‖) * (2 * n * (2 * n)) =
      n ^ 2 / (n ^ 2 + 1) * (‖(v : A) - 1‖ / 2) := by
    rw [one_div, mul_inv]
    ring
  rw [h5]
  refine mul_le_of_le_one_left (by positivity) ?_
  rw [div_le_one (by positivity)]
  linarith

end Ring

variable {G : Type*} [Group G]

/-- A function on a group that measures the distance to `1`, such that commutators of elements of
size at most `ε` are at most half as large as the second element. -/
structure IsSize (size : G → ℝ) (ε : ℝ) : Prop where
  pos : 0 < ε
  size_pos : ∀ g, g ≠ 1 → 0 < size g
  commutator : ∀ g h, size g ≤ ε → size h ≤ ε → size (g * h * g⁻¹ * h⁻¹) ≤ size h / 2

/-- **A shortest element commutes with all short elements.** -/
theorem IsSize.exists_shortest {size : G → ℝ} {ε : ℝ} (hsize : IsSize size ε) {Γ : Subgroup G}
    {g : G} (hfin : {γ | γ ∈ Γ ∧ size (g⁻¹ * γ * g) ≤ ε}.Finite) {γ₀ : G} (h₀ : γ₀ ∈ Γ)
    (h₁ : γ₀ ≠ 1) (h₂ : size (g⁻¹ * γ₀ * g) ≤ ε) :
    ∃ α ∈ Γ, α ≠ 1 ∧ size (g⁻¹ * α * g) ≤ size (g⁻¹ * γ₀ * g) ∧
      ∀ β ∈ Γ, size (g⁻¹ * β * g) ≤ ε → β * α = α * β := by
  obtain ⟨α, ⟨⟨hαΓ, hαε⟩, hα1⟩, hmin⟩ := Set.exists_min_image
    ({γ | γ ∈ Γ ∧ size (g⁻¹ * γ * g) ≤ ε} \ {1}) (fun γ => size (g⁻¹ * γ * g))
      (hfin.subset Set.sdiff_subset)
      ⟨γ₀, ⟨h₀, h₂⟩, h₁⟩
  have hα1' : α ≠ 1 := hα1
  refine ⟨α, hαΓ, hα1', hmin γ₀ ⟨⟨h₀, h₂⟩, h₁⟩, fun β hβ hβε => ?_⟩
  have hpos : 0 < size (g⁻¹ * α * g) := hsize.size_pos _ fun h => hα1' (by
    have h3 : α = g * (g⁻¹ * α * g) * g⁻¹ := by group
    rw [h3, h, mul_one, mul_inv_cancel])
  have h3 := hsize.commutator _ _ hβε hαε
  have h4 : g⁻¹ * β * g * (g⁻¹ * α * g) * (g⁻¹ * β * g)⁻¹ * (g⁻¹ * α * g)⁻¹ =
      g⁻¹ * (β * α * β⁻¹ * α⁻¹) * g := by group
  rw [h4] at h3
  by_contra h5
  have h6 : β * α * β⁻¹ * α⁻¹ ≠ 1 := fun h => h5 (by
    rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h)
  have h7 := hmin (β * α * β⁻¹ * α⁻¹)
    ⟨⟨Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hβ hαΓ) (Γ.inv_mem hβ)) (Γ.inv_mem hαΓ), by linarith⟩, h6⟩
  linarith

end GroupApproximation.Taut.Cusp
