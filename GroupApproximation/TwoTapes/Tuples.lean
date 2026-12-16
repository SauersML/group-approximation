import GroupApproximation.TwoTapes.Main
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Collapse of unitary tuples

Put unitary matrices of varying sizes in place of a fixed generating set of `2V`.  If every fixed word which
represents the identity of `2V` tends to the identity in normalised Hilbert--Schmidt norm, then so does every generator.
`Collapses` speaks of maps on the whole group; here a word is chosen for every element of the group.
-/

namespace GroupApproximation
namespace TwoTapes

open Filter Topology

/-- The distance of the values of two words is the distance of the value of `v * w⁻¹` from the identity. -/
theorem hsSq_lift_sub {σ : Type} {d : ℕ} (U : σ → Matrix.unitaryGroup (Fin d) ℂ) (v w : FreeGroup σ) :
    hsSq ((FreeGroup.lift U v).1 - (FreeGroup.lift U w).1) = hsSq ((FreeGroup.lift U (v * w⁻¹)).1 - 1) := by
  have h : FreeGroup.lift U v = FreeGroup.lift U (v * w⁻¹) * FreeGroup.lift U w := by
    rw [← map_mul, inv_mul_cancel_right]
  have e : (FreeGroup.lift U v).1 = (FreeGroup.lift U (v * w⁻¹)).1 * (FreeGroup.lift U w).1 := congrArg Subtype.val h
  rw [e, ← hsSq_mul_unitary_right (FreeGroup.lift U w) ((FreeGroup.lift U (v * w⁻¹)).1 - 1), sub_mul, one_mul]

/-- **Collapse of tuples**, for any group which collapses and any family `x` of generators. -/
theorem Collapses.tuple {G : Type*} [Group G] (h : Collapses G) {σ : Type} (x : σ → G)
    (hx : Function.Surjective (FreeGroup.lift x)) (d : ℕ → ℕ) (U : ∀ i, σ → Matrix.unitaryGroup (Fin (d i)) ℂ)
    (hU : ∀ w : FreeGroup σ, FreeGroup.lift x w = 1 →
      Tendsto (fun i ↦ hsSq ((FreeGroup.lift (U i) w).1 - 1)) atTop (𝓝 0)) (s : σ) :
    Tendsto (fun i ↦ hsSq ((U i s).1 - 1)) atTop (𝓝 0) := by
  choose w hw using hx
  have hφ : ∀ a b, Tendsto (fun i ↦ hsSq ((FreeGroup.lift (U i) (w (a * b))).1 -
      (FreeGroup.lift (U i) (w a)).1 * (FreeGroup.lift (U i) (w b)).1)) atTop (𝓝 0) := by
    intro a b
    have h1 := hU (w (a * b) * (w a * w b)⁻¹) (by rw [map_mul, map_inv, map_mul, hw, hw, hw, mul_inv_cancel])
    refine h1.congr fun i ↦ ?_
    have e : (FreeGroup.lift (U i) (w a * w b)).1 =
        (FreeGroup.lift (U i) (w a)).1 * (FreeGroup.lift (U i) (w b)).1 :=
      congrArg Subtype.val (map_mul (FreeGroup.lift (U i)) (w a) (w b))
    rw [← hsSq_lift_sub (U i) (w (a * b)) (w a * w b), e]
  have h2 : Tendsto (fun i ↦ hsSq ((FreeGroup.lift (U i) (w (x s))).1 - 1)) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun i ↦ ha.trans_le (hsSq_nonneg _), fun ε hε ↦ ?_⟩
    obtain ⟨F, δ, hδ, hF⟩ := h (x s) ε hε
    have h3 : ∀ᶠ i in atTop, ∀ a ∈ F, ∀ b ∈ F, hsSq ((FreeGroup.lift (U i) (w (a * b))).1 -
        (FreeGroup.lift (U i) (w a)).1 * (FreeGroup.lift (U i) (w b)).1) ≤ δ :=
      (eventually_all_finset F).2 fun a _ ↦ (eventually_all_finset F).2 fun b _ ↦
        ((tendsto_order.1 (hφ a b)).2 δ hδ).mono fun i hi ↦ hi.le
    exact h3.mono fun i hi ↦ hF (d i) (fun a ↦ FreeGroup.lift (U i) (w a)) hi
  have h4 := hU (FreeGroup.of s * (w (x s))⁻¹) (by simp [hw])
  have h5 := (h4.const_mul 2).add (h2.const_mul 2)
  rw [mul_zero, add_zero] at h5
  refine squeeze_zero (fun i ↦ hsSq_nonneg _) (fun i ↦ ?_) h5
  have e : (U i s).1 = (FreeGroup.lift (U i) (FreeGroup.of s)).1 := by simp
  have h6 := hsSq_add_le ((FreeGroup.lift (U i) (FreeGroup.of s)).1 - (FreeGroup.lift (U i) (w (x s))).1)
    ((FreeGroup.lift (U i) (w (x s))).1 - 1)
  rw [sub_add_sub_cancel] at h6
  rw [e, ← hsSq_lift_sub (U i) (FreeGroup.of s) (w (x s))]
  exact h6

/-- **Every generator tends to the identity.**  Unitary matrices of any sizes `d i` are put in place of a fixed
finite generating set of Brin's group `2V`; every fixed word which represents the identity tends to the identity.
The norm is the square of the normalised Hilbert--Schmidt norm. -/
theorem brinTwoV_generators (S : Finset brinTwoV) (hS : Subgroup.closure (S : Set brinTwoV) = ⊤) (d : ℕ → ℕ)
    (U : ∀ i, S → Matrix.unitaryGroup (Fin (d i)) ℂ)
    (hU : ∀ w : FreeGroup S, FreeGroup.lift (fun s : S ↦ (s : brinTwoV)) w = 1 →
      Tendsto (fun i ↦ hsSq ((FreeGroup.lift (U i) w).1 - 1)) atTop (𝓝 0)) (s : S) :
    Tendsto (fun i ↦ hsSq ((U i s).1 - 1)) atTop (𝓝 0) := by
  refine collapses_brinTwoV.tuple (fun s : S ↦ (s : brinTwoV)) ?_ d U hU s
  rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure, ← hS]
  congr 1
  ext g
  simp

end TwoTapes
end GroupApproximation
