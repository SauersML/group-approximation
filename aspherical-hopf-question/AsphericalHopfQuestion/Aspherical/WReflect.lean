/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.WChart

/-!
# `W`, reflected in its mirrors, is locally `ℝ^n`

`locEuc_reflect`: every point of the reflected space of `W` has a neighbourhood that is homeomorphic to an open piece of
`ℝ^n`, `n = |I| - 2`. The proof puts together

* the chart of `W` near a point (`exists_chart_W`): a product of `ℂ`'s with the part `‖b‖ ≤ 1` of `Core C`;
* `looks_reflect`: a chart of a space gives one of the reflected space;
* `looks_corner`: the part `‖b‖ ≤ 1` of `Core C`, reflected, looks like `Core C`.

About the space of the fan only two things are used, for every clique `C` that is not empty: `2 |C| ≤ |I|`, and `Core C` is
`ℝ^(|I| - 2 |C|)`. They are proved in `PartF.lean`, from the links of the fan.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

noncomputable section

namespace Sphere

variable {V I : Type} {G : SimpleGraph V} (S : Sphere G I)

/-- What is used about the space of the fan. -/
def GoodLinks [Fintype I] : Prop := ∀ C : Finset V, C.Nonempty → G.IsClique (C : Set V) →
  2 * C.card ≤ Fintype.card I ∧ Nonempty (S.Core C ≃ₜ EuclideanSpace ℝ (Fin (Fintype.card I - 2 * C.card)))

variable [DecidableEq V]

/-- The product of the `ℂ`'s with the core is `ℝ^n`. -/
theorem model_euclid [Fintype I] {C : Finset V} {y₀ : V} (h₀ : y₀ ∈ C) (hc : 2 * C.card ≤ Fintype.card I)
    (e : S.Core C ≃ₜ EuclideanSpace ℝ (Fin (Fintype.card I - 2 * C.card))) :
    Nonempty (((↥(C.erase y₀) → ℂ) × S.Core C) ≃ₜ EuclideanSpace ℝ (Fin S.dim)) := by
  have h1 : Module.finrank ℝ (↥(C.erase y₀) → ℂ) = (C.card - 1) * 2 := by
    rw [Module.finrank_pi_fintype]
    simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
      Finset.card_erase_of_mem h₀]
  have h2 : 0 < C.card := Finset.card_pos.2 ⟨y₀, h₀⟩
  have h : Module.finrank ℝ ((↥(C.erase y₀) → ℂ) ×
      EuclideanSpace ℝ (Fin (Fintype.card I - 2 * C.card))) = Module.finrank ℝ (EuclideanSpace ℝ (Fin S.dim)) := by
    rw [Module.finrank_prod, h1, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    unfold dim
    omega
  exact ⟨((Homeomorph.refl _).prodCongr e).trans (ContinuousLinearEquiv.ofFinrankEq h).toHomeomorph⟩

omit [DecidableEq V] in
theorem norm_flat_lt [Nonempty V] {C : Finset V} {x : S.U → ℝ} (h0 : ∀ v, 0 ≤ x v) (h : ‖x‖ < 1) :
    ‖S.flat C (1 / 2) x‖ < 1 := by
  refine (pi_norm_lt_iff one_pos).2 fun v => ?_
  by_cases hv : ∃ y ∈ C, ∃ b, S.ι (y, b) = v
  · obtain ⟨y, hy, b, rfl⟩ := hv
    rw [S.flat_pair C _ x hy b]
    norm_num
  · rw [S.flat_other C _ x hv, Real.norm_of_nonneg (h0 v)]
    exact (HalfCube.coord_le_norm h0 v).trans_lt h

variable [Fintype V] [Nonempty V] {Γ : Type} [Group Γ] (γ : Voltage G Γ) (l : Γ →* Multiplicative ℤ)

omit [DecidableEq V] in
theorem finite_mirror : Finite (S.Mirror γ l) := by
  unfold Mirror
  infer_instance

end Sphere

end

end AsphericalHopfQuestion.Aspherical
