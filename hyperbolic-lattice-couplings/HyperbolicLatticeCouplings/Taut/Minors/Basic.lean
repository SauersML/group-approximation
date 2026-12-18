/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Minors.Statement
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Norms of minors: products and sums

The elementary rules for `minorNorm k A`, for continuous linear maps between real normed spaces:
products, sums with their mixed terms, powers of the operator norm, continuity in `A`.
The bound for sums is proved by fixing some of the entries of an alternating form: what remains is
an alternating form in the other entries.
-/

set_option autoImplicit false

@[expose] public section

namespace HyperbolicLatticeCouplings.Lib.Taut

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem minorNorm_nonneg (k : ℕ) (A : E →L[ℝ] F) : 0 ≤ minorNorm k A :=
  ContinuousLinearMap.opNorm_nonneg (ContinuousAlternatingMap.compContinuousLinearMapCLM A :
    (F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))

/-- The norm of a pulled back form. -/
theorem norm_pullback_le (k : ℕ) (A : E →L[ℝ] F) (ω : F [⋀^Fin k]→L[ℝ] ℝ) :
    ‖ω.compContinuousLinearMap A‖ ≤ minorNorm k A * ‖ω‖ :=
  ContinuousLinearMap.le_opNorm (ContinuousAlternatingMap.compContinuousLinearMapCLM A :
    (F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ)) ω

/-- The values of a pulled back form. -/
theorem abs_pullback_le (k : ℕ) (A : E →L[ℝ] F) (ω : F [⋀^Fin k]→L[ℝ] ℝ) (x : Fin k → E) :
    |ω fun i => A (x i)| ≤ minorNorm k A * ‖ω‖ * ∏ i, ‖x i‖ :=
  ContinuousAlternatingMap.le_of_opNorm_le (norm_pullback_le k A ω) x

/-- `minorNorm k A` is the best constant in `abs_pullback_le`. -/
theorem minorNorm_le {k : ℕ} {A : E →L[ℝ] F} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (ω : F [⋀^Fin k]→L[ℝ] ℝ) (x : Fin k → E),
      |ω fun i => A (x i)| ≤ c * ‖ω‖ * ∏ i, ‖x i‖) :
    minorNorm k A ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun ω => ?_
  refine ContinuousAlternatingMap.opNorm_le_bound _ (mul_nonneg hc (norm_nonneg _)) fun x => ?_
  exact h ω x

/-- The bound for the values of a pulled back form, for any index set with `k` elements and for a
form given with a bound. -/
theorem abs_pullback_le_of_card {ι : Type*} [Fintype ι] {k : ℕ} (hk : Fintype.card ι = k)
    (A : E →L[ℝ] F) (ω : F [⋀^ι]→ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hω : ∀ z, |ω z| ≤ C * ∏ i, ‖z i‖) (x : ι → E) :
    |ω fun i => A (x i)| ≤ C * minorNorm k A * ∏ i, ‖x i‖ := by
  have e : ι ≃ Fin k := Fintype.equivFinOfCardEq hk
  have h1 : ∀ z : Fin k → F, ‖ω.domDomCongr e z‖ ≤ C * ∏ i, ‖z i‖ := by
    intro z
    rw [← Equiv.prod_comp e fun i => ‖z i‖]
    exact hω (z ∘ e)
  have h2 : ‖(ω.domDomCongr e).mkContinuous C h1‖ ≤ C :=
    AlternatingMap.mkContinuous_norm_le _ hC h1
  have h3 := abs_pullback_le k A ((ω.domDomCongr e).mkContinuous C h1) (x ∘ e.symm)
  have h4 : (ω.domDomCongr e).mkContinuous C h1 (fun i => A ((x ∘ e.symm) i)) =
      ω fun i => A (x i) := by
    change ω ((fun i => A ((x ∘ e.symm) i)) ∘ e) = _
    congr 1
    funext i
    simp
  have h5 : ∏ i, ‖(x ∘ e.symm) i‖ = ∏ i, ‖x i‖ := Equiv.prod_comp e.symm fun i => ‖x i‖
  rw [h4, h5] at h3
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => norm_nonneg _))
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left h2 (minorNorm_nonneg k A)

/-- The bound for products. -/
theorem minorNorm_comp_le (k : ℕ) (A : F →L[ℝ] G) (B : E →L[ℝ] F) :
    minorNorm k (A ∘L B) ≤ minorNorm k A * minorNorm k B := by
  refine minorNorm_le (mul_nonneg (minorNorm_nonneg k A) (minorNorm_nonneg k B)) fun ω x => ?_
  have h := abs_pullback_le k B (ω.compContinuousLinearMap A) x
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => norm_nonneg _))
  calc minorNorm k B * ‖ω.compContinuousLinearMap A‖
      ≤ minorNorm k B * (minorNorm k A * ‖ω‖) :=
        mul_le_mul_of_nonneg_left (norm_pullback_le k A ω) (minorNorm_nonneg k B)
    _ = minorNorm k A * minorNorm k B * ‖ω‖ := by ring

/-- The norm of the `k`-minors is at most the `k`-th power of the operator norm. -/
theorem minorNorm_le_pow (k : ℕ) (A : E →L[ℝ] F) : minorNorm k A ≤ ‖A‖ ^ k := by
  refine minorNorm_le (pow_nonneg (norm_nonneg A) k) fun ω x => ?_
  have h := ω.le_opNorm_mul_prod_of_le (m := fun i => A (x i)) (b := fun i => ‖A‖ * ‖x i‖)
    fun i => A.le_opNorm (x i)
  refine h.trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

@[simp]
theorem minorNorm_zero_left (A : E →L[ℝ] F) : minorNorm 0 A = 1 := by
  refine le_antisymm ((minorNorm_le_pow 0 A).trans_eq (pow_zero _)) ?_
  have h := abs_pullback_le 0 A (ContinuousAlternatingMap.constOfIsEmpty ℝ F (Fin 0) (1 : ℝ))
    fun _ => 0
  rw [ContinuousAlternatingMap.norm_constOfIsEmpty] at h
  simpa using h

theorem minorNorm_one_left (A : E →L[ℝ] F) : minorNorm 1 A = ‖A‖ := by
  refine le_antisymm ((minorNorm_le_pow 1 A).trans_eq (pow_one _)) ?_
  refine A.opNorm_le_bound (minorNorm_nonneg 1 A) fun x => ?_
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℝ (A x)
  have h := abs_pullback_le 1 A (ContinuousAlternatingMap.ofSubsingleton ℝ F ℝ (0 : Fin 1) g)
    fun _ => x
  rw [ContinuousAlternatingMap.norm_ofSubsingleton, Fin.prod_univ_one] at h
  have h1 : |g (A x)| ≤ minorNorm 1 A * ‖g‖ * ‖x‖ := h
  have h2 : g (A x) = ‖A x‖ := by simpa using hgx
  rw [h2, abs_norm] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
  exact mul_le_of_le_one_right (minorNorm_nonneg 1 A) hg

theorem minorNorm_le_one {k : ℕ} {A : E →L[ℝ] F} (hA : ‖A‖ ≤ 1) : minorNorm k A ≤ 1 :=
  (minorNorm_le_pow k A).trans (pow_le_one₀ (norm_nonneg _) hA)

/-- An isometry behind `B` does not change the norm of the minors. -/
theorem minorNorm_isometry_comp (k : ℕ) (e : F ≃ₗᵢ[ℝ] G) (B : E →L[ℝ] F) :
    minorNorm k ((e.toContinuousLinearEquiv : F →L[ℝ] G) ∘L B) = minorNorm k B := by
  have h1 : ‖(e.toContinuousLinearEquiv : F →L[ℝ] G)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]
      exact (e.norm_map x).le
  have h2 : ‖(e.symm.toContinuousLinearEquiv : G →L[ℝ] F)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]
      exact (e.symm.norm_map x).le
  refine le_antisymm ((minorNorm_comp_le k _ B).trans
    (mul_le_of_le_one_left (minorNorm_nonneg k B) (minorNorm_le_one h1))) ?_
  have h3 : B = (e.symm.toContinuousLinearEquiv : G →L[ℝ] F) ∘L
      ((e.toContinuousLinearEquiv : F →L[ℝ] G) ∘L B) := by
    ext x
    exact (e.symm_apply_apply (B x)).symm
  calc minorNorm k B
      = minorNorm k ((e.symm.toContinuousLinearEquiv : G →L[ℝ] F) ∘L
          ((e.toContinuousLinearEquiv : F →L[ℝ] G) ∘L B)) := congrArg (minorNorm k) h3
    _ ≤ minorNorm k ((e.toContinuousLinearEquiv : F →L[ℝ] G) ∘L B) :=
        (minorNorm_comp_le k _ _).trans
          (mul_le_of_le_one_left (minorNorm_nonneg _ _) (minorNorm_le_one h2))

/-- An isometry in front of `A` does not change the norm of the minors. -/
theorem minorNorm_comp_isometry (k : ℕ) (A : F →L[ℝ] G) (e : E ≃ₗᵢ[ℝ] F) :
    minorNorm k (A ∘L (e.toContinuousLinearEquiv : E →L[ℝ] F)) = minorNorm k A := by
  have h1 : ‖(e.toContinuousLinearEquiv : E →L[ℝ] F)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]
      exact (e.norm_map x).le
  have h2 : ‖(e.symm.toContinuousLinearEquiv : F →L[ℝ] E)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]
      exact (e.symm.norm_map x).le
  refine le_antisymm ((minorNorm_comp_le k A _).trans
    (mul_le_of_le_one_right (minorNorm_nonneg k A) (minorNorm_le_one h1))) ?_
  have h3 : A = (A ∘L (e.toContinuousLinearEquiv : E →L[ℝ] F)) ∘L
      (e.symm.toContinuousLinearEquiv : F →L[ℝ] E) := by
    ext x
    exact congrArg A (e.apply_symm_apply x).symm
  calc minorNorm k A
      = minorNorm k ((A ∘L (e.toContinuousLinearEquiv : E →L[ℝ] F)) ∘L
          (e.symm.toContinuousLinearEquiv : F →L[ℝ] E)) := congrArg (minorNorm k) h3
    _ ≤ minorNorm k (A ∘L (e.toContinuousLinearEquiv : E →L[ℝ] F)) :=
        (minorNorm_comp_le k _ _).trans
          (mul_le_of_le_one_right (minorNorm_nonneg _ _) (minorNorm_le_one h2))

/-- `minorNorm k A` depends continuously on `A`. -/
theorem continuous_minorNorm (k : ℕ) : Continuous fun A : E →L[ℝ] F => minorNorm k A := by
  have h : Continuous fun A : E →L[ℝ] F =>
      (ContinuousAlternatingMap.compContinuousLinearMapCLM A :
        (F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ)) :=
    ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM
  have hn := continuous_norm (E := (F [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))
  have h1 := hn.comp h
  exact h1

section Mixed

variable {ι : Type*} [DecidableEq ι]

/-- An alternating form in the entries of `s`, when the other entries are fixed. -/
private noncomputable def fixOutside (ω : F [⋀^ι]→ₗ[ℝ] ℝ) (s : Finset ι) (v : ι → F) :
    F [⋀^{i // i ∈ s}]→ₗ[ℝ] ℝ where
  toMultilinearMap := ω.toMultilinearMap.domDomRestrict (fun i => i ∈ s) fun i => v i
  map_eq_zero_of_eq' := by
    intro z i j h hij
    have e : ∀ l : {i // i ∈ s}, (if h : (l : ι) ∈ s then z ⟨l, h⟩ else v l) = z l :=
      fun l => dite_eq_left l.2
    change ω (fun l => if h : l ∈ s then z ⟨l, h⟩ else v l) = 0
    exact ω.map_eq_zero_of_eq _ ((e i).trans (h.trans (e j).symm)) fun h => hij (Subtype.ext h)

private theorem fixOutside_apply (ω : F [⋀^ι]→ₗ[ℝ] ℝ) (s : Finset ι) (v : ι → F)
    (z : {i // i ∈ s} → F) :
    fixOutside ω s v z = ω fun l => if h : l ∈ s then z ⟨l, h⟩ else v l := rfl

/-- If a form is bounded in the entries of `s`, then so is the form with `A` put into them. -/
theorem abs_piecewise_le [Fintype ι] (ω : F [⋀^ι]→ₗ[ℝ] ℝ) (A : E →L[ℝ] F) (s : Finset ι)
    (x : ι → E) (v : ι → F) {C : ℝ} (hC : 0 ≤ C)
    (hω : ∀ z : ι → F, (∀ i, i ∉ s → z i = v i) → |ω z| ≤ C * ∏ i ∈ s, ‖z i‖) :
    |ω (s.piecewise (fun i => A (x i)) v)| ≤ C * minorNorm s.card A * ∏ i ∈ s, ‖x i‖ := by
  have key : ∀ z : {i // i ∈ s} → F, |fixOutside ω s v z| ≤ C * ∏ i, ‖z i‖ := by
    intro z
    have h := hω (fun l => if h : l ∈ s then z ⟨l, h⟩ else v l) fun i hi => dite_eq_right hi
    have e : ∏ i ∈ s, ‖(fun l => if h : l ∈ s then z ⟨l, h⟩ else v l) i‖ = ∏ i, ‖z i‖ := by
      rw [← Finset.prod_coe_sort s]
      exact Finset.prod_congr rfl fun i _ => congrArg norm (dite_eq_left i.2)
    rw [e] at h
    rwa [fixOutside_apply]
  have h := abs_pullback_le_of_card (Fintype.card_coe s) A (fixOutside ω s v) hC key fun i => x i
  have e : fixOutside ω s v (fun i => A (x i)) = ω (s.piecewise (fun i => A (x i)) v) := by
    rw [fixOutside_apply]
    congr 1
  rw [e, Finset.prod_coe_sort s fun i => ‖x i‖] at h
  exact h

end Mixed

/-- A mixed term: `A` stands in the entries of `s` and `B` in the others. -/
theorem abs_mixed_le {k : ℕ} (ω : F [⋀^Fin k]→L[ℝ] ℝ) (A B : E →L[ℝ] F) (s : Finset (Fin k))
    (x : Fin k → E) :
    |ω (s.piecewise (fun i => A (x i)) fun i => B (x i))| ≤
      ‖ω‖ * (minorNorm s.card A * minorNorm (k - s.card) B) * ∏ i, ‖x i‖ := by
  have hs : sᶜ.card = k - s.card := by rw [Finset.card_compl, Fintype.card_fin]
  have pn : ∀ (t : Finset (Fin k)) (y : Fin k → ℝ), (∀ i, 0 ≤ y i) → 0 ≤ ∏ i ∈ t, y i :=
    fun t y hy => Finset.prod_nonneg fun i _ => hy i
  have hC : 0 ≤ ‖ω‖ * minorNorm sᶜ.card B * ∏ i ∈ sᶜ, ‖x i‖ :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (minorNorm_nonneg _ _)) (pn _ _ fun i => norm_nonneg _)
  have outer : ∀ z : Fin k → F, (∀ i, i ∉ s → z i = B (x i)) →
      |ω.toAlternatingMap z| ≤
        ‖ω‖ * minorNorm sᶜ.card B * (∏ i ∈ sᶜ, ‖x i‖) * ∏ i ∈ s, ‖z i‖ := by
    intro z hz
    have inner : ∀ w : Fin k → F, (∀ i, i ∉ sᶜ → w i = z i) →
        |ω.toAlternatingMap w| ≤ ‖ω‖ * (∏ i ∈ s, ‖z i‖) * ∏ i ∈ sᶜ, ‖w i‖ := by
      intro w hw
      have h : |ω.toAlternatingMap w| ≤ ‖ω‖ * ∏ i, ‖w i‖ := ω.le_opNorm w
      have e : ∏ i ∈ s, ‖w i‖ = ∏ i ∈ s, ‖z i‖ :=
        Finset.prod_congr rfl fun i hi => by rw [hw i (by simpa using hi)]
      rw [← Finset.prod_mul_prod_compl s, e] at h
      exact h.trans_eq (by ring)
    have h := abs_piecewise_le ω.toAlternatingMap B sᶜ x z
      (mul_nonneg (norm_nonneg _) (pn _ _ fun i => norm_nonneg _)) inner
    have e : sᶜ.piecewise (fun i => B (x i)) z = z := by
      funext i
      by_cases hi : i ∈ s
      · simp [hi]
      · simp [hi, hz i hi]
    rw [e] at h
    exact h.trans_eq (by ring)
  have h := abs_piecewise_le ω.toAlternatingMap A s x (fun i => B (x i)) hC outer
  refine h.trans_eq ?_
  rw [← Finset.prod_mul_prod_compl s, hs]
  ring

/-- The bound for sums. -/
theorem minorNorm_add_le (k : ℕ) (A B : E →L[ℝ] F) :
    minorNorm k (A + B) ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (minorNorm j A * minorNorm (k - j) B) := by
  have nn : ∀ j, 0 ≤ minorNorm j A * minorNorm (k - j) B :=
    fun j => mul_nonneg (minorNorm_nonneg _ _) (minorNorm_nonneg _ _)
  refine minorNorm_le (Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (nn j))
    fun ω x => ?_
  have e : ω (fun i => (A + B) (x i)) =
      ∑ s : Finset (Fin k), ω (s.piecewise (fun i => A (x i)) fun i => B (x i)) :=
    ω.toMultilinearMap.map_add_univ (fun i => A (x i)) fun i => B (x i)
  have e2 : ∑ s : Finset (Fin k), minorNorm s.card A * minorNorm (k - s.card) B =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (minorNorm j A * minorNorm (k - j) B) := by
    have h := Finset.sum_powerset_apply_card
      (fun j => minorNorm j A * minorNorm (k - j) B) (x := (Finset.univ : Finset (Fin k)))
    rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h
    rw [h]
    exact Finset.sum_congr rfl fun j _ => nsmul_eq_mul _ _
  rw [e, ← e2]
  calc |∑ s : Finset (Fin k), ω (s.piecewise (fun i => A (x i)) fun i => B (x i))|
      ≤ ∑ s : Finset (Fin k), |ω (s.piecewise (fun i => A (x i)) fun i => B (x i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : Finset (Fin k),
        ‖ω‖ * (minorNorm s.card A * minorNorm (k - s.card) B) * ∏ i, ‖x i‖ :=
        Finset.sum_le_sum fun s _ => abs_mixed_le ω A B s x
    _ = (∑ s : Finset (Fin k), minorNorm s.card A * minorNorm (k - s.card) B) * ‖ω‖ *
        ∏ i, ‖x i‖ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring

variable (E F G)

theorem minorsOfProduct : MinorsOfProduct E F G := minorNorm_comp_le

theorem minorsOfSum : MinorsOfSum E F := minorNorm_add_le

end HyperbolicLatticeCouplings.Lib.Taut
