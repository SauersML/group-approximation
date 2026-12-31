/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Whitney.Homotopy

/-!
# Local bounds for the cone operators and the Whitney operators, and their equivariance
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open ContinuousAlternatingMap MeasureTheory Finset
open scoped ContDiff

namespace RankOneMERigidity.Lib.Whitney

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The output in degree `n` is bounded on compact sets by the input in degree `n + s`. -/
def Tame (s : ℕ) (T : Graded E → Graded E) : Prop :=
  ∀ (n : ℕ) (A : Set E), IsCompact A → ∃ B : Set E, IsCompact B ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ b : Graded E, Smooth b → ∀ M : ℝ, (∀ z ∈ B, ‖b (n + s) z‖ ≤ M) → ∀ z ∈ A, ‖T b n z‖ ≤ C * M

theorem tame_id : Tame 0 (id : Graded E → Graded E) := fun _ A hA =>
  ⟨A, hA, 1, zero_le_one, fun _ _ M h z hz => (h z hz).trans_eq (one_mul M).symm⟩

theorem Tame.comp {s t : ℕ} {T U : Graded E → Graded E} (hT : Tame s T) (hU : Tame t U)
    (hs : ∀ b, Smooth b → Smooth (U b)) : Tame (s + t) (T ∘ U) := by
  intro n A hA
  obtain ⟨B, hB, C, hC, h⟩ := hT n A hA
  obtain ⟨B', hB', C', hC', h'⟩ := hU (n + s) B hB
  refine ⟨B', hB', C * C', mul_nonneg hC hC', fun b hb M hM z hz => ?_⟩
  rw [mul_assoc]
  refine h (U b) (hs b hb) (C' * M) (fun w hw => h' b hb M (fun y hy => ?_) w hw) z hz
  rw [Nat.add_assoc]
  exact hM y hy

theorem norm_cone0_le {q : ℕ} {a : Field E (q + 1)} {z : E} {M : ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖a (t • z)‖ ≤ M) : ‖cone0 a z‖ ≤ M * ‖z‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (h 0 ⟨le_rfl, zero_le_one⟩)
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := M * ‖z‖) (f := fun t : ℝ => t ^ q • (a (t • z)).curryLeft z) fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_nonneg ht.1.le]
      have h2 : ‖(a (t • z)).curryLeft z‖ ≤ M * ‖z‖ := by
        refine ((a (t • z)).curryLeft.le_opNorm z).trans ?_
        rw [norm_curryLeft]
        exact mul_le_mul_of_nonneg_right (h t ht') (norm_nonneg _)
      exact (mul_le_mul (pow_le_one₀ ht.1.le ht.2) h2 (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
  unfold cone0
  refine h1.trans_eq ?_
  rw [sub_zero, abs_one, mul_one]

theorem norm_pullF_le {n : ℕ} (g : E → E) (a : Field E n) (z : E) :
    ‖pullF g a z‖ ≤ ‖a (g z)‖ * ‖fderiv ℝ g z‖ ^ n := by
  refine (norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Fintype.card_fin]

theorem exists_bound_fderiv {g : E → E} (hg : ContDiff ℝ ∞ g) {A : Set E} (hA : IsCompact A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ A, ‖fderiv ℝ g z‖ ≤ C := by
  obtain ⟨C, hC⟩ := hA.exists_bound_of_continuousOn
    (hg.continuous_fderiv (by simp)).continuousOn
  exact ⟨max C 0, le_max_right _ _, fun z hz => (hC z hz).trans (le_max_left _ _)⟩

theorem tame_K (g : Diffeo E) : Tame 1 (K g) := by
  intro n A hA
  -- the star of the preimage
  set A₁ : Set E := g.inv '' A with hA₁
  have hA₁c : IsCompact A₁ := hA.image g.smooth_inv.continuous
  set A₂ : Set E := (fun p : ℝ × E => p.1 • p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ A₁) with hA₂
  have hA₂c : IsCompact A₂ := (isCompact_Icc.prod hA₁c).image continuous_smul
  obtain ⟨R, hR⟩ := hA₁c.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨c₁, hc₁, h₁⟩ := exists_bound_fderiv g.smooth_inv hA
  obtain ⟨c₂, hc₂, h₂⟩ := exists_bound_fderiv g.smooth hA₂c
  refine ⟨g.toFun '' A₂, hA₂c.image g.smooth.continuous,
    c₂ ^ (n + 1) * max R 0 * c₁ ^ n, mul_nonneg (mul_nonneg (pow_nonneg hc₂ _)
      (le_max_right _ _)) (pow_nonneg hc₁ _), fun b _ M hM z hz => ?_⟩
  have hz₁ : g.inv z ∈ A₁ := Set.mem_image_of_mem _ hz
  have hstar : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • g.inv z ∈ A₂ := fun t ht =>
    ⟨(t, g.inv z), ⟨ht, hz₁⟩, rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (Set.mem_image_of_mem _
    (hstar 0 ⟨le_rfl, zero_le_one⟩)))
  have h3 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖pullF g.toFun (b (n + 1)) (t • g.inv z)‖ ≤
      M * c₂ ^ (n + 1) := by
    intro t ht
    refine (norm_pullF_le _ _ _).trans (mul_le_mul ?_ ?_ (pow_nonneg (norm_nonneg _) _) hM0)
    · exact hM _ (Set.mem_image_of_mem _ (hstar t ht))
    · exact pow_le_pow_left₀ (norm_nonneg _) (h₂ _ (hstar t ht)) _
  have h4 : ‖cone0 (pullF g.toFun (b (n + 1))) (g.inv z)‖ ≤ M * c₂ ^ (n + 1) * max R 0 :=
    (norm_cone0_le h3).trans (mul_le_mul_of_nonneg_left ((hR _ hz₁).trans (le_max_left _ _))
      (mul_nonneg hM0 (pow_nonneg hc₂ _)))
  refine (norm_pullF_le _ _ _).trans ((mul_le_mul h4
    (pow_le_pow_left₀ (norm_nonneg _) (h₁ z hz) n) (pow_nonneg (norm_nonneg _) _)
    (mul_nonneg (mul_nonneg hM0 (pow_nonneg hc₂ _)) (le_max_right _ _))).trans_eq ?_)
  ring

variable {ι : Type*} (g : ι → Diffeo E)

theorem tame_P (l : List ι) : Tame l.length (P g l) := by
  induction l with
  | nil => exact tame_id
  | cons i l ih =>
    have h := (tame_K (g i)).comp ih fun b hb => hb.P g l
    rw [List.length_cons, Nat.add_comm]
    exact h

theorem norm_alternatizeUncurryFin_smulRight_le {n : ℕ} (f : E →L[ℝ] ℝ)
    (b : E [⋀^Fin n]→L[ℝ] ℂ) :
    ‖alternatizeUncurryFin (f.smulRight b)‖ ≤ (n + 1) * (‖f‖ * ‖b‖) := by
  refine opNorm_le_bound _ (by positivity) fun v => ?_
  rw [alternatizeUncurryFin_apply]
  have h : ∀ i : Fin (n + 1), ‖(-1 : ℤ) ^ (i : ℕ) • (f.smulRight b) (v i) (i.removeNth v)‖ ≤
      ‖f‖ * ‖b‖ * ∏ j, ‖v j‖ := by
    intro i
    have hs : ‖(-1 : ℤ) ^ (i : ℕ) • (f.smulRight b) (v i) (i.removeNth v)‖ =
        ‖(f.smulRight b) (v i) (i.removeNth v)‖ := by
      rcases neg_one_pow_eq_or ℤ (i : ℕ) with h | h <;> rw [h] <;> simp
    rw [hs]
    change ‖f (v i) • b (i.removeNth v)‖ ≤ _
    rw [norm_smul, Fin.prod_univ_succAbove (fun j => ‖v j‖) i]
    refine (mul_le_mul (f.le_opNorm _) (b.le_opNorm _) (norm_nonneg _) (by positivity)).trans_eq ?_
    change ‖f‖ * ‖v i‖ * (‖b‖ * ∏ j, ‖v (i.succAbove j)‖) = _
    ring
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => h i).trans_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

variable {φ : ι → E → ℝ}

theorem norm_W1_le (i : ι) (b : Graded E) (n : ℕ) (z : E) :
    ‖W1 φ i b (n + 1) z‖ ≤ (n + 1) * (‖fderiv ℝ (φ i) z‖ * ‖b n z‖) :=
  norm_alternatizeUncurryFin_smulRight_le _ _

/-- A bound for iterated wedges in terms of a bound `c` for the differentials. -/
theorem norm_EW_le (l : List ι) (b : Graded E) (z : E) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ l, ‖fderiv ℝ (φ i) z‖ ≤ c) (n : ℕ) :
    ‖EW φ l b (n + l.length) z‖ ≤ (((n + l.length).factorial : ℝ) * c ^ l.length) * ‖b n z‖ := by
  induction l with
  | nil =>
    change ‖b n z‖ ≤ (n.factorial : ℝ) * c ^ 0 * ‖b n z‖
    rw [pow_zero, mul_one]
    exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast Nat.factorial_pos n)
  | cons i l ih =>
    have h1 := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    refine (norm_W1_le i (EW φ l b) (n + l.length) z).trans ?_
    have h2 := mul_le_mul (h i List.mem_cons_self) h1 (norm_nonneg _) hc
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    rw [List.length_cons, ← Nat.add_assoc, Nat.factorial_succ, pow_succ]
    push_cast
    ring

/-- A wedge with a differential which vanishes at the point vanishes. -/
theorem EW_eq_zero_of_mem (l : List ι) (b : Graded E) (z : E) {i : ι} (hi : i ∈ l)
    (h : ∀ᶠ w in nhds z, φ i w = 0) (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) (hb : Smooth b) (n : ℕ) :
    ∀ᶠ w in nhds z, EW φ l b n w = 0 := by
  induction l generalizing n with
  | nil => simp at hi
  | cons j l ih =>
    have base : ∀ (c : Graded E) (n : ℕ) (w : E),
        (∀ m, m + 1 = n → (fderiv ℝ (φ j) w).smulRight (c m w) = 0) → W1 φ j c n w = 0 := by
      intro c n w hw
      cases n with
      | zero => rfl
      | succ n =>
        change alternatizeUncurryFin ((fderiv ℝ (φ j) w).smulRight (c n w)) = 0
        rw [hw n rfl]
        exact map_zero (alternatizeUncurryFinCLM ℝ E ℂ)
    rcases List.mem_cons.1 hi with rfl | hi
    · filter_upwards [h.eventually_nhds] with w hw
      refine base _ n w fun m _ => ?_
      have e : φ i =ᶠ[nhds w] fun _ => (0 : ℝ) := hw
      rw [e.fderiv_eq, fderiv_fun_const]
      ext u v
      simp
    · cases n with
      | zero => exact Filter.Eventually.of_forall fun w => rfl
      | succ n =>
        filter_upwards [ih hi n] with w hw
        refine base _ (n + 1) w fun m hm => ?_
        obtain rfl : m = n := by omega
        change (fderiv ℝ (φ j) w).smulRight (EW φ l b m w) = 0
        rw [hw]
        ext u v
        simp

/-! ### Equivariance -/

theorem pullF_comp {n : ℕ} {f h : E → E} (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (a : Field E n) : pullF (f ∘ h) a = pullF h (pullF f a) := by
  funext z
  ext v
  change a (f (h z)) (fun i => fderiv ℝ (f ∘ h) z (v i)) =
    a (f (h z)) (fun i => fderiv ℝ f (h z) (fderiv ℝ h z (v i)))
  rw [fderiv_comp z (hf.differentiable (by simp) (h z)) (hh.differentiable (by simp) z)]
  rfl

/-- The composition of two diffeomorphisms. -/
def Diffeo.trans (f h : Diffeo E) : Diffeo E where
  toFun := f.toFun ∘ h.toFun
  inv := h.inv ∘ f.inv
  smooth := f.smooth.comp h.smooth
  smooth_inv := h.smooth_inv.comp f.smooth_inv
  left_inv x := by simp [f.left_inv, h.left_inv]
  right_inv x := by simp [f.right_inv, h.right_inv]

/-- Pullback in all degrees. -/
noncomputable def pullG (f : E → E) (b : Graded E) : Graded E := fun n => pullF f (b n)

theorem smooth_pullG {f : E → E} (hf : ContDiff ℝ ∞ f) {b : Graded E} (hb : Smooth b) :
    Smooth (pullG f b) := fun n => contDiff_pullF hf (hb n)

theorem K_trans (f h : Diffeo E) (b : Graded E) :
    K (f.trans h) b = pullG f.inv (K h (pullG f.toFun b)) := by
  funext n
  change pullF (h.inv ∘ f.inv) (cone0 (pullF (f.toFun ∘ h.toFun) (b (n + 1)))) =
    pullF f.inv (pullF h.inv (cone0 (pullF h.toFun (pullF f.toFun (b (n + 1))))))
  rw [pullF_comp h.smooth_inv f.smooth_inv, pullF_comp f.smooth h.smooth]

theorem pullG_toFun_inv (f : Diffeo E) (b : Graded E) : pullG f.toFun (pullG f.inv b) = b := by
  funext n
  exact pullF_inv ⟨f.inv, f.toFun, f.smooth_inv, f.smooth, f.right_inv, f.left_inv⟩ (b n)

theorem P_map_trans (f : Diffeo E) (σ : ι → ι) (hσ : ∀ i, g (σ i) = f.trans (g i)) (l : List ι)
    (b : Graded E) : P g (l.map σ) b = pullG f.inv (P g l (pullG f.toFun b)) := by
  induction l with
  | nil =>
    change b = pullG f.inv (pullG f.toFun b)
    funext n
    exact (pullF_inv f (b n)).symm
  | cons i l ih =>
    change K (g (σ i)) (P g (l.map σ) b) = pullG f.inv (K (g i) (P g l (pullG f.toFun b)))
    rw [ih, hσ, K_trans, pullG_toFun_inv]

end RankOneMERigidity.Lib.Whitney
