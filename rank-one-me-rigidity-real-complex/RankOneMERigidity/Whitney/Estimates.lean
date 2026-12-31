/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Whitney.Lattice

/-!
# Estimates in an invariant frame

On a translate `g • D` of a compact set, the homotopy of `a` and its integrals are bounded by the
size of `a` on `g • B`, and the Whitney form of a cochain by its values near `g`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open ContinuousAlternatingMap MeasureTheory Finset
open scoped ContDiff Topology Pointwise

namespace RankOneMERigidity.Lib.Whitney

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Γ : Type*} [Group Γ] [MulAction Γ E]

/-- A continuous frame for which the action is isometric. -/
structure Frame (c : Cover Γ E) where
  L : E → E ≃L[ℝ] E
  cont : Continuous fun y => (L y : E →L[ℝ] E)
  cont_symm : Continuous fun y => ((L y).symm : E →L[ℝ] E)
  isometry : ∀ (g : Γ) (y : E), ‖((L (g • y) : E →L[ℝ] E).comp
    ((fderiv ℝ (fun w : E => g • w) y).comp ((L y).symm : E →L[ℝ] E)))‖ ≤ 1

namespace Frame

variable {c : Cover Γ E} (F : Frame c)

/-- The components of a form in the frame. -/
noncomputable def nz (b : Graded E) (n : ℕ) (y : E) : E [⋀^Fin n]→L[ℝ] ℂ :=
  (b n y).compContinuousLinearMap ((F.L y).symm : E →L[ℝ] E)

theorem norm_comp_le_one {n : ℕ} (om : E [⋀^Fin n]→L[ℝ] ℂ) {A : E →L[ℝ] E} (h : ‖A‖ ≤ 1) :
    ‖om.compContinuousLinearMap A‖ ≤ ‖om‖ := by
  refine (norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h)

/-- `nz` of a pullback by a group element. -/
theorem norm_nz_pull_le (g : Γ) (b : Graded E) (n : ℕ) (y : E) :
    ‖F.nz (pullG (fun w : E => g • w) b) n y‖ ≤ ‖F.nz b n (g • y)‖ := by
  have e : F.nz (pullG (fun w : E => g • w) b) n y = (F.nz b n (g • y)).compContinuousLinearMap
      ((F.L (g • y) : E →L[ℝ] E).comp
        ((fderiv ℝ (fun w : E => g • w) y).comp ((F.L y).symm : E →L[ℝ] E))) := by
    ext v
    change b n (g • y) (fun i => fderiv ℝ (fun w : E => g • w) y ((F.L y).symm (v i))) =
      b n (g • y) (fun i => (F.L (g • y)).symm (F.L (g • y)
        (fderiv ℝ (fun w : E => g • w) y ((F.L y).symm (v i)))))
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  rw [e]
  exact norm_comp_le_one _ (F.isometry g y)

theorem norm_le_nz (b : Graded E) (n : ℕ) (y : E) :
    ‖b n y‖ ≤ ‖F.nz b n y‖ * ‖(F.L y : E →L[ℝ] E)‖ ^ n := by
  have e : b n y = (F.nz b n y).compContinuousLinearMap (F.L y : E →L[ℝ] E) := by
    ext v
    change b n y v = b n y (fun i => (F.L y).symm (F.L y (v i)))
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  conv_lhs => rw [e]
  refine (norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Fintype.card_fin]

theorem norm_nz_le (b : Graded E) (n : ℕ) (y : E) :
    ‖F.nz b n y‖ ≤ ‖b n y‖ * ‖((F.L y).symm : E →L[ℝ] E)‖ ^ n := by
  refine (norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Fintype.card_fin]

/-- The differentials of the partition are uniformly bounded in the frame. -/
theorem exists_dφ_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Γ) (y : E),
    ‖(fderiv ℝ (c.φ g) y).comp ((F.L y).symm : E →L[ℝ] E)‖ ≤ C := by
  set f : E → E →L[ℝ] ℝ := fun w => (fderiv ℝ (c.φ 1) w).comp ((F.L w).symm : E →L[ℝ] E) with hf
  have hfc : Continuous f :=
    ((c.contDiff_φ 1).continuous_fderiv (by simp)).clm_comp F.cont_symm
  have hsupp : HasCompactSupport f := by
    have h1 : HasCompactSupport (c.φ 1) := by
      have e : c.φ 1 = fun w => c.χ w * (c.total w)⁻¹ := by
        funext w
        unfold Cover.φ
        rw [inv_one, one_smul, div_eq_mul_inv]
      rw [e]
      exact c.χ_compact.mul_right
    refine (h1.fderiv ℝ).mono' fun w hw => subset_tsupport _ fun h => hw ?_
    change (fderiv ℝ (c.φ 1) w).comp ((F.L w).symm : E →L[ℝ] E) = 0
    rw [h, ContinuousLinearMap.zero_comp]
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hfc
  refine ⟨max C 0, le_max_right _ _, fun g y => ?_⟩
  have e : c.φ g = c.φ 1 ∘ fun w : E => g⁻¹ • w := by
    funext w
    have h := c.φ_mul g 1 (g⁻¹ • w)
    rw [mul_one, smul_inv_smul] at h
    exact h
  have h1 : (fderiv ℝ (c.φ g) y).comp ((F.L y).symm : E →L[ℝ] E) = (f (g⁻¹ • y)).comp
      ((F.L (g⁻¹ • y) : E →L[ℝ] E).comp
        ((fderiv ℝ (fun w : E => g⁻¹ • w) y).comp ((F.L y).symm : E →L[ℝ] E))) := by
    rw [e, fderiv_comp y ((c.contDiff_φ 1).differentiable (by simp) _)
      ((c.smooth g⁻¹).differentiable (by simp) y)]
    ext v
    change fderiv ℝ (c.φ 1) (g⁻¹ • y) (fderiv ℝ (fun w : E => g⁻¹ • w) y ((F.L y).symm v)) =
      fderiv ℝ (c.φ 1) (g⁻¹ • y) ((F.L (g⁻¹ • y)).symm (F.L (g⁻¹ • y)
        (fderiv ℝ (fun w : E => g⁻¹ • w) y ((F.L y).symm v))))
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [h1]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (F.isometry g⁻¹ y)).trans
    ((hC _).trans (le_max_left _ _))

theorem norm_nz_W1_le {C : ℝ} (i : Γ) (y : E)
    (h : ‖(fderiv ℝ (c.φ i) y).comp ((F.L y).symm : E →L[ℝ] E)‖ ≤ C) (b : Graded E) (n : ℕ) :
    ‖F.nz (W1 c.φ i b) (n + 1) y‖ ≤ (n + 1) * (C * ‖F.nz b n y‖) := by
  have e : F.nz (W1 c.φ i b) (n + 1) y = alternatizeUncurryFin
      (((fderiv ℝ (c.φ i) y).comp ((F.L y).symm : E →L[ℝ] E)).smulRight (F.nz b n y)) := by
    ext v
    change alternatizeUncurryFin ((fderiv ℝ (c.φ i) y).smulRight (b n y))
      (fun j => (F.L y).symm (v j)) = _
    rw [alternatizeUncurryFin_apply, alternatizeUncurryFin_apply]
    rfl
  rw [e]
  exact (norm_alternatizeUncurryFin_smulRight_le _ _).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (by positivity))

theorem norm_nz_EW_le {C : ℝ} (hC : 0 ≤ C) (y : E)
    (h : ∀ i : Γ, ‖(fderiv ℝ (c.φ i) y).comp ((F.L y).symm : E →L[ℝ] E)‖ ≤ C)
    (l : List Γ) (b : Graded E) (n : ℕ) :
    ‖F.nz (EW c.φ l b) (n + l.length) y‖ ≤
      (((n + l.length).factorial : ℝ) * C ^ l.length) * ‖F.nz b n y‖ := by
  induction l with
  | nil =>
    change ‖F.nz b n y‖ ≤ (n.factorial : ℝ) * C ^ 0 * ‖F.nz b n y‖
    rw [pow_zero, mul_one]
    exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast Nat.factorial_pos n)
  | cons i l ih =>
    refine (F.norm_nz_W1_le i y (h i) (EW c.φ l b) (n + l.length)).trans ?_
    have h2 := mul_le_mul_of_nonneg_left ih hC
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    rw [List.length_cons, ← Nat.add_assoc, Nat.factorial_succ, pow_succ]
    push_cast
    ring

theorem norm_nz_term_le {C : ℝ} (hC : 0 ≤ C) (y : E)
    (h : ∀ i : Γ, ‖(fderiv ℝ (c.φ i) y).comp ((F.L y).symm : E →L[ℝ] E)‖ ≤ C)
    {m : ℕ} (x : Fin (m + 1) → Γ) (b : Graded E) (n : ℕ) :
    ‖F.nz (c.term x b) (n + m) y‖ ≤ (((n + m).factorial : ℝ) * C ^ m) * ‖F.nz b n y‖ := by
  have h1 := F.norm_nz_EW_le hC y h (List.ofFn (Fin.tail x)) b n
  rw [List.length_ofFn] at h1
  have e : F.nz (c.term x b) (n + m) y =
      c.φ (x 0) y • F.nz (EW c.φ (List.ofFn (Fin.tail x)) b) (n + m) y := rfl
  rw [e, norm_smul, Real.norm_of_nonneg (c.φ_nonneg _ _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (c.φ_le_one _ _)).trans h1

/-- The iterated cones over translated vertices. -/
theorem cones_smul (a : Graded E) (g : Γ) {m : ℕ} (x : Fin m → Γ) :
    c.cones a m (fun i => g * x i) =
      pullG (fun w : E => g⁻¹ • w) (c.cones (pullG (fun w : E => g • w) a) m x) := by
  have h := P_map_trans c.diffeo (c.diffeo g) (fun i => g * i) (fun i => c.diffeo_mul g i)
    (List.ofFn x) a
  rw [List.map_ofFn] at h
  exact h

/-- One iterated cone on a translate of a compact set. -/
theorem exists_cones_bound {m : ℕ} (x : Fin m → Γ) (n : ℕ) {D : Set E} (hD : IsCompact D) :
    ∃ B : Set E, IsCompact B ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Graded E, Smooth a → ∀ (g : Γ) (M : ℝ),
      (∀ w ∈ B, ‖F.nz a (n + m) (g • w)‖ ≤ M) →
      ∀ z ∈ D, ‖F.nz (c.cones a m fun i => g * x i) n (g • z)‖ ≤ C * M := by
  have htame := tame_P c.diffeo (List.ofFn x)
  rw [List.length_ofFn] at htame
  obtain ⟨B, hB, C, hC, h⟩ := htame n D hD
  obtain ⟨c₁, hc₁⟩ := hB.exists_bound_of_continuousOn F.cont.continuousOn
  obtain ⟨c₂, hc₂⟩ := hD.exists_bound_of_continuousOn F.cont_symm.continuousOn
  set d₁ := max c₁ 0 with hd₁
  set d₂ := max c₂ 0 with hd₂
  have hd₁0 : 0 ≤ d₁ := le_max_right _ _
  have hd₂0 : 0 ≤ d₂ := le_max_right _ _
  refine ⟨B, hB, C * d₁ ^ (n + m) * d₂ ^ n,
    mul_nonneg (mul_nonneg hC (pow_nonneg hd₁0 _)) (pow_nonneg hd₂0 _),
    fun a ha g M hM z hz => ?_⟩
  set Q := c.cones (pullG (fun w : E => g • w) a) m x with hQ
  have h1 : ‖F.nz (c.cones a m fun i => g * x i) n (g • z)‖ ≤ ‖F.nz Q n z‖ := by
    rw [cones_smul]
    have h := F.norm_nz_pull_le g⁻¹ Q n (g • z)
    rwa [inv_smul_smul] at h
  have h2 : ∀ w ∈ B, ‖pullG (fun w : E => g • w) a (n + m) w‖ ≤ M * d₁ ^ (n + m) := by
    intro w hw
    refine (F.norm_le_nz _ _ _).trans (mul_le_mul ((F.norm_nz_pull_le g a _ w).trans (hM w hw))
      (pow_le_pow_left₀ (norm_nonneg _) ((hc₁ w hw).trans (le_max_left c₁ 0)) _)
      (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans (hM w hw)))
  have h3 : ‖Q n z‖ ≤ C * (M * d₁ ^ (n + m)) :=
    h _ (smooth_pullG (c.smooth g) ha) _ h2 z hz
  refine h1.trans ((F.norm_nz_le Q n z).trans ?_)
  refine (mul_le_mul h3 (pow_le_pow_left₀ (norm_nonneg _) ((hc₂ z hz).trans (le_max_left c₂ 0)) n)
    (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans h3)).trans_eq ?_
  ring

/-- Finitely many iterated cones on a translate of a compact set. -/
theorem exists_cones_bound_finset {m : ℕ} (s : Finset (Fin m → Γ)) (n : ℕ) {D : Set E}
    (hD : IsCompact D) :
    ∃ B : Set E, IsCompact B ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Graded E, Smooth a → ∀ (g : Γ) (M : ℝ),
      0 ≤ M → (∀ w ∈ B, ‖F.nz a (n + m) (g • w)‖ ≤ M) →
      ∀ x ∈ s, ∀ z ∈ D, ‖F.nz (c.cones a m fun i => g * x i) n (g • z)‖ ≤ C * M := by
  choose B hB C hC h using fun x : Fin m → Γ => F.exists_cones_bound x n hD
  refine ⟨⋃ x ∈ s, B x, s.isCompact_biUnion fun x _ => hB x, ∑ x ∈ s, C x,
    sum_nonneg fun x _ => hC x, fun a ha g M hM0 hM x hx z hz => ?_⟩
  refine (h x a ha g M (fun w hw => hM w (Set.mem_biUnion hx hw)) z hz).trans ?_
  exact mul_le_mul_of_nonneg_right (single_le_sum (fun x _ => hC x) hx) hM0

end Frame

namespace Cover

variable (c : Cover Γ E)

/-- On `g • D` only the vertices `g * x` with `x` near `D` enter a global sum. -/
theorem glob_smul {m : ℕ} {β : (Fin (m + 1) → Γ) → Graded E} (hβ : ∀ x, Smooth (β x))
    {D : Set E} (hA : IsCompact (Metric.cthickening 1 D)) (g : Γ) (n : ℕ) {z : E} (hz : z ∈ D) :
    c.glob m β n (g • z) = ∑ x : Fin (m + 1) → c.near _ hA,
      c.term (fun i => g * (x i).1) (β fun i => g * (x i).1) n (g • z) := by
  classical
  set A := Metric.cthickening 1 D with hAdef
  have hgA : IsCompact ((fun w : E => g • w) '' A) := hA.image (c.smooth g).continuous
  have hnhds : (fun w : E => g • w) '' A ∈ 𝓝 (g • z) := by
    have h1 : A ∈ 𝓝 z := Filter.mem_of_superset (Metric.ball_mem_nhds z one_pos) fun w hw =>
      Metric.mem_cthickening_of_dist_le w z 1 D hz (le_of_lt hw)
    have h2 : (fun w : E => g⁻¹ • w) ⁻¹' A ∈ 𝓝 (g • z) := by
      refine (c.smooth g⁻¹).continuous.continuousAt.preimage_mem_nhds ?_
      rwa [inv_smul_smul]
    exact Filter.mem_of_superset h2 fun w hw => ⟨g⁻¹ • w, hw, smul_inv_smul g w⟩
  set S : Finset (Fin (m + 1) → Γ) := (univ : Finset (Fin (m + 1) → c.near A hA)).image
    fun x i => g * (x i).1 with hS
  have h1 : c.glob m β n (g • z) = ∑ x ∈ S, c.term x (β x) n (g • z) := by
    refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
    have hxA : ∀ i, g⁻¹ * x i ∈ c.near A hA := by
      intro i
      by_contra h
      have h' : x i ∉ c.near _ hgA := by
        intro hm
        obtain ⟨y, ⟨w, hw, rfl⟩, hy⟩ := (c.mem_near hgA).1 hm
        refine h ((c.mem_near hA).2 ⟨w, hw, ?_⟩)
        rwa [mul_inv_rev, inv_inv, mul_smul]
      exact hx (c.term_eventually_zero (hβ x) hgA h' hnhds n).self_of_nhds
    refine mem_image.2 ⟨fun i => ⟨g⁻¹ * x i, hxA i⟩, mem_univ _, ?_⟩
    funext i
    exact mul_inv_cancel_left _ _
  rw [h1, hS, sum_image]
  intro a _ b _ h
  funext i
  exact Subtype.ext (mul_left_cancel (congrFun h i))

end Cover

namespace Frame

variable {c : Cover Γ E} (F : Frame c)

/-- **The homotopy on a translate** is bounded by `a` on the translate of a compact set. -/
theorem exists_homo_bound (k : ℕ) {D : Set E} (hD : IsCompact D) :
    ∃ B : Set E, IsCompact B ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Graded E, Smooth a → ∀ (g : Γ) (M : ℝ),
      0 ≤ M → (∀ w ∈ B, ‖F.nz a (k + 1) (g • w)‖ ≤ M) →
      ∀ z ∈ D, ‖F.nz (c.homo (k + 1) a) k (g • z)‖ ≤ C * M := by
  classical
  have hA : IsCompact (Metric.cthickening 1 D) := hD.cthickening
  obtain ⟨C₀, hC₀, hdφ⟩ := F.exists_dφ_bound
  -- one term at a time
  have each : ∀ m ∈ range (k + 1), ∃ B : Set E, IsCompact B ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ a : Graded E, Smooth a → ∀ (g : Γ) (M : ℝ), 0 ≤ M →
        (∀ w ∈ B, ‖F.nz a (k + 1) (g • w)‖ ≤ M) →
        ∀ z ∈ D, ‖F.nz (c.glob m (c.cones a (m + 1))) k (g • z)‖ ≤ C * M := by
    intro m hm
    obtain ⟨n, rfl⟩ : ∃ n, k = n + m := ⟨k - m, by have := mem_range.1 hm; omega⟩
    set s : Finset (Fin (m + 1) → Γ) :=
      (univ : Finset (Fin (m + 1) → c.near _ hA)).image fun x i => (x i).1 with hs
    obtain ⟨B, hB, C, hC, h⟩ := F.exists_cones_bound_finset s n hD
    refine ⟨B, hB, (s.card : ℝ) * ((((n + m).factorial : ℝ) * C₀ ^ m) * C),
      by positivity, fun a ha g M hM0 hM z hz => ?_⟩
    have e : F.nz (c.glob m (c.cones a (m + 1))) (n + m) (g • z) =
        ∑ x : Fin (m + 1) → c.near _ hA, F.nz (c.term (fun i => g * (x i).1)
          (c.cones a (m + 1) fun i => g * (x i).1)) (n + m) (g • z) := by
      unfold nz
      rw [c.glob_smul (c.smooth_cones ha _) hA g (n + m) hz]
      ext v
      simp only [compContinuousLinearMap_apply, ContinuousAlternatingMap.sum_apply]
    rw [e]
    have hcard : s.card = Fintype.card (Fin (m + 1) → c.near _ hA) := by
      rw [hs, card_image_of_injective, card_univ]
      intro x y h
      funext i
      exact Subtype.ext (congrFun h i)
    refine (norm_sum_le _ _).trans ?_
    rw [hcard, ← card_univ, ← nsmul_eq_mul, smul_mul_assoc, ← sum_const]
    refine sum_le_sum fun x _ => ?_
    refine (F.norm_nz_term_le hC₀ (g • z) (fun i => hdφ i _) _ _ n).trans ?_
    rw [mul_assoc (((n + m).factorial : ℝ) * C₀ ^ m)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hn : n + (m + 1) = n + m + 1 := by omega
    exact h a ha g M hM0 (fun w hw => by rw [hn]; exact hM w hw) (fun i => (x i).1)
      (mem_image_of_mem _ (mem_univ x)) z hz
  choose! B hB C hC h using each
  refine ⟨⋃ m ∈ range (k + 1), B m, (range (k + 1)).isCompact_biUnion fun m hm => hB m hm,
    ∑ m ∈ range (k + 1), |sgn m| * C m,
    sum_nonneg fun m hm => mul_nonneg (abs_nonneg _) (hC m hm), fun a ha g M hM0 hM z hz => ?_⟩
  have e : F.nz (c.homo (k + 1) a) k (g • z) =
      ∑ m ∈ range (k + 1), sgn m • F.nz (c.glob m (c.cones a (m + 1))) k (g • z) := by
    unfold nz Cover.homo
    ext v
    simp only [compContinuousLinearMap_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply]
  rw [e, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (h m hm a ha g M hM0 (fun w hw => hM w (Set.mem_biUnion hm hw)) z hz) (abs_nonneg _)

/-- **The integrals** over translated cones are bounded by `a` on the translate of a compact set. -/
theorem exists_integrals_bound (k : ℕ) (s : Finset (Fin (k + 2) → Γ)) :
    ∃ B : Set E, IsCompact B ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Graded E, Smooth a → ∀ (g : Γ) (M : ℝ),
      0 ≤ M → (∀ w ∈ B, ‖F.nz a (k + 1) (g • w)‖ ≤ M) →
      ∀ x ∈ s, ‖c.integrals a (k + 1) (fun i => g * x i)‖ ≤ C * M := by
  classical
  set D : Set E := (fun x : Fin (k + 2) → Γ => x 0 • (0 : E)) '' (s : Set (Fin (k + 2) → Γ))
    with hDdef
  have hD : IsCompact D := (s.finite_toSet.image _).isCompact
  obtain ⟨B, hB, C, hC, h⟩ := F.exists_cones_bound_finset (s.image Fin.tail) 0 hD
  refine ⟨B, hB, C, hC, fun a ha g M hM0 hM x hx => ?_⟩
  have hn : 0 + (k + 1) = k + 1 := by omega
  have h1 := h a ha g M hM0 (fun w hw => by rw [hn]; exact hM w hw) (Fin.tail x)
    (mem_image_of_mem _ hx) (x 0 • (0 : E)) ⟨x, hx, rfl⟩
  refine le_trans ?_ h1
  set om := F.nz (c.cones a (k + 1) fun i => g * Fin.tail x i) 0 (g • x 0 • (0 : E)) with hω
  have e : c.integrals a (k + 1) (fun i => g * x i) = om 0 := by
    unfold Cover.integrals
    rw [mul_smul]
    change _ = (c.cones a (k + 1) fun i => g * Fin.tail x i) 0 (g • x 0 • (0 : E)) _
    congr 1
    exact Subsingleton.elim _ _
  rw [e]
  exact (om.le_opNorm 0).trans_eq (by rw [Fin.prod_univ_zero, mul_one])

/-- **The Whitney form** of a cochain on a translate is bounded by the values near it. -/
theorem exists_whit_bound (m : ℕ) {D : Set E} (hA : IsCompact (Metric.cthickening 1 D)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : (Fin (m + 1) → Γ) → ℂ) (g : Γ), ∀ z ∈ D,
      ‖F.nz (c.whit m f) m (g • z)‖ ≤
        C * ∑ x : Fin (m + 1) → c.near _ hA, ‖f fun i => g * (x i).1‖ := by
  obtain ⟨C₀, hC₀, hdφ⟩ := F.exists_dφ_bound
  refine ⟨(m.factorial : ℝ) * C₀ ^ m, by positivity, fun f g z hz => ?_⟩
  have e : F.nz (c.whit m f) m (g • z) =
      ∑ x : Fin (m + 1) → c.near _ hA, F.nz (c.term (fun i => g * (x i).1)
        (Cover.const0 (f fun i => g * (x i).1))) m (g • z) := by
    unfold nz Cover.whit
    rw [c.glob_smul (fun x => Cover.smooth_const0 _) hA g m hz]
    ext v
    simp only [compContinuousLinearMap_apply, ContinuousAlternatingMap.sum_apply]
  rw [e, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  have h := F.norm_nz_term_le hC₀ (g • z) (fun i => hdφ i _) (fun i => g * (x i).1)
    (Cover.const0 (E := E) (f fun i => g * (x i).1)) 0
  rw [Nat.zero_add] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  rw [Fin.prod_univ_zero, mul_one]
  exact le_rfl

end Frame

end RankOneMERigidity.Lib.Whitney
