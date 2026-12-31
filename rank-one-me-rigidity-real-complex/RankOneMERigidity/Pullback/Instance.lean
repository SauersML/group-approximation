/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Pullback.ThetaMeas
public import RankOneMERigidity.Pullback.Contract
public import RankOneMERigidity.Pullback.Geo

/-!
# The geometric data of a family of smooth maps

A measurable family of smooth maps which is equivariant for two proper cocompact actions, together
with an equivariant vertex map, gives the chain maps of `Geo`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

namespace RankOneMERigidity.Lib.Pull

open Finset Finsupp MeasureTheory Lib.Chains Lib.Whitney
open scoped ContDiff Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {G H : Type} [Group G] [Group H] [Countable G] [Countable H]
  [MulAction G E] [MulAction H E] (c : Cover G E) (c' : Cover H E)

/-- Two elements are near if the translates of the bump meet. -/
def nerve : Sc H where
  near a b := ∃ w : E, w ∈ a • tsupport c'.χ ∧ w ∈ b • tsupport c'.χ
  mul s a b := by
    constructor
    · rintro ⟨w, ha, hb⟩
      refine ⟨s⁻¹ • w, ?_, ?_⟩
      · rw [mul_smul] at ha
        exact Set.mem_smul_set_iff_inv_smul_mem.1 ha
      · rw [mul_smul] at hb
        exact Set.mem_smul_set_iff_inv_smul_mem.1 hb
    · rintro ⟨w, ha, hb⟩
      refine ⟨s • w, ?_, ?_⟩
      · rw [mul_smul]
        exact Set.smul_mem_smul_set ha
      · rw [mul_smul]
        exact Set.smul_mem_smul_set hb
  finite := by
    have hK : IsCompact (tsupport c'.χ) := c'.χ_compact
    refine (c'.proper _ _ hK hK).subset fun g hg => ?_
    obtain ⟨w, h1, h2⟩ := hg
    rw [one_smul] at h1
    exact ⟨w, h1, Set.mem_smul_set_iff_inv_smul_mem.1 h2⟩

/-- The Whitney form of a simplex which is not in the nerve vanishes. -/
theorem whit_delta_eq_zero [DecidableEq H] (m : ℕ) (y : Fin (m + 1) → H)
    (hy : ¬ Rips (nerve c') y) : c'.whit m (Pi.single y 1) = 0 := by
  funext n w
  have hex : ∃ i, w ∉ y i • tsupport c'.χ := by
    by_contra h
    push Not at h
    exact hy fun i j => ⟨w, h i, h j⟩
  obtain ⟨i, hi⟩ := hex
  have hcl : IsClosed (y i • tsupport c'.χ) := by
    have e : y i • tsupport c'.χ = (fun z : E => (y i)⁻¹ • z) ⁻¹' tsupport c'.χ := by
      ext z
      exact Set.mem_smul_set_iff_inv_smul_mem
    rw [e]
    exact (isClosed_tsupport _).preimage (c'.smooth _).continuous
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hcl.isOpen_compl.mem_nhds hi)
  have hA : IsCompact (Metric.closedBall w r) := isCompact_closedBall w r
  have hn : y i ∉ c'.near _ hA := by
    rw [c'.mem_near]
    rintro ⟨z, hz, h0⟩
    exact hrU hz (Set.mem_smul_set_iff_inv_smul_mem.2 h0)
  change ∑ᶠ x : Fin (m + 1) → H, c'.term x (Cover.const0 ((Pi.single y 1 : (Fin (m + 1) → H) → ℂ) x)) n w
    = 0
  refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
  by_cases h : x = y
  · subst h
    exact (c'.term_eventually_zero (Cover.smooth_const0 _) hA hn
      (Metric.closedBall_mem_nhds w hr) n).self_of_nhds
  · rw [Pi.single_eq_of_ne h]
    have h0 : c'.term x (Cover.const0 (E := E) 0) = 0 := by
      have e : (Cover.const0 0 : Graded E) = 0 := by
        funext n w
        cases n with
        | zero =>
          ext v
          rfl
        | succ n => rfl
      have hE : ∀ l : List H, EW c'.φ l (0 : Graded E) = 0 := by
        intro l
        induction l with
        | nil => rfl
        | cons a l ih =>
          change W1 c'.φ a (EW c'.φ l 0) = 0
          rw [ih]
          exact W1_zero _ a
      rw [e]
      unfold Cover.term
      rw [hE]
      exact M_zero _ _
    rw [h0]
    rfl

variable (F : Frame c) {f : E → E} (hf : ContDiff ℝ ∞ f)

section
variable [DecidableEq H]

/-- The coefficient of `y` in the image of `x`. -/
def coef (f : E → E) (m : ℕ) (x : Fin (m + 1) → G) (y : Fin (m + 1) → H) : ℝ :=
  (tmap c c' f m (Pi.single y 1) x).re

end

/-- The simplices which the image of `x` can involve. -/
def tset (m : ℕ) (x : Fin (m + 1) → G) : Finset (Fin (m + 1) → H) :=
  (tmap_local c c' hf F m x).choose

theorem tmap_expand [DecidableEq H] (m : ℕ) (x : Fin (m + 1) → G)
    (a : (Fin (m + 1) → H) → ℝ) :
    tmap c c' f m (fun y => (a y : ℂ)) x =
      ∑ y ∈ tset c c' F hf m x, (a y : ℂ) * tmap c c' f m (Pi.single y 1) x := by
  set S := tset c c' F hf m x with hS
  set b : (Fin (m + 1) → H) → ℂ := fun z => ∑ y ∈ S, (a y : ℂ) * (Pi.single y 1 : _ → ℂ) z with hb
  have h1 : tmap c c' f m b x = ∑ y ∈ S, (a y : ℂ) * tmap c c' f m (Pi.single y 1) x :=
    tmap_sum c c' hf m S a (fun y => Pi.single y 1) b (fun _ => rfl) x
  have hbS : ∀ z ∈ S, b z = a z := by
    intro z hz
    change ∑ y ∈ S, (a y : ℂ) * (Pi.single y 1 : _ → ℂ) z = a z
    rw [Finset.sum_eq_single z]
    · rw [Pi.single_eq_same, mul_one]
    · intro y _ hy
      rw [Pi.single_eq_of_ne hy.symm, mul_zero]
    · exact fun h => absurd hz h
  set d : (Fin (m + 1) → H) → ℂ := fun z => (a z : ℂ) - b z with hd
  have h2 : tmap c c' f m d x = 0 := by
    refine (tmap_local c c' hf F m x).choose_spec d fun z hz => ?_
    change (a z : ℂ) - b z = 0
    rw [hbS z hz, sub_self]
  have h3 : tmap c c' f m (fun y => (a y : ℂ)) x =
      ∑ k : Bool, ((1 : ℝ) : ℂ) * tmap c c' f m (cond k b d) x := by
    refine tmap_sum c c' hf m univ (fun _ => 1) (fun k => cond k b d) _ (fun y => ?_) x
    simp [hd]
  rw [h3, Fintype.sum_bool]
  simp only [cond_true, cond_false, Complex.ofReal_one, one_mul, h2, add_zero, h1]

/-- The image of a simplex. -/
def timg [DecidableEq H] (m : ℕ) (x : Fin (m + 1) → G) : Ch H (m + 1) :=
  ∑ y ∈ tset c c' F hf m x, single y (coef c c' f m x y)

theorem timg_apply [DecidableEq H] (m : ℕ) (x : Fin (m + 1) → G) (y : Fin (m + 1) → H) :
    timg c c' F hf m x y = coef c c' f m x y := by
  classical
  unfold timg
  rw [Finsupp.coe_finsetSum, Finset.sum_apply]
  by_cases hy : y ∈ tset c c' F hf m x
  · rw [Finset.sum_eq_single y]
    · rw [single_eq_same]
    · exact fun z _ hz => single_eq_of_ne hz.symm
    · exact fun h => absurd hy h
  · have h0 : coef c c' f m x y = 0 := by
      have h : tmap c c' f m (Pi.single y 1) x = 0 :=
        (tmap_local c c' hf F m x).choose_spec _ fun z hz =>
          Pi.single_eq_of_ne (fun e => hy (by rw [← e]; exact hz)) _
      rw [coef, h, Complex.zero_re]
    rw [h0]
    exact sum_eq_zero fun z hz => single_eq_of_ne fun e => hy (by rw [e]; exact hz)

/-- The chain map of a smooth map. -/
def theta [DecidableEq H] : (n : ℕ) → Ch G n →ₗ[ℝ] Ch H n
  | 0 => push (fun _ => (1 : H)) 0
  | m + 1 => linearCombination ℝ fun x => timg c c' F hf m x

theorem theta_single [DecidableEq H] (m : ℕ) (x : Fin (m + 1) → G) :
    theta c c' F hf (m + 1) (single x 1) = timg c c' F hf m x := by
  rw [theta, linearCombination_single, one_smul]

theorem theta_bd [DecidableEq H] (n : ℕ) (z : Ch G (n + 1)) :
    theta c c' F hf n (bd n z) = bd n (theta c c' F hf (n + 1) z) := by
  have e : (theta c c' F hf n).comp (bd n) = (bd n).comp (theta c c' F hf (n + 1)) := by
    refine lhom_ext' fun x => LinearMap.ext_ring ?_
    change theta c c' F hf n (bd n (single x 1)) = bd n (theta c c' F hf (n + 1) (single x 1))
    rw [theta_single]
    cases n with
    | zero =>
      have hR : theta c c' F hf 0 (bd 0 (single x 1)) = single (fun _ => (1 : H)) 1 := by
        rw [bd_single, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
        change push (fun _ => (1 : H)) 0 (single (x ∘ Fin.succAbove 0) 1) = _
        rw [push_single]
        exact congrArg (fun a => single a (1 : ℝ)) (Subsingleton.elim _ _)
      have hsum : ∑ y ∈ tset c c' F hf 0 x, coef c c' f 0 x y = 1 := by
        have h := tmap_expand c c' F hf 0 x (fun _ => 1)
        rw [tmap_one c c' hf x _ fun _ => Complex.ofReal_one] at h
        have h' := congrArg Complex.re h
        rw [Complex.one_re, Complex.re_sum] at h'
        refine Eq.trans (sum_congr rfl fun y _ => ?_) h'.symm
        rw [Complex.ofReal_one, one_mul, coef]
      have hL : bd 0 (timg c c' F hf 0 x) = single (fun _ => (1 : H)) 1 := by
        unfold timg
        have h : ∀ y : Fin 1 → H, bd 0 (single y (coef c c' f 0 x y)) =
            single (fun _ => (1 : H)) (coef c c' f 0 x y) := by
          intro y
          have es : single y (coef c c' f 0 x y) = coef c c' f 0 x y • single y (1 : ℝ) := by
            rw [smul_single_one]
          rw [es, map_smul, bd_single, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul,
            smul_single_one]
          exact congrArg (fun a => single a (coef c c' f 0 x y)) (Subsingleton.elim _ _)
        rw [map_sum, sum_congr rfl fun y _ => h y, ← single_finsetSum, hsum]
      rw [hR, hL]
    | succ m =>
      ext w
      have hL : bd (m + 1) (timg c c' F hf (m + 1) x) w =
          (tmap c c' f (m + 1) (cdelta (Pi.single w 1)) x).re := by
        have hb : ∀ y : Fin (m + 2) → H, bd (m + 1) (single y 1) w =
            ∑ j : Fin (m + 2), (-1 : ℝ) ^ (j : ℕ) *
              (if y ∘ j.succAbove = w then 1 else 0) := by
          intro y
          rw [bd_single, Finsupp.coe_finsetSum, Finset.sum_apply]
          refine sum_congr rfl fun j _ => ?_
          rw [Finsupp.smul_apply, smul_eq_mul, single_apply]
          simp only [eq_comm (a := w)]
          split_ifs <;> simp
        have ha : cdelta (Pi.single w 1 : (Fin (m + 1) → H) → ℂ) =
            fun y => ((bd (m + 1) (single y 1) w : ℝ) : ℂ) := by
          funext y
          rw [hb]
          push_cast
          unfold cdelta
          refine sum_congr rfl fun j _ => ?_
          rw [Pi.single_apply]
          split_ifs <;> simp
        rw [ha, tmap_expand c c' F hf (m + 1) x fun y => bd (m + 1) (single y 1) w,
          Complex.re_sum]
        unfold timg
        rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
        refine sum_congr rfl fun y _ => ?_
        have es : single y (coef c c' f (m + 1) x y) =
            coef c c' f (m + 1) x y • single y (1 : ℝ) := by rw [smul_single_one]
        rw [es, map_smul, Finsupp.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, coef, mul_comm]
      have hR : theta c c' F hf (m + 1) (bd (m + 1) (single x 1)) w =
          (cdelta (tmap c c' f m (Pi.single w 1)) x).re := by
        rw [bd_single, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
        unfold cdelta
        rw [Complex.re_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [map_smul, theta_single, Finsupp.smul_apply, smul_eq_mul, timg_apply, coef]
        have e : ((-1 : ℂ) ^ (j : ℕ)) = (((-1 : ℝ) ^ (j : ℕ) : ℝ) : ℂ) := by push_cast; rfl
        rw [e, Complex.re_ofReal_mul]
      rw [hR, hL, tmap_delta c c' hf]
  exact LinearMap.congr_fun e z

/-! ### The family -/

variable {Ω : Type*} [MeasurableSpace Ω] [MulAction G Ω] [MulAction H Ω] [SMulCommClass G H Ω]

/-- What is needed of the two families. -/
structure Family (μ : Measure Ω) where
  good : Set Ω
  good_meas : MeasurableSet good
  good_g : ∀ (g : G) (om : Ω), g • om ∈ good ↔ om ∈ good
  good_h : ∀ (h : H) (om : Ω), h • om ∈ good ↔ om ∈ good
  good_ae : ∀ᵐ om ∂μ, om ∈ good
  v : Ω → H → G
  v_meas : ∀ h g, MeasurableSet {om | v om h = g}
  v_g : ∀ (g : G), ∀ om ∈ good, ∀ h, v (g • om) h = g * v om h
  v_h : ∀ (t : H), ∀ om ∈ good, ∀ h, v (t • om) (t * h) = v om h
  fib : ∀ om ∈ good, ∀ g, {h | v om h = g}.Finite
  f : Ω → E → E
  f_smooth : ∀ om, ContDiff ℝ ∞ (f om)
  f_meas : ∀ z, Measurable fun om => f om z
  f_g : ∀ (g : G), ∀ om ∈ good, ∀ z, f (g • om) z = f om (g⁻¹ • z)
  f_h : ∀ (t : H), ∀ om ∈ good, ∀ z, f (t • om) z = t • f om z

theorem htpy_congr {Ω : Type*} [MulAction G Ω] (R : Sc G)
    (fam : Ω → (j : ℕ) → Ch G j →ₗ[ℝ] Ch G j) :
    ∀ (j : ℕ) (om om' : Ω), (∀ g : G, fam (g • om') = fam (g • om)) →
      htpy R fam j om' = htpy R fam j om := by
  intro j
  induction j with
  | zero => exact fun _ _ _ => rfl
  | succ j ih =>
    intro om om' h
    refine lhom_ext' fun x => LinearMap.ext_ring ?_
    change htpy R fam (j + 1) om' (single x 1) = htpy R fam (j + 1) om (single x 1)
    have h' : ∀ g : G, fam (g • (x 0)⁻¹ • om') = fam (g • (x 0)⁻¹ • om) := by
      intro g
      rw [← mul_smul, ← mul_smul]
      exact h _
    rw [htpy_single, htpy_single, h (x 0)⁻¹, ih _ _ h']

variable {c c'} {μ : Measure Ω}

namespace Family

variable (𝒜 : Family (G := G) (H := H) (E := E) (Ω := Ω) μ) [DecidableEq H]

/-- The chain map at `om`. -/
def θ (om : Ω) : (n : ℕ) → Ch G n →ₗ[ℝ] Ch H n := theta c c' F (𝒜.f_smooth om)

theorem coef_θ (om : Ω) (m : ℕ) (x : Fin (m + 1) → G) (y : Fin (m + 1) → H) :
    𝒜.θ (c := c) (c' := c') F om (m + 1) (single x 1) y = coef c c' (𝒜.f om) m x y := by
  rw [θ, theta_single, timg_apply]

theorem θ_g (g : G) {om : Ω} (hω : om ∈ 𝒜.good) (n : ℕ) (z : Ch G n) :
    𝒜.θ (c := c) (c' := c') F (g • om) n (push (g * ·) n z) = 𝒜.θ (c := c) (c' := c') F om n z := by
  have e : (𝒜.θ (c := c) (c' := c') F (g • om) n).comp (push (g * ·) n) =
      𝒜.θ (c := c) (c' := c') F om n := by
    refine lhom_ext' fun x => LinearMap.ext_ring ?_
    change 𝒜.θ F (g • om) n (push (g * ·) n (single x 1)) = 𝒜.θ F om n (single x 1)
    rw [push_single]
    cases n with
    | zero =>
      have e : (g * ·) ∘ x = x := Subsingleton.elim _ _
      rw [e]
      rfl
    | succ m =>
      ext y
      have e : 𝒜.f (g • om) = 𝒜.f om ∘ fun w : E => g⁻¹ • w := funext fun w => 𝒜.f_g g om hω w
      rw [coef_θ, coef_θ, coef, coef, e]
      exact congrArg Complex.re (tmap_left c c' (𝒜.f_smooth om) g m _ x)
  exact LinearMap.congr_fun e z

theorem θ_h (t : H) {om : Ω} (hω : om ∈ 𝒜.good) (n : ℕ) (z : Ch G n) :
    𝒜.θ (c := c) (c' := c') F (t • om) n z =
      push (t * ·) n (𝒜.θ (c := c) (c' := c') F om n z) := by
  have e : 𝒜.θ (c := c) (c' := c') F (t • om) n =
      (push (t * ·) n).comp (𝒜.θ (c := c) (c' := c') F om n) := by
    refine lhom_ext' fun x => LinearMap.ext_ring ?_
    change 𝒜.θ F (t • om) n (single x 1) = push (t * ·) n (𝒜.θ F om n (single x 1))
    cases n with
    | zero =>
      change push (fun _ => (1 : H)) 0 (single x 1) =
        push (t * ·) 0 (push (fun _ => (1 : H)) 0 (single x 1))
      rw [push_single, push_single]
      exact congrArg (fun a => single a (1 : ℝ)) (Subsingleton.elim _ _)
    | succ m =>
      ext y
      have hinj : Function.Injective ((t * ·) : H → H) := mul_right_injective t
      set y' : Fin (m + 1) → H := (t⁻¹ * ·) ∘ y with hy'
      have ey : y = (t * ·) ∘ y' := funext fun i => (mul_inv_cancel_left _ _).symm
      have e : 𝒜.f (t • om) = (fun w : E => t • w) ∘ 𝒜.f om := funext fun w => 𝒜.f_h t om hω w
      conv_rhs => rw [ey]
      rw [push_apply_of_injective hinj, coef_θ, coef_θ, coef, coef, e,
        tmap_right c c' (𝒜.f_smooth om)]
      have ed : (fun w : Fin (m + 1) → H => (Pi.single y 1 : _ → ℂ) fun i => t * w i) =
          Pi.single y' 1 := by
        funext w
        rw [Pi.single_apply, Pi.single_apply]
        refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
        · funext i
          rw [hy', Function.comp_apply, ← h, inv_mul_cancel_left]
        · rw [h, ey]
          rfl
      rw [ed]
  exact LinearMap.congr_fun e z

variable (R : Sc G)

open Classical in
/-- The chain maps of `G` into its Rips complex. -/
def fam (om : Ω) (j : ℕ) : Ch G j →ₗ[ℝ] Ch G j :=
  if om ∈ 𝒜.good then
    (retr R j).comp ((push (𝒜.v om) j).comp (𝒜.θ (c := c) (c' := c') F om j))
  else retr R j

theorem chainFamily (hF : Fills R) (h1 : R.near 1 1) :
    ChainFamily R (𝒜.fam (c := c) (c' := c') F R) where
  chain om j z := by
    by_cases h : om ∈ 𝒜.good
    · simp only [fam, if_pos h, LinearMap.comp_apply]
      rw [bd_retr R hF h1, bd_push, θ, ← theta_bd]
    · simp only [fam, if_neg h]
      exact bd_retr R hF h1 j z
  zero om := by
    by_cases h : om ∈ 𝒜.good
    · rw [fam, if_pos h]
      refine lhom_ext' fun x => LinearMap.ext_ring ?_
      change push (𝒜.v om) 0 (push (fun _ => (1 : H)) 0 (single x 1)) = single x 1
      rw [push_single, push_single]
      exact congrArg (fun a => single a (1 : ℝ)) (Subsingleton.elim _ _)
    · rw [fam, if_neg h]
      rfl
  push s om j z := by
    by_cases h : om ∈ 𝒜.good
    · simp only [fam, if_pos h, if_pos ((𝒜.good_g s om).2 h), LinearMap.comp_apply]
      rw [θ_g F 𝒜 s h, ← retr_push]
      congr 1
      have e : 𝒜.v (s • om) = (s * ·) ∘ 𝒜.v om := funext fun t => 𝒜.v_g s om h t
      rw [e]
      change mapDomain _ _ = mapDomain _ (mapDomain _ _)
      rw [← mapDomain_comp]
      rfl
    · have h' : s • om ∉ 𝒜.good := fun hs => h ((𝒜.good_g s om).1 hs)
      simp only [fam, if_neg h, if_neg h']
      exact retr_push R s j z
  rips om j z := by
    unfold fam
    split
    · exact isR_retr R h1 _ _
    · exact isR_retr R h1 _ _

theorem fam_h (t : H) (om : Ω) :
    𝒜.fam (c := c) (c' := c') F R (t • om) = 𝒜.fam (c := c) (c' := c') F R om := by
  funext j
  by_cases h : om ∈ 𝒜.good
  · rw [fam, fam, if_pos h, if_pos ((𝒜.good_h t om).2 h)]
    refine LinearMap.ext fun z => ?_
    simp only [LinearMap.comp_apply]
    rw [θ_h F 𝒜 t h]
    congr 1
    change mapDomain _ (mapDomain _ _) = mapDomain _ _
    rw [← mapDomain_comp]
    congr 1
    funext x i
    exact 𝒜.v_h t om h (x i)
  · have h' : t • om ∉ 𝒜.good := fun ht => h ((𝒜.good_h t om).1 ht)
    rw [fam, fam, if_neg h, if_neg h']

theorem cMeas_θ (m : ℕ) (x : Fin (m + 1) → G) :
    CMeas fun om => 𝒜.θ (c := c) (c' := c') F om (m + 1) (single x 1) := by
  intro y
  simp only [coef_θ, coef]
  exact Complex.measurable_re.comp (measurable_tmap c c' 𝒜.f_smooth 𝒜.f_meas m _ x)

theorem cMeas_fam (j : ℕ) (x : Fin j → G) :
    CMeas fun om => 𝒜.fam (c := c) (c' := c') F R om j (single x 1) := by
  classical
  have h1 : CMeas fun om => 𝒜.θ (c := c) (c' := c') F om j (single x 1) := by
    cases j with
    | zero => exact cMeas_const (push (fun _ => (1 : H)) 0 (single x 1))
    | succ m => exact cMeas_θ F 𝒜 m x
  have h2 : CMeas fun om =>
      push (𝒜.v om) j (𝒜.θ (c := c) (c' := c') F om j (single x 1)) := by
    have hA : ∀ y : Fin j → H, CMeas fun om => single (𝒜.v om ∘ y) (1 : ℝ) := by
      intro y t
      have e : (fun om => single (𝒜.v om ∘ y) (1 : ℝ) t) =
          fun om => if om ∈ {om | ∀ i, 𝒜.v om (y i) = t i} then 1 else 0 := by
        funext om
        rw [single_apply]
        exact if_congr ⟨fun h i => congrFun h i, fun h => funext h⟩ rfl rfl
      rw [e]
      refine Measurable.ite ?_ measurable_const measurable_const
      rw [Set.setOf_forall]
      exact MeasurableSet.iInter fun i => 𝒜.v_meas _ _
    have h := h1.map (fun om y => single (𝒜.v om ∘ y) (1 : ℝ)) hA
    have e : ∀ om, push (𝒜.v om) j (𝒜.θ (c := c) (c' := c') F om j (single x 1)) =
        linearCombination ℝ (fun y => single (𝒜.v om ∘ y) (1 : ℝ))
          (𝒜.θ (c := c) (c' := c') F om j (single x 1)) := by
      intro om
      have e : push (𝒜.v om) j = linearCombination ℝ fun y => single (𝒜.v om ∘ y) (1 : ℝ) := by
        refine lhom_ext' fun y => LinearMap.ext_ring ?_
        change push (𝒜.v om) j (single y 1) = _
        rw [push_single]
        simp
      rw [← e]
    simpa only [e] using h
  intro y
  have e : (fun om => 𝒜.fam (c := c) (c' := c') F R om j (single x 1) y) =
      fun om => if om ∈ 𝒜.good then
        retr R j (push (𝒜.v om) j (𝒜.θ (c := c) (c' := c') F om j (single x 1))) y
        else retr R j (single x 1) y := by
    funext om
    unfold fam
    split <;> rfl
  rw [e]
  exact Measurable.ite 𝒜.good_meas (h2.linear (retr R j) y) measurable_const

/-- The geometric data of the family. -/
def geo (hF : Fills R) (h1 : R.near 1 1) (hg : ∀ g : G, Measurable fun om : Ω => g • om) (k : ℕ) :
    Geo R (nerve c') k μ where
  good := 𝒜.good
  good_meas := 𝒜.good_meas
  good_g := 𝒜.good_g
  good_h := 𝒜.good_h
  good_ae := 𝒜.good_ae
  v := 𝒜.v
  v_meas := 𝒜.v_meas
  v_g := 𝒜.v_g
  v_h := 𝒜.v_h
  fib := 𝒜.fib
  ρ := retr R
  ρ_bd n z := (bd_retr R hF h1 n z).symm
  ρ_g g n z := retr_push R g n z
  ρ_rips n x t ht := by
    cases n with
    | zero => exact fun i => i.elim0
    | succ n => exact isR_retr R h1 n _ t ht
  θ := 𝒜.θ (c := c) (c' := c') F
  θ_bd om _ z := theta_bd c c' F (𝒜.f_smooth om) (k + 2) z
  θ_g g om hω n z := θ_g F 𝒜 g hω n z
  θ_h t om hω n z := θ_h F 𝒜 t hω n z
  θ_rips om _ n x _ y hy := by
    cases n with
    | zero => exact fun i => i.elim0
    | succ m =>
      by_contra h
      refine mem_support_iff.1 hy ?_
      rw [coef_θ, coef]
      have e : tmap c c' (𝒜.f om) m (Pi.single y 1) x = 0 := by
        unfold tmap Cover.J
        rw [whit_delta_eq_zero c' m y h]
        have e : pullG (𝒜.f om) (0 : Graded E) = 0 := by
          funext n w
          rfl
        rw [e, c.integrals_zero, mul_zero]
      rw [e, Complex.zero_re]
  θ_meas n x y := by
    cases n with
    | zero =>
      exact (measurable_const : Measurable fun _ : Ω => push (fun _ => (1 : H)) 0 (single x 1) y)
    | succ m => exact cMeas_θ F 𝒜 m x y
  U := htpy R (𝒜.fam (c := c) (c' := c') F R) (k + 1)
  U' := htpy R (𝒜.fam (c := c) (c' := c') F R) (k + 2)
  U_g g om _ z := htpy_push R _ g (k + 1) om z
  U_h t om _ z := by
    refine LinearMap.congr_fun (htpy_congr R _ (k + 1) om (t • om) fun g => ?_) z
    rw [smul_comm g t om]
    exact fam_h F 𝒜 R t (g • om)
  U_rips om _ y _ t ht := isR_htpy R _ h1 _ _ _ t ht
  U_meas x y := cMeas_htpy R _ hg (cMeas_fam F 𝒜 R) (k + 1) (single x 1) y
  U'_rips om _ x _ t ht := isR_htpy R _ h1 _ _ _ t ht
  homotopy om hω x hx := by
    have h := bd_htpy R hF h1 (chainFamily (c := c) (c' := c') F 𝒜 R hF h1) (k + 1) om
      (single x 1) (isR_single R hx 1)
    have e : 𝒜.fam (c := c) (c' := c') F R om (k + 2) (single x 1) =
        retr R (k + 2) (push (𝒜.v om) (k + 2)
          (𝒜.θ (c := c) (c' := c') F om (k + 2) (single x 1))) := by
      rw [fam, if_pos hω]
      rfl
    rw [← e, sub_sub, h, sub_sub_cancel]

end Family

end RankOneMERigidity.Lib.Pull
