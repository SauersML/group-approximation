/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Challenge
public import FiniteRangeExclusion.Donsker.Brownian
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The law of two-sided Brownian motion on `C(ℝ, ℝ)`

It exists (`exists_isBrownianLaw`) and it is unique (`IsBrownianLaw.unique`). Standard Brownian
motion in the sense of Mathlib exists too, so the last two parts of `KPZExists` hold.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Complex
open scoped NNReal ENNReal

namespace FiniteRangeExclusion.Donsker

open FiniteRangeExclusion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The characteristic function of the increments of a standard motion over increasing times. -/
theorem StandardBM.integral_exp_times [IsProbabilityMeasure P] (hB : StandardBM P B) {N : ℕ}
    {τ : Fin (N + 1) → ℝ≥0} (mono : Monotone τ) (r : Fin N → ℝ) :
    ∫ ω, exp ((∑ i, r i * (B (τ i.succ) ω - B (τ i.castSucc) ω) : ℝ) * I) ∂P =
      ∏ i, exp (-((((τ i.succ : ℝ) - τ i.castSucc) * r i ^ 2 / 2 : ℝ) : ℂ)) := by
  set D : Fin N → Ω → ℝ := fun i ω => B (τ i.succ) ω - B (τ i.castSucc) ω with hD
  have mD : ∀ i, Measurable (D i) := fun i => (hB.measurable _).sub (hB.measurable _)
  have hind : iIndepFun D P := hB.pre.hasIndepIncrements N τ mono
  have le : ∀ i : Fin N, τ i.castSucc ≤ τ i.succ := fun i => mono i.castSucc_le_succ
  have law : ∀ i, P.map (D i) = gaussianReal 0 (τ i.succ - τ i.castSucc) := by
    intro i
    have := (hB.pre.hasLaw_sub (τ i.succ) (τ i.castSucc)).map_eq
    have e : nnDist (τ i.succ).val (τ i.castSucc).val = τ i.succ - τ i.castSucc := by
      refine NNReal.eq ?_
      rw [coe_nnDist, Real.dist_eq, NNReal.coe_sub (le i)]
      exact abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 (le i)))
    rw [e] at this
    exact this
  set Y : Fin N → Ω → ℝ := fun i ω => r i * D i ω with hY
  have mY : ∀ i, Measurable (Y i) := fun i => (mD i).const_mul _
  have iY : iIndepFun Y P := hind.comp (fun i x => r i * x) fun i => measurable_const_mul _
  have key := iY.charFun_map_fun_sum_eq_prod fun i => (mY i).aemeasurable
  have lhs : ∫ ω, exp ((∑ i, r i * (B (τ i.succ) ω - B (τ i.castSucc) ω) : ℝ) * I) ∂P =
      charFun (P.map fun ω => ∑ i, Y i ω) 1 := by
    rw [charFun_apply_real, integral_map
      (Finset.measurable_fun_sum _ fun i _ => mY i).aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hY, hD, ofReal_one, one_mul]
  rw [lhs, key, Finset.prod_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  have e : P.map (Y i) = (P.map (D i)).map (r i * ·) := by
    rw [Measure.map_map (measurable_const_mul _) (mD i)]
    rfl
  rw [e, charFun_map_mul, mul_one, law, charFun_gaussianReal]
  push_cast [NNReal.coe_sub (le i)]
  ring_nf

/-- The same for decreasing times. -/
theorem StandardBM.integral_exp_times_anti [IsProbabilityMeasure P] (hB : StandardBM P B) {N : ℕ}
    {τ : Fin (N + 1) → ℝ≥0} (anti : Antitone τ) (r : Fin N → ℝ) :
    ∫ ω, exp ((∑ i, r i * (B (τ i.succ) ω - B (τ i.castSucc) ω) : ℝ) * I) ∂P =
      ∏ i, exp (-((((τ i.castSucc : ℝ) - τ i.succ) * r i ^ 2 / 2 : ℝ) : ℂ)) := by
  have mono : Monotone fun i : Fin (N + 1) => τ i.rev :=
    anti.comp (Fin.rev_strictAnti.antitone)
  have h := hB.integral_exp_times mono fun i => -r i.rev
  have e1 : ∀ i : Fin N, (i.succ).rev = (i.rev).castSucc := Fin.rev_succ
  have e2 : ∀ i : Fin N, (i.castSucc).rev = (i.rev).succ := Fin.rev_castSucc
  simp only [e1, e2] at h
  have l : ∀ ω, ∑ i : Fin N, -r i.rev * (B (τ i.rev.castSucc) ω - B (τ i.rev.succ) ω) =
      ∑ i, r i * (B (τ i.succ) ω - B (τ i.castSucc) ω) := by
    intro ω
    rw [← Equiv.sum_comp Fin.revPerm fun i => r i * (B (τ i.succ) ω - B (τ i.castSucc) ω)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.revPerm_apply]
    ring
  simp only [l] at h
  rw [h, ← Equiv.prod_comp Fin.revPerm fun i =>
    exp (-((((τ i.castSucc : ℝ) - τ i.succ) * r i ^ 2 / 2 : ℝ) : ℂ))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.revPerm_apply, neg_sq]

/-- The increments of the two-sided motion over increasing points are independent Gaussians. -/
theorem integral_exp_twoSided [IsProbabilityMeasure P] (hB : StandardBM P B) (σ : ℝ) {N : ℕ}
    {x : Fin (N + 1) → ℝ} (mono : Monotone x) (r : Fin N → ℝ) :
    ∫ ω, exp ((∑ i, r i * (twoSided σ B ω (x i.succ) - twoSided σ B ω (x i.castSucc)) : ℝ) * I)
        ∂(P.prod P) =
      ∏ i, exp (-((σ ^ 2 * (x i.succ - x i.castSucc) * r i ^ 2 / 2 : ℝ) : ℂ)) := by
  set τ : Fin (N + 1) → ℝ≥0 := fun i => (x i).toNNReal with hτ
  set ρ : Fin (N + 1) → ℝ≥0 := fun i => (-x i).toNNReal with hρ
  have mτ : Monotone τ := fun i j h => Real.toNNReal_le_toNNReal (mono h)
  have aρ : Antitone ρ := fun i j h => Real.toNNReal_le_toNNReal (neg_le_neg (mono h))
  set S : (Fin (N + 1) → ℝ≥0) → Ω → ℝ := fun u ω =>
    ∑ i, σ * r i * (B (u i.succ) ω - B (u i.castSucc) ω) with hS
  have e : ∀ ω : Ω × Ω,
      exp ((∑ i, r i * (twoSided σ B ω (x i.succ) - twoSided σ B ω (x i.castSucc)) : ℝ) * I) =
        exp ((S τ ω.1 : ℝ) * I) * exp ((S ρ ω.2 : ℝ) * I) := by
    intro ω
    have : ∑ i, r i * (twoSided σ B ω (x i.succ) - twoSided σ B ω (x i.castSucc)) =
        S τ ω.1 + S ρ ω.2 := by
      simp only [hS, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [twoSided, hτ, hρ]
      ring
    rw [this, ofReal_add, add_mul, Complex.exp_add]
  simp only [e]
  rw [integral_prod_mul (fun ω => exp ((S τ ω : ℝ) * I)) (fun ω => exp ((S ρ ω : ℝ) * I))]
  simp only [hS]
  rw [hB.integral_exp_times mτ, hB.integral_exp_times_anti aρ, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Complex.exp_add]
  congr 1
  have key : ∀ y : ℝ, ((y.toNNReal : ℝ) - ((-y).toNNReal : ℝ)) = y := by
    intro y
    rw [Real.coe_toNNReal', Real.coe_toNNReal']
    rcases le_total 0 y with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]
      ring
  have : (x i.succ - x i.castSucc) =
      ((τ i.succ : ℝ) - τ i.castSucc) + ((ρ i.castSucc : ℝ) - ρ i.succ) := by
    have h1 := key (x i.succ)
    have h2 := key (x i.castSucc)
    simp only [hτ, hρ]
    linarith
  rw [this]
  push_cast
  ring

/-- The negated two-sided motion of diffusivity `2`, as a random continuous function. -/
noncomputable def brownPath (hB : StandardBM P B) (ω : Ω × Ω) : C(ℝ, ℝ) :=
  ⟨fun x => -twoSided (√2) B ω x, ((isRandomPath_twoSided hB _).continuous ω).neg⟩

theorem measurable_brownPath (hB : StandardBM P B) : Measurable (brownPath hB) :=
  ContinuousMap.measurable_iff_eval.2 fun x => ((isRandomPath_twoSided hB _).measurable x).neg

theorem isBrownianLaw_brownPath [IsProbabilityMeasure P] (hB : StandardBM P B) :
    IsBrownianLaw ((P.prod P).map (brownPath hB)) := by
  have mb := measurable_brownPath hB
  have prob : IsProbabilityMeasure ((P.prod P).map (brownPath hB)) :=
    (Measure.isProbabilityMeasure_map_iff mb.aemeasurable).2 inferInstance
  have mev : ∀ x : ℝ, Measurable fun f : C(ℝ, ℝ) => f x := fun x =>
    (continuous_eval_const x).measurable
  -- characteristic function of the increments under the law
  have cf : ∀ (N : ℕ) (τ : Fin (N + 1) → ℝ), Monotone τ → ∀ r : Fin N → ℝ,
      ∫ f : C(ℝ, ℝ), exp ((∑ i, r i * (f (τ i.succ) - f (τ i.castSucc)) : ℝ) * I)
          ∂((P.prod P).map (brownPath hB)) =
        ∏ i, exp (-((2 * (τ i.succ - τ i.castSucc) * r i ^ 2 / 2 : ℝ) : ℂ)) := by
    intro N τ mono r
    have m : Measurable fun f : C(ℝ, ℝ) =>
        exp ((∑ i, r i * (f (τ i.succ) - f (τ i.castSucc)) : ℝ) * I) := by
      have : Measurable fun f : C(ℝ, ℝ) => ∑ i, r i * (f (τ i.succ) - f (τ i.castSucc)) :=
        Finset.measurable_fun_sum _ fun i _ => ((mev _).sub (mev _)).const_mul _
      fun_prop
    rw [integral_map mb.aemeasurable m.aestronglyMeasurable]
    have h := integral_exp_twoSided hB (√2) mono fun i => -r i
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
    simp only [neg_sq] at h
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have : ∑ i, r i * (brownPath hB ω (τ i.succ) - brownPath hB ω (τ i.castSucc)) =
        ∑ i, -r i * (twoSided (√2) B ω (τ i.succ) - twoSided (√2) B ω (τ i.castSucc)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change r i * (-twoSided (√2) B ω (τ i.succ) - -twoSided (√2) B ω (τ i.castSucc)) = _
      ring
    simp only [this]
  have law : ∀ x y : ℝ, x ≤ y → Measure.map (fun f : C(ℝ, ℝ) => f y - f x)
      ((P.prod P).map (brownPath hB)) = gaussianReal 0 (2 * (y - x)).toNNReal := by
    intro x y hxy
    have : IsProbabilityMeasure (Measure.map (fun f : C(ℝ, ℝ) => f y - f x)
        ((P.prod P).map (brownPath hB))) :=
      (Measure.isProbabilityMeasure_map_iff ((mev y).sub (mev x)).aemeasurable).2 inferInstance
    refine Measure.ext_of_charFun (funext fun u => ?_)
    have mono : Monotone (![x, y] : Fin 2 → ℝ) := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    have h := cf 1 ![x, y] mono fun _ => u
    simp only [Fin.sum_univ_one, Fin.prod_univ_one, Fin.succ_zero_eq_one, Fin.castSucc_zero,
      Matrix.cons_val_one, Matrix.cons_val_zero] at h
    have mxy : Measurable fun f : C(ℝ, ℝ) => f y - f x := (mev y).sub (mev x)
    rw [charFun_apply_real, integral_map mxy.aemeasurable (by fun_prop),
      charFun_gaussianReal]
    have e : ∫ f : C(ℝ, ℝ), exp (u * ((f y - f x : ℝ) : ℂ) * I)
        ∂((P.prod P).map (brownPath hB)) =
        ∫ f : C(ℝ, ℝ), exp ((u * (f y - f x) : ℝ) * I) ∂((P.prod P).map (brownPath hB)) := by
      refine integral_congr_ae (ae_of_all _ fun f => ?_)
      simp only [ofReal_mul]
    rw [e, h]
    have : (0 : ℝ) ≤ 2 * (y - x) := by linarith
    push_cast [Real.coe_toNNReal _ this]
    ring_nf
  refine ⟨prob, ⟨mev, ae_of_all _ fun f => f.continuous, ?_, ?_, law⟩⟩
  · rw [ae_map_iff mb.aemeasurable (measurableSet_eq_fun (mev 0) measurable_const)]
    refine ae_of_all _ fun ω => ?_
    change -twoSided (√2) B ω 0 = 0
    rw [(isRandomPath_twoSided hB _).zero, neg_zero]
  · intro N τ mono
    have mD : ∀ i : Fin N, Measurable fun f : C(ℝ, ℝ) => f (τ i.succ) - f (τ i.castSucc) :=
      fun i => (mev _).sub (mev _)
    refine (iIndepFun_iff_charFun_pi fun i => (mD i).aemeasurable).2 fun t => ?_
    have m : Measurable fun f : C(ℝ, ℝ) =>
        WithLp.toLp 2 fun i : Fin N => f (τ i.succ) - f (τ i.castSucc) :=
      (show Measurable (WithLp.toLp 2 : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N)) by
        fun_prop).comp (measurable_pi_iff.2 mD)
    have e1 : charFun (Measure.map (fun f : C(ℝ, ℝ) =>
        WithLp.toLp 2 fun i : Fin N => f (τ i.succ) - f (τ i.castSucc))
        ((P.prod P).map (brownPath hB))) t =
        ∫ f : C(ℝ, ℝ), exp ((∑ i, t i * (f (τ i.succ) - f (τ i.castSucc)) : ℝ) * I)
          ∂((P.prod P).map (brownPath hB)) := by
      rw [charFun_apply, integral_map m.aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun f => ?_)
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [e1, cf N τ mono fun i => t i]
    refine Finset.prod_congr rfl fun i _ => ?_
    have le : τ i.castSucc ≤ τ i.succ := mono i.castSucc_le_succ
    have nn : (0 : ℝ) ≤ 2 * (τ i.succ - τ i.castSucc) := by linarith
    rw [law _ _ le, charFun_gaussianReal]
    push_cast [Real.coe_toNNReal _ nn]
    ring_nf

/-- Two-sided Brownian motion of diffusivity `2` has a law on `C(ℝ, ℝ)`. -/
theorem exists_isBrownianLaw : ∃ β : Measure C(ℝ, ℝ), IsBrownianLaw β := by
  obtain ⟨Ω, _, P, B, _, hB⟩ := exists_standardBM
  exact ⟨_, isBrownianLaw_brownPath hB⟩

/-- Brownian motion in the sense of Mathlib exists. -/
theorem exists_isBrownianReal : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ), IsProbabilityMeasure P ∧ IsBrownianReal W P := by
  obtain ⟨Ω, _, P, B, hP, hB⟩ := exists_standardBM
  exact ⟨Ω, inferInstance, P, B, hP, ⟨hB.pre, ae_of_all _ hB.continuous⟩⟩

end FiniteRangeExclusion.Donsker
