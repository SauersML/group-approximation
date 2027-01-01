/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Sign.Duhamel
public import FiniteRangeExclusion.Growth.Sign.Space
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# The derivative of the mean of a product at several times

`Dual.add`, `Dual.smul`, `Dual.sum'`: sums and multiples of operators with adjoints.
`exists_chain`: the function `chain R l G`, for rules `R` that depend linearly on finitely many rates, is
represented by a differentiable function of the rates with values in a Banach space, and the derivative
is the one of Duhamel's formula.
-/

@[expose] public section

set_option autoImplicit false

open NormedSpace

namespace FiniteRangeExclusion.Growth.Sign

variable {X : Type*}

/-! ### Sums of operators with adjoints -/

namespace Dual

variable {ν : X → ℝ} {A A' B B' : Op X}

theorem add (hA : Dual ν A A') (hB : Dual ν B B') : Dual ν (A + B) (A' + B') where
  sum := by
    obtain ⟨C, hC⟩ := hA.sum
    obtain ⟨D, hD⟩ := hB.sum
    refine ⟨C + D, fun f hf => ?_⟩
    obtain ⟨h1, h2⟩ := hC f hf
    obtain ⟨h3, h4⟩ := hD f hf
    have e : ∀ h, ν h * (A + B) f h = ν h * A f h + ν h * B f h := fun h =>
      mul_add (ν h) (A f h) (B f h)
    have hs : Summable fun h => ν h * (A + B) f h := by
      simp only [e]
      exact h1.add h3
    refine ⟨hs, ?_⟩
    calc ∑' h, |ν h * (A + B) f h| ≤ ∑' h, (|ν h * A f h| + |ν h * B f h|) := by
          refine hs.abs.tsum_le_tsum (fun h => ?_) (h1.abs.add h3.abs)
          rw [e h]
          exact abs_add_le _ _
      _ = ∑' h, |ν h * A f h| + ∑' h, |ν h * B f h| := h1.abs.tsum_add h3.abs
      _ ≤ (C + D) * ∑' h, |ν h * f h| := by
          rw [add_mul]
          exact add_le_add h2 h4
  bdd := by
    obtain ⟨C, hC⟩ := hA.bdd
    obtain ⟨D, hD⟩ := hB.bdd
    refine ⟨C + D, fun g M hM h => ?_⟩
    have h1 : |A' g h + B' g h| ≤ C * M + D * M :=
      (abs_add_le _ _).trans (add_le_add (hC g M hM h) (hD g M hM h))
    rw [add_mul]
    exact h1
  pairing := by
    intro f g hf hg
    obtain ⟨C, hC⟩ := hA.sum
    obtain ⟨D, hD⟩ := hB.sum
    have s1 := summable_bdd_mul hg (hC f hf).1
    have s2 := summable_bdd_mul hg (hD f hf).1
    have s3 := summable_bdd_mul (hA.bdd_apply hg) hf
    have s4 := summable_bdd_mul (hB.bdd_apply hg) hf
    have e1 : ∀ h, ν h * (g h * (A + B) f h) = ν h * (g h * A f h) + ν h * (g h * B f h) := by
      intro h
      change ν h * (g h * (A f h + B f h)) = _
      ring
    have e2 : ∀ h, ν h * ((A' + B') g h * f h) = ν h * (A' g h * f h) + ν h * (B' g h * f h) := by
      intro h
      change ν h * ((A' g h + B' g h) * f h) = _
      ring
    rw [tsum_congr e1, tsum_congr e2, s1.tsum_add s2, s3.tsum_add s4, hA.pairing f g hf hg,
      hB.pairing f g hf hg]

theorem smul (hA : Dual ν A A') (c : ℝ) : Dual ν (c • A) (c • A') where
  sum := by
    obtain ⟨C, hC⟩ := hA.sum
    refine ⟨|c| * C, fun f hf => ?_⟩
    obtain ⟨h1, h2⟩ := hC f hf
    have e : ∀ h, ν h * (c • A) f h = c * (ν h * A f h) := fun h =>
      mul_left_comm (ν h) c (A f h)
    have e' : ∀ h, |ν h * (c • A) f h| = |c| * |ν h * A f h| := fun h => by
      rw [e h, abs_mul]
    refine ⟨?_, ?_⟩
    · simp only [e]
      exact h1.mul_left c
    · rw [tsum_congr e', tsum_mul_left, mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
  bdd := by
    obtain ⟨C, hC⟩ := hA.bdd
    refine ⟨|c| * C, fun g M hM h => ?_⟩
    change |c * A' g h| ≤ |c| * C * M
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC g M hM h) (abs_nonneg c)
  pairing := by
    intro f g hf hg
    have e1 : ∀ h, ν h * (g h * (c • A) f h) = c * (ν h * (g h * A f h)) := by
      intro h
      change ν h * (g h * (c * A f h)) = _
      ring
    have e2 : ∀ h, ν h * ((c • A') g h * f h) = c * (ν h * (A' g h * f h)) := by
      intro h
      change ν h * (c * A' g h * f h) = _
      ring
    rw [tsum_congr e1, tsum_congr e2, tsum_mul_left, tsum_mul_left, hA.pairing f g hf hg]

theorem zero : Dual ν (0 : Op X) (0 : Op X) where
  sum := by
    refine ⟨0, fun f _ => ?_⟩
    have e : ∀ h, ν h * (0 : Op X) f h = 0 := fun h => mul_zero (ν h)
    refine ⟨?_, ?_⟩
    · simp only [e]
      exact summable_zero
    · simp only [e, abs_zero, tsum_zero, zero_mul, le_refl]
  bdd := by
    refine ⟨0, fun g M _ h => ?_⟩
    change |(0 : ℝ)| ≤ 0 * M
    rw [abs_zero, zero_mul]
  pairing := by
    intro f g _ _
    have e1 : ∀ h, ν h * (g h * (0 : Op X) f h) = 0 := by
      intro h
      change ν h * (g h * 0) = 0
      ring
    have e2 : ∀ h, ν h * ((0 : Op X) g h * f h) = 0 := by
      intro h
      change ν h * (0 * f h) = 0
      ring
    rw [tsum_congr e1, tsum_congr e2]

theorem sum' {ι : Type*} (s : Finset ι) {A A' : ι → Op X} (h : ∀ i, Dual ν (A i) (A' i)) :
    Dual ν (∑ i ∈ s, A i) (∑ i ∈ s, A' i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

end Dual

theorem Bdd.mul {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (f * g) := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨K, hK⟩ := hg
  refine ⟨M * K, fun h => ?_⟩
  rw [Pi.mul_apply, abs_mul]
  exact mul_le_mul (hM h) (hK h) (abs_nonneg _) ((abs_nonneg _).trans (hM h))

theorem bdd_one : Bdd (1 : X → ℝ) := ⟨1, fun _ => le_of_eq abs_one⟩

/-! ### Pairs that stand for summable functions -/

/-- The pair stands for a `ν`-summable function. -/
def Good (ν : X → ℝ) (e : Pairs X) : Prop :=
  e.1 = 0 ∧ ∀ h, ν h = 0 → e.2 h = 0

variable {ν a : X → ℝ}

theorem Good.rep {e : Pairs X} (he : Good ν e) (a : X → ℝ) :
    Rep ν a e fun h => (ν h)⁻¹ * e.2 h := by
  intro h
  rw [he.1, zero_mul, zero_add]
  by_cases hν : ν h = 0
  · rw [hν, he.2 h hν, zero_mul]
  · exact mul_inv_cancel_left₀ hν (e.2 h)

theorem Rep.good {e : Pairs X} {f : X → ℝ} (hf : Rep ν a e f) (he : e.1 = 0) : Good ν e := by
  refine ⟨he, fun h hν => ?_⟩
  have h1 := hf h
  rw [he, hν, zero_mul, zero_mul, zero_add] at h1
  exact h1.symm

theorem Good.add {e e' : Pairs X} (he : Good ν e) (he' : Good ν e') : Good ν (e + e') := by
  refine ⟨?_, fun h hν => ?_⟩
  · change e.1 + e'.1 = 0
    rw [he.1, he'.1, add_zero]
  · change e.2 h + e'.2 h = 0
    rw [he.2 h hν, he'.2 h hν, add_zero]

theorem Good.exp {T : Pairs X →L[ℝ] Pairs X} {A : Op X} (hT : Lift ν a T A) (t : ℝ) {e : Pairs X}
    (he : Good ν e) : Good ν (NormedSpace.exp (t • T) e) :=
  (hT.rep_exp t (he.rep a)).good ((hT.fst_exp t e).trans he.1)

theorem Lift.good {T : Pairs X →L[ℝ] Pairs X} {A : Op X} (hT : Lift ν a T A) {e : Pairs X}
    {f : X → ℝ} (hf : Rep ν a e f) : Good ν (T e) :=
  (hT.rep e f hf).good (hT.fst e)

theorem Lift.snd {T : Pairs X →L[ℝ] Pairs X} {A : Op X} (hT : Lift ν a T A) {e : Pairs X}
    {f : X → ℝ} (hf : Rep ν a e f) (h : X) : (T e).2 h = ν h * A f h := by
  rw [hT.rep e f hf h, hT.fst, zero_mul, zero_add]

theorem MulLift.good {T : Pairs X →L[ℝ] Pairs X} {H : X → ℝ} (hT : MulLift ν a T H) {e : Pairs X}
    (he : Good ν e) : Good ν (T e) :=
  (hT.rep e _ (he.rep a)).good ((hT.fst e).trans he.1)

theorem MulLift.snd {T : Pairs X →L[ℝ] Pairs X} {H : X → ℝ} (hT : MulLift ν a T H) {e : Pairs X}
    (he : Good ν e) (h : X) : (T e).2 h = H h * e.2 h := by
  have h1 := hT.rep e _ (he.rep a) h
  have h2 := he.rep a h
  rw [hT.fst, he.1, zero_mul, zero_add] at h1
  rw [he.1, zero_mul, zero_add] at h2
  rw [← h1, ← h2, Pi.mul_apply, mul_left_comm]

/-- A linear functional of the derivative of the exponential, applied to a vector. -/
theorem apply_duhamelMap (T S : Pairs X →L[ℝ] Pairs X) (t : ℝ) (e : Pairs X)
    (L : Pairs X →L[ℝ] ℝ) :
    L (duhamelMap t T S e) =
      ∫ s in (0 : ℝ)..t, L (NormedSpace.exp ((t - s) • T) (S (NormedSpace.exp (s • T) e))) := by
  have hc : Continuous fun s : ℝ =>
      NormedSpace.exp ((t - s) • T) * S * NormedSpace.exp (s • T) :=
    (((continuous_exp_smul T).comp (continuous_const.sub continuous_id)).mul
      continuous_const).mul (continuous_exp_smul T)
  have h1 := (L.comp (ContinuousLinearMap.apply ℝ (Pairs X) e)).intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
  rw [duhamelMap_apply]
  exact h1.symm

/-! ### The derivative -/

/-- The vector with entry one at `i` and zero elsewhere. -/
def unitVec {ι : Type*} [DecidableEq ι] (i : ι) : ι → ℝ := fun j => if i = j then 1 else 0

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The chain of functions as a differentiable function of the rates.** -/
theorem exists_chain {R R' : Op X} {A A' : ι → Op X} (hR : Dual ν R R')
    (hA : ∀ i, Dual ν (A i) (A' i)) (hRa : Summable fun h => ν h * R a h)
    (hAa : ∀ i, Summable fun h => ν h * A i a h) {G : X → ℝ}
    (hG : Summable fun h => ν h * (G h - a h)) :
    ∀ l : List ((X → ℝ) × ℝ), (∀ p ∈ l, Factor ν a p.1) →
      ∃ w : (ι → ℝ) → Pairs X,
        (∀ r, (w r).1 = 1 ∧ Rep ν a (w r) (chain (R + ∑ i, r i • A i) l G)) ∧
        ∀ r, ∃ w' : (ι → ℝ) →L[ℝ] Pairs X, HasFDerivAt w w' r ∧
          ∀ i, Good ν (w' (unitVec i)) ∧ ∀ B, Bdd B →
            ∑' h, B h * (w' (unitVec i)).2 h =
              response ν (R + ∑ i, r i • A i) (R' + ∑ i, r i • A' i) (A i) B l G := by
  obtain ⟨T₀, hT₀⟩ := exists_lift (a := a) hR.sum hRa
  choose T hT using fun i => exists_lift (a := a) (hA i).sum (hAa i)
  let D : (ι → ℝ) →L[ℝ] (Pairs X →L[ℝ] Pairs X) :=
    ∑ i, (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).smulRight (T i)
  have hD : ∀ r, D r = ∑ i, r i • T i := by
    intro r
    exact map_sum (ContinuousLinearMap.apply ℝ (Pairs X →L[ℝ] Pairs X) r)
      (fun i => (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).smulRight (T i)) Finset.univ
  have hDi : ∀ i, D (unitVec i) = T i := by
    intro i
    rw [hD]
    simp only [unitVec, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hTr : ∀ r, Lift ν a (T₀ + D r) (R + ∑ i, r i • A i) := by
    intro r
    rw [hD]
    exact hT₀.add (Lift.sum Finset.univ fun i => (hT i).smul (r i))
  have hdual : ∀ r : ι → ℝ, Dual ν (R + ∑ i, r i • A i) (R' + ∑ i, r i • A' i) := fun r =>
    hR.add (Dual.sum' Finset.univ fun i => (hA i).smul (r i))
  intro l
  induction l with
  | nil =>
    intro _
    refine ⟨fun _ => (1, toL1 _ hG), fun r => ⟨rfl, fun h => ?_⟩, fun r =>
      ⟨0, hasFDerivAt_const _ _, fun i => ⟨⟨rfl, fun h _ => rfl⟩, fun B _ => ?_⟩⟩⟩
    · change ν h * G h = 1 * (ν h * a h) + ν h * (G h - a h)
      ring
    · have e : ∀ h, B h * ((0 : (ι → ℝ) →L[ℝ] Pairs X) (unitVec i)).2 h = 0 := fun h =>
        mul_zero (B h)
      exact (tsum_congr e).trans tsum_zero
  | cons p l ih =>
    intro hl
    obtain ⟨H, t⟩ := p
    obtain ⟨w, hw1, hw2⟩ := ih fun p hp => hl p (List.mem_cons_of_mem _ hp)
    have hH : Factor ν a H := hl (H, t) List.mem_cons_self
    obtain ⟨M, hM⟩ := exists_mulLift hH
    refine ⟨fun r => M (NormedSpace.exp (t • (T₀ + D r)) (w r)), fun r => ⟨?_, ?_⟩, fun r => ?_⟩
    · change (M (NormedSpace.exp (t • (T₀ + D r)) (w r))).1 = 1
      rw [hM.fst, (hTr r).fst_exp, (hw1 r).1]
    · exact hM.rep _ _ ((hTr r).rep_exp t (hw1 r).2)
    obtain ⟨w', hw', hw''⟩ := hw2 r
    have hE : HasFDerivAt (fun r : ι → ℝ => NormedSpace.exp (t • (T₀ + D r)))
        ((duhamelMap t (T₀ + D r)).comp D) r := by
      have h0 : HasFDerivAt (fun r : ι → ℝ => T₀ + D r) D r := D.hasFDerivAt.const_add T₀
      have h1 := HasFDerivAt.comp r (hasFDerivAt_exp_smul t (T₀ + D r)) h0
      exact h1
    refine ⟨M.comp ((NormedSpace.exp (t • (T₀ + D r))).comp w' +
      ((duhamelMap t (T₀ + D r)).comp D).flip (w r)),
      M.hasFDerivAt.comp r (hE.clm_apply hw'), fun i => ?_⟩
    obtain ⟨hgood, hresp⟩ := hw'' i
    -- the two parts of the derivative in the direction `i`
    have hval : (M.comp ((NormedSpace.exp (t • (T₀ + D r))).comp w' +
        ((duhamelMap t (T₀ + D r)).comp D).flip (w r))) (unitVec i) =
        M (NormedSpace.exp (t • (T₀ + D r)) (w' (unitVec i)) +
          duhamelMap t (T₀ + D r) (T i) (w r)) := by
      have h1 : (M.comp ((NormedSpace.exp (t • (T₀ + D r))).comp w' +
          ((duhamelMap t (T₀ + D r)).comp D).flip (w r))) (unitVec i) =
          M (NormedSpace.exp (t • (T₀ + D r)) (w' (unitVec i)) +
            duhamelMap t (T₀ + D r) (D (unitVec i)) (w r)) := rfl
      rw [h1, hDi i]
    have hq : ∀ s : ℝ, Good ν (T i (NormedSpace.exp (s • (T₀ + D r)) (w r))) := fun s =>
      (hT i).good ((hTr r).rep_exp s (hw1 r).2)
    have hq' : ∀ s : ℝ, Good ν (NormedSpace.exp ((t - s) • (T₀ + D r))
        (T i (NormedSpace.exp (s • (T₀ + D r)) (w r)))) := fun s => Good.exp (hTr r) (t - s) (hq s)
    have hP : Good ν (NormedSpace.exp (t • (T₀ + D r)) (w' (unitVec i))) :=
      Good.exp (hTr r) t hgood
    have hQ : Good ν (duhamelMap t (T₀ + D r) (T i) (w r)) := by
      refine ⟨?_, fun h hν => ?_⟩
      · have h1 := apply_duhamelMap (T₀ + D r) (T i) t (w r) (ContinuousLinearMap.fst ℝ ℝ (L1 X))
        refine h1.trans ?_
        have h2 : ∀ s : ℝ, (ContinuousLinearMap.fst ℝ ℝ (L1 X)) (NormedSpace.exp
            ((t - s) • (T₀ + D r)) (T i (NormedSpace.exp (s • (T₀ + D r)) (w r)))) = 0 :=
          fun s => (hq' s).1
        simp only [h2, intervalIntegral.integral_zero]
      · have h1 := apply_duhamelMap (T₀ + D r) (T i) t (w r)
          ((evalL1 h).comp (ContinuousLinearMap.snd ℝ ℝ (L1 X)))
        refine h1.trans ?_
        have h2 : ∀ s : ℝ, ((evalL1 h).comp (ContinuousLinearMap.snd ℝ ℝ (L1 X)))
            (NormedSpace.exp ((t - s) • (T₀ + D r))
              (T i (NormedSpace.exp (s • (T₀ + D r)) (w r)))) = 0 :=
          fun s => (hq' s).2 h hν
        simp only [h2, intervalIntegral.integral_zero]
    rw [hval]
    refine ⟨hM.good (hP.add hQ), fun B hB => ?_⟩
    have hBH : Bdd (B * H) := hB.mul hH.1
    have hflow : Bdd (flow (R' + ∑ i, r i • A' i) t (B * H)) := bdd_flow (hdual r) hBH t
    -- the part from the later times
    have e1 : ∑' h, (B * H) h * (NormedSpace.exp (t • (T₀ + D r)) (w' (unitVec i))).2 h =
        response ν (R + ∑ i, r i • A i) (R' + ∑ i, r i • A' i) (A i)
          (flow (R' + ∑ i, r i • A' i) t (B * H)) l G := by
      rw [tsum_mul_flow (hdual r) (hTr r) hBH t hgood.1 (hgood.rep a)]
      exact hresp _ hflow
    -- the part from this interval
    have e2 : ∑' h, (B * H) h * (duhamelMap t (T₀ + D r) (T i) (w r)).2 h =
        ∫ s in (0 : ℝ)..t, ∑' h, ν h * (flow (R' + ∑ i, r i • A' i) (t - s) (B * H) h *
          A i (flow (R + ∑ i, r i • A i) s (chain (R + ∑ i, r i • A i) l G)) h) := by
      have h1 := apply_duhamelMap (T₀ + D r) (T i) t (w r)
        ((pair (B * H) hBH).comp (ContinuousLinearMap.snd ℝ ℝ (L1 X)))
      refine h1.trans (intervalIntegral.integral_congr fun s _ => ?_)
      have h3 := (hTr r).rep_exp s (hw1 r).2
      have h2 := tsum_mul_flow (hdual r) (hTr r) hBH (t - s) (hq s).1 ((hq s).rep a)
      refine h2.trans (tsum_congr fun h => ?_)
      rw [(hT i).snd h3, mul_left_comm]
    have e3 : ∀ h, B h * (M (NormedSpace.exp (t • (T₀ + D r)) (w' (unitVec i)) +
        duhamelMap t (T₀ + D r) (T i) (w r))).2 h =
        (B * H) h * (NormedSpace.exp (t • (T₀ + D r)) (w' (unitVec i))).2 h +
          (B * H) h * (duhamelMap t (T₀ + D r) (T i) (w r)).2 h := by
      intro h
      have h1 : (NormedSpace.exp (t • (T₀ + D r)) (w' (unitVec i)) +
          duhamelMap t (T₀ + D r) (T i) (w r)).2 h =
          (NormedSpace.exp (t • (T₀ + D r)) (w' (unitVec i))).2 h +
            (duhamelMap t (T₀ + D r) (T i) (w r)).2 h := rfl
      rw [hM.snd (hP.add hQ) h, h1, Pi.mul_apply]
      ring
    have e4 : response ν (R + ∑ i, r i • A i) (R' + ∑ i, r i • A' i) (A i) B ((H, t) :: l) G =
        (∫ s in (0 : ℝ)..t, ∑' h, ν h * (flow (R' + ∑ i, r i • A' i) (t - s) (B * H) h *
          A i (flow (R + ∑ i, r i • A i) s (chain (R + ∑ i, r i • A i) l G)) h)) +
        response ν (R + ∑ i, r i • A i) (R' + ∑ i, r i • A' i) (A i)
          (flow (R' + ∑ i, r i • A' i) t (B * H)) l G := rfl
    rw [e4, tsum_congr e3, (summable_bdd_mul_L1 hBH _).tsum_add (summable_bdd_mul_L1 hBH _), e1, e2,
      add_comm]

end FiniteRangeExclusion.Growth.Sign
