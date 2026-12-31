/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The cone operator on differential forms

`cone0 a z = ∫₀¹ t^q a(tz)(z, ·) dt` satisfies `d (cone0 a) + cone0 (d a) = a` in positive degree.
Forms of all degrees are collected in `Graded`, so that no degrees have to be cast.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open ContinuousAlternatingMap MeasureTheory Finset
open scoped ContDiff

namespace RankOneMERigidity.Lib.Whitney

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A field of complex valued `n`-forms. -/
abbrev Field (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  E → E [⋀^Fin n]→L[ℝ] ℂ

/-- The cone operator with vertex the origin. -/
noncomputable def cone0 {q : ℕ} (a : Field E (q + 1)) : Field E q :=
  fun z => ∫ t in (0 : ℝ)..1, t ^ q • (a (t • z)).curryLeft z

theorem contDiff_integrand {q : ℕ} {a : Field E (q + 1)} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ fun p : E × ℝ => p.2 ^ q • (a (p.2 • p.1)).curryLeft p.1 := by
  have h1 : ContDiff ℝ ∞ fun p : E × ℝ => a (p.2 • p.1) := ha.comp (contDiff_snd.smul contDiff_fst)
  have hB : IsBoundedBilinearMap ℝ fun p : (E [⋀^Fin (q + 1)]→L[ℝ] ℂ) × E => p.1.curryLeft p.2 :=
    { add_left := fun x y z => by rw [curryLeft_add]; rfl
      smul_left := fun r x y => by rw [curryLeft_smul]; rfl
      add_right := fun x y z => map_add _ _ _
      smul_right := fun r x y => map_smul _ _ _
      bound := ⟨1, one_pos, fun x y => by
        rw [one_mul]
        refine (x.curryLeft.le_opNorm y).trans ?_
        rw [norm_curryLeft]⟩ }
  have h2 : ContDiff ℝ ∞ fun p : E × ℝ => (a (p.2 • p.1)).curryLeft p.1 :=
    hB.contDiff.comp (h1.prodMk contDiff_fst)
  exact (contDiff_snd.pow q).smul h2

theorem contDiff_cone0 {q : ℕ} {a : Field E (q + 1)} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (cone0 a) := by
  rw [contDiff_infty]
  intro m
  exact ContDiff.parametric_intervalIntegral (n := (m : ℕ∞))
    ((contDiff_integrand ha).of_le (by exact_mod_cast le_top))

theorem cone0_apply {q : ℕ} {a : Field E (q + 1)} (ha : ContDiff ℝ ∞ a) (z : E)
    (w : Fin q → E) :
    cone0 a z w = ∫ t in (0 : ℝ)..1, t ^ q • a (t • z) (Fin.cons z w) := by
  have hc : Continuous fun t : ℝ => t ^ q • (a (t • z)).curryLeft z :=
    (contDiff_integrand ha).continuous.comp (Continuous.prodMk_right z)
  have h := (ContinuousAlternatingMap.apply ℝ E ℂ w).intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := volume) 0 1)
  exact h.symm

theorem hasFDerivAt_cone0_apply {q : ℕ} {a : Field E (q + 1)} (ha : ContDiff ℝ ∞ a) (z u : E)
    (w : Fin q → E) :
    fderiv ℝ (fun y => cone0 a y w) z u = ∫ t in (0 : ℝ)..1,
      t ^ q • (t • fderiv ℝ a (t • z) u (Fin.cons z w) + a (t • z) (Fin.cons u w)) := by
  have had : Differentiable ℝ a := ha.differentiable (by simp)
  set f : E → ℝ → ℂ := fun y t => t ^ q • a (t • y) (Fin.cons y w) with hf
  have hF : ContDiff ℝ ∞ f.uncurry :=
    (ContinuousAlternatingMap.apply ℝ E ℂ w).contDiff.comp (contDiff_integrand ha)
  have h1 : (fun y => cone0 a y w) = fun y => ∫ t in (0 : ℝ)..1, f y t :=
    funext fun y => cone0_apply ha y w
  have h2 := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := f)
    (x₀ := z) (u := Set.univ) Filter.univ_mem (a := 0) (b := 1)
    (hF.of_le (by exact_mod_cast le_top)).contDiffOn
  have hD : ∀ (t : ℝ) (u : E), fderiv ℝ (fun y => f y t) z u =
      t ^ q • (fderiv ℝ a (t • z) (t • u) (Fin.cons z w) + a (t • z) (Fin.cons u w)) := by
    intro t u
    let L : (E [⋀^Fin (q + 1)]→L[ℝ] ℂ) →L[ℝ] E →L[ℝ] ℂ :=
      (ContinuousLinearMap.compL ℝ E (E [⋀^Fin q]→L[ℝ] ℂ) ℂ
        (ContinuousAlternatingMap.apply ℝ E ℂ w)).comp
      (curryLeftLI (𝕜 := ℝ) (E := E) (F := ℂ) (n := q)).toContinuousLinearMap
    have h3 : HasFDerivAt (fun y : E => a (t • y))
        ((fderiv ℝ a (t • z)).comp (t • ContinuousLinearMap.id ℝ E)) z :=
      (had (t • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul t)
    have h4 : HasFDerivAt (fun y : E => L (a (t • y)))
        (L.comp ((fderiv ℝ a (t • z)).comp (t • ContinuousLinearMap.id ℝ E))) z :=
      L.hasFDerivAt.comp z h3
    have h5 := (h4.clm_apply (hasFDerivAt_id z)).const_smul (t ^ q)
    have h6 : (fun y => f y t) = fun y => t ^ q • L (a (t • y)) (id y) := rfl
    refine (DFunLike.congr_fun h5.fderiv u).trans ?_
    exact congrArg (fun v : ℂ => t ^ q • v)
      (add_comm (a (t • z) (Fin.cons u w)) (fderiv ℝ a (t • z) (t • u) (Fin.cons z w)))
  rw [h1, h2.fderiv]
  have hc : Continuous fun t : ℝ => fderiv ℝ (fun y => f y t) z := by
    have : ContDiff ℝ ∞ fun t : ℝ => fderiv ℝ (fun y => f y t) z := by
      refine ContDiff.fderiv (f := fun t y => f y t) (n := ∞) (m := ∞) ?_ contDiff_const (by simp)
      exact hF.comp (contDiff_snd.prodMk contDiff_fst)
    exact this.continuous
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [hD t u, map_smul]
  rfl

/-- **The cone formula** in positive degree. -/
theorem extDeriv_cone0 {q : ℕ} {a : Field E (q + 1)} (ha : ContDiff ℝ ∞ a) (z : E) :
    extDeriv (cone0 a) z + cone0 (extDeriv a) z = a z := by
  have had : Differentiable ℝ a := ha.differentiable (by simp)
  have hda : ContDiff ℝ ∞ (extDeriv a) := by
    have h1 : ContDiff ℝ ∞ (fderiv ℝ a) := ha.fderiv_right (by simp)
    exact (alternatizeUncurryFinCLM ℝ E ℂ).contDiff.comp h1
  ext v
  have hK : Differentiable ℝ (cone0 a) := (contDiff_cone0 ha).differentiable (by simp)
  rw [ContinuousAlternatingMap.add_apply, extDeriv_apply (hK z), cone0_apply hda]
  simp only [hasFDerivAt_cone0_apply ha]
  -- continuity of the pieces
  have c1 : Continuous fun t : ℝ => a (t • z) :=
    ha.continuous.comp (continuous_id.smul continuous_const)
  have c2 : Continuous fun t : ℝ => fderiv ℝ a (t • z) :=
    (ha.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)
  have ev : ∀ (m : Fin (q + 1) → E) (g : ℝ → E [⋀^Fin (q + 1)]→L[ℝ] ℂ), Continuous g →
      Continuous fun t => g t m := fun m g hg =>
    (ContinuousAlternatingMap.apply ℝ E ℂ m).continuous.comp hg
  have ci : ∀ i : Fin (q + 1), Continuous fun t : ℝ => t ^ q •
      (t • fderiv ℝ a (t • z) (v i) (Fin.cons z (i.removeNth v)) +
        a (t • z) (Fin.cons (v i) (i.removeNth v))) := fun i =>
    (continuous_id.pow q).smul ((continuous_id.smul
      (ev _ _ (c2.clm_apply continuous_const))).add (ev _ _ c1))
  have cd : Continuous fun t : ℝ => t ^ (q + 1) • extDeriv a (t • z) (Fin.cons z v) := by
    refine (continuous_id.pow (q + 1)).smul ?_
    exact (ContinuousAlternatingMap.apply ℝ E ℂ (Fin.cons z v)).continuous.comp
      (hda.continuous.comp (continuous_id.smul continuous_const))
  have hsum : (∑ i : Fin (q + 1), (-1 : ℤ) ^ (i : ℕ) • ∫ t in (0 : ℝ)..1, t ^ q •
      (t • fderiv ℝ a (t • z) (v i) (Fin.cons z (i.removeNth v)) +
        a (t • z) (Fin.cons (v i) (i.removeNth v)))) =
      ∫ t in (0 : ℝ)..1, ∑ i : Fin (q + 1), (-1 : ℤ) ^ (i : ℕ) • (t ^ q •
        (t • fderiv ℝ a (t • z) (v i) (Fin.cons z (i.removeNth v)) +
          a (t • z) (Fin.cons (v i) (i.removeNth v)))) := by
    rw [intervalIntegral.integral_finsetSum fun (i : Fin (q + 1)) _ =>
      (show Continuous fun t : ℝ => (-1 : ℤ) ^ (i : ℕ) • (t ^ q •
        (t • fderiv ℝ a (t • z) (v i) (Fin.cons z (i.removeNth v)) +
          a (t • z) (Fin.cons (v i) (i.removeNth v)))) from
        (ci i).const_smul _).intervalIntegrable 0 1]
    refine sum_congr rfl fun i _ => ?_
    rcases neg_one_pow_eq_or ℤ (i : ℕ) with h | h <;>
      simp only [h, one_smul, neg_one_zsmul, intervalIntegral.integral_neg]
  have cs : Continuous fun t : ℝ => ∑ i : Fin (q + 1), (-1 : ℤ) ^ (i : ℕ) • (t ^ q •
      (t • fderiv ℝ a (t • z) (v i) (Fin.cons z (i.removeNth v)) +
        a (t • z) (Fin.cons (v i) (i.removeNth v)))) :=
    continuous_finsetSum _ fun i _ => (ci i).const_smul _
  rw [hsum, ← intervalIntegral.integral_add (cs.intervalIntegrable 0 1) (cd.intervalIntegrable 0 1)]
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ (q + 1) • a (t • z) v)
      ((∑ i : Fin (q + 1), (-1 : ℤ) ^ (i : ℕ) • (t ^ q •
        (t • fderiv ℝ a (t • z) (v i) (Fin.cons z (i.removeNth v)) +
          a (t • z) (Fin.cons (v i) (i.removeNth v))))) +
        t ^ (q + 1) • extDeriv a (t • z) (Fin.cons z v)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => a (t • z)) (fderiv ℝ a (t • z) z) t := by
      have := (had (t • z)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const z)
      rwa [one_smul] at this
    have h2 : HasDerivAt (fun t : ℝ => a (t • z) v) (fderiv ℝ a (t • z) z v) t :=
      (ContinuousAlternatingMap.apply ℝ E ℂ v).hasFDerivAt.comp_hasDerivAt t h1
    have h3 := (hasDerivAt_pow (q + 1) t).smul h2
    refine h3.congr_deriv ?_
    have e1 : ∀ i : Fin (q + 1), (-1 : ℤ) ^ (i : ℕ) • a (t • z) (Fin.cons (v i) (i.removeNth v)) =
        a (t • z) v := by
      intro i
      have h := (a (t • z)).map_insertNth i (v i) (i.removeNth v)
      rw [Fin.insertNth_self_removeNth] at h
      exact h.symm
    have e2 : extDeriv a (t • z) (Fin.cons z v) = fderiv ℝ a (t • z) z v -
        ∑ i : Fin (q + 1), (-1 : ℤ) ^ (i : ℕ) •
          fderiv ℝ a (t • z) (v i) (Fin.cons z (i.removeNth v)) := by
      rw [extDeriv_apply (had _), Fin.sum_univ_succ, sub_eq_add_neg, ← sum_neg_distrib]
      have l : ∀ (m : Fin (q + 1) → E) (u : E),
          fderiv ℝ (fun y => a y m) (t • z) u = fderiv ℝ a (t • z) u m := by
        intro m u
        have h := (ContinuousAlternatingMap.apply ℝ E ℂ m).hasFDerivAt.comp (t • z)
          (had (t • z)).hasFDerivAt
        exact congrArg (fun L => L u) h.fderiv
      congr 1
      · rw [Fin.val_zero, pow_zero, one_smul, Fin.removeNth_zero, Fin.tail_cons, Fin.cons_zero, l]
      · refine sum_congr rfl fun i _ => ?_
        have h : (i.succ).removeNth (Fin.cons z v : Fin (q + 2) → E) =
            Fin.cons z (i.removeNth v) := by
          funext j
          cases j using Fin.cases with
          | zero => simp [Fin.removeNth]
          | succ j => simp [Fin.removeNth]
        rw [h, l, Fin.cons_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
    have e3 : ∑ i : Fin (q + 1), (-1 : ℤ) ^ (i : ℕ) • (t ^ q •
        (t • fderiv ℝ a (t • z) (v i) (Fin.cons z (i.removeNth v)) +
          a (t • z) (Fin.cons (v i) (i.removeNth v)))) =
        t ^ (q + 1) • (∑ i : Fin (q + 1), (-1 : ℤ) ^ (i : ℕ) •
          fderiv ℝ a (t • z) (v i) (Fin.cons z (i.removeNth v))) +
        ((q + 1 : ℕ) : ℝ) • t ^ q • a (t • z) v := by
      have h : ∀ i : Fin (q + 1), (-1 : ℤ) ^ (i : ℕ) • (t ^ q •
          (t • fderiv ℝ a (t • z) (v i) (Fin.cons z (i.removeNth v)) +
            a (t • z) (Fin.cons (v i) (i.removeNth v)))) =
          t ^ (q + 1) • ((-1 : ℤ) ^ (i : ℕ) •
            fderiv ℝ a (t • z) (v i) (Fin.cons z (i.removeNth v))) + t ^ q • a (t • z) v := by
        intro i
        rw [← e1 i, smul_add, smul_add, smul_smul, ← pow_succ, smul_comm, smul_comm _ (t ^ q)]
      rw [sum_congr rfl fun i _ => h i, sum_add_distrib, ← smul_sum, sum_const, card_univ,
        Fintype.card_fin, Nat.cast_smul_eq_nsmul]
    rw [e3, e2, smul_sub, Nat.add_sub_cancel, mul_smul]
    abel
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    ((cs.add cd).intervalIntegrable 0 1)]
  simp

/-- **The cone formula** in degree zero. -/
theorem cone0_extDeriv_zero {a : Field E 0} (ha : ContDiff ℝ ∞ a) (z : E) (w : Fin 0 → E) :
    cone0 (extDeriv a) z w = a z w - a 0 w := by
  have had : Differentiable ℝ a := ha.differentiable (by simp)
  have hda : ContDiff ℝ ∞ (extDeriv a) := by
    have h1 : ContDiff ℝ ∞ (fderiv ℝ a) := ha.fderiv_right (by simp)
    exact (alternatizeUncurryFinCLM ℝ E ℂ).contDiff.comp h1
  rw [cone0_apply hda]
  have e : ∀ t : ℝ, extDeriv a (t • z) (Fin.cons z w) = fderiv ℝ a (t • z) z w := by
    intro t
    have h := (ContinuousAlternatingMap.apply ℝ E ℂ w).hasFDerivAt.comp (t • z)
      (had (t • z)).hasFDerivAt
    have h' := congrArg (fun L => L z) h.fderiv
    rw [extDeriv_apply (had _), Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, Fin.cons_zero,
      Fin.removeNth_zero, Fin.tail_cons]
    exact h'
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => a (t • z) w) (fderiv ℝ a (t • z) z w) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => a (t • z)) (fderiv ℝ a (t • z) z) t := by
      have := (had (t • z)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const z)
      rwa [one_smul] at this
    exact (ContinuousAlternatingMap.apply ℝ E ℂ w).hasFDerivAt.comp_hasDerivAt t h1
  have c : Continuous fun t : ℝ => fderiv ℝ a (t • z) z w :=
    (ContinuousAlternatingMap.apply ℝ E ℂ w).continuous.comp
      (((ha.continuous_fderiv (by simp)).comp
        (continuous_id.smul continuous_const)).clm_apply continuous_const)
  simp only [pow_zero, one_smul, e]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (c.intervalIntegrable 0 1), one_smul, zero_smul]

end RankOneMERigidity.Lib.Whitney
