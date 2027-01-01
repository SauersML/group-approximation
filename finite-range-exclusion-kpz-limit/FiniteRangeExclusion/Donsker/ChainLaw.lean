/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Challenge
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# The law of the Markov chain

`chainKernel` is the law of the chain whose expectations are `chainMean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace FiniteRangeExclusion.Donsker

open FiniteRangeExclusion

theorem measurable_cons (n : ℕ) :
    Measurable fun q : C(ℝ, ℝ) × (Fin n → C(ℝ, ℝ)) =>
      (Fin.cons q.1 q.2 : Fin (n + 1) → C(ℝ, ℝ)) := by
  refine measurable_pi_iff.2 fun i => ?_
  induction i using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero]
    exact measurable_fst
  | succ i =>
    simp only [Fin.cons_succ]
    exact (measurable_pi_apply i).comp measurable_snd

/-- The law of `(h_1, …, h_n)` for the chain that starts at `h`. -/
noncomputable def chainKernel (κ : ℝ → Kernel C(ℝ, ℝ) C(ℝ, ℝ)) :
    (n : ℕ) → (Fin n → ℝ) → Kernel C(ℝ, ℝ) (Fin n → C(ℝ, ℝ))
  | 0, _ => Kernel.const _ (Measure.dirac Fin.elim0)
  | n + 1, d =>
    ((κ (d 0)).compProd (Kernel.prodMkLeft C(ℝ, ℝ) (chainKernel κ n (Fin.tail d)))).map
      fun q => Fin.cons q.1 q.2

theorem isMarkovKernel_chainKernel (κ : ℝ → Kernel C(ℝ, ℝ) C(ℝ, ℝ)) :
    ∀ (n : ℕ) (d : Fin n → ℝ), (∀ i, IsMarkovKernel (κ (d i))) →
      IsMarkovKernel (chainKernel κ n d) := by
  intro n
  induction n with
  | zero =>
    intro d _
    unfold chainKernel
    infer_instance
  | succ n ih =>
    intro d hd
    have := hd 0
    have := ih (Fin.tail d) fun i => hd i.succ
    unfold chainKernel
    exact Kernel.IsMarkovKernel.map _ (measurable_cons n)

theorem integral_chainKernel (κ : ℝ → Kernel C(ℝ, ℝ) C(ℝ, ℝ)) {M : ℝ} :
    ∀ (n : ℕ) (d : Fin n → ℝ), (∀ i, IsMarkovKernel (κ (d i))) → ∀ (h : C(ℝ, ℝ))
      (F : (Fin n → C(ℝ, ℝ)) → ℝ), Measurable F → (∀ r, |F r| ≤ M) →
      ∫ r, F r ∂(chainKernel κ n d h) = chainMean κ n d h F := by
  intro n
  induction n with
  | zero =>
    intro d _ h F hF _
    unfold chainKernel chainMean
    rw [Kernel.const_apply, integral_dirac' _ _ hF.stronglyMeasurable]
  | succ n ih =>
    intro d hd h F hF hb
    have := hd 0
    have := isMarkovKernel_chainKernel κ n (Fin.tail d) fun i => hd i.succ
    have mc := measurable_cons n
    have mF : Measurable fun q : C(ℝ, ℝ) × (Fin n → C(ℝ, ℝ)) => F (Fin.cons q.1 q.2) :=
      hF.comp mc
    unfold chainKernel chainMean
    rw [Kernel.map_apply _ mc, integral_map mc.aemeasurable hF.aestronglyMeasurable,
      ProbabilityTheory.integral_compProd]
    · refine integral_congr_ae (ae_of_all _ fun g => ?_)
      change ∫ r, F (Fin.cons g r) ∂(chainKernel κ n (Fin.tail d) g) = _
      exact ih (Fin.tail d) (fun i => hd i.succ) g _
        (mF.comp (measurable_const.prodMk measurable_id)) fun r => hb _
    · exact Integrable.of_bound mF.aestronglyMeasurable M (ae_of_all _ fun q => hb _)

end FiniteRangeExclusion.Donsker
