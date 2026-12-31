/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Pullback.ThetaMeas

/-!
# Joint measurability of the global homotopy and of Whitney forms
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

namespace RankOneMERigidity.Lib.Whitney

open Finset MeasureTheory Filter ContinuousAlternatingMap
open scoped ContDiff Topology

theorem stronglyMeasurable_finsum {α β ι : Type*} [MeasurableSpace α] [Countable ι]
    [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β] [AddCommMonoid β]
    [ContinuousAdd β] (f : ι → α → β) (hf : ∀ i, StronglyMeasurable (f i))
    (hfin : ∀ a, (Function.support fun i => f i a).Finite) :
    StronglyMeasurable fun a => ∑ᶠ i, f i a := by
  classical
  cases isEmpty_or_nonempty ι
  · simp only [finsum_of_isEmpty]
    by_cases h : Nonempty α
    · exact stronglyMeasurable_const
    · haveI := not_nonempty_iff.1 h
      exact StronglyMeasurable.of_subsingleton_dom
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun N a => ∑ i ∈ (range N).image e, f i a)
    (fun N => Finset.stronglyMeasurable_fun_sum _ fun i _ => hf i) (tendsto_pi_nhds.2 fun a => ?_)
  have h : ∀ᶠ N in atTop, (hfin a).toFinset ⊆ (range N).image e := by
    have h : ∀ i ∈ (hfin a).toFinset, ∀ᶠ N in atTop, i ∈ (range N).image e := by
      intro i _
      obtain ⟨n, hn⟩ := he i
      filter_upwards [eventually_gt_atTop n] with N hN
      exact mem_image.2 ⟨n, mem_range.2 hN, hn⟩
    exact (eventually_all_finset _).2 h
  refine tendsto_nhds_of_eventually_eq (h.mono fun N hN => ?_)
  refine (finsum_eq_sum_of_support_subset _ fun i hi => ?_).symm
  exact Finset.mem_coe.2 (hN ((hfin a).mem_toFinset.2 hi))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω]

theorem jMeas_const (a : Graded E) (ha : Smooth a) : JMeas fun _ : Ω => a := fun n =>
  (ha n).continuous.comp_stronglyMeasurable measurable_snd.stronglyMeasurable

theorem jMeas_M {ι : Type*} (φ : ι → E → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (i : ι)
    {b : Ω → Graded E} (hb : JMeas b) : JMeas fun om => M φ i (b om) := fun n =>
  ((hφ i).continuous.comp_stronglyMeasurable measurable_snd.stronglyMeasurable).smul (hb n)

theorem jMeas_W1 {ι : Type*} (φ : ι → E → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (i : ι)
    {b : Ω → Graded E} (hb : JMeas b) : JMeas fun om => W1 φ i (b om) := by
  intro n
  cases n with
  | zero => exact stronglyMeasurable_const
  | succ n =>
    have h1 : StronglyMeasurable fun p : Ω × E => fderiv ℝ (φ i) p.2 :=
      ((hφ i).continuous_fderiv (by simp)).comp_stronglyMeasurable measurable_snd.stronglyMeasurable
    have h2 := h1.prodMk (hb n)
    have h3 : Continuous fun q : (E →L[ℝ] ℝ) × (E [⋀^Fin n]→L[ℝ] ℂ) => q.1.smulRight q.2 :=
      isBoundedBilinearMap_smulRight.continuous
    exact ((alternatizeUncurryFinCLM ℝ E ℂ (n := n)).continuous.comp h3).comp_stronglyMeasurable h2

theorem jMeas_EW {ι : Type*} (φ : ι → E → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (l : List ι)
    {b : Ω → Graded E} (hb : JMeas b) : JMeas fun om => EW φ l (b om) := by
  induction l with
  | nil => exact hb
  | cons i l ih => exact jMeas_W1 φ hφ i ih

variable {Γ : Type*} [Group Γ] [MulAction Γ E] [Countable Γ] (c : Cover Γ E)

theorem jMeas_glob (m : ℕ) {β : Ω → (Fin (m + 1) → Γ) → Graded E} (hs : ∀ om x, Smooth (β om x))
    (hβ : ∀ x, JMeas fun om => β om x) : JMeas fun om => c.glob m (β om) := by
  intro n
  refine stronglyMeasurable_finsum
    (fun (x : Fin (m + 1) → Γ) (p : Ω × E) => c.term x (β p.1 x) n p.2) (fun x => ?_) fun p => ?_
  · exact jMeas_M c.φ c.contDiff_φ (x 0) (jMeas_EW c.φ c.contDiff_φ _ (hβ x)) n
  · have hA : IsCompact (Metric.closedBall p.2 1) := isCompact_closedBall _ _
    refine (Fintype.piFinset fun _ : Fin (m + 1) => c.near _ hA).finite_toSet.subset
      fun x hx => ?_
    refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => ?_)
    by_contra h
    exact hx (c.term_eventually_zero (hs p.1 x) hA h
      (Metric.closedBall_mem_nhds p.2 one_pos) n).self_of_nhds

theorem jMeas_const0 {a : Ω → ℂ} (ha : Measurable a) :
    JMeas fun om => Cover.const0 (E := E) (a om) := by
  intro n
  cases n with
  | zero =>
    let L : ℂ →ₗ[ℝ] (E [⋀^Fin 0]→L[ℝ] ℂ) :=
      { toFun := fun z => constOfIsEmpty ℝ E (Fin 0) z
        map_add' := fun _ _ => by
          ext v
          rfl
        map_smul' := fun _ _ => by
          ext v
          rfl }
    exact L.continuous_of_finiteDimensional.comp_stronglyMeasurable
      (ha.comp measurable_fst).stronglyMeasurable
  | succ n => exact stronglyMeasurable_const

theorem jMeas_whit (m : ℕ) {a : Ω → (Fin (m + 1) → Γ) → ℂ} (ha : ∀ x, Measurable fun om => a om x) :
    JMeas fun om => c.whit m (a om) :=
  jMeas_glob c m (fun _ _ => Cover.smooth_const0 _) fun x => jMeas_const0 (ha x)

theorem jMeas_homo (k : ℕ) {b : Ω → Graded E} (hs : ∀ om, Smooth (b om)) (hb : JMeas b) :
    JMeas fun om => c.homo k (b om) := by
  intro n
  have h : ∀ m, JMeas fun om => c.glob m (c.cones (b om) (m + 1)) := fun m =>
    jMeas_glob c m (fun om x => c.smooth_cones (hs om) _ x) fun x => jMeas_P c.diffeo _ hb
  exact Finset.stronglyMeasurable_fun_sum _ fun m _ => (h m n).const_smul (sgn m)

end RankOneMERigidity.Lib.Whitney
