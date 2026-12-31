/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RandomStirring.Defs

/-!
# The clocks

Almost surely all ring times are distinct and inside `(0, 1)`, and the occupation of disjoint time
cells by rings are independent Bernoulli variables.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace RandomStirring

/-- The uniform law on `[0, 1]`. -/
noncomputable abbrev unif : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc 0 1)

instance : IsProbabilityMeasure unif := ⟨by simp⟩

instance (β : ℝ) : IsProbabilityMeasure (clockLaw β) := by
  unfold clockLaw; infer_instance

instance (d : ℕ) (β : ℝ) : IsProbabilityMeasure (stirLaw d β) := by
  unfold stirLaw; infer_instance

/-- Two different coordinates of a product measure are independent. -/
lemma map_two {ι Y : Type*} [MeasurableSpace Y] (ν : ι → Measure Y)
    [∀ i, IsProbabilityMeasure (ν i)] {i j : ι} (h : i ≠ j) :
    (Measure.infinitePi ν).map (fun x => (x i, x j)) = (ν i).prod (ν j) := by
  classical
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  have m : Measurable fun x : ι → Y => (x i, x j) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  rw [Measure.map_apply m (hs.prod ht)]
  set t' : ι → Set Y := Function.update (fun _ => t) i s with ht'
  have e : (fun x : ι → Y => (x i, x j)) ⁻¹' s ×ˢ t = Set.pi ({i, j} : Finset ι) t' := by
    ext x
    simp [ht', h.symm]
  rw [e, Measure.infinitePi_pi, prod_pair h]
  · simp [ht', h.symm]
  · intro k _
    rw [ht']
    by_cases hk : k = i
    · rw [hk, Function.update_self]; exact hs
    · rw [Function.update_of_ne hk]; exact ht

lemma map_time (β : ℝ) (i : ℕ) : (clockLaw β).map (fun c => c.2 i) = unif := by
  have e : (fun c : Clock => c.2 i) = (fun t : ℕ → ℝ => t i) ∘ Prod.snd := rfl
  rw [e, ← Measure.map_map (measurable_pi_apply i) measurable_snd]
  unfold clockLaw
  rw [show ∀ (μ : Measure ℕ) (ν : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ] [SFinite ν],
    (μ.prod ν).map Prod.snd = ν from fun μ ν _ _ => by
      rw [Measure.map_snd_prod, measure_univ, one_smul]]
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => unif) i).map_eq

lemma measurable_time (i : ℕ) : Measurable fun c : Clock => c.2 i :=
  (measurable_pi_apply i).comp measurable_snd

lemma null_diagonal : (unif.prod unif) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  have : ∀ x : ℝ, unif (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
    intro x
    have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
    rw [this]
    exact measure_singleton x
  simp [this]

/-- All ring times are inside `(0, 1)` and no two are equal. -/
def Good {d : ℕ} (ω : Rings d) : Prop :=
  (∀ e i, (ω e).2 i ∈ Set.Ioo (0 : ℝ) 1) ∧
    ∀ e i e' i', (ω e).2 i = (ω e').2 i' → e = e' ∧ i = i'

lemma measurable_ringtime {d : ℕ} (e : Edge d) (i : ℕ) :
    Measurable fun ω : Rings d => (ω e).2 i :=
  (measurable_time i).comp (measurable_pi_apply e)

lemma map_eval (d : ℕ) (β : ℝ) (e : Edge d) : (stirLaw d β).map (fun ω => ω e) = clockLaw β :=
  (measurePreserving_eval_infinitePi (fun _ : Edge d => clockLaw β) e).map_eq

lemma map_ringtime (d : ℕ) (β : ℝ) (e : Edge d) (i : ℕ) :
    (stirLaw d β).map (fun ω => (ω e).2 i) = unif := by
  have h : (fun ω : Rings d => (ω e).2 i) = (fun c : Clock => c.2 i) ∘ fun ω => ω e := rfl
  rw [h, ← Measure.map_map (measurable_time i) (measurable_pi_apply e), map_eval, map_time]

lemma ae_good (d : ℕ) (β : ℝ) : ∀ᵐ ω ∂stirLaw d β, Good ω := by
  have h1 : ∀ᵐ ω ∂stirLaw d β, ∀ e : Edge d, ∀ i : ℕ, (ω e).2 i ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_all_iff]; intro e; rw [ae_all_iff]; intro i
    have h : ∀ᵐ t ∂unif, t ∈ Set.Ioo (0 : ℝ) 1 := by
      unfold unif
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    rw [← map_ringtime d β e i] at h
    exact ae_of_ae_map (measurable_ringtime e i).aemeasurable h
  have h2 : ∀ᵐ ω ∂stirLaw d β, ∀ e : Edge d, ∀ i : ℕ, ∀ e' : Edge d, ∀ i' : ℕ,
      (ω e).2 i = (ω e').2 i' → e = e' ∧ i = i' := by
    rw [ae_all_iff]; intro e; rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro e'; rw [ae_all_iff]; intro i'
    have m : Measurable fun ω : Rings d => ((ω e).2 i, (ω e').2 i') :=
      (measurable_ringtime e i).prodMk (measurable_ringtime e' i')
    by_cases h : e = e' ∧ i = i'
    · exact ae_of_all _ fun _ _ => h
    have key : (stirLaw d β).map (fun ω => ((ω e).2 i, (ω e').2 i')) = unif.prod unif := by
      by_cases he : e = e'
      · subst he
        have hi : i ≠ i' := fun c => h ⟨rfl, c⟩
        have f : (fun ω : Rings d => ((ω e).2 i, (ω e).2 i'))
            = (fun c : Clock => (c.2 i, c.2 i')) ∘ fun ω => ω e := rfl
        have m2 : Measurable fun c : Clock => (c.2 i, c.2 i') :=
          (measurable_time i).prodMk (measurable_time i')
        rw [f, ← Measure.map_map m2 (measurable_pi_apply e), map_eval]
        have g : (fun c : Clock => (c.2 i, c.2 i'))
            = (fun t : ℕ → ℝ => (t i, t i')) ∘ Prod.snd := rfl
        have m3 : Measurable fun t : ℕ → ℝ => (t i, t i') :=
          (measurable_pi_apply i).prodMk (measurable_pi_apply i')
        rw [g, ← Measure.map_map m3 measurable_snd]
        unfold clockLaw
        rw [Measure.map_snd_prod, measure_univ, one_smul]
        exact map_two (fun _ : ℕ => unif) hi
      · have f : (fun ω : Rings d => ((ω e).2 i, (ω e').2 i'))
            = (Prod.map (fun c : Clock => c.2 i) fun c : Clock => c.2 i')
              ∘ fun ω => (ω e, ω e') := rfl
        have m4 : Measurable fun ω : Rings d => (ω e, ω e') :=
          (measurable_pi_apply e).prodMk (measurable_pi_apply e')
        rw [f, ← Measure.map_map ((measurable_time i).prodMap (measurable_time i')) m4]
        unfold stirLaw
        rw [map_two (fun _ : Edge d => clockLaw β) he,
          ← Measure.map_prod_map _ _ (measurable_time i) (measurable_time i'),
          map_time, map_time]
    have hnull : (stirLaw d β) {ω | (ω e).2 i = (ω e').2 i'} = 0 := by
      have := null_diagonal
      rw [← key, Measure.map_apply m
        (measurableSet_eq_fun measurable_fst measurable_snd)] at this
      exact this
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) hnull
    by_contra c
    exact hω fun hh => absurd hh c
  filter_upwards [h1, h2] with ω a b
  exact ⟨a, b⟩

/-! ### Occupation of time cells -/

/-- Some ring of the clock falls in `U`. -/
def Occ (U : Set ℝ) : Set Clock := {c | ∃ i < c.1, c.2 i ∈ U}

lemma measurableSet_occ {U : Set ℝ} (hU : MeasurableSet U) : MeasurableSet (Occ U) := by
  have e : Occ U = ⋃ n : ℕ, ({c : Clock | c.1 = n} ∩ ⋃ i ∈ range n, {c : Clock | c.2 i ∈ U}) := by
    ext c
    simp [Occ]
  rw [e]
  refine MeasurableSet.iUnion fun n => (measurable_fst (measurableSet_singleton n)).inter ?_
  exact (range n).measurableSet_biUnion fun i _ => measurable_time i hU

lemma unif_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unif.real (Set.Ioc a b) = b - a := by
  have : Set.Ioc a b ⊆ Set.Icc 0 1 := fun x hx => ⟨ha.trans hx.1.le, hx.2.trans hb⟩
  rw [unif, measureReal_restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.2 this, Real.volume_real_Ioc_of_le hab]

/-- No ring in `U`. -/
lemma clockLaw_compl_occ (β : ℝ) {U : Set ℝ} (hU : MeasurableSet U) :
    (clockLaw β).real (Occ U)ᶜ = Real.exp (-((β / 2).toNNReal : ℝ) * unif.real U) := by
  set r := (β / 2).toNNReal with hr
  set v := unif.real U with hv
  have hv1 : 0 ≤ 1 - v := sub_nonneg.2 measureReal_le_one
  have inner : ∀ n : ℕ, (Measure.infinitePi fun _ : ℕ => unif)
      (Prod.mk n ⁻¹' (Occ U)ᶜ) = ENNReal.ofReal ((1 - v) ^ n) := by
    intro n
    have e : Prod.mk n ⁻¹' (Occ U)ᶜ = Set.pi (range n : Finset ℕ) fun _ => Uᶜ := by
      ext t
      simp [Occ]
    rw [e, Measure.infinitePi_pi _ fun _ _ => hU.compl, prod_const, card_range,
      ENNReal.ofReal_pow hv1]
    congr 1
    rw [← ofReal_measureReal (measure_ne_top unif Uᶜ), probReal_compl_eq_one_sub hU]
  have hs : HasSum (fun n : ℕ => Real.exp (-r) * r ^ n / n.factorial * (1 - v) ^ n)
      (Real.exp (-r * v)) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * (1 - v))).mul_left
      (Real.exp (-r))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h
    rw [show -(r : ℝ) * v = -r + r * (1 - v) by ring]
    refine h.congr_fun fun n => ?_
    rw [mul_pow]; ring
  have key : clockLaw β (Occ U)ᶜ = ENNReal.ofReal (Real.exp (-r * v)) := by
    unfold clockLaw
    rw [Measure.prod_apply (measurableSet_occ hU).compl, lintegral_countable']
    simp_rw [inner, ← hr, poissonMeasure_singleton]
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => ?_) hs.summable]
    · refine tsum_congr fun n => ?_
      rw [← ENNReal.ofReal_mul (pow_nonneg hv1 n), mul_comm]
    · exact mul_nonneg (by positivity) (pow_nonneg hv1 n)
  rw [measureReal_def, key, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Independence of events follows from the probabilities of all intersections. -/
lemma atoms_of_inter {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (q : ι → ℝ)
    (h : ∀ S : Finset ι, μ.real (⋂ i ∈ S, A i) = ∏ i ∈ S, q i) (S R : Finset ι)
    (hSR : Disjoint S R) :
    μ.real ((⋂ i ∈ S, (A i)ᶜ) ∩ ⋂ i ∈ R, A i) = (∏ i ∈ S, (1 - q i)) * ∏ i ∈ R, q i := by
  induction S using Finset.induction_on generalizing R with
  | empty => simp [h]
  | insert a S ha ih =>
    rw [disjoint_insert_left] at hSR
    set B := (⋂ i ∈ S, (A i)ᶜ) ∩ ⋂ i ∈ R, A i with hB
    have e1 : (⋂ i ∈ insert a S, (A i)ᶜ) ∩ ⋂ i ∈ R, A i = B \ A a := by
      rw [set_biInter_insert, hB, Set.sdiff_eq, Set.inter_comm (A a)ᶜ, Set.inter_right_comm]
    have e2 : B ∩ A a = (⋂ i ∈ S, (A i)ᶜ) ∩ ⋂ i ∈ insert a R, A i := by
      rw [set_biInter_insert, hB, Set.inter_assoc, Set.inter_comm _ (A a)]
    have hd : Disjoint S (insert a R) := by
      rw [disjoint_insert_right]; exact ⟨ha, hSR.2⟩
    have := measureReal_inter_add_sdiff (μ := μ) (s := B) (hA a)
    rw [e1, prod_insert ha]
    rw [e2, ih _ hd, ih _ hSR.2, prod_insert hSR.1] at this
    linear_combination this

/-- The occupations of disjoint cells are independent. -/
lemma clockLaw_cells {ι : Type*} [Fintype ι] [DecidableEq ι] (β : ℝ) (I : ι → Set ℝ)
    (hI : ∀ i, MeasurableSet (I i)) (hd : Pairwise (Function.onFun Disjoint I)) (η : ι → Bool) :
    (clockLaw β).real {c | ∀ i, c ∈ Occ (I i) ↔ η i = true}
      = ∏ i, if η i then 1 - Real.exp (-((β / 2).toNNReal : ℝ) * unif.real (I i))
          else Real.exp (-((β / 2).toNNReal : ℝ) * unif.real (I i)) := by
  set q := fun i => Real.exp (-((β / 2).toNNReal : ℝ) * unif.real (I i)) with hq
  have inter : ∀ S : Finset ι, (clockLaw β).real (⋂ i ∈ S, (Occ (I i))ᶜ) = ∏ i ∈ S, q i := by
    intro S
    have e : (⋂ i ∈ S, (Occ (I i))ᶜ) = (Occ (⋃ i ∈ S, I i))ᶜ := by
      ext c
      simp only [Set.mem_iInter, Set.mem_compl_iff, Occ, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro h ⟨j, hj, i, hi, hm⟩
        exact h i hi ⟨j, hj, hm⟩
      · rintro h i hi ⟨j, hj, hm⟩
        exact h ⟨j, hj, i, hi, hm⟩
    rw [e, clockLaw_compl_occ β (S.measurableSet_biUnion fun i _ => hI i),
      measureReal_biUnion_finset (fun i _ j _ hij => hd hij) fun i _ => hI i, mul_sum,
      Real.exp_sum]
  have := atoms_of_inter (clockLaw β) (fun i => (Occ (I i))ᶜ)
    (fun i => (measurableSet_occ (hI i)).compl) q inter
    (univ.filter fun i => η i = true) (univ.filter fun i => ¬ η i = true)
    (disjoint_filter_filter_not _ _ _)
  have e : {c | ∀ i, c ∈ Occ (I i) ↔ η i = true}
      = (⋂ i ∈ univ.filter (fun i => η i = true), (Occ (I i))ᶜᶜ) ∩
        ⋂ i ∈ univ.filter (fun i => ¬ η i = true), (Occ (I i))ᶜ := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, mem_filter, mem_univ,
      true_and, compl_compl, Set.mem_compl_iff]
    constructor
    · intro h
      exact ⟨fun i hi => (h i).2 hi, fun i hi hc => hi ((h i).1 hc)⟩
    · rintro ⟨h1, h2⟩ i
      refine ⟨fun hc => ?_, h1 i⟩
      by_contra hn
      exact h2 i hn hc
  rw [e, this, prod_ite]

end RandomStirring
