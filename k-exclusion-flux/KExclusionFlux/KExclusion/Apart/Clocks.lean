/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Apart.Infinite
public import KExclusionFlux.KExclusion.Apart.Counts
public import KExclusionFlux.Growth.Line.Field

set_option autoImplicit false

/-!
# Listening to independent clocks at disjoint moments

For every `e` in a countable set there is a Poisson clock, and the clocks are independent. A
*listener* `γ` hears finitely many clocks `N γ`, each of them at a set of moments `K γ e`, and is
happy if the number of rings that it hears (`heardBy`) lies in a lower set `G γ` of numbers. Then
the probability that two listeners who never hear the same clock at the same moment are happy is at
most the product of the probabilities that there is a happy one (`field_apart_le`).

For finitely many listeners the moments of each clock fall into finitely many classes: two moments
are in the same class if the same listeners hear the clock then. The numbers of rings in the classes
are independent (`map_counts_field`), listeners who are never together use different classes, and so
the inequality of van den Berg and Kesten applies (`infinitePi_apart_le`). For countably many
listeners the event is an increasing union.

Inequalities of this kind for Poisson processes are known: C. Bezuidenhout and G. Grimmett (1991),
R. Roy and A. Sarkar (1992, for certain connection events), and for all increasing events J. van den
Berg, *A note on disjoint-occurrence inequalities for marked Poisson point processes*, J. Appl.
Probab. 33 (1996), 420-426. They cut the space into small cells and let the size of the cells tend
to zero. The theorem of the note is for increasing events, and it remarks that its proof does not
carry over to decreasing ones. Here the events are decreasing and of a special form, few rings in
one of countably many given sets, and for them no limit of this kind is needed.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace KExclusionFlux.KExclusion

open Growth.Line (Reading poissonClock field)

variable {E : Type*}

/-! ### What a listener hears -/

open scoped Classical in
/-- The number of rings of a clock in a set of times. -/
noncomputable def ringsIn (r : Reading) (K : Set ℝ) : ℕ :=
  (Finset.univ.filter fun j : Fin r.1 ↦ r.2 j ∈ K).card

/-- The number of rings of the clocks `N`, each at the moments `K e`. -/
noncomputable def heardBy (K : E → Set ℝ) (N : Finset E) (ω : E → Reading) : ℕ :=
  ∑ e ∈ N, ringsIn (ω e) (K e)

/-- If the set of times consists of whole classes, the numbers of rings add up. -/
theorem ringsIn_eq_sum {S : Type*} [DecidableEq S] (c : ℝ → S) {K : Set ℝ} {J : Finset S}
    (h : ∀ t, t ∈ K ↔ c t ∈ J) (r : Reading) : ringsIn r K = ∑ s ∈ J, counts c r s := by
  classical
  unfold ringsIn
  refine (Finset.card_eq_sum_card_fiberwise (f := fun j ↦ c (r.2 j)) (t := J) fun _ hj ↦
    (h _).1 (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2).trans
      (Finset.sum_congr rfl fun s hs ↦ ?_)
  unfold counts
  rw [Finset.filter_filter]
  refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
  exact ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨(h _).2 (mem_of_eq_of_mem h1 hs), h1⟩⟩

/-! ### The classes of all clocks -/

/-- **The numbers of rings in the classes of all clocks are independent.** -/
theorem map_counts_field {S : Type*} [DecidableEq S] [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (ν : E → Measure ℝ) [∀ e, IsFiniteMeasure (ν e)]
    {c : E → ℝ → S} (hc : ∀ e, Measurable (c e)) :
    (field ν).map (fun ω (p : E × S) ↦ counts (c p.1) (ω p.1) p.2) =
      Measure.infinitePi fun p : E × S ↦
        ProbabilityTheory.poissonMeasure (ν p.1 (c p.1 ⁻¹' {p.2})).toNNReal := by
  have hm : Measurable fun (ω : E → Reading) (e : E) ↦ counts (c e) (ω e) :=
    measurable_pi_iff.2 fun e ↦ (measurable_counts (hc e)).comp (measurable_pi_apply e)
  have h1 : (field ν).map (fun (ω : E → Reading) (e : E) ↦ counts (c e) (ω e)) =
      Measure.infinitePi fun e ↦ Measure.infinitePi fun s ↦
        ProbabilityTheory.poissonMeasure (ν e (c e ⁻¹' {s})).toNNReal := by
    unfold field
    refine (Measure.infinitePi_map_pi _ fun e ↦ measurable_counts (hc e)).trans
      (congrArg Measure.infinitePi (funext fun e ↦ ?_))
    rw [map_counts (ν e) (hc e), Measure.infinitePi_eq_pi]
  refine (Measure.map_map (MeasurableEquiv.curry E S ℕ).symm.measurable hm).symm.trans ?_
  rw [h1]
  exact Measure.infinitePi_map_curry_symm fun e s ↦
    ProbabilityTheory.poissonMeasure (ν e (c e ⁻¹' {s})).toNNReal

section Some

variable {I Λ : Type*} (J : Λ → Finset I) {G : Λ → Set ℕ}

theorem isLowerSet_some (hG : ∀ l, IsLowerSet (G l)) :
    IsLowerSet {n : I → ℕ | ∃ l, ∑ p ∈ J l, n p ∈ G l} := by
  rintro n n' hle ⟨l, hl⟩
  exact ⟨l, hG l (Finset.sum_le_sum fun p _ ↦ hle p) hl⟩

theorem measurableSet_some [Countable Λ] :
    MeasurableSet {n : I → ℕ | ∃ l, ∑ p ∈ J l, n p ∈ G l} := by
  have h1 : {n : I → ℕ | ∃ l, ∑ p ∈ J l, n p ∈ G l} =
      ⋃ l, (fun n : I → ℕ ↦ ∑ p ∈ J l, n p) ⁻¹' G l := by
    ext n
    exact ⟨fun ⟨l, hl⟩ ↦ mem_iUnion.2 ⟨l, hl⟩, fun h ↦ mem_iUnion.1 h⟩
  rw [h1]
  exact MeasurableSet.iUnion fun _ ↦
    (Finset.measurable_fun_sum _ fun p _ ↦ measurable_pi_apply p) (Set.to_countable _).measurableSet

end Some

/-! ### The inequality -/

variable {Γ : Type*} [Countable E] (ν : E → Measure ℝ) [∀ e, IsFiniteMeasure (ν e)]
  {K : Γ → E → Set ℝ} (hK : ∀ γ e, MeasurableSet (K γ e)) (N : Γ → Finset E) {G G' : Γ → Set ℕ}
  (hG : ∀ γ, IsLowerSet (G γ)) (hG' : ∀ γ, IsLowerSet (G' γ))

include hK hG hG'

theorem field_apart_finset_le (F : Finset Γ) :
    field ν {ω | ∃ γ ∈ F, ∃ γ' ∈ F, (∀ e ∈ N γ, e ∈ N γ' → Disjoint (K γ e) (K γ' e)) ∧
        heardBy (K γ) (N γ) ω ∈ G γ ∧ heardBy (K γ') (N γ') ω ∈ G' γ'} ≤
      field ν {ω | ∃ γ, heardBy (K γ) (N γ) ω ∈ G γ} *
        field ν {ω | ∃ γ, heardBy (K γ) (N γ) ω ∈ G' γ} := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : E → ℝ → F → Bool, ∀ e t γ, c e t γ = decide (t ∈ K γ e) :=
    ⟨fun e t γ ↦ decide (t ∈ K γ e), fun _ _ _ ↦ rfl⟩
  have hc' : ∀ e t γ, c e t γ = true ↔ t ∈ K γ e := fun e t γ ↦ by
    rw [hc, decide_eq_true_iff]
  have hcm : ∀ e, Measurable (c e) := fun e ↦ measurable_pi_iff.2 fun γ ↦ by
    refine measurable_to_bool ?_
    have h1 : (fun t ↦ c e t γ) ⁻¹' {true} = K γ e := ext fun t ↦ hc' e t γ
    rw [h1]
    exact hK _ _
  obtain ⟨T, hT⟩ : ∃ T : (E → Reading) → E × (F → Bool) → ℕ,
      ∀ ω p, T ω p = counts (c p.1) (ω p.1) p.2 := ⟨_, fun _ _ ↦ rfl⟩
  have hT' : T = fun ω p ↦ counts (c p.1) (ω p.1) p.2 := funext fun ω ↦ funext fun p ↦ hT ω p
  have hTm : Measurable T := by
    rw [hT']
    exact measurable_pi_iff.2 fun p ↦ (measurable_pi_apply p.2).comp
      ((measurable_counts (hcm p.1)).comp (measurable_pi_apply p.1))
  obtain ⟨Q, hQ, hmap⟩ : ∃ Q : E × (F → Bool) → Measure ℕ, (∀ p, IsProbabilityMeasure (Q p)) ∧
      (field ν).map T = Measure.infinitePi Q :=
    ⟨fun p ↦ ProbabilityTheory.poissonMeasure (ν p.1 (c p.1 ⁻¹' {p.2})).toNNReal,
      fun _ ↦ inferInstance, by rw [hT']; exact map_counts_field ν hcm⟩
  -- the classes that a listener hears
  obtain ⟨J, hJ⟩ : ∃ J : F → Finset (E × (F → Bool)), ∀ γ p, p ∈ J γ ↔
      p.1 ∈ N γ ∧ p.2 ∈ Finset.univ.filter fun s ↦ s γ = true ∧ ∃ t, c p.1 t = s :=
    ⟨fun γ ↦ (N γ ×ˢ Finset.univ).filter fun p ↦ p.2 γ = true ∧ ∃ t, c p.1 t = p.2, fun γ p ↦ by
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
      exact ⟨fun h ↦ ⟨h.1.1, Finset.mem_univ _, h.2⟩, fun h ↦ ⟨⟨h.1, Finset.mem_univ _⟩, h.2.2⟩⟩⟩
  have hheard : ∀ (γ : F) (ω : E → Reading), heardBy (K γ) (N γ) ω = ∑ p ∈ J γ, T ω p := by
    intro γ ω
    refine Eq.trans ?_ (Finset.sum_finset_product (J γ) (N γ)
      (fun e ↦ Finset.univ.filter fun s ↦ s γ = true ∧ ∃ t, c e t = s) (hJ γ)).symm
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [hT]
    refine ringsIn_eq_sum (c e) (fun t ↦ ?_) (ω e)
    rw [Finset.mem_filter, hc']
    exact ⟨fun h ↦ ⟨Finset.mem_univ _, h, t, rfl⟩, fun h ↦ h.2.1⟩
  have hdisj : ∀ γ γ' : F, (∀ e ∈ N γ, e ∈ N γ' → Disjoint (K γ e) (K γ' e)) →
      Disjoint (J γ) (J γ') := fun γ γ' h ↦ Finset.disjoint_left.2 fun p hp hp' ↦ by
    obtain ⟨h1, h2⟩ := (hJ γ p).1 hp
    obtain ⟨h1', h2'⟩ := (hJ γ' p).1 hp'
    obtain ⟨-, h3, t, ht⟩ := Finset.mem_filter.1 h2
    obtain ⟨-, h3', -⟩ := Finset.mem_filter.1 h2'
    rw [← ht] at h3 h3'
    exact disjoint_left.1 (h p.1 h1 h1') ((hc' _ _ _).1 h3) ((hc' _ _ _).1 h3')
  have hforce : ∀ (H : Γ → Set ℕ) (γ : F) (ω : E → Reading), heardBy (K γ) (N γ) ω ∈ H γ →
      Forces {n : E × (F → Bool) → ℕ | ∃ l : F, ∑ p ∈ J l, n p ∈ H l} (J γ) (T ω) :=
    fun _ γ ω h _ hn ↦
      ⟨γ, mem_of_eq_of_mem ((Finset.sum_congr rfl hn).trans (hheard γ ω).symm) h⟩
  have hback : ∀ H : Γ → Set ℕ,
      (field ν).map T {n : E × (F → Bool) → ℕ | ∃ l : F, ∑ p ∈ J l, n p ∈ H l} ≤
        field ν {ω | ∃ γ, heardBy (K γ) (N γ) ω ∈ H γ} := fun H ↦ by
    rw [Measure.map_apply hTm (measurableSet_some (G := fun l : F ↦ H l) J)]
    refine measure_mono ?_
    rintro ω ⟨l, hl⟩
    exact ⟨l, mem_of_eq_of_mem (hheard l ω) hl⟩
  refine le_trans ?_ (mul_le_mul' (hback G) (hback G'))
  rw [hmap]
  refine le_trans ?_ (infinitePi_apart_le Q (isLowerSet_some J fun l : F ↦ hG l)
    (isLowerSet_some J fun l : F ↦ hG' l))
  rw [← hmap]
  refine (measure_mono ?_).trans (Measure.le_map_apply hTm.aemeasurable _)
  rintro ω ⟨γ, hγ, γ', hγ', h, h1, h2⟩
  exact ⟨J ⟨γ, hγ⟩, J ⟨γ', hγ'⟩, hdisj ⟨γ, hγ⟩ ⟨γ', hγ'⟩ h, hforce G ⟨γ, hγ⟩ ω h1,
    hforce G' ⟨γ', hγ'⟩ ω h2⟩

/-- **Two listeners who are never together.** The probability that two of them are happy is at most
the product of the probabilities that there is a happy one. -/
theorem field_apart_le [Countable Γ] :
    field ν {ω | ∃ γ γ', (∀ e ∈ N γ, e ∈ N γ' → Disjoint (K γ e) (K γ' e)) ∧
        heardBy (K γ) (N γ) ω ∈ G γ ∧ heardBy (K γ') (N γ') ω ∈ G' γ'} ≤
      field ν {ω | ∃ γ, heardBy (K γ) (N γ) ω ∈ G γ} *
        field ν {ω | ∃ γ, heardBy (K γ) (N γ) ω ∈ G' γ} := by
  classical
  obtain ⟨U, hU⟩ : ∃ U : Finset Γ → Set (E → Reading), ∀ F ω, ω ∈ U F ↔ ∃ γ ∈ F, ∃ γ' ∈ F,
      (∀ e ∈ N γ, e ∈ N γ' → Disjoint (K γ e) (K γ' e)) ∧ heardBy (K γ) (N γ) ω ∈ G γ ∧
        heardBy (K γ') (N γ') ω ∈ G' γ' :=
    ⟨fun F ↦ {ω | ∃ γ ∈ F, ∃ γ' ∈ F, (∀ e ∈ N γ, e ∈ N γ' → Disjoint (K γ e) (K γ' e)) ∧
      heardBy (K γ) (N γ) ω ∈ G γ ∧ heardBy (K γ') (N γ') ω ∈ G' γ'}, fun _ _ ↦ Iff.rfl⟩
  have hmono : Monotone U := fun F F' hF ω hω ↦ by
    obtain ⟨γ, hγ, γ', hγ', h⟩ := (hU _ _).1 hω
    exact (hU _ _).2 ⟨γ, hF hγ, γ', hF hγ', h⟩
  calc _ ≤ field ν (⋃ F, U F) := by
        refine measure_mono ?_
        rintro ω ⟨γ, γ', h⟩
        exact mem_iUnion.2 ⟨{γ, γ'}, (hU _ _).2 ⟨γ, Finset.mem_insert_self _ _, γ',
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h⟩⟩
    _ = ⨆ F, field ν (U F) := hmono.measure_iUnion
    _ ≤ _ := iSup_le fun F ↦ (measure_mono fun _ hω ↦ (hU _ _).1 hω).trans
        (field_apart_finset_le ν hK N hG hG' F)

end KExclusionFlux.KExclusion
