/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Void

/-!
# The formula of Campbell and Mecke for tuples

For a Poisson process of rate `1` the mean number of tuples of `k` different points in a set
`B ⊆ ℂ^k` is the volume of `B` (`IsPoissonProcess.campbell`). Everything is derived from the joint
law of the numbers of points, so it holds for every Poisson process.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Metric Set
open scoped Nat ENNReal NNReal

namespace ProximityRoutesKPZ

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}

/-- The numbers of points in finitely many disjoint sets are independent Poisson variables. -/
lemma IsPoissonProcess.map_counts [IsProbabilityMeasure P] (h : IsPoissonProcess P ω)
    {ι : Type*} [Fintype ι] (B : ι → Set ℂ) (hB : ∀ i, MeasurableSet (B i))
    (hBb : ∀ i, Bornology.IsBounded (B i)) (hd : Pairwise (Function.onFun Disjoint B)) :
    P.map (fun a i => (ω a ∩ B i).ncard)
      = Measure.pi fun i => poissonMeasure (volume (B i)).toReal.toNNReal := by
  have hm : Measurable fun a (i : ι) => (ω a ∩ B i).ncard :=
    Measurable.of_eval fun i => h.measurable_count _ (hB i) (hBb i)
  refine Measure.ext_of_singleton fun k => ?_
  rw [Measure.map_apply hm (measurableSet_singleton _), Measure.pi_singleton]
  set e := (Fintype.equivFin ι).symm with he
  have hlaw := h.law _ (fun j => B (e j)) (fun _ => hB _) (fun _ => hBb _)
    (fun i j hij => hd (fun c => hij (e.injective c))) (fun j => k (e j))
  have hs : (fun a (i : ι) => (ω a ∩ B i).ncard) ⁻¹' {k}
      = {a | ∀ j, (ω a ∩ B (e j)).ncard = k (e j)} := by
    ext a
    simp only [mem_preimage, mem_singleton_iff, funext_iff]
    exact ⟨fun hh j => hh (e j), fun hh i => by simpa using hh (e.symm i)⟩
  rw [hs, hlaw, ← e.prod_comp fun i => poissonMeasure (volume (B i)).toReal.toNNReal {k i}]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [poissonMeasure_singleton, Real.coe_toNNReal _ ENNReal.toReal_nonneg]

/-- The `m`-th factorial moment of a Poisson variable of mean `r` is `r ^ m`. -/
lemma lintegral_descFactorial (r : ℝ≥0) (m : ℕ) :
    ∫⁻ n, (n.descFactorial m : ℝ≥0∞) ∂poissonMeasure r = (r : ℝ≥0∞) ^ m := by
  set f : ℕ → ℝ := fun n => Real.exp (-r) * r ^ n / (n)! * n.descFactorial m with hf
  have hshift : HasSum (fun j => f (j + m)) ((r : ℝ) ^ m) := by
    have e : ∀ j, f (j + m) = (r : ℝ) ^ m * (Real.exp (-r) * r ^ j / (j)!) := by
      intro j
      have hfac : ((j)! : ℝ) * ((j + m).descFactorial m : ℝ) = ((j + m)! : ℝ) := by
        have := Nat.factorial_mul_descFactorial (Nat.le_add_left m j)
        rw [Nat.add_sub_cancel] at this
        exact_mod_cast this
      have h1 : ((j + m)! : ℝ) ≠ 0 := by positivity
      have h2 : ((j)! : ℝ) ≠ 0 := by positivity
      simp only [hf]
      rw [pow_add]
      field_simp
      linear_combination (r : ℝ) ^ j * (r : ℝ) ^ m * hfac
    simp_rw [e]
    simpa using (hasSum_one_poissonMeasure r).mul_left ((r : ℝ) ^ m)
  have hsum : HasSum f ((r : ℝ) ^ m) := by
    have h0 : ∑ i ∈ Finset.range m, f i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [hf]
      rw [Nat.descFactorial_eq_zero_iff_lt.2 (Finset.mem_range.1 hi), Nat.cast_zero, mul_zero]
    have := (hasSum_nat_add_iff m).1 hshift
    rwa [h0, add_zero] at this
  have hnn : ∀ n, 0 ≤ f n := fun n => by simp only [hf]; positivity
  rw [lintegral_countable']
  have e : ∀ n : ℕ, (n.descFactorial m : ℝ≥0∞) * poissonMeasure r {n} = ENNReal.ofReal (f n) := by
    intro n
    rw [poissonMeasure_singleton, ← ENNReal.ofReal_natCast, mul_comm,
      ← ENNReal.ofReal_mul (by positivity)]
  simp_rw [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable, hsum.tsum_eq,
    ENNReal.ofReal_pow r.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- Tuples of `k` different points of `S`. -/
def tuples (S : Set ℂ) (k : ℕ) : Set (Fin k → ℂ) := {f | Function.Injective f ∧ ∀ i, f i ∈ S}

section Atoms

variable {k : ℕ} (A : Fin k → Set ℂ)

/-- The points which lie in exactly the sets `A j`, `j ∈ T`. -/
def atom (T : {T : Finset (Fin k) // T.Nonempty}) : Set ℂ := {z | ∀ j, z ∈ A j ↔ j ∈ T.1}

lemma measurableSet_atom (hA : ∀ j, MeasurableSet (A j)) (T) : MeasurableSet (atom A T) := by
  have e : atom A T = ⋂ j, {z | z ∈ A j ↔ j ∈ T.1} := by ext z; simp [atom]
  rw [e]
  refine MeasurableSet.iInter fun j => ?_
  by_cases hj : j ∈ T.1
  · simpa [hj] using hA j
  · have : {z | z ∈ A j ↔ j ∈ T.1} = (A j)ᶜ := by ext z; simp [hj]
    rw [this]; exact (hA j).compl

lemma isBounded_atom (hA : ∀ j, Bornology.IsBounded (A j)) (T) :
    Bornology.IsBounded (atom A T) := by
  obtain ⟨j, hj⟩ := T.2
  exact (hA j).subset fun z hz => (hz j).2 hj

lemma atom_unique {T T' : {T : Finset (Fin k) // T.Nonempty}} {z : ℂ} (h : z ∈ atom A T)
    (h' : z ∈ atom A T') : T = T' :=
  Subtype.ext (Finset.ext fun j => (h j).symm.trans (h' j))

lemma pairwise_disjoint_atom : Pairwise (Function.onFun Disjoint (atom A)) := fun _ _ hne =>
  Set.disjoint_left.2 fun _ h h' => hne (atom_unique A h h')

/-- The choices of an atom inside `A i` for every `i`. -/
noncomputable def choices : Finset (Fin k → {T : Finset (Fin k) // T.Nonempty}) :=
  Fintype.piFinset fun i => Finset.univ.filter fun T => i ∈ T.1

/-- Number of tuples of different points with the `i`-th one in `A i`. -/
lemma encard_tuples_pi (S : Set ℂ) (hS : ∀ j, (S ∩ A j).Finite) :
    (tuples S k ∩ Set.univ.pi A).encard = Nat.cast (R := ℕ∞) (∑ σ ∈ choices (k := k),
      ∏ T, (S ∩ atom A T).ncard.descFactorial (Fintype.card {i // σ i = T})) := by
  classical
  have hF : ∀ T, (S ∩ atom A T).Finite := by
    intro T
    obtain ⟨j, hj⟩ := T.2
    exact (hS j).subset fun z hz => ⟨hz.1, (hz.2 j).2 hj⟩
  set C : (Fin k → {T : Finset (Fin k) // T.Nonempty}) → Set (Fin k → ℂ) :=
    fun σ => {f | Function.Injective f ∧ ∀ i, f i ∈ S ∩ atom A (σ i)} with hC
  have hunion : tuples S k ∩ Set.univ.pi A = ⋃ σ ∈ choices (k := k), C σ := by
    ext f
    simp only [mem_inter_iff, tuples, mem_setOf_eq, mem_univ_pi, mem_iUnion, exists_prop, hC,
      choices, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hinj, hfS⟩, hfA⟩
      have hne : ∀ i, (Finset.univ.filter fun j => f i ∈ A j).Nonempty := fun i =>
        ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hfA i⟩⟩
      refine ⟨fun i => ⟨_, hne i⟩, fun i => ?_, hinj, fun i => ⟨hfS i, fun j => ?_⟩⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hfA i⟩
      · simp
    · rintro ⟨σ, hσ, hinj, hf⟩
      exact ⟨⟨hinj, fun i => (hf i).1⟩, fun i => ((hf i).2 i).2 (hσ i)⟩
  have hfin : ∀ σ, (C σ).Finite := by
    intro σ
    refine (Set.Finite.pi fun i => hF (σ i)).subset fun f hf i _ => hf.2 i
  have hdisj : (choices (k := k) : Set _).PairwiseDisjoint C := by
    intro σ _ τ _ hne
    refine Set.disjoint_left.2 fun f hf hf' => hne (funext fun i => ?_)
    exact atom_unique A (hf.2 i).2 (hf'.2 i).2
  have hcard : ∀ σ, (C σ).ncard
      = ∏ T, (S ∩ atom A T).ncard.descFactorial (Fintype.card {i // σ i = T}) := by
    intro σ
    have : ∀ T, Fintype ↥(S ∩ atom A T) := fun T => (hF T).fintype
    have hmem : ∀ (f : C σ) T (i : {i // σ i = T}), (f.1 i.1) ∈ S ∩ atom A T := by
      intro f T i
      have := f.2.2 i.1
      rwa [i.2] at this
    have key : ∀ (g : ∀ T, {i // σ i = T} ↪ ↥(S ∩ atom A T)) (i : Fin k) (T)
        (hi : σ i = T), (g (σ i) ⟨i, rfl⟩ : ℂ) = (g T ⟨i, hi⟩ : ℂ) := by
      intro g i T hi
      subst hi
      rfl
    let e : C σ ≃ ∀ T, ({i // σ i = T} ↪ ↥(S ∩ atom A T)) :=
      { toFun := fun f T => ⟨fun i => ⟨f.1 i.1, hmem f T i⟩, fun i j hij =>
          Subtype.ext (f.2.1 (congrArg Subtype.val hij))⟩
        invFun := fun g => ⟨fun i => (g (σ i) ⟨i, rfl⟩ : ℂ), by
          refine ⟨fun i j hij => ?_, fun i => (g (σ i) ⟨i, rfl⟩).2⟩
          have hT : σ i = σ j := by
            have h1 := (g (σ i) ⟨i, rfl⟩).2.2
            have h2 := (g (σ j) ⟨j, rfl⟩).2.2
            simp only at hij
            rw [hij] at h1
            exact atom_unique A h1 h2
          simp only at hij
          rw [key g j (σ i) hT.symm] at hij
          have := (g (σ i)).injective (Subtype.ext hij)
          exact congrArg Subtype.val this⟩
        left_inv := fun f => rfl
        right_inv := fun g => by
          funext T
          ext i
          exact key g i.1 T i.2 }
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_pi]
    refine Finset.prod_congr rfl fun T _ => ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card]
  have hU : (⋃ σ ∈ choices (k := k), C σ)
      = ↑((choices (k := k)).biUnion fun σ => (hfin σ).toFinset) := by
    simp
  have hdisj' : ((choices (k := k)) : Set _).PairwiseDisjoint fun σ => (hfin σ).toFinset := by
    intro σ hσ τ hτ hne
    simpa [Function.onFun, Set.Finite.disjoint_toFinset] using hdisj hσ hτ hne
  rw [hunion, hU, Set.encard_coe_eq_coe_finsetCard, Finset.card_biUnion hdisj']
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← hcard σ, Set.ncard_eq_toFinset_card _ (hfin σ)]

end Atoms

lemma IsPoissonProcess.finite_inter (h : IsPoissonProcess P ω) (a : Ω) {A : Set ℂ}
    (hA : Bornology.IsBounded A) : (ω a ∩ A).Finite := by
  obtain ⟨R, hR⟩ := hA.subset_closedBall 0
  exact (h.locallyFinite a R).subset (inter_subset_inter_right _ hR)

/-- The formula for a product of bounded sets. -/
lemma IsPoissonProcess.campbell_pi [IsProbabilityMeasure P] (h : IsPoissonProcess P ω) {k : ℕ}
    (A : Fin k → Set ℂ) (hA : ∀ j, MeasurableSet (A j)) (hAb : ∀ j, Bornology.IsBounded (A j)) :
    Measurable (fun a => Measure.count (tuples (ω a) k ∩ Set.univ.pi A)) ∧
      ∫⁻ a, Measure.count (tuples (ω a) k ∩ Set.univ.pi A) ∂P = ∏ j, volume (A j) := by
  classical
  set N : Ω → {T : Finset (Fin k) // T.Nonempty} → ℕ := fun a T => (ω a ∩ atom A T).ncard with hN
  have hNm : Measurable N := Measurable.of_eval fun T =>
    h.measurable_count _ (measurableSet_atom A hA T) (isBounded_atom A hAb T)
  set G : ({T : Finset (Fin k) // T.Nonempty} → ℕ) → ℝ≥0∞ := fun n => ∑ σ ∈ choices (k := k),
    ∏ T, ((n T).descFactorial (Fintype.card {i // σ i = T}) : ℝ≥0∞) with hG
  have hGm : Measurable G := measurable_of_countable _
  have hfin : ∀ a, (tuples (ω a) k ∩ Set.univ.pi A).Finite := by
    intro a
    refine (Set.Finite.pi fun i => h.finite_inter a (hAb i)).subset fun f hf i _ => ?_
    exact ⟨hf.1.2 i, hf.2 i (mem_univ _)⟩
  have e : (fun a => Measure.count (tuples (ω a) k ∩ Set.univ.pi A)) = G ∘ N := by
    funext a
    rw [Measure.count_apply (hfin a).measurableSet,
      encard_tuples_pi A (ω a) fun j => h.finite_inter a (hAb j)]
    simp only [G, N, Function.comp_apply]
    rw [ENat.toENNReal_coe]
    simp only [Nat.cast_sum, Nat.cast_prod]
  rw [e]
  refine ⟨hGm.comp hNm, ?_⟩
  have hmap := h.map_counts (atom A) (measurableSet_atom A hA) (isBounded_atom A hAb)
    (pairwise_disjoint_atom A)
  rw [show (∫⁻ a, (G ∘ N) a ∂P) = ∫⁻ n, G n ∂(P.map N) from (lintegral_map hGm hNm).symm]
  rw [hN, hmap]
  set lam : {T : Finset (Fin k) // T.Nonempty} → ℝ≥0 :=
    fun T => (volume (atom A T)).toReal.toNNReal with hlam
  have hlam' : ∀ T, (lam T : ℝ≥0∞) = volume (atom A T) := by
    intro T
    exact ENNReal.ofReal_toReal (isBounded_atom A hAb T).measure_lt_top.ne
  have hterm : ∀ σ ∈ choices (k := k),
      ∫⁻ n, ∏ T, ((n T).descFactorial (Fintype.card {i // σ i = T}) : ℝ≥0∞)
        ∂(Measure.pi fun T => poissonMeasure (lam T)) = ∏ i, volume (atom A (σ i)) := by
    intro σ _
    have hind := iIndepFun_pi (μ := fun T => poissonMeasure (lam T))
      (X := fun T (m : ℕ) => (m.descFactorial (Fintype.card {i // σ i = T}) : ℝ≥0∞))
      (fun _ => (measurable_of_countable _).aemeasurable)
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind
      (fun T => (measurable_of_countable
        (fun m : ℕ => (m.descFactorial (Fintype.card {i // σ i = T}) : ℝ≥0∞))).comp
        (measurable_pi_apply T))]
    have h1 : ∀ T, ∫⁻ n, ((n T).descFactorial (Fintype.card {i // σ i = T}) : ℝ≥0∞)
          ∂(Measure.pi fun T => poissonMeasure (lam T))
        = volume (atom A T) ^ Fintype.card {i // σ i = T} := by
      intro T
      rw [(measurePreserving_eval (fun T => poissonMeasure (lam T)) T).lintegral_comp
        (measurable_of_countable
          (fun m : ℕ => (m.descFactorial (Fintype.card {i // σ i = T}) : ℝ≥0∞))),
        lintegral_descFactorial, hlam']
    simp_rw [h1]
    rw [← Fintype.prod_fiberwise' σ fun T => volume (atom A T)]
    refine Finset.prod_congr rfl fun T _ => ?_
    rw [Finset.prod_const, Finset.card_univ]
  simp only [hG]
  rw [lintegral_finsetSum _ fun σ _ => measurable_of_countable _,
    Finset.sum_congr rfl hterm]
  have hsum : ∀ i, volume (A i)
      = ∑ T ∈ Finset.univ.filter (fun T : {T : Finset (Fin k) // T.Nonempty} => i ∈ T.1),
          volume (atom A T) := by
    intro i
    have hU : A i = ⋃ T ∈ Finset.univ.filter
        (fun T : {T : Finset (Fin k) // T.Nonempty} => i ∈ T.1), atom A T := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_iUnion, exists_prop]
      constructor
      · intro hz
        have hne : (Finset.univ.filter fun j => z ∈ A j).Nonempty :=
          ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩⟩
        refine ⟨⟨_, hne⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩, fun j => ?_⟩
        simp
      · rintro ⟨T, hi, hz⟩
        exact (hz i).2 hi
    conv_lhs => rw [hU]
    exact measure_biUnion_finset (fun T _ T' _ hne => pairwise_disjoint_atom A hne)
      fun T _ => measurableSet_atom A hA T
  simp_rw [hsum]
  rw [Finset.prod_univ_sum]
  rfl

/-- **The formula of Campbell and Mecke.** The mean number of tuples of `k` different points of a
Poisson process of rate `1` which lie in `B` is the volume of `B`. -/
theorem IsPoissonProcess.campbell [IsProbabilityMeasure P] (h : IsPoissonProcess P ω) {k : ℕ}
    {B : Set (Fin k → ℂ)} (hB : MeasurableSet B) :
    Measurable (fun a => Measure.count (tuples (ω a) k ∩ B)) ∧
      ∫⁻ a, Measure.count (tuples (ω a) k ∩ B) ∂P = volume B := by
  set Q : ℕ → Set (Fin k → ℂ) := fun n => Set.univ.pi fun _ => closedBall (0 : ℂ) n with hQ
  have hQm : ∀ n, MeasurableSet (Q n) :=
    fun n => MeasurableSet.univ_pi fun _ => measurableSet_closedBall
  have htm : ∀ (a : Ω), MeasurableSet (tuples (ω a) k) := by
    intro a
    have : (tuples (ω a) k).Countable := by
      have hc : (ω a).Countable := by
        have e : ω a = ⋃ n : ℕ, ω a ∩ closedBall (0 : ℂ) n := by
          rw [← inter_iUnion, iUnion_closedBall_nat, inter_univ]
        rw [e]
        exact countable_iUnion fun n => (h.locallyFinite a n).countable
      exact Set.Countable.mono (fun f (hf : f ∈ tuples (ω a) k) =>
        (fun i _ => hf.2 i : f ∈ Set.univ.pi fun _ : Fin k => ω a))
        (countable_univ_pi fun _ : Fin k => hc)
    exact this.measurableSet
  have key : ∀ (n : ℕ) (B : Set (Fin k → ℂ)), MeasurableSet B →
      Measurable (fun a => Measure.count (tuples (ω a) k ∩ (B ∩ Q n))) ∧
        ∫⁻ a, Measure.count (tuples (ω a) k ∩ (B ∩ Q n)) ∂P = volume (B ∩ Q n) := by
    intro n
    have hbox : ∀ A : Fin k → Set ℂ, (∀ j, MeasurableSet (A j)) →
        Measurable (fun a => Measure.count (tuples (ω a) k ∩ (Set.univ.pi A ∩ Q n))) ∧
          ∫⁻ a, Measure.count (tuples (ω a) k ∩ (Set.univ.pi A ∩ Q n)) ∂P
            = volume (Set.univ.pi A ∩ Q n) := by
      intro A hA
      have e : Set.univ.pi A ∩ Q n = Set.univ.pi fun j => A j ∩ closedBall (0 : ℂ) n :=
        (pi_inter_distrib).symm
      have := h.campbell_pi (fun j => A j ∩ closedBall (0 : ℂ) n)
        (fun j => (hA j).inter measurableSet_closedBall)
        (fun j => isBounded_closedBall.subset inter_subset_right)
      rw [e, volume_pi_pi]
      exact this
    have hQ' := hbox (fun _ => univ) fun _ => MeasurableSet.univ
    rw [pi_univ, univ_inter] at hQ'
    have hQfin : volume (Q n) ≠ ∞ := by
      rw [hQ, volume_pi_pi]
      exact ENNReal.prod_ne_top fun _ _ => isBounded_closedBall.measure_lt_top.ne
    intro B hB
    induction B, hB using MeasurableSpace.induction_on_inter
      (s := Set.pi univ '' Set.pi univ fun _ : Fin k => {s : Set ℂ | MeasurableSet s})
      generateFrom_pi.symm isPiSystem_pi with
    | empty => simp
    | basic t ht =>
      obtain ⟨A, hA, rfl⟩ := ht
      exact hbox A fun j => hA j (mem_univ _)
    | compl t htm' ih =>
      have e : ∀ a, Measure.count (tuples (ω a) k ∩ (tᶜ ∩ Q n))
          = Measure.count (tuples (ω a) k ∩ Q n)
            - Measure.count (tuples (ω a) k ∩ (t ∩ Q n)) := by
        intro a
        have hsplit := measure_inter_add_sdiff (μ := Measure.count) (tuples (ω a) k ∩ Q n) htm'
        have e1 : tuples (ω a) k ∩ Q n ∩ t = tuples (ω a) k ∩ (t ∩ Q n) := by
          rw [inter_assoc, inter_comm (Q n)]
        have e2 : (tuples (ω a) k ∩ Q n) \ t = tuples (ω a) k ∩ (tᶜ ∩ Q n) := by
          rw [Set.sdiff_eq, inter_assoc, inter_comm (Q n)]
        rw [e1, e2] at hsplit
        have hne : Measure.count (tuples (ω a) k ∩ (t ∩ Q n)) ≠ ∞ := by
          have hf : (tuples (ω a) k ∩ (t ∩ Q n)).Finite := by
            refine (Set.Finite.pi fun _ : Fin k => h.locallyFinite a n).subset fun f hf i _ => ?_
            exact ⟨hf.1.2 i, hf.2.2 i (mem_univ _)⟩
          exact (Measure.count_apply_lt_top.2 hf).ne
        rw [← hsplit, ENNReal.add_sub_cancel_left hne]
      simp_rw [e]
      have hle : ∀ a, Measure.count (tuples (ω a) k ∩ (t ∩ Q n))
          ≤ Measure.count (tuples (ω a) k ∩ Q n) :=
        fun a => measure_mono (inter_subset_inter_right _ inter_subset_right)
      refine ⟨hQ'.1.sub ih.1, ?_⟩
      have htfin : volume (t ∩ Q n) ≠ ∞ := measure_ne_top_of_subset inter_subset_right hQfin
      rw [lintegral_sub ih.1 (by rw [ih.2]; exact htfin) (ae_of_all _ hle), hQ'.2, ih.2]
      have e3 : tᶜ ∩ Q n = Q n \ (t ∩ Q n) := by
        ext x; simp [and_comm]
      rw [e3, measure_sdiff inter_subset_right (htm'.inter (hQm n)).nullMeasurableSet htfin]
    | iUnion f hd hfm ih =>
      have e : ∀ a, Measure.count (tuples (ω a) k ∩ ((⋃ i, f i) ∩ Q n))
          = ∑' i, Measure.count (tuples (ω a) k ∩ (f i ∩ Q n)) := by
        intro a
        rw [iUnion_inter, inter_iUnion]
        exact measure_iUnion (fun i j hij => ((hd hij).mono inter_subset_left
          inter_subset_left).mono inter_subset_right inter_subset_right)
          fun i => (htm a).inter ((hfm i).inter (hQm n))
      simp_rw [e]
      refine ⟨Measurable.tsum fun i => (ih i).1, ?_⟩
      rw [lintegral_tsum fun i => (ih i).1.aemeasurable, iUnion_inter,
        measure_iUnion (fun i j hij => (hd hij).mono inter_subset_left inter_subset_left)
          fun i => (hfm i).inter (hQm n)]
      exact tsum_congr fun i => (ih i).2
  have hmono : Monotone fun n => B ∩ Q n := fun n m hnm =>
    inter_subset_inter_right _ (pi_mono fun _ _ => closedBall_subset_closedBall (by exact_mod_cast hnm))
  have hcover : ⋃ n, B ∩ Q n = B := by
    rw [← inter_iUnion]
    refine inter_eq_left.2 fun f _ => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (∑ i, ‖f i‖)
    refine mem_iUnion.2 ⟨n, fun i _ => mem_closedBall_zero_iff.2 (le_trans ?_ hn)⟩
    exact Finset.single_le_sum (fun j _ => norm_nonneg (f j)) (Finset.mem_univ i)
  have hlim : ∀ a, Measure.count (tuples (ω a) k ∩ B)
      = ⨆ n, Measure.count (tuples (ω a) k ∩ (B ∩ Q n)) := by
    intro a
    have : Monotone fun n => tuples (ω a) k ∩ (B ∩ Q n) :=
      fun n m hnm => inter_subset_inter_right _ (hmono hnm)
    rw [← this.measure_iUnion, ← inter_iUnion, hcover]
  simp_rw [hlim]
  refine ⟨Measurable.iSup fun n => (key n B hB).1, ?_⟩
  rw [lintegral_iSup (fun n => (key n B hB).1) fun n m hnm a =>
    measure_mono (inter_subset_inter_right _ (hmono hnm))]
  simp_rw [fun n => (key n B hB).2]
  rw [← hmono.measure_iUnion, hcover]

/-- The probability that some tuple of different points lies in `B` is at most the volume of
`B`. -/
lemma IsPoissonProcess.measure_exists_tuple_le [IsProbabilityMeasure P]
    (h : IsPoissonProcess P ω) {k : ℕ} {B : Set (Fin k → ℂ)} (hB : MeasurableSet B) :
    P {a | (tuples (ω a) k ∩ B).Nonempty} ≤ volume B := by
  obtain ⟨hm, hv⟩ := h.campbell hB
  have hsub : {a | (tuples (ω a) k ∩ B).Nonempty}
      ⊆ {a | 1 ≤ Measure.count (tuples (ω a) k ∩ B)} := by
    rintro a ⟨f, hf⟩
    exact (Measure.count_singleton f).symm.trans_le (measure_mono (singleton_subset_iff.2 hf))
  refine (measure_mono hsub).trans ?_
  have := mul_meas_ge_le_lintegral (μ := P) hm 1
  rwa [one_mul, hv] at this

end ProximityRoutesKPZ
