/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Challenge
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# The graphical construction is measurable

`measurable_state`: the state at time `t` is a measurable function of the start and the marks.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace FiniteRangeExclusion.Donsker

open FiniteRangeExclusion

variable {ι : Type} [LinearOrder ι]

/-- The ring with index `q`. -/
noncomputable def mkRing (R : Rule ι) (ω : Marks ι) (q : ℤ × ι × ℕ) : Ring ι :=
  toLex (ringTime R ω q.1 q.2.1 q.2.2, toLex (q.1, toLex (q.2.1, q.2.2)))

/-- The index of a ring. -/
def ringIndex (e : Ring ι) : ℤ × ι × ℕ := (e.place, e.type, e.number)

theorem ringIndex_mkRing (R : Rule ι) (ω : Marks ι) (q : ℤ × ι × ℕ) :
    ringIndex (mkRing R ω q) = q := rfl

/-- The indices of the rings up to time `t` at the places `|x| ≤ N`. -/
def indexSet (R : Rule ι) (ω : Marks ι) (N : ℕ) (t : ℝ) : Set (ℤ × ι × ℕ) :=
  {q | ringTime R ω q.1 q.2.1 q.2.2 ≤ t ∧ q.1.natAbs ≤ N ∧ q.2.1 ∈ R.types}

theorem ringSet_eq (R : Rule ι) (ω : Marks ι) (N : ℕ) (t : ℝ) :
    ringSet R ω N t = mkRing R ω '' indexSet R ω N t := by
  ext e
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨ringIndex e, ⟨?_, h3, h4⟩, ?_⟩
    · change ringTime R ω e.place e.type e.number ≤ t
      rw [← h1]
      exact h2
    · change toLex (ringTime R ω e.place e.type e.number, _) = e
      rw [← h1]
      rfl
  · rintro ⟨q, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨rfl, h1, h2, h3⟩

theorem measurable_ringTime (R : Rule ι) (x : ℤ) (i : ι) (n : ℕ) :
    Measurable fun ω : Marks ι => ringTime R ω x i n :=
  (Finset.measurable_fun_sum _ fun _ _ => (measurable_pi_apply _).fst).div_const _

/-- The indices of the rings in the order of the rings. -/
noncomputable def ringList (R : Rule ι) (ω : Marks ι) (N : ℕ) (t : ℝ) : List (ℤ × ι × ℕ) :=
  ((rings R ω N t).sort (· ≤ ·)).map ringIndex

theorem map_mkRing_ringList (R : Rule ι) (ω : Marks ι) (N : ℕ) (t : ℝ) :
    (ringList R ω N t).map (mkRing R ω) = (rings R ω N t).sort (· ≤ ·) := by
  rw [ringList, List.map_map]
  conv_rhs => rw [← List.map_id ((rings R ω N t).sort (· ≤ ·))]
  refine List.map_congr_left fun e he => ?_
  rw [Finset.mem_sort] at he
  unfold rings at he
  split at he
  · next h =>
    rw [Finite.mem_toFinset, ringSet_eq] at he
    obtain ⟨q, -, rfl⟩ := he
    rfl
  · exact absurd he (Finset.notMem_empty _)

/-- The list is the only strictly sorted list of the indices. -/
theorem ringList_eq_iff (R : Rule ι) (ω : Marks ι) (N : ℕ) (t : ℝ) (l : List (ℤ × ι × ℕ)) :
    ringList R ω N t = l ↔
      ((indexSet R ω N t).Finite ∧ (∀ q, q ∈ indexSet R ω N t ↔ q ∈ l) ∧
        l.Pairwise fun a b => mkRing R ω a < mkRing R ω b) ∨
      (¬ (indexSet R ω N t).Finite ∧ l = []) := by
  have inj : Function.Injective (mkRing R ω) := fun a b h => by
    rw [← ringIndex_mkRing R ω a, h, ringIndex_mkRing]
  have fin : (ringSet R ω N t).Finite ↔ (indexSet R ω N t).Finite := by
    rw [ringSet_eq]
    exact finite_image_iff inj.injOn
  by_cases h : (indexSet R ω N t).Finite
  swap
  · have e : ringList R ω N t = [] := by
      have : rings R ω N t = ∅ := dif_neg (mt fin.1 h)
      simp [ringList, this]
    simp [e, h, eq_comm]
  have hr : rings R ω N t = (fin.2 h).toFinset := dif_pos (fin.2 h)
  have mem : ∀ q, q ∈ ringList R ω N t ↔ q ∈ indexSet R ω N t := by
    intro q
    rw [ringList, hr, List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      rw [Finset.mem_sort, Finite.mem_toFinset, ringSet_eq] at he
      obtain ⟨q, hq, rfl⟩ := he
      rwa [ringIndex_mkRing]
    · intro hq
      refine ⟨mkRing R ω q, ?_, ringIndex_mkRing R ω q⟩
      rw [Finset.mem_sort, Finite.mem_toFinset, ringSet_eq]
      exact mem_image_of_mem _ hq
  have sorted : (ringList R ω N t).Pairwise fun a b => mkRing R ω a < mkRing R ω b := by
    rw [← List.pairwise_map (f := mkRing R ω) (R := (· < ·)), map_mkRing_ringList]
    exact (Finset.sortedLT_sort _).pairwise
  constructor
  · rintro rfl
    exact Or.inl ⟨h, fun q => (mem q).symm, sorted⟩
  rintro (⟨-, hm, hs⟩ | ⟨hn, -⟩)
  swap
  · exact absurd h hn
  have nd : ∀ {l' : List (ℤ × ι × ℕ)},
      (l'.Pairwise fun a b => mkRing R ω a < mkRing R ω b) → l'.Nodup := fun hp =>
    hp.imp fun hab e => by
      rw [e] at hab
      exact lt_irrefl _ hab
  have perm : (ringList R ω N t).Perm l :=
    (List.perm_ext_iff_of_nodup (nd sorted) (nd hs)).2 fun q => (mem q).trans (hm q)
  exact perm.eq_of_pairwise (fun a b _ _ hab hba => absurd hab (lt_asymm hba)) sorted hs

theorem measurableSet_mkRing_lt (R : Rule ι) (a b : ℤ × ι × ℕ) :
    MeasurableSet {ω : Marks ι | mkRing R ω a < mkRing R ω b} := by
  have e : {ω : Marks ι | mkRing R ω a < mkRing R ω b} =
      {ω | ringTime R ω a.1 a.2.1 a.2.2 < ringTime R ω b.1 b.2.1 b.2.2} ∪
        ({ω | ringTime R ω a.1 a.2.1 a.2.2 = ringTime R ω b.1 b.2.1 b.2.2} ∩
          {_ω | toLex (a.1, toLex (a.2.1, a.2.2)) < toLex (b.1, toLex (b.2.1, b.2.2))}) := by
    ext ω
    exact Prod.Lex.toLex_lt_toLex
  rw [e]
  exact (measurableSet_lt (measurable_ringTime R _ _ _) (measurable_ringTime R _ _ _)).union
    ((measurableSet_eq_fun (measurable_ringTime R _ _ _) (measurable_ringTime R _ _ _)).inter
      (MeasurableSet.const _))

theorem measurableSet_pairwise_mkRing (R : Rule ι) (l : List (ℤ × ι × ℕ)) :
    MeasurableSet {ω : Marks ι | l.Pairwise fun a b => mkRing R ω a < mkRing R ω b} := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.pairwise_cons]
    show MeasurableSet ({ω : Marks ι | ∀ b ∈ l, mkRing R ω a < mkRing R ω b} ∩
      {ω | l.Pairwise fun a b => mkRing R ω a < mkRing R ω b})
    refine MeasurableSet.inter ?_ ih
    have : {ω : Marks ι | ∀ b ∈ l, mkRing R ω a < mkRing R ω b} =
        ⋂ b ∈ l.toFinset, {ω | mkRing R ω a < mkRing R ω b} := by
      ext ω
      simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun b _ => measurableSet_mkRing_lt R a b

variable [Countable ι]

theorem measurableSet_ringList_eq (R : Rule ι) (N : ℕ) (t : ℝ) (l : List (ℤ × ι × ℕ)) :
    MeasurableSet {ω : Marks ι | ringList R ω N t = l} := by
  have mem : ∀ q, MeasurableSet {ω : Marks ι | q ∈ indexSet R ω N t} := by
    intro q
    exact (measurableSet_le (measurable_ringTime R _ _ _) measurable_const).inter
      (MeasurableSet.const (q.1.natAbs ≤ N ∧ q.2.1 ∈ R.types))
  have mfin : MeasurableSet {ω : Marks ι | (indexSet R ω N t).Finite} := by
    have e : {ω : Marks ι | (indexSet R ω N t).Finite} =
        ⋃ F : Finset (ℤ × ι × ℕ), ⋂ q, {ω | q ∈ indexSet R ω N t → q ∈ F} := by
      ext ω
      simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
      constructor
      · intro h
        exact ⟨h.toFinset, fun q hq => h.mem_toFinset.2 hq⟩
      · rintro ⟨F, hF⟩
        exact F.finite_toSet.subset fun q hq => hF q hq
    rw [e]
    refine MeasurableSet.iUnion fun F => MeasurableSet.iInter fun q => ?_
    have : {ω : Marks ι | q ∈ indexSet R ω N t → q ∈ F} =
        {ω | q ∈ indexSet R ω N t}ᶜ ∪ {_ω | q ∈ F} := by
      ext ω
      exact imp_iff_not_or
    rw [this]
    exact (mem q).compl.union (MeasurableSet.const _)
  have e : {ω : Marks ι | ringList R ω N t = l} =
      ({ω | (indexSet R ω N t).Finite} ∩ (⋂ q, {ω | q ∈ indexSet R ω N t ↔ q ∈ l}) ∩
        {ω | l.Pairwise fun a b => mkRing R ω a < mkRing R ω b}) ∪
      ({ω | (indexSet R ω N t).Finite}ᶜ ∩ {_ω | l = []}) := by
    ext ω
    simp only [mem_setOf_eq, ringList_eq_iff, mem_union, mem_inter_iff, mem_iInter,
      mem_compl_iff, and_assoc]
  rw [e]
  refine MeasurableSet.union (MeasurableSet.inter (mfin.inter (MeasurableSet.iInter fun q => ?_))
    ?_) (mfin.compl.inter (MeasurableSet.const _))
  · by_cases h : q ∈ l
    · simp only [h, iff_true]
      exact mem q
    · simp only [h, iff_false]
      exact (mem q).compl
  · exact measurableSet_pairwise_mkRing R l

theorem measurable_gain (s : Finset ℤ) : Measurable fun η : Config => gain η s := by
  unfold gain
  refine Finset.measurable_fun_sum _ fun y _ => ?_
  exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply y) measurable_const)
    measurable_const measurable_const

theorem measurable_flipSites (s : Finset ℤ) : Measurable fun η : Config => flipSites η s := by
  refine measurable_pi_iff.2 fun y => ?_
  unfold flipSites
  by_cases h : y ∈ s
  · simp only [if_pos h]
    exact (measurable_of_finite (fun b : Bool => !b)).comp (measurable_pi_apply y)
  · simp only [if_neg h]
    exact measurable_pi_apply y

open scoped Classical in
theorem measurable_ringStep (R : Rule ι) (hR : ∀ i, Measurable (R.rate i)) (q : ℤ × ι × ℕ) :
    Measurable fun p : (Config × ℤ) × Marks ι => ringStep R p.2 p.1 (mkRing R p.2 q) := by
  set s : Finset ℤ := (R.flip q.2.1).image fun d => q.1 + d with hs
  have e : (fun p : (Config × ℤ) × Marks ι => ringStep R p.2 p.1 (mkRing R p.2 q)) =
      fun p => if ((p.2 q).2 : ℝ) * R.bound < R.rate q.2.1 (fun y => p.1.1 (q.1 + y)) then
        (flipSites p.1.1 s, p.1.2 + gain p.1.1 s) else p.1 := rfl
  rw [e]
  have mη : Measurable fun p : (Config × ℤ) × Marks ι => p.1.1 := measurable_fst.fst
  refine Measurable.ite (measurableSet_lt ?_ ?_) ?_ measurable_fst
  · exact (measurable_subtype_coe.comp
      ((measurable_pi_apply q).comp measurable_snd).snd).mul_const _
  · refine (hR _).comp (measurable_pi_iff.2 fun y => ?_)
    exact (measurable_pi_apply (q.1 + y)).comp mη
  · exact ((measurable_flipSites s).comp mη).prodMk
      (measurable_fst.snd.add ((measurable_gain s).comp mη))

/-- The run through a given list of rings. -/
noncomputable def runList (R : Rule ι) (ω : Marks ι) (l : List (ℤ × ι × ℕ)) (S : Config × ℤ) :
    Config × ℤ :=
  l.foldl (fun S q => ringStep R ω S (mkRing R ω q)) S

theorem measurable_runList (R : Rule ι) (hR : ∀ i, Measurable (R.rate i))
    (l : List (ℤ × ι × ℕ)) :
    Measurable fun p : (Config × ℤ) × Marks ι => runList R p.2 l p.1 := by
  induction l with
  | nil => exact measurable_fst
  | cons q l ih => exact ih.comp ((measurable_ringStep R hR q).prodMk measurable_snd)

theorem runFinite_eq_runList (R : Rule ι) (ω : Marks ι) (N : ℕ) (t : ℝ) (η : Config) :
    runFinite R ω N t η = runList R ω (ringList R ω N t) (η, 0) := by
  rw [runFinite, ← map_mkRing_ringList, List.foldl_map]
  rfl

theorem measurable_runFinite (R : Rule ι) (hR : ∀ i, Measurable (R.rate i)) (N : ℕ) (t : ℝ) :
    Measurable fun p : Config × Marks ι => runFinite R p.2 N t p.1 := by
  intro s hs
  have e : (fun p : Config × Marks ι => runFinite R p.2 N t p.1) ⁻¹' s =
      ⋃ l : List (ℤ × ι × ℕ), {p | ringList R p.2 N t = l} ∩
        (fun p : Config × Marks ι => runList R p.2 l (p.1, 0)) ⁻¹' s := by
    ext p
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_setOf_eq, runFinite_eq_runList]
    constructor
    · intro h
      exact ⟨_, rfl, h⟩
    · rintro ⟨l, rfl, h⟩
      exact h
  rw [e]
  refine MeasurableSet.iUnion fun l => MeasurableSet.inter
    (measurable_snd (measurableSet_ringList_eq R N t l)) ?_
  exact ((measurable_runList R hR l).comp
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)) hs

/-- The state at time `t` is a measurable function of the start and the marks. -/
theorem measurable_state (R : Rule ι) (hR : ∀ i, Measurable (R.rate i)) (t : ℝ) :
    Measurable fun p : Config × Marks ι => state R p.2 t p.1 := by
  have h : StronglyMeasurable fun p : Config × Marks ι =>
      limUnder atTop fun N => runFinite R p.2 N t p.1 :=
    StronglyMeasurable.limUnder fun N => (measurable_runFinite R hR N t).stronglyMeasurable
  exact h.measurable

theorem measurable_state_comp (R : Rule ι) (hR : ∀ i, Measurable (R.rate i)) (t : ℝ)
    {A : Type*} [MeasurableSpace A] {f : A → Config} {g : A → Marks ι} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun a => state R (g a) t (f a) :=
  by
  have h := (measurable_state R hR t).comp (hf.prodMk hg)
  simpa only [Function.comp_def] using h

theorem measurable_rate_exclusion (p : ℤ →₀ NNReal) (v : ℤ) :
    Measurable ((exclusion p).rate v) := by
  have e : (exclusion p).rate v =
      fun η : Config => if η 0 = true ∧ η v = false then (p v : ℝ) else 0 := rfl
  rw [e]
  exact Measurable.ite
    ((measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
      (measurableSet_eq_fun (measurable_pi_apply v) measurable_const))
    measurable_const measurable_const

end FiniteRangeExclusion.Donsker
