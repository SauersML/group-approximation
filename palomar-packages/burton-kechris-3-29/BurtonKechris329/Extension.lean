/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BurtonKechris329.Weak

/-!
# An extension with a treeing that can be imitated

Let the action on `(X, μ)` have a word treeing `T` and be weakly contained in the action on `(Y, ν)`.
Then there are graphs `K j` on `Y` whose statistics tend to those of `T`. The images of `ν` under
`y ↦ (y, behaviour of K j at y)` are measures on `Y × Conf G`, where `Conf G` is the compact space of
all behaviours. They converge along an ultrafilter (`exists_limit_measure`), and the limit `m` is
invariant. The space `(Y × Conf G, m)` is an extension of `(Y, ν)`. The second
coordinate has the distribution of `T` and gives a word treeing of the extension, and every finite
family of sets in the extension can be imitated in `Y`, jointly with given sets of `Y`
(`exists_extension`).

A lemma of this kind is Lemma 6.16 of I. Goldbring, B. Seward and R. Tucker-Drob, *Existentially
closed measure-preserving actions of approximately treeable groups*, arXiv:2507.03195.
-/

@[expose] public section

set_option autoImplicit false

namespace BurtonKechris329

open MeasureTheory Filter
open scoped Topology ENNReal

/-! ### Finite pieces of a countable type -/

section UpTo

variable {β : Type*} [Countable β]

/-- The first elements of a countable type. -/
noncomputable def upTo (β : Type*) [Countable β] (n : ℕ) : Finset β :=
  ((Set.finite_lt_nat n).preimage (place_injective (α := β)).injOn).toFinset

theorem mem_upTo {n : ℕ} {b : β} : b ∈ upTo β n ↔ place b < n := by
  rw [upTo, Set.Finite.mem_toFinset]
  exact Iff.rfl

theorem exists_subset_upTo (W : Finset β) : ∃ n₀, ∀ n, n₀ ≤ n → W ⊆ upTo β n := by
  refine ⟨W.sup place + 1, fun n hn b hb => mem_upTo.2 ?_⟩
  exact lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := place) hb)) hn

end UpTo

/-! ### Making a graph a forest everywhere -/

variable {G : Type*} [Group G] {X Y : Type*} [MulAction G X] [MulAction G Y] [MeasurableSpace X]
  [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

theorem Invariant.ae_smul [Countable G] (hμ : Invariant G μ) {p : X → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂μ, ∀ g : G, p (g • x) :=
  ae_all_iff.2 fun g => (hμ g).quasiMeasurePreserving.ae h

/-- A measurable graph that is a tree on almost every orbit, in the sense of words, becomes a word
treeing if it is removed from the bad orbits. -/
theorem exists_wordTreeing [Countable G] (hμ : Invariant G μ) {T : X → G → Prop}
    (hT : ∀ g, Meas fun x => T x g)
    (h1 : ∀ᵐ x ∂μ, ∀ w, Allowed T w x → wordVal w = 1 → FreeGroup.mk w = 1)
    (h2 : ∀ᵐ x ∂μ, ∀ g, Gen T x g) :
    ∃ T' : X → G → Prop, IsWordTreeing μ T' ∧ ∀ᵐ x ∂μ, ∀ g, T' x g ↔ T x g := by
  let R : X → Prop := fun x => ∀ w, Allowed T w x → wordVal w = 1 → FreeGroup.mk w = 1
  have hact := hμ.measurable
  have hR : Meas R := Meas.forall fun w => (meas_allowed hact hT w).imp (meas_const _)
  have hRae : ∀ᵐ x ∂μ, ∀ u : G, R (u • x) := hμ.ae_smul h1
  let T' : X → G → Prop := fun x g => T x g ∧ ∀ u : G, R (u • x)
  refine ⟨T', ⟨fun g => (hT g).and (Meas.forall fun u => hR.comp (hact u)), ?_, ?_⟩, ?_⟩
  · intro x φ hφ h
    by_cases hx : ∀ u : G, R (u • x)
    · obtain ⟨w, hw, rfl⟩ := hφ
      have h3 := hx 1
      rw [one_smul] at h3
      rw [prod_mk_eq] at h
      exact h3 w (hw.mono fun _ _ h => h.1) h
    · refine Path.induct (D := T') (x := x) (C := fun φ => φ = 1) rfl ?_ ?_ hφ
      · intro φ g _ hg _
        refine absurd (fun u => ?_) hx
        have h3 := hg.2 (u * (FreeGroup.prod φ)⁻¹)
        rwa [smul_smul, inv_mul_cancel_right] at h3
      · intro φ g _ hg _
        refine absurd (fun u => ?_) hx
        have h3 := hg.2 (u * (FreeGroup.prod φ)⁻¹ * g)
        rwa [smul_smul, mul_inv_cancel_right, smul_smul, inv_mul_cancel_right] at h3
  · filter_upwards [hRae, h2] with x hx hx2 g
    obtain ⟨w, hw, hg⟩ := gen_iff.1 (hx2 g)
    refine gen_iff.2 ⟨w, ?_, hg⟩
    rw [allowed_iff] at hw ⊢
    refine fun p hp => ⟨hw p hp, fun u => ?_⟩
    rw [smul_smul]
    exact hx _
  · filter_upwards [hRae] with x hx g
    exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩

/-! ### The space of behaviours -/

/-- The space of all behaviours of a graph along an orbit. -/
def Conf (G : Type*) : Type _ := G × G → Prop

instance : MeasurableSpace (Conf G) := inferInstanceAs (MeasurableSpace (G × G → Prop))

instance : MulAction G (Conf G) where
  smul g ω := fun p => ω (p.1 * g, p.2)
  one_smul ω := by
    funext p
    change ω (p.1 * 1, p.2) = ω p
    rw [mul_one]
  mul_smul g h ω := by
    funext p
    change ω (p.1 * (g * h), p.2) = ω (p.1 * g * h, p.2)
    rw [mul_assoc]

/-- The behaviour of the graph `K` along the orbit of `y`. -/
def conf (K : Y → G → Prop) (y : Y) : Conf G := pattern K y

omit [MeasurableSpace Y] in
theorem conf_smul (K : Y → G → Prop) (g : G) (y : Y) : conf K (g • y) = g • conf K y := by
  funext p
  change K (p.1 • g • y) p.2 = K ((p.1 * g) • y) p.2
  rw [mul_smul]

omit [Group G] in
theorem meas_conf_apply (p : G × G) : Meas fun ω : Conf G => ω p :=
  meas_iff_measurableSet.2 (measurableSet_setOfPred.2 (measurable_pi_apply (X := fun _ => Prop) p))

theorem measurable_conf (hact : ∀ g : G, Measurable fun y : Y => g • y) {K : Y → G → Prop}
    (hK : ∀ g, Meas fun y => K y g) : Measurable (conf K) :=
  Measurable.of_eval (X := fun _ => Prop) fun p =>
    measurableSet_setOfPred.1 (meas_pattern hact hK p).measurableSet

theorem measurable_smul_conf (g : G) : Measurable fun ω : Conf G => g • ω :=
  Measurable.of_eval (X := fun _ => Prop) fun p =>
    measurable_pi_apply (X := fun _ => Prop) (p.1 * g, p.2)

omit [Group G] in
/-- Compactness: a decreasing sequence of nonempty events, each looking at finitely many places, has
a common point. -/
theorem exists_forall_mem {s : ℕ → Set (Conf G)}
    (hs : ∀ n, ∃ W : Finset (G × G), ∀ ω ω' : Conf G, (∀ p ∈ W, ω p = ω' p) → (ω ∈ s n ↔ ω' ∈ s n))
    (ha : ∀ n, s (n + 1) ⊆ s n) (hne : ∀ n, (s n).Nonempty) : ∃ ω, ∀ n, ω ∈ s n := by
  classical
  let e : (G × G → Bool) → Conf G := fun β p => β p = true
  have hopen : ∀ (r : Set (G × G → Bool)) (W : Finset (G × G)),
      (∀ β β' : G × G → Bool, (∀ p ∈ W, β p = β' p) → (β ∈ r ↔ β' ∈ r)) → IsOpen r := by
    intro r W h
    refine isOpen_iff_forall_mem_open.2 fun β hβ => ⟨(W : Set (G × G)).pi fun p => {β p}, ?_,
      isOpen_set_pi W.finite_toSet fun p _ => isOpen_discrete _, fun p _ => Set.mem_singleton _⟩
    intro β' hβ'
    exact (h β β' fun p hp => (Set.mem_singleton_iff.1 (hβ' p (Finset.mem_coe.2 hp))).symm).1 hβ
  have hclosed : ∀ n, IsClosed (e ⁻¹' s n) := by
    intro n
    obtain ⟨W, hW⟩ := hs n
    refine isOpen_compl_iff.1 (hopen _ W fun β β' h => not_congr (hW _ _ fun p hp => ?_))
    change (β p = true) = (β' p = true)
    rw [h p hp]
  have hne' : ∀ n, (e ⁻¹' s n).Nonempty := by
    intro n
    obtain ⟨ω, hω⟩ := hne n
    refine ⟨fun p => decide (ω p), ?_⟩
    have h : e (fun p => decide (ω p)) = ω := by
      funext p
      exact propext decide_eq_true_iff
    change e (fun p => decide (ω p)) ∈ s n
    rw [h]
    exact hω
  obtain ⟨β, hβ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => e ⁻¹' s n) (fun n => Set.preimage_mono (ha n)) hne' (hclosed 0).isCompact hclosed
  exact ⟨e β, fun n => Set.mem_iInter.1 hβ n⟩

/-! ### Events that look at finitely many places of the behaviour -/

/-- The sets in `Y × Conf G` that look at finitely many places of the second coordinate. -/
def cyl (Y : Type*) [MeasurableSpace Y] (G : Type*) : Set (Set (Y × Conf G)) :=
  {S | (∀ ω, MeasurableSet {y | (y, ω) ∈ S}) ∧ ∃ W : Finset (G × G), ∀ (y : Y) (ω ω' : Conf G),
    (∀ p ∈ W, ω p = ω' p) → ((y, ω) ∈ S ↔ (y, ω') ∈ S)}

omit [Group G] [MulAction G Y] in
theorem isSetAlgebra_cyl : IsSetAlgebra (cyl Y G) where
  empty_mem := ⟨fun _ => MeasurableSet.empty, ∅, fun _ _ _ _ => Iff.rfl⟩
  compl_mem := by
    rintro S ⟨h1, W, h2⟩
    exact ⟨fun ω => (h1 ω).compl, W, fun y ω ω' h => not_congr (h2 y ω ω' h)⟩
  union_mem := by
    classical
    rintro S S' ⟨h1, W, h2⟩ ⟨h1', W', h2'⟩
    refine ⟨fun ω => (h1 ω).union (h1' ω), W ∪ W', fun y ω ω' h => or_congr ?_ ?_⟩
    · exact h2 y ω ω' fun p hp => h p (Finset.mem_union_left _ hp)
    · exact h2' y ω ω' fun p hp => h p (Finset.mem_union_right _ hp)

omit [Group G] [MulAction G Y] in
theorem fst_mem_cyl {B : Set Y} (hB : MeasurableSet B) :
    (Prod.fst ⁻¹' B : Set (Y × Conf G)) ∈ cyl Y G :=
  ⟨fun _ => hB, ∅, fun _ _ _ _ => Iff.rfl⟩

omit [Group G] [MulAction G Y] in
theorem snd_mem_cyl {W : Finset (G × G)} {q : (G × G → Prop) → Prop} (hq : DependsOn q (W : Set _)) :
    {z : Y × Conf G | q z.2} ∈ cyl Y G :=
  ⟨fun ω => (MeasurableSet.const (q ω) : MeasurableSet {_y : Y | q ω}), W, fun _ _ _ h =>
    iff_of_eq (hq fun p hp => h p (Finset.mem_coe.1 hp))⟩

theorem smul_mem_cyl (hact : ∀ g : G, Measurable fun y : Y => g • y) (g : G)
    {S : Set (Y × Conf G)} (hS : S ∈ cyl Y G) : (fun z : Y × Conf G => g • z) ⁻¹' S ∈ cyl Y G := by
  classical
  obtain ⟨h1, W, h2⟩ := hS
  refine ⟨fun ω => hact g (h1 (g • ω)), W.image fun p => (p.1 * g, p.2), fun y ω ω' h => ?_⟩
  exact h2 (g • y) (g • ω) (g • ω') fun p hp =>
    h (p.1 * g, p.2) (Finset.mem_image_of_mem (fun p : G × G => (p.1 * g, p.2)) hp)

omit [Group G] [MulAction G Y] in
/-- The set of all `y` over which there is a point of a cylinder set. -/
theorem measurableSet_shadow {S : Set (Y × Conf G)} (hS : S ∈ cyl Y G) :
    MeasurableSet {y | ∃ ω, (y, ω) ∈ S} := by
  classical
  obtain ⟨h1, W, h2⟩ := hS
  have e : {y | ∃ ω, (y, ω) ∈ S}
      = ⋃ A ∈ W.powerset, {y | (y, (fun p => p ∈ A : Conf G)) ∈ S} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨ω, hω⟩
      refine ⟨W.filter fun p => ω p, Finset.mem_powerset.2 (Finset.filter_subset _ _), ?_⟩
      refine (h2 y ω _ fun p hp => propext ?_).1 hω
      exact ⟨fun h => Finset.mem_filter.2 ⟨hp, h⟩, fun h => (Finset.mem_filter.1 h).2⟩
    · rintro ⟨A, -, h⟩
      exact ⟨_, h⟩
  rw [e]
  exact Finset.measurableSet_biUnion _ fun A _ => h1 _

omit [Group G] [MulAction G Y] in
theorem measurableSet_of_mem_cyl {S : Set (Y × Conf G)} (hS : S ∈ cyl Y G) : MeasurableSet S := by
  classical
  obtain ⟨h1, W, h2⟩ := hS
  have e : S = ⋃ A ∈ W.powerset, (Prod.fst ⁻¹' {y | (y, (fun p => p ∈ A : Conf G)) ∈ S}) ∩
      (Prod.snd ⁻¹' {ω : Conf G | IsAtom W A ω}) := by
    ext ⟨y, ω⟩
    simp only [Set.mem_iUnion, exists_prop, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro hω
      refine ⟨W.filter fun p => ω p, Finset.mem_powerset.2 (Finset.filter_subset _ _), ?_, ?_⟩
      · refine (h2 y ω _ fun p hp => propext ?_).1 hω
        exact ⟨fun h => Finset.mem_filter.2 ⟨hp, h⟩, fun h => (Finset.mem_filter.1 h).2⟩
      · exact fun p hp => ⟨fun h => Finset.mem_filter.2 ⟨hp, h⟩, fun h => (Finset.mem_filter.1 h).2⟩
    · rintro ⟨A, -, h3, h4⟩
      exact (h2 y ω _ fun p hp => propext (h4 p hp)).2 h3
  rw [e]
  refine Finset.measurableSet_biUnion _ fun A _ => ?_
  refine (measurable_fst (h1 _)).inter (measurable_snd ?_)
  exact (meas_event (P := fun (ω : Conf G) p => ω p) (fun p _ => meas_conf_apply p)
    (dependsOn_isAtom W A)).measurableSet

omit [Group G] [MulAction G Y] in
theorem generateFrom_cyl :
    @Prod.instMeasurableSpace Y (Conf G) _ _ = MeasurableSpace.generateFrom (cyl Y G) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun S hS => measurableSet_of_mem_cyl hS)
  refine sup_le ?_ ?_
  · rintro _ ⟨B, hB, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom (fst_mem_cyl hB)
  · change MeasurableSpace.comap Prod.snd (⨆ p : G × G,
      MeasurableSpace.comap (fun ω : G × G → Prop => ω p) inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun p => ?_
    rintro _ ⟨_, ⟨B, _, rfl⟩, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom
      ⟨fun ω => (MeasurableSet.const (ω p ∈ B) : MeasurableSet {_y : Y | ω p ∈ B}), {p}, ?_⟩
    intro y ω ω' h
    change ω p ∈ B ↔ ω' p ∈ B
    rw [h p (Finset.mem_singleton_self p)]

/-! ### The limit measure -/

/-- The limit of a sequence along a fixed ultrafilter. -/
noncomputable def ulim (u : ℕ → ℝ≥0∞) : ℝ≥0∞ := ((hyperfilter ℕ).map u).lim

theorem tendsto_ulim (u : ℕ → ℝ≥0∞) : Tendsto u (hyperfilter ℕ) (𝓝 (ulim u)) :=
  Ultrafilter.le_nhds_lim _

/-- The images of `ν` under `y ↦ (y, conf (K j) y)` converge on all cylinder sets, along an
ultrafilter, to a measure on `Y × Conf G`. -/
theorem exists_limit_measure [IsProbabilityMeasure ν] (hact : ∀ g : G, Measurable fun y : Y => g • y)
    {K : ℕ → Y → G → Prop} (hK : ∀ j g, Meas fun y => K j y g) :
    ∃ m : Measure (Y × Conf G), ∀ S ∈ cyl Y G,
      Tendsto (fun j => ν {y | (y, conf (K j) y) ∈ S}) (hyperfilter ℕ) (𝓝 (m S)) := by
  have hC : IsSetRing (cyl Y G) := isSetAlgebra_cyl.isSetRing
  let c : Set (Y × Conf G) → ℝ≥0∞ := fun S => ulim fun j => ν {y | (y, conf (K j) y) ∈ S}
  have hc : ∀ S, Tendsto (fun j => ν {y | (y, conf (K j) y) ∈ S}) (hyperfilter ℕ) (𝓝 (c S)) :=
    fun S => tendsto_ulim _
  have hle : ∀ S, c S ≤ 1 := fun S => le_of_tendsto' (hc S) fun j => prob_le_one
  have hmeas : ∀ j, ∀ S ∈ cyl Y G, MeasurableSet {y | (y, conf (K j) y) ∈ S} := fun j S hS =>
    (measurable_id.prodMk (measurable_conf hact (hK j))) (measurableSet_of_mem_cyl hS)
  have h0 : c ∅ = 0 := by
    refine tendsto_nhds_unique (hc ∅) ?_
    have e : (fun j => ν {y | (y, conf (K j) y) ∈ (∅ : Set (Y × Conf G))}) = fun _ => 0 := by
      funext j
      exact measure_empty
    rw [e]
    exact tendsto_const_nhds
  have hadd : ∀ {s t : Set (Y × Conf G)}, s ∈ cyl Y G → t ∈ cyl Y G → Disjoint s t →
      c (s ∪ t) = c s + c t := by
    intro s t _ ht hst
    refine tendsto_nhds_unique (hc (s ∪ t)) ?_
    have e : (fun j => ν {y | (y, conf (K j) y) ∈ s ∪ t})
        = fun j => ν {y | (y, conf (K j) y) ∈ s} + ν {y | (y, conf (K j) y) ∈ t} := by
      funext j
      have e1 : {y | (y, conf (K j) y) ∈ s ∪ t}
          = {y | (y, conf (K j) y) ∈ s} ∪ {y | (y, conf (K j) y) ∈ t} := Set.ext fun _ => Iff.rfl
      rw [e1]
      refine measure_union (Set.disjoint_left.2 fun y hy hy' => ?_) (hmeas j t ht)
      exact Set.disjoint_left.1 hst hy hy'
    rw [e]
    exact (hc s).add (hc t)
  let M : AddContent ℝ≥0∞ (cyl Y G) := hC.addContent_of_union c h0 hadd
  have hM : ∀ S, M S = c S := fun S => rfl
  have hfin : ∀ S ∈ cyl Y G, M S ≠ ∞ := fun S _ =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hle S)
  have hcont : ∀ ⦃s : ℕ → Set (Y × Conf G)⦄, (∀ n, s n ∈ cyl Y G) → Antitone s →
      (⋂ n, s n) = ∅ → Tendsto (fun n => M (s n)) atTop (𝓝 0) := by
    intro s hs ha he
    have h1 : (⋂ n, {y | ∃ ω, (y, ω) ∈ s n}) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
      obtain ⟨ω, hω⟩ := exists_forall_mem (s := fun n => {ω | (y, ω) ∈ s n})
        (fun n => (hs n).2.imp fun W h ω ω' h' => h y ω ω' h')
        (fun n ω hω => ha (Nat.le_succ n) hω) (fun n => Set.mem_iInter.1 hy n)
      have h2 : (y, ω) ∈ ⋂ n, s n := Set.mem_iInter.2 hω
      rw [he] at h2
      exact h2
    have h2 := tendsto_measure_iInter_atTop (μ := ν)
      (fun n => (measurableSet_shadow (hs n)).nullMeasurableSet)
      (fun i j hij y hy => hy.imp fun ω hω => ha hij hω) ⟨0, measure_ne_top ν _⟩
    rw [h1, measure_empty] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun n => ?_
    exact le_of_tendsto' (hc (s n)) fun j => measure_mono fun y hy => ⟨_, hy⟩
  have hsub : M.IsSigmaSubadditive := isSigmaSubadditive_of_addContent_iUnion_eq_tsum hC
    fun f hf hU hd => addContent_iUnion_eq_sum_of_tendsto_zero hC M hfin hcont hf hU hd
  refine ⟨M.measure hC.isSetSemiring generateFrom_cyl.le hsub, fun S hS => ?_⟩
  rw [M.measure_eq hC.isSetSemiring generateFrom_cyl hsub hS, hM]
  exact hc S

/-! ### The extension -/

/-- The space `(Z, m)` over `(Y, ν)` can be imitated in `Y`: each family of sets in `Z` has nearly the
same statistics, jointly with a given family in `Y`, as some family in `Y`. -/
def Imitates {Z : Type*} [MulAction G Z] [MeasurableSpace Z] (π : Z → Y) (m : Measure Z)
    (ν : Measure Y) : Prop :=
  ∀ (D : Z → G → Prop) (L : Y → G → Prop), (∀ g, Meas fun z => D z g) → (∀ g, Meas fun y => L y g) →
    ∀ (W : Finset (G × (G ⊕ G))) (ε : ℝ), 0 < ε → ∃ E : Y → G → Prop, (∀ g, Meas fun y => E y g) ∧
      StatClose W ε ν (pair E L) m (pair D fun z => L (π z))

theorem exists_extension [Countable G] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Invariant G μ) (hν : Invariant G ν) (hw : WeakIn G μ ν) {T : X → G → Prop}
    (hT : IsWordTreeing μ T) :
    ∃ m : Measure (Y × Conf G), IsProbabilityMeasure m ∧ Invariant G m ∧
      MeasurePreserving Prod.fst m ν ∧ (∃ T' : Y × Conf G → G → Prop, IsWordTreeing m T') ∧
      Imitates (G := G) Prod.fst m ν := by
  classical
  have hact := hν.measurable
  -- graphs on `Y` whose statistics tend to those of `T`
  have hex : ∀ j : ℕ, ∃ K : Y → G → Prop, (∀ g, Meas fun y => K y g) ∧
      StatClose (upTo (G × G) j) (1 / ((j : ℝ) + 1)) ν K μ T := fun j =>
    exists_statClose_of_weakIn hμ hν hw hT.meas _ Nat.one_div_pos_of_nat
  choose K hK hKT using hex
  obtain ⟨m, hm⟩ := exists_limit_measure (ν := ν) hact hK
  -- the total mass
  have huniv : m Set.univ = 1 := by
    refine tendsto_nhds_unique (hm Set.univ isSetAlgebra_cyl.univ_mem) ?_
    have e : (fun j => ν {y | (y, conf (K j) y) ∈ (Set.univ : Set (Y × Conf G))}) = fun _ => 1 := by
      funext j
      exact measure_univ
    rw [e]
    exact tendsto_const_nhds
  have hprob : IsProbabilityMeasure m := ⟨huniv⟩
  have hreal : ∀ S ∈ cyl Y G, Tendsto (fun j => ν.real {y | (y, conf (K j) y) ∈ S})
      (hyperfilter ℕ) (𝓝 (m.real S)) := fun S hS =>
    (ENNReal.tendsto_toReal (measure_ne_top m S)).comp (hm S hS)
  -- invariance
  have hactZ : ∀ g : G, Measurable fun z : Y × Conf G => g • z := fun g =>
    ((hact g).comp measurable_fst).prodMk ((measurable_smul_conf g).comp measurable_snd)
  have hinv : Invariant G m := by
    intro g
    refine ⟨hactZ g, ?_⟩
    have hprob' : IsProbabilityMeasure (m.map fun z : Y × Conf G => g • z) := by
      refine ⟨?_⟩
      rw [Measure.map_apply (hactZ g) MeasurableSet.univ, Set.preimage_univ]
      exact huniv
    refine ext_of_generate_finite (cyl Y G) generateFrom_cyl
      isSetAlgebra_cyl.isSetRing.isSetSemiring.isPiSystem (fun S hS => ?_)
      (by rw [measure_univ, measure_univ])
    rw [Measure.map_apply (hactZ g) (measurableSet_of_mem_cyl hS)]
    refine tendsto_nhds_unique (hm _ (smul_mem_cyl hact g hS)) ?_
    have e : (fun j => ν {y | (y, conf (K j) y) ∈ (fun z : Y × Conf G => g • z) ⁻¹' S})
        = fun j => ν {y | (y, conf (K j) y) ∈ S} := by
      funext j
      have hmeas : MeasurableSet {y | (y, conf (K j) y) ∈ S} :=
        (measurable_id.prodMk (measurable_conf hact (hK j))) (measurableSet_of_mem_cyl hS)
      rw [← (hν g).measure_preimage hmeas.nullMeasurableSet]
      congr 1
      ext y
      change (g • y, g • conf (K j) y) ∈ S ↔ (g • y, conf (K j) (g • y)) ∈ S
      rw [conf_smul]
    rw [e]
    exact hm S hS
  -- the first coordinate
  have hfst : MeasurePreserving Prod.fst m ν := by
    refine ⟨measurable_fst, Measure.ext fun B hB => ?_⟩
    rw [Measure.map_apply measurable_fst hB]
    exact tendsto_nhds_unique (hm _ (fst_mem_cyl hB)) tendsto_const_nhds
  -- the second coordinate has the statistics of `T`
  have hsnd : ∀ (W : Finset (G × G)) (q : (G × G → Prop) → Prop), DependsOn q (W : Set _) →
      m.real {z | q z.2} = μ.real {x | q (pattern T x)} := by
    intro W q hq
    refine tendsto_nhds_unique (hreal _ (snd_mem_cyl hq)) ?_
    refine Tendsto.mono_left ?_ Nat.hyperfilter_le_atTop
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n₀, hn₀⟩ := exists_subset_upTo W
    filter_upwards [eventually_ge_atTop n₀] with j hj
    rw [Real.dist_eq]
    exact hKT j q (hq.mono (Finset.coe_subset.2 (hn₀ j hj)))
  let T₀ : Y × Conf G → G → Prop := fun z g => z.2 (1, g)
  have hT₀ : ∀ z, pattern (G := G) T₀ z = z.2 := by
    intro z
    funext p
    change z.2 (1 * p.1, p.2) = z.2 p
    rw [one_mul]
  have hT₀m : ∀ g, Meas fun z => T₀ z g := fun g => (meas_conf_apply (1, g)).comp measurable_snd
  have hword : ∀ (w : List (G × Bool)) (z : Y × Conf G), Allowed T₀ w z ↔ InPattern z.2 w := by
    intro w z
    rw [allowed_iff_inPattern, hT₀]
  have hdep : ∀ w : List (G × Bool), DependsOn (fun ω : G × G → Prop => InPattern ω w)
      ((edgesOf {w} : Finset (G × G)) : Set (G × G)) := by
    intro w ω ω' h
    exact propext (inPattern_congr (V := {w}) (fun p hp => Finset.mem_coe.2 hp) h
      (Finset.mem_singleton_self w))
  have hacyc : ∀ᵐ z ∂m, ∀ w, Allowed T₀ w z → wordVal w = 1 → FreeGroup.mk w = 1 := by
    refine ae_all_iff.2 fun w => ?_
    by_cases h : wordVal w = 1 ∧ FreeGroup.mk w ≠ 1
    · have h1 : {x | InPattern (pattern T x) w} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun x hx => h.2 ?_
        refine hT.forest x _ ⟨w, (allowed_iff_inPattern T w x).2 hx, rfl⟩ ?_
        rw [prod_mk_eq, h.1]
      have h2 : m.real {z : Y × Conf G | InPattern z.2 w} = 0 := by
        rw [hsnd _ _ (hdep w), h1, measureReal_empty]
      have h3 : m {z : Y × Conf G | InPattern z.2 w} = 0 := (measureReal_eq_zero_iff).1 h2
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with z hz hw'
      exact absurd ((hword w z).1 hw') hz
    · refine Eventually.of_forall fun z _ h1 => ?_
      by_contra h2
      exact h ⟨h1, h2⟩
  have hconn : ∀ᵐ z ∂m, ∀ g, Gen T₀ z g := by
    refine ae_all_iff.2 fun g => ?_
    have h1 : m.real {z | ¬ Gen T₀ z g} = 0 := by
      by_contra h
      have hpos : 0 < m.real {z | ¬ Gen T₀ z g} := lt_of_le_of_ne measureReal_nonneg (Ne.symm h)
      obtain ⟨V, hV⟩ := exists_words hμ hT {g} hpos
      have h2 := hV g (Finset.mem_singleton_self g)
      have h3 : {x | ¬ Reached T (V : Set _) x g}
          = {x | ¬ ∃ w, w ∈ V ∧ InPattern (pattern T x) w ∧ wordVal w = g} := by
        ext x
        simp only [Set.mem_ofPred_eq, Reached, allowed_iff_inPattern, Finset.mem_coe]
      have h4 := hsnd (edgesOf V) (fun ω => ¬ ∃ w, w ∈ V ∧ InPattern ω w ∧ wordVal w = g)
        (dependsOn_not (dependsOn_exists_word (fun p hp => Finset.mem_coe.2 hp)
          fun w => wordVal w = g))
      rw [h3, ← h4] at h2
      refine absurd (measureReal_mono ?_ (measure_ne_top m _)) (not_le.2 h2)
      intro z hz
      rintro ⟨w, _, hw', hg⟩
      exact hz (gen_iff.2 ⟨w, (hword w z).2 hw', hg⟩)
    have h2 : m {z | ¬ Gen T₀ z g} = 0 := (measureReal_eq_zero_iff).1 h1
    exact ae_iff.2 h2
  obtain ⟨T', hT', -⟩ := exists_wordTreeing hinv hT₀m hacyc hconn
  refine ⟨m, hprob, hinv, hfst, ⟨T', hT'⟩, ?_⟩
  -- imitation
  intro D L hD hL W ε hε
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ W.card * η ≤ ε / 2 := by
    refine ⟨ε / 2 / (W.card + 1), by positivity, ?_⟩
    have h1 : (W.card : ℝ) + 1 ≠ 0 := by positivity
    have h2 : ε / 2 / (W.card + 1) * ((W.card : ℝ) + 1) = ε / 2 := div_mul_cancel₀ _ h1
    have h3 : 0 < ε / 2 / ((W.card : ℝ) + 1) := by positivity
    linarith
  -- approximation by cylinder sets
  have happ : ∀ g, ∃ S ∈ cyl Y G, m.real {z | ¬ (z ∈ S ↔ D z g)} ≤ η := by
    intro g
    obtain ⟨S, hS, h1⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := m)
      isSetAlgebra_cyl.isSetRing
      ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.2 isSetAlgebra_cyl.univ_mem,
        by simp⟩
      generateFrom_cyl (hD g).measurableSet (ENNReal.ofReal_pos.2 hη)
    refine ⟨S, hS, ?_⟩
    have h2 : {z | ¬ (z ∈ S ↔ D z g)} = symmDiff S {z | D z g} := by
      ext z
      rw [Set.mem_symmDiff, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      tauto
    rw [h2]
    exact (ENNReal.toReal_lt_of_lt_ofReal h1).le
  choose S hS hSD using happ
  let D₀ : Y × Conf G → G → Prop := fun z g => z ∈ S g
  have hD₀ : ∀ g, Meas fun z => D₀ z g := fun g =>
    meas_iff_measurableSet.2 (measurableSet_of_mem_cyl (hS g))
  have hL' : ∀ g, Meas fun z : Y × Conf G => L z.1 g := fun g => (hL g).comp measurable_fst
  have hclose : StatClose W (W.card * η) m (pair D₀ fun z => L z.1) m (pair D fun z => L z.1) := by
    refine statClose_of_close hinv (meas_pair hD₀ hL') (meas_pair hD hL') ?_
    rintro ⟨u, g | g⟩ _
    · exact hSD g
    · have h1 : {z : Y × Conf G | ¬ (pair D₀ (fun z => L z.1) z (Sum.inr g) ↔
          pair D (fun z => L z.1) z (Sum.inr g))} = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun z hz => hz Iff.rfl
      change m.real {z : Y × Conf G | ¬ (pair D₀ (fun z => L z.1) z (Sum.inr g) ↔
          pair D (fun z => L z.1) z (Sum.inr g))} ≤ η
      rw [h1, measureReal_empty]
      exact hη.le
  -- the imitation
  let E : ℕ → Y → G → Prop := fun j y g => (y, conf (K j) y) ∈ S g
  have hE : ∀ j g, Meas fun y => E j y g := fun j g => meas_iff_measurableSet.2
    ((measurable_id.prodMk (measurable_conf hact (hK j))) (measurableSet_of_mem_cyl (hS g)))
  have hpat : ∀ j y, pattern (G := G) (pair (E j) L) y
      = pattern (pair D₀ fun z => L z.1) (y, conf (K j) y) := by
    intro j y
    funext p
    obtain ⟨u, g | g⟩ := p
    · change ((u • y, conf (K j) (u • y)) ∈ S g) = ((u • y, u • conf (K j) y) ∈ S g)
      rw [conf_smul]
    · rfl
  have hatom : ∀ A : Finset (G × (G ⊕ G)),
      {z : Y × Conf G | IsAtom W A (pattern (pair D₀ fun z => L z.1) z)} ∈ cyl Y G := by
    intro A
    refine setAlgebra_event isSetAlgebra_cyl
      (P := fun z : Y × Conf G => pattern (pair D₀ fun z => L z.1) z) ?_ (dependsOn_isAtom W A)
    rintro ⟨u, g | g⟩ _
    · exact smul_mem_cyl hact u (hS g)
    · exact fst_mem_cyl ((hL g).comp (hact u)).measurableSet
  obtain ⟨θ, hθ, hθε⟩ : ∃ θ : ℝ, 0 < θ ∧ W.powerset.card * θ = ε / 2 := by
    have h1 : (W.powerset.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (Finset.empty_mem_powerset W))
    have h2 : (0 : ℝ) < W.powerset.card := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h1)
    exact ⟨ε / 2 / W.powerset.card, by positivity, by rw [mul_comm]; exact div_mul_cancel₀ _ h1⟩
  have hev : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), ∀ A ∈ W.powerset,
      |ν.real {y | IsAtom W A (pattern (pair (E j) L) y)}
        - m.real {z | IsAtom W A (pattern (pair D₀ fun z => L z.1) z)}| ≤ θ := by
    refine (eventually_all_finset _).2 fun A _ => ?_
    have h1 := (tendsto_iff_dist_tendsto_zero.1 (hreal _ (hatom A))).eventually_lt_const hθ
    refine h1.mono fun j hj => ?_
    rw [Real.dist_eq] at hj
    have h2 : {y | IsAtom W A (pattern (pair (E j) L) y)}
        = {y | (y, conf (K j) y) ∈
          {z : Y × Conf G | IsAtom W A (pattern (pair D₀ fun z => L z.1) z)}} := by
      ext y
      rw [Set.mem_ofPred_eq, hpat]
      rfl
    rw [h2]
    exact hj.le
  obtain ⟨j, hj⟩ := hev.exists
  refine ⟨E j, hE j, ?_⟩
  have h1 := statClose_of_atoms hact hactZ (meas_pair (hE j) hL) (meas_pair hD₀ hL') hj
  refine (h1.trans hclose).mono (Finset.Subset.refl W) ?_
  rw [hθε]
  linarith

end BurtonKechris329
