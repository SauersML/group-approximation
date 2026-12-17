/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BurtonKechris329.Extension

/-!
# From a treeing of an extension that can be imitated to a treeing

Let `(Z, m)` be an extension of `(Y, ν)` with a word treeing that can be imitated in `Y`
(`Imitates`). A sequence of graphs `K n` on `Y` and of word treeings `T n` on `Z` is built by turns:
`K (n + 1)` imitates `T n` jointly with `K n`, and `T (n + 1)` is a word treeing near `K (n + 1)`,
which exists by `stability`. The errors are summable, so by the Borel-Cantelli lemma the graphs
`K n` converge almost everywhere. The limit is acyclic since the `T n` are, and it is connected since
finitely many words that connect a point with its first neighbours are fixed at every step.

`exists_wordTreeing_of_weakIn` puts this together with `exists_extension`: word treeings pass from an
action of an infinite group to every action that weakly contains it.
-/

@[expose] public section

set_option autoImplicit false

namespace BurtonKechris329

open MeasureTheory Filter
open scoped Topology ENNReal

/-! ### Small general facts -/

theorem exists_seq_of_step {α : Type*} {P : ℕ → α → Prop} {R : ℕ → α → α → Prop}
    (h0 : ∃ a, P 0 a) (h : ∀ k a, P k a → ∃ b, P (k + 1) b ∧ R k a b) :
    ∃ s : ℕ → α, ∀ k, P k (s k) ∧ R k (s k) (s (k + 1)) := by
  obtain ⟨a, ha⟩ := h0
  have hne : Nonempty α := ⟨a⟩
  choose! f hf hR using h
  let s : ℕ → α := fun n => Nat.rec a (fun k b => f k b) n
  have hs : ∀ k, P k (s k) := by
    intro k
    induction k with
    | zero => exact ha
    | succ k ih => exact hf k (s k) ih
  exact ⟨s, fun k => ⟨hs k, hR k (s k) (hs k)⟩⟩

theorem const_from {p : ℕ → Prop} {n₀ : ℕ} (h : ∀ n, n₀ ≤ n → (p (n + 1) ↔ p n)) :
    ∀ n, n₀ ≤ n → (p n ↔ p n₀) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact Iff.rfl
  | succ n hn ih => exact (h n hn).trans ih

theorem exists_mul_le (n : ℕ) {b : ℝ} (hb : 0 < b) : ∃ η : ℝ, 0 < η ∧ n * η ≤ b := by
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : 0 < b / ((n : ℝ) + 1) := by positivity
  have h3 : b / ((n : ℝ) + 1) * ((n : ℝ) + 1) = b := div_mul_cancel₀ _ h1
  exact ⟨b / ((n : ℝ) + 1), h2, by linarith⟩

/-- The Borel-Cantelli lemma for geometric bounds. -/
theorem ae_eventually_notMem_of_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {s : ℕ → Set α} (h : ∀ n, μ.real (s n) ≤ 2 * (1 / 2) ^ n) :
    ∀ᵐ x ∂μ, ∃ n₀, ∀ n, n₀ ≤ n → x ∉ s n := by
  have h1 : ∑' n, μ (s n) ≠ ∞ := by
    have h2 : Summable fun n : ℕ => (2 : ℝ) * (1 / 2) ^ n := summable_geometric_two.mul_left 2
    refine ne_top_of_le_ne_top h2.tsum_ofReal_ne_top (tsum_le_tsum fun n => ?_)
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (by positivity)).2 (h n)
  filter_upwards [ae_eventually_notMem h1] with x hx
  exact eventually_atTop.1 hx

/-! ### Places that are not reached -/

section Missed

variable {G : Type*} [Group G] {X : Type*} [MulAction G X]

theorem reached_iff {K : X → G → Prop} {V : Finset (List (G × Bool))} {x : X} {h : G} :
    Reached K (V : Set (List (G × Bool))) x h ↔
      ∃ w, w ∈ V ∧ InPattern (pattern K x) w ∧ wordVal w = h := by
  simp only [Reached, allowed_iff_inPattern, Finset.mem_coe]

/-- In the pattern `ω`, some place in `F` is not the value of a word in `V`. -/
def Missed (F : Finset G) (V : Finset (List (G × Bool))) (ω : G × G → Prop) : Prop :=
  ∃ g, g ∈ F ∧ ¬ ∃ w, w ∈ V ∧ InPattern ω w ∧ wordVal w = g

theorem dependsOn_missed (F : Finset G) (V : Finset (List (G × Bool))) :
    DependsOn (Missed F V) (edgesOf V : Set (G × G)) := by
  intro ω ω' h
  refine propext (exists_congr fun g => and_congr_right fun _ => ?_)
  exact iff_of_eq (dependsOn_not (dependsOn_exists_word (V := V)
    (W := (edgesOf V : Set (G × G))) (fun p hp => Finset.mem_coe.2 hp) fun w => wordVal w = g) h)

theorem missed_pattern {F : Finset G} {V : Finset (List (G × Bool))} {K : X → G → Prop} {x : X} :
    Missed F V (pattern K x) ↔ ∃ g, g ∈ F ∧ ¬ Reached K (V : Set (List (G × Bool))) x g :=
  exists_congr fun _ => and_congr_right fun _ => not_congr reached_iff.symm

end Missed

/-! ### The steps -/

/-- A step of the construction: a graph on `Y`, a word treeing of `Z`, and the places at which the
two agree up to a small probability. -/
structure Stage (G Y Z : Type*) where
  /-- the graph on `Y` -/
  K : Y → G → Prop
  /-- the word treeing of `Z` -/
  T : Z → G → Prop
  /-- the places at which they are compared -/
  Q : Finset (G × G)

variable {G : Type*} [Group G] [Countable G] {Y Z : Type*} [MulAction G Y] [MulAction G Z]
  [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Y} {m : Measure Z} {π : Z → Y}

/-- What holds at step `k`. -/
structure Stage.Good (s : Stage G Y Z) (π : Z → Y) (m : Measure Z) (k : ℕ) : Prop where
  meas : ∀ g, Meas fun y => s.K y g
  tree : IsWordTreeing m s.T
  close : m.real {z | ∃ p ∈ s.Q, ¬ (s.T (p.1 • z) p.2 ↔ s.K (π (p.1 • z)) p.2)} ≤ (1 / 2) ^ k
  mem : ∀ g : G, place g < k → ((1 : G), g) ∈ s.Q

/-- What holds between step `k` and the following step. -/
structure Stage.Next (s s' : Stage G Y Z) (ν : Measure Y) (k : ℕ) : Prop where
  subset : s.Q ⊆ s'.Q
  differ : ν.real {y | ∃ p ∈ s.Q, ¬ (s'.K (p.1 • y) p.2 ↔ s.K (p.1 • y) p.2)} ≤ 2 * (1 / 2) ^ k
  reach : ∃ V : Finset (List (G × Bool)), edgesOf V ⊆ s'.Q ∧
    ν.real {y | ∃ g, g ∈ upTo G k ∧ ¬ Reached s'.K (V : Set (List (G × Bool))) y g} ≤
      2 * (1 / 2) ^ k

variable [Infinite G] [IsProbabilityMeasure m] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem Stage.Good.next (hm : Invariant G m) (hν : Invariant G ν) (hπ : MeasurePreserving π m ν)
    (hπ' : ∀ (g : G) (z : Z), π (g • z) = g • π z) (him : Imitates (G := G) π m ν)
    {s : Stage G Y Z} {k : ℕ} (hs : s.Good π m k) :
    ∃ s' : Stage G Y Z, s'.Good π m (k + 1) ∧ s.Next s' ν k := by
  classical
  have hb : ∀ n : ℕ, (0 : ℝ) < (1 / 2) ^ n := fun n => by positivity
  -- the words that connect points with their first neighbours, and the new places
  obtain ⟨η, hη, hηk⟩ := exists_mul_le (upTo G k).card (hb k)
  obtain ⟨V, hV⟩ := exists_words hm hs.tree (upTo G k) hη
  let Q' : Finset (G × G) := s.Q ∪ edgesOf V ∪ (upTo G (k + 1)).image fun g => ((1 : G), g)
  obtain ⟨c, hc, hck⟩ := exists_mul_le Q'.card (hb (k + 1))
  obtain ⟨W, ε, hε, hst⟩ := stability hm hs.tree (Q'.image Prod.snd) hc
  -- the imitation
  let W₀ : Finset (G × G) := W ∪ edgesOf V ∪ s.Q
  let U : Finset (G × (G ⊕ G)) := W₀.image (fun p => (p.1, Sum.inl p.2)) ∪
    s.Q.image fun p => (p.1, Sum.inr p.2)
  have hU : ∀ p ∈ W₀, (p.1, (Sum.inl p.2 : G ⊕ G)) ∈ U := fun p hp =>
    Finset.mem_union_left _
      (Finset.mem_image_of_mem (fun p : G × G => (p.1, (Sum.inl p.2 : G ⊕ G))) hp)
  have hU' : ∀ p ∈ s.Q, (p.1, (Sum.inr p.2 : G ⊕ G)) ∈ U := fun p hp =>
    Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun p : G × G => (p.1, (Sum.inr p.2 : G ⊕ G))) hp)
  obtain ⟨K', hK', hKT⟩ := him s.T s.K hs.tree.meas hs.meas U (min ε ((1 / 2) ^ k))
    (lt_min hε (hb k))
  have h1 : StatClose W₀ (min ε ((1 / 2) ^ k)) ν K' m s.T := hKT.fst hU
  have h2 : StatClose W ε m (fun z => K' (π z)) m s.T :=
    StatClose.comp hπ hπ' hν.measurable hK'
      (h1.mono (fun p hp => Finset.mem_union_left _ (Finset.mem_union_left _ hp)) (min_le_left _ _))
  have hK'π : ∀ g, Meas fun z => K' (π z) g := fun g => (hK' g).comp hπ.measurable
  obtain ⟨T', hT', hTK⟩ := hst (fun z => K' (π z)) hK'π h2
  -- the new graph and the new treeing are close
  have h3 : m.real {z | ∃ p ∈ Q', ¬ (T' (p.1 • z) p.2 ↔ K' (π (p.1 • z)) p.2)} ≤
      (1 / 2) ^ (k + 1) := by
    have h4 : {z | ∃ p ∈ Q', ¬ (T' (p.1 • z) p.2 ↔ K' (π (p.1 • z)) p.2)} ⊆
        ⋃ p ∈ Q', {z | ¬ (T' (p.1 • z) p.2 ↔ K' (π (p.1 • z)) p.2)} := by
      rintro z ⟨p, hp, hz⟩
      exact Set.mem_iUnion₂.2 ⟨p, hp, hz⟩
    refine (measureReal_mono h4 (measure_ne_top m _)).trans ((real_biUnion_le Q' _ fun p hp => ?_).trans hck)
    refine (hm.real_smul (q := fun z => ¬ (T' z p.2 ↔ K' (π z) p.2))
      ((hT'.meas p.2).map₂ (hK'π p.2) fun a b => ¬ (a ↔ b)) p.1).le.trans ?_
    exact (hTK p.2 (Finset.mem_image_of_mem _ hp)).le
  -- the new graph and the old graph are close
  have h5 : ν.real {y | ∃ p ∈ s.Q, ¬ (K' (p.1 • y) p.2 ↔ s.K (p.1 • y) p.2)} ≤
      2 * (1 / 2) ^ k := by
    have h6 : ν.real {y | ∃ p ∈ s.Q, ¬ (K' (p.1 • y) p.2 ↔ s.K (p.1 • y) p.2)} ≤
        m.real {z | ∃ p ∈ s.Q, ¬ (s.T (p.1 • z) p.2 ↔ s.K (π (p.1 • z)) p.2)}
          + min ε ((1 / 2) ^ k) :=
      StatClose.differ hKT (fun p hp => hU p (Finset.mem_union_right _ hp)) hU'
    have h7 := hs.close
    have h8 := min_le_right ε ((1 / 2 : ℝ) ^ k)
    linarith
  -- the new graph connects points with their first neighbours
  have h9 : ν.real {y | ∃ g, g ∈ upTo G k ∧ ¬ Reached K' (V : Set (List (G × Bool))) y g} ≤
      2 * (1 / 2) ^ k := by
    have h10 : |ν.real {y | Missed (upTo G k) V (pattern K' y)}
        - m.real {z | Missed (upTo G k) V (pattern s.T z)}| ≤ min ε ((1 / 2) ^ k) :=
      h1 _ ((dependsOn_missed (upTo G k) V).mono (Finset.coe_subset.2 fun p hp =>
        Finset.mem_union_left _ (Finset.mem_union_right _ hp)))
    have h11 : m.real {z | Missed (upTo G k) V (pattern s.T z)} ≤ (1 / 2) ^ k := by
      have h12 : {z | Missed (upTo G k) V (pattern s.T z)} ⊆
          ⋃ g ∈ upTo G k, {z | ¬ Reached s.T (V : Set (List (G × Bool))) z g} := by
        intro z hz
        obtain ⟨g, hg, hz'⟩ := missed_pattern.1 hz
        exact Set.mem_iUnion₂.2 ⟨g, hg, hz'⟩
      exact (measureReal_mono h12 (measure_ne_top m _)).trans
        ((real_biUnion_le _ _ fun g hg => (hV g hg).le).trans hηk)
    have h13 : {y | ∃ g, g ∈ upTo G k ∧ ¬ Reached K' (V : Set (List (G × Bool))) y g}
        = {y | Missed (upTo G k) V (pattern K' y)} := Set.ext fun y => missed_pattern.symm
    rw [h13]
    have h14 := (abs_le.1 h10).2
    have h15 := min_le_right ε ((1 / 2 : ℝ) ^ k)
    linarith
  refine ⟨⟨K', T', Q'⟩, ⟨hK', hT', h3, fun g hg => ?_⟩, ⟨fun p hp => ?_, h5, V, fun p hp => ?_, h9⟩⟩
  · exact Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun g : G => ((1 : G), g)) (mem_upTo.2 hg))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ hp)

/-! ### The limit -/

theorem exists_wordTreeing_of_imitates (hm : Invariant G m) (hν : Invariant G ν)
    (hπ : MeasurePreserving π m ν) (hπ' : ∀ (g : G) (z : Z), π (g • z) = g • π z)
    (him : Imitates (G := G) π m ν) (hT : ∃ T : Z → G → Prop, IsWordTreeing m T) :
    ∃ K : Y → G → Prop, IsWordTreeing ν K := by
  obtain ⟨T₀, hT₀⟩ := hT
  have h0 : ∃ s : Stage G Y Z, s.Good π m 0 := by
    refine ⟨⟨fun _ _ => False, T₀, ∅⟩, fun _ => meas_const _, hT₀, ?_, fun g hg => ?_⟩
    · rw [pow_zero]
      exact measureReal_le_one
    · exact absurd hg (Nat.not_lt_zero _)
  obtain ⟨s, hs⟩ := exists_seq_of_step (P := fun k (s : Stage G Y Z) => s.Good π m k)
    (R := fun k (s s' : Stage G Y Z) => s.Next s' ν k) h0 fun k s h => h.next hm hν hπ hπ' him
  have hgood : ∀ k, (s k).Good π m k := fun k => (hs k).1
  have hnext : ∀ k, (s k).Next (s (k + 1)) ν k := fun k => (hs k).2
  have hmono : ∀ i j, i ≤ j → (s i).Q ⊆ (s j).Q := fun i j hij =>
    monotone_nat_of_le_succ (f := fun k => (s k).Q) (fun k => (hnext k).subset) hij
  choose V hVQ hVr using fun k => (hnext k).reach
  -- the exceptional sets are met only finitely often
  have hdiff := ae_eventually_notMem_of_real fun n => (hnext n).differ
  have hreach := ae_eventually_notMem_of_real hVr
  have hclose := ae_eventually_notMem_of_real (μ := m) fun n =>
    (hgood n).close.trans (le_mul_of_one_le_left (by positivity) one_le_two)
  -- the limit graph
  let K : Y → G → Prop := fun y g => ∃ a, ∀ b, a ≤ b → (s b).K y g
  have hK : ∀ g, Meas fun y => K y g := fun g =>
    Meas.exists fun a => Meas.forall fun b => (meas_const _).imp ((hgood b).meas g)
  -- it is connected
  have hconn : ∀ᵐ y ∂ν, ∀ g, Gen K y g := by
    filter_upwards [hdiff, hreach] with y hy hy' g
    obtain ⟨n₀, hn₀⟩ := hy
    obtain ⟨n₁, hn₁⟩ := hy'
    obtain ⟨n, h1, h2, h3⟩ : ∃ n, n₀ ≤ n ∧ n₁ ≤ n ∧ place g < n :=
      ⟨n₀ + n₁ + place g + 1, by omega, by omega, by omega⟩
    have h4 : Reached (s (n + 1)).K (V n : Set (List (G × Bool))) y g :=
      by_contra fun h => hn₁ n h2 ⟨g, mem_upTo.2 h3, h⟩
    obtain ⟨w, hw, hw', hg⟩ := h4
    refine gen_iff.2 ⟨w, ?_, hg⟩
    rw [allowed_iff] at hw' ⊢
    intro p hp
    have hpQ : p ∈ (s (n + 1)).Q := hVQ n (mem_edgesOf (Finset.mem_coe.1 hw) hp)
    refine ⟨n + 1, fun b hb => ?_⟩
    refine (const_from (p := fun j => (s j).K (p.1 • y) p.2) (n₀ := n + 1) (fun j hj => ?_) b hb).2
      (hw' p hp)
    exact by_contra fun h => hn₀ j (by omega) ⟨p, hmono _ _ hj hpQ, h⟩
  -- it is acyclic, since the treeings upstairs are
  have hZ : ∀ᵐ z ∂m, ∀ w, Allowed K w (π z) → wordVal w = 1 → FreeGroup.mk w = 1 := by
    filter_upwards [hm.ae_smul hclose] with z hz w hw h1
    rw [allowed_iff] at hw
    have h2 : ∀ p ∈ {p | p ∈ edgeList w}, ∀ᶠ n in atTop, (s n).T (p.1 • z) p.2 := by
      intro p hp
      obtain ⟨a, ha⟩ := hw p hp
      obtain ⟨n₀, hn₀⟩ := hz p.1
      filter_upwards [eventually_ge_atTop (a + n₀ + place p.2 + 1)] with n hn
      have h3 : ((1 : G), p.2) ∈ (s n).Q := (hgood n).mem p.2 (by omega)
      have h4 : (s n).T ((1 : G) • p.1 • z) p.2 ↔ (s n).K (π ((1 : G) • p.1 • z)) p.2 :=
        by_contra fun h => hn₀ n (by omega) ⟨_, h3, h⟩
      rw [one_smul, hπ'] at h4
      exact h4.2 (ha n (by omega))
    obtain ⟨n, hn⟩ := ((eventually_all_finite (edgeList w).finite_toSet).2 h2).exists
    refine (hgood n).tree.forest z (FreeGroup.mk w) ⟨w, (allowed_iff _ w z).2 hn, rfl⟩ ?_
    rw [prod_mk_eq]
    exact h1
  have hacyc : ∀ᵐ y ∂ν, ∀ w, Allowed K w y → wordVal w = 1 → FreeGroup.mk w = 1 := by
    have h1 : MeasurableSet {y | ∀ w, Allowed K w y → wordVal w = 1 → FreeGroup.mk w = 1} :=
      (Meas.forall fun w => (meas_allowed hν.measurable hK w).imp (meas_const _)).measurableSet
    rw [← hπ.map_eq]
    exact (ae_map_iff hπ.measurable.aemeasurable h1).2 hZ
  obtain ⟨K', hK', -⟩ := exists_wordTreeing hν hK hacyc hconn
  exact ⟨K', hK'⟩

/-- **Word treeings pass from an action of an infinite group to every action that weakly contains
it.** -/
theorem exists_wordTreeing_of_weakIn {X : Type*} [MulAction G X] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (hμ : Invariant G μ) (hν : Invariant G ν)
    (hw : WeakIn G μ ν) {T : X → G → Prop} (hT : IsWordTreeing μ T) :
    ∃ K : Y → G → Prop, IsWordTreeing ν K := by
  obtain ⟨m, hprob, hinv, hfst, hT', him⟩ := exists_extension hμ hν hw hT
  exact exists_wordTreeing_of_imitates (π := Prod.fst) hinv hν hfst (fun _ _ => rfl) him hT'

end BurtonKechris329
