/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import TreeableNotStronglyTreeable.Alternating
public import TreeableNotStronglyTreeable.Compression
public import TreeableNotStronglyTreeable.Invariant

/-!
# Two graphs over an amalgam

`exists_factor_graphs`: let `P true`, `P false` be an amalgam over `P₀`, and let `E true`, `E false`
be graphs in these relations. Then there are graphs `F true`, `F false` in the same relations that
generate, together with steps in `P₀`, everything that `E true` and `E false` generate, and

`cost (F true) + cost (F false) + μ Z ≤ cost (E true) + cost (E false) + kappa (P₀ ∩ Q) + ε`,

where `Q` is the relation that `E true` and `E false` generate.

The supplied relation is increased step by step, by turns with the two types, and each time the
compression lemma pays for it. This is Section 4.2 and 4.3 of OpenAI, *A group without fixed price*
(2026), for relations instead of groups and with both graphs kept; the method is that of D. Gaboriau,
*Coût des relations d'équivalence et des groupes*, Invent. Math. 139 (2000), Section IV.
-/

@[expose] public section

set_option autoImplicit false

namespace TreeableNotStronglyTreeable

open MeasureTheory Filter
open scoped ENNReal Topology

variable {G : Type*} [Group G] {Z : Type*} [MulAction G Z]

/-! ### Increasing unions -/

theorem isSubrel_iUnion {S : ℕ → Z → G → Prop} (hS : ∀ n, IsSubrel (S n))
    (hmono : ∀ i j, i ≤ j → ∀ z g, S i z g → S j z g) : IsSubrel fun z g => ∃ n, S n z g where
  one z := ⟨0, (hS 0).one z⟩
  mul := by
    rintro z g h ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨max i j, (hS _).mul (hmono _ _ (le_max_left i j) _ _ hi)
      (hmono _ _ (le_max_right i j) _ _ hj)⟩
  inv := by
    rintro z h ⟨i, hi⟩
    exact ⟨i, (hS i).inv hi⟩

theorem isSubrel_inter {S T : Z → G → Prop} (hS : IsSubrel S) (hT : IsSubrel T) :
    IsSubrel fun z g => S z g ∧ T z g where
  one z := ⟨hS.one z, hT.one z⟩
  mul h1 h2 := ⟨hS.mul h1.1 h2.1, hT.mul h1.2 h2.2⟩
  inv h := ⟨hS.inv h.1, hT.inv h.2⟩

/-- The trivial relation. -/
theorem isSubrel_one : IsSubrel fun (_ : Z) (g : G) => g = 1 where
  one _ := rfl
  mul := by
    rintro _ _ _ rfl rfl
    exact one_mul 1
  inv := by
    rintro _ _ rfl
    exact inv_one

omit [Group G] [MulAction G Z] in
theorem size_mono {S T : Z → G → Prop} (h : ∀ z g, S z g → T z g) (z : Z) : size S z ≤ size T z :=
  ENat.toENNReal_le.2 (Set.encard_le_encard fun g hg => h z g hg)

omit [MulAction G Z] in
theorem size_one (z : Z) : size (fun (_ : Z) (g : G) => g = 1) z = 1 := by
  have h : ({g | g = 1} : Set G) = {1} := rfl
  rw [size, h, Set.encard_singleton, ENat.toENNReal_one]

omit [Group G] [MulAction G Z] in
theorem tendsto_size {S : ℕ → Z → G → Prop} (hmono : ∀ i j, i ≤ j → ∀ z g, S i z g → S j z g)
    (z : Z) : Tendsto (fun n => size (S n) z) atTop (𝓝 (size (fun z g => ∃ n, S n z g) z)) := by
  letI : MeasurableSpace G := ⊤
  have h1 : ∀ A : Set G, Measure.count A = ((A.encard : ℕ∞) : ℝ≥0∞) := fun A =>
    Measure.count_apply trivial
  have h2 : Monotone fun n => ({g | S n z g} : Set G) := fun i j hij g hg => hmono i j hij z g hg
  have h3 := tendsto_measure_iUnion_atTop (μ := (Measure.count : Measure G)) h2
  have h4 : (⋃ n, {g | S n z g} : Set G) = {g | ∃ n, S n z g} := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  rw [h4, h1] at h3
  have h5 : (fun n => size (S n) z)
      = (Measure.count : Measure G) ∘ fun n => ({g | S n z g} : Set G) := by
    funext n
    exact (h1 _).symm
  rw [h5]
  exact h3

variable [Countable G] [MeasurableSpace Z] {μ : Measure Z}

omit [Group G] [MulAction G Z] [Countable G] in
theorem kappa_anti {S T : Z → G → Prop} (h : ∀ z g, S z g → T z g) : kappa μ T ≤ kappa μ S :=
  lintegral_mono fun z => ENNReal.inv_le_inv.2 (size_mono h z)

theorem tendsto_kappa [IsFiniteMeasure μ] {S : ℕ → Z → G → Prop} (hS : ∀ n, IsSubrel (S n))
    (hSm : ∀ n g, Meas fun z => S n z g)
    (hmono : ∀ i j, i ≤ j → ∀ z g, S i z g → S j z g) :
    Tendsto (fun n => kappa μ (S n)) atTop (𝓝 (kappa μ fun z g => ∃ n, S n z g)) := by
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    (fun n => (measurable_size (hSm n)).inv)
    (fun n => Eventually.of_forall fun z => ENNReal.inv_le_one.2 (one_le_size (hS n) z)) ?_
    (Eventually.of_forall fun z => tendsto_inv_iff.2 (tendsto_size hmono z))
  rw [lintegral_one]
  exact measure_ne_top μ _

/-! ### The steps -/

/-- A step of the construction: the supplied relation and the two graphs. -/
structure Supply (G Z : Type*) where
  /-- the supplied relation -/
  S : Z → G → Prop
  /-- the two graphs -/
  E : Bool → Z → G → Prop

/-- What holds at every step. Here `c` is the cost at the start and `e` the sum of the errors. -/
structure Supply.Good (s : Supply G Z) (P : Bool → Z → G → Prop) (P₀ : Z → G → Prop) (μ : Measure Z)
    (c e : ℝ≥0∞) : Prop where
  subrel : IsSubrel s.S
  measS : ∀ g, Meas fun z => s.S z g
  measE : ∀ i g, Meas fun z => s.E i z g
  le₀ : ∀ z g, s.S z g → P₀ z g
  le : ∀ i z g, s.E i z g → P i z g
  cost : wordCost μ (s.E true) + wordCost μ (s.E false) + μ Set.univ ≤ c + kappa μ s.S + e

/-- What holds between two steps, if the type `i` was treated. -/
structure Supply.Next (s s' : Supply G Z) (P₀ : Z → G → Prop) (i : Bool) : Prop where
  mono : ∀ z g, s.S z g → s'.S z g
  gen : ∀ j z g, Gen (join s.S (s.E j)) z g → Gen (join s'.S (s'.E j)) z g
  base : ∀ z g, Gen (join s.S (s.E i)) z g → P₀ z g → s'.S z g

omit [Group G] [MulAction G Z] [Countable G] [MeasurableSpace Z] in
theorem join_mono {S S' E E' : Z → G → Prop} (h : ∀ z g, S z g → S' z g)
    (h' : ∀ z g, E z g → E' z g) (z : Z) (g : G) (hg : join S E z g) : join S' E' z g :=
  hg.imp (h z g) (h' z g)

theorem Supply.Good.next [IsFiniteMeasure μ] (hμ : Invariant G μ) {r : Z → ℝ} (hr : Measurable r)
    (hr' : Function.Injective r) (hr0 : ∀ z, 0 ≤ r z) (hfree : ∀ (z : Z) (g : G), g • z = z → g = 1)
    {P : Bool → Z → G → Prop} {P₀ : Z → G → Prop} (hP : IsAmalgam P P₀)
    (hP₀m : ∀ g, Meas fun z => P₀ z g) {s : Supply G Z} {c e : ℝ≥0∞} (hs : s.Good P P₀ μ c e)
    (i : Bool) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ s' : Supply G Z, s'.Good P P₀ μ c (e + ε) ∧ s.Next s' P₀ i := by
  classical
  have hact := hμ.measurable
  have hQ := isSubrel_gen (join s.S (s.E i))
  let S' : Z → G → Prop := fun z g => Gen (join s.S (s.E i)) z g ∧ P₀ z g
  have hS' : IsSubrel S' := isSubrel_inter hQ hP.subrel₀
  have hS'm : ∀ g, Meas fun z => S' z g := fun g =>
    (meas_gen hact (fun g => (hs.measS g).or (hs.measE i g)) g).and (hP₀m g)
  have hSS' : ∀ z g, s.S z g → S' z g := fun z g h => ⟨Gen.edge (Or.inl h), hs.le₀ z g h⟩
  obtain ⟨F, hF, hFQ, hQF, hcost⟩ := compression hμ hr hr' hr0 hfree hs.subrel hs.measS hS' hS'm
    (hs.measE i) hSS' (fun z g h => h.1) hε
  have hQP : ∀ z g, Gen (join s.S (s.E i)) z g → P i z g := fun z g h =>
    Gen.le (hP.subrel i) (fun z g h => h.elim (fun h => hP.le i z g (hs.le₀ z g h)) (hs.le i z g)) h
  have hEi : ∀ j, (Function.update s.E i F) j = if j = i then F else s.E j := by
    intro j
    by_cases h : j = i
    · subst h
      rw [Function.update_self, ite_eq_left rfl]
    · rw [Function.update_of_ne h, ite_eq_right h]
  refine ⟨⟨S', Function.update s.E i F⟩, ⟨hS', hS'm, fun j g => ?_, fun z g h => h.2,
    fun j z g => ?_, ?_⟩, ⟨hSS', fun j z g h => ?_, fun z g h h' => ⟨h, h'⟩⟩⟩
  · change Meas fun z => Function.update s.E i F j z g
    rw [hEi j]
    by_cases h : j = i
    · rw [ite_eq_left h]
      exact hF g
    · rw [ite_eq_right h]
      exact hs.measE j g
  · change Function.update s.E i F j z g → P j z g
    rw [hEi j]
    by_cases h : j = i
    · rw [ite_eq_left h, h]
      exact fun h1 => hQP z g (hFQ z g h1)
    · rw [ite_eq_right h]
      exact hs.le j z g
  · -- the cost
    change wordCost μ (Function.update s.E i F true) + wordCost μ (Function.update s.E i F false)
      + μ Set.univ ≤ c + kappa μ S' + (e + ε)
    have hk : kappa μ s.S ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top μ _) (kappa_le hs.subrel)
    have h1 : wordCost μ (Function.update s.E i F true) + wordCost μ (Function.update s.E i F false)
        = wordCost μ F + wordCost μ (s.E (!i)) := by
      cases i with
      | true =>
        rw [Function.update_self, Function.update_of_ne Bool.false_ne_true]
        rfl
      | false =>
        rw [Function.update_self, Function.update_of_ne Bool.false_ne_true.symm, add_comm]
        rfl
    have h2 : wordCost μ (s.E true) + wordCost μ (s.E false)
        = wordCost μ (s.E i) + wordCost μ (s.E (!i)) := by
      cases i with
      | true => rfl
      | false => exact add_comm _ _
    have h3 := hs.cost
    rw [h2] at h3
    rw [h1]
    refine (ENNReal.add_le_add_iff_right hk).1 ?_
    calc wordCost μ F + wordCost μ (s.E (!i)) + μ Set.univ + kappa μ s.S
        = (wordCost μ F + kappa μ s.S) + (wordCost μ (s.E (!i)) + μ Set.univ) := by ring
      _ ≤ (wordCost μ (s.E i) + kappa μ S' + ε) + (wordCost μ (s.E (!i)) + μ Set.univ) := by
          gcongr
      _ = (wordCost μ (s.E i) + wordCost μ (s.E (!i)) + μ Set.univ) + (kappa μ S' + ε) := by ring
      _ ≤ (c + kappa μ s.S + e) + (kappa μ S' + ε) := by gcongr
      _ = c + kappa μ S' + (e + ε) + kappa μ s.S := by ring
  · change Gen (join S' (Function.update s.E i F j)) z g
    rw [hEi j]
    by_cases h1 : j = i
    · rw [ite_eq_left h1]
      rw [h1] at h
      exact hQF z g h
    · rw [ite_eq_right h1]
      exact h.mono (join_mono hSS' fun _ _ h => h)

/-! ### The result -/

/-- The relation that two graphs generate. -/
def both (E : Bool → Z → G → Prop) (z : Z) (g : G) : Prop := ∃ i, E i z g

theorem exists_factor_graphs [IsFiniteMeasure μ] (hμ : Invariant G μ) {r : Z → ℝ}
    (hr : Measurable r) (hr' : Function.Injective r) (hr0 : ∀ z, 0 ≤ r z)
    (hfree : ∀ (z : Z) (g : G), g • z = z → g = 1) {P : Bool → Z → G → Prop} {P₀ : Z → G → Prop}
    (hP : IsAmalgam P P₀) (hP₀m : ∀ g, Meas fun z => P₀ z g) {E : Bool → Z → G → Prop}
    (hE : ∀ i g, Meas fun z => E i z g) (hEP : ∀ i z g, E i z g → P i z g) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ F : Bool → Z → G → Prop, (∀ i g, Meas fun z => F i z g) ∧ (∀ i z g, F i z g → P i z g) ∧
      (∀ z g, Gen (both E) z g → Gen (join P₀ (both F)) z g) ∧
      wordCost μ (F true) + wordCost μ (F false) + μ Set.univ ≤
        wordCost μ (E true) + wordCost μ (E false)
          + kappa μ (fun z g => P₀ z g ∧ Gen (both E) z g) + ε := by
  classical
  obtain ⟨c, hc⟩ : ∃ c, c = wordCost μ (E true) + wordCost μ (E false) := ⟨_, rfl⟩
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_sum_of_countable' hε2 ℕ
  -- the sequence
  have h0 : ∃ s : Supply G Z, s.Good P P₀ μ c (∑ k ∈ Finset.range 0, δ k) ∧
      ∀ i z g, E i z g → Gen (join s.S (s.E i)) z g := by
    refine ⟨⟨fun _ g => g = 1, E⟩, ⟨isSubrel_one, fun g => meas_const _, hE, ?_, hEP, ?_⟩,
      fun i z g h => Gen.edge (Or.inr h)⟩
    · rintro z g rfl
      exact hP.subrel₀.one z
    · change wordCost μ (E true) + wordCost μ (E false) + μ Set.univ
        ≤ c + kappa μ (fun (_ : Z) (g : G) => g = 1) + ∑ k ∈ Finset.range 0, δ k
      have h1 : kappa μ (fun (_ : Z) (g : G) => g = 1) = μ Set.univ := by
        rw [kappa, lintegral_congr fun z => by rw [size_one, inv_one], lintegral_one]
      rw [h1, ← hc, Finset.sum_range_zero, add_zero]
  obtain ⟨s, hs⟩ := exists_seq_of_step
    (P := fun n (s : Supply G Z) => s.Good P P₀ μ c (∑ k ∈ Finset.range n, δ k) ∧
      ∀ i z g, E i z g → Gen (join s.S (s.E i)) z g)
    (R := fun n (s s' : Supply G Z) => s.Next s' P₀ (n % 2 == 1)) h0 (by
      rintro n s ⟨h1, h2⟩
      obtain ⟨s', h3, h4⟩ := h1.next hμ hr hr' hr0 hfree hP hP₀m (n % 2 == 1) (hδ n)
      rw [← Finset.sum_range_succ] at h3
      exact ⟨s', ⟨h3, fun i z g h => h4.gen i z g (h2 i z g h)⟩, h4⟩)
  have hgood := fun n => (hs n).1.1
  have hstart := fun n => (hs n).1.2
  have hnext := fun n => (hs n).2
  have hSmono : ∀ i j, i ≤ j → ∀ z g, (s i).S z g → (s j).S z g := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ _ h => h
    | succ j _ ih => exact fun z g h => (hnext j).mono z g (ih z g h)
  have hQmono : ∀ k i j, i ≤ j → ∀ z g, Gen (join (s i).S ((s i).E k)) z g →
      Gen (join (s j).S ((s j).E k)) z g := by
    intro k i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ _ h => h
    | succ j _ ih => exact fun z g h => (hnext j).gen k z g (ih z g h)
  -- the limits
  let S : Z → G → Prop := fun z g => ∃ n, (s n).S z g
  let U : Bool → Z → G → Prop := fun k z g => ∃ n, Gen (join (s n).S ((s n).E k)) z g
  have hS : IsSubrel S := isSubrel_iUnion (fun n => (hgood n).subrel) hSmono
  have hU : ∀ k, IsSubrel (U k) := fun k => isSubrel_iUnion (fun n => isSubrel_gen _) (hQmono k)
  have hUP : ∀ k z g, U k z g → P k z g := by
    rintro k z g ⟨n, hn⟩
    exact Gen.le (hP.subrel k) (fun z g h => h.elim
      (fun h => hP.le k z g ((hgood n).le₀ z g h)) ((hgood n).le k z g)) hn
  have hin : ∀ k z g, U k z g → P₀ z g → S z g := by
    rintro k z g ⟨n, hn⟩ h
    obtain ⟨j, hj, hjk⟩ : ∃ j, n ≤ j ∧ (j % 2 == 1) = k := by
      cases k with
      | true => exact ⟨2 * n + 1, by omega, by rw [beq_iff_eq]; omega⟩
      | false => exact ⟨2 * n, by omega, by rw [beq_eq_false_iff_ne]; omega⟩
    refine ⟨j + 1, (hnext j).base z g ?_ h⟩
    rw [hjk]
    exact hQmono k n j hj z g hn
  have hbase : ∀ z g, P₀ z g ∧ Gen (both E) z g → S z g := by
    rintro z g ⟨h1, h2⟩
    refine hP.mem_base hUP hU hS (fun k z g => ?_) (fun z g => ?_) hin (h2.mono ?_) h1
    · rintro ⟨n, hn⟩
      exact ⟨n, Gen.edge (Or.inl hn)⟩
    · rintro ⟨n, hn⟩
      exact (hgood n).le₀ z g hn
    · rintro z g ⟨i, hi⟩
      exact ⟨i, 0, hstart 0 i z g hi⟩
  -- a late step
  have hlim : Tendsto (fun n => kappa μ (s n).S) atTop (𝓝 (kappa μ S)) :=
    tendsto_kappa (fun n => (hgood n).subrel) (fun n => (hgood n).measS) hSmono
  have hkS : kappa μ S ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top μ _) (kappa_le hS)
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const (ENNReal.lt_add_right hkS hε2)).exists
  refine ⟨(s n).E, (hgood n).measE, (hgood n).le, fun z g h => ?_, ?_⟩
  · refine Gen.le (isSubrel_gen _) ?_ h
    rintro z g ⟨i, hi⟩
    refine (hstart n i z g hi).mono ?_
    rintro z g (h1 | h1)
    · exact Or.inl ((hgood n).le₀ z g h1)
    · exact Or.inr ⟨i, h1⟩
  · have h1 : ∑ k ∈ Finset.range n, δ k ≤ ε / 2 := (ENNReal.sum_le_tsum _).trans hδε.le
    calc wordCost μ ((s n).E true) + wordCost μ ((s n).E false) + μ Set.univ
        ≤ c + kappa μ (s n).S + ∑ k ∈ Finset.range n, δ k := (hgood n).cost
      _ ≤ c + (kappa μ S + ε / 2) + ε / 2 := by gcongr
      _ = c + kappa μ S + (ε / 2 + ε / 2) := by ring
      _ = c + kappa μ S + ε := by rw [ENNReal.add_halves]
      _ ≤ c + kappa μ (fun z g => P₀ z g ∧ Gen (both E) z g) + ε := by
          gcongr
          exact kappa_anti hbase
      _ = _ := by rw [hc]

end TreeableNotStronglyTreeable
