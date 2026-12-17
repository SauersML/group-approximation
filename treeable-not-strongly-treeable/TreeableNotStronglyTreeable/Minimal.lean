/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import TreeableNotStronglyTreeable.Graphs
public import TreeableNotStronglyTreeable.Truncate

/-!
# Treeings have minimal cost

`IsForest.wordCost_le`: let `T` be a forest and let `E` be a graph that generates the same relation, for
a free action that preserves a finite measure. Then the cost of `T` is at most the cost of `E`. So two
treeings of the same relation have the same cost. This is a theorem of D. Gaboriau, *Coût des relations
d'équivalence et des groupes*, Invent. Math. 139 (2000), Théorème IV.1.

The proof here: the edges of a forest that lie in two disjoint parts form an amalgam over the trivial
relation (`isAmalgam_forest`). So `deploy_graph` splits off one group element after another. For the
edges `z → g • z` with one fixed `g` the inequality is a count of classes: a graph whose classes have the
sizes `n` costs at least the integral of `1 - 1 / n` (`le_wordCost_add_kappa`, G. Levitt), and in a
finite class at least one point has no edge `z → g • z` (`piece_le`).
-/

@[expose] public section

set_option autoImplicit false

namespace TreeableNotStronglyTreeable

open MeasureTheory
open scoped ENNReal

variable {G : Type*} [Group G] {Z : Type*} [MulAction G Z]

/-! ### Two disjoint parts of a forest -/

omit [Group G] in
theorem isReduced_append {b : G × Bool} {v : List (G × Bool)} (hv : FreeGroup.IsReduced (b :: v))
    (u : List (G × Bool)) : FreeGroup.IsReduced u →
      (∀ u' a, u = u' ++ [a] → a.1 = b.1 → a.2 = b.2) → FreeGroup.IsReduced (u ++ b :: v) := by
  induction u with
  | nil => exact fun _ _ => hv
  | cons a u ih =>
    intro hu h
    cases u with
    | nil => exact FreeGroup.isReduced_cons_cons.2 ⟨h [] a rfl, hv⟩
    | cons a' u =>
      obtain ⟨h1, h2⟩ := FreeGroup.isReduced_cons_cons.1 hu
      refine FreeGroup.isReduced_cons_cons.2 ⟨h1, ih h2 fun u' c e => h (a :: u') c ?_⟩
      rw [e]
      rfl

theorem not_stepOK_both {D : Bool → Z → G → Prop} (hdis : ∀ z g, D true z g → ¬ D false z g)
    {i : Bool} {a : G × Bool} {z : Z} (h1 : StepOK (D i) a z) : ¬ StepOK (D (!i)) a z := by
  intro h2
  obtain ⟨g, s⟩ := a
  cases i <;> cases s
  · exact hdis _ _ h2 h1
  · exact hdis _ _ h2 h1
  · exact hdis _ _ h1 h2
  · exact hdis _ _ h1 h2

/-- An alternating product of steps in two disjoint graphs has a reduced word, whose last step is in
the graph of the last step of the product. -/
theorem exists_reduced_of_alt {D : Bool → Z → G → Prop} (hdis : ∀ z g, D true z g → ¬ D false z g)
    {i : Bool} {z : Z} {g : G} (h : Alt (fun i => Gen (D i)) (fun _ g => g = 1) i z g) :
    ∃ b v, Allowed (both D) (b :: v) z ∧ FreeGroup.IsReduced (b :: v) ∧ wordVal (b :: v) = g ∧
      StepOK (D i) b (wordVal v • z) := by
  have step : ∀ (i : Bool) (z : Z) (g : G), Gen (D i) z g → g ≠ 1 →
      ∃ b v, Allowed (D i) (b :: v) z ∧ FreeGroup.IsReduced (b :: v) ∧ wordVal (b :: v) = g := by
    intro i z g h1 h2
    obtain ⟨w, hw, hwg⟩ := gen_iff.1 h1
    obtain ⟨w', hw', hred, hmk⟩ := exists_reduced hw
    have h3 : wordVal w' = g := by rw [← prod_mk_eq, hmk, prod_mk_eq, hwg]
    cases w' with
    | nil =>
      rw [wordVal_nil] at h3
      exact absurd h3.symm h2
    | cons b v => exact ⟨b, v, hw', hred, h3⟩
  have hboth : ∀ (i : Bool) (z : Z) (g : G), D i z g → both D z g := fun i _ _ h => ⟨i, h⟩
  induction h with
  | @single i z g h1 h2 =>
    obtain ⟨b, v, hw, hred, hg⟩ := step i z g h1 h2
    exact ⟨b, v, hw.mono (hboth i), hred, hg, hw.2⟩
  | @cons i z g h _ h2 h3 ih =>
    obtain ⟨b, v, hw, hred, hh, hb⟩ := ih
    obtain ⟨a, u, hw', hred', hg⟩ := step i (h • z) g h2 h3
    refine ⟨a, u ++ b :: v, (allowed_append (both D) (a :: u) (b :: v) z).2
      ⟨hw, by rw [hh]; exact hw'.mono (hboth i)⟩, ?_, ?_, ?_⟩
    · refine isReduced_append hred (a :: u) hred' fun u' c e h4 => by_contra fun h5 => ?_
      rw [e, allowed_append, allowed_singleton] at hw'
      have h6 := stepOK_inv hb
      have h7 : (b.1, !b.2) = c := by
        refine Prod.ext h4.symm ?_
        change (!b.2) = c.2
        revert h5
        generalize c.2 = s
        generalize b.2 = t
        revert s t
        decide
      rw [h7, ← mul_smul, ← wordVal_cons, hh] at h6
      exact not_stepOK_both hdis hw'.1 h6
    · change wordVal ((a :: u) ++ b :: v) = g * h
      rw [wordVal_append, hg, hh]
    · rw [wordVal_append, hh, mul_smul]
      exact hw'.2

/-- **Two disjoint parts of a forest** form an amalgam over the trivial relation. -/
theorem isAmalgam_forest {D : Bool → Z → G → Prop} (hdis : ∀ z g, D true z g → ¬ D false z g)
    (hD : IsForest (both D)) : IsAmalgam (fun i => Gen (D i)) (fun _ g => g = 1) := by
  have halt : ∀ i z g, Alt (fun i => Gen (D i)) (fun _ g => g = 1) i z g → g ≠ 1 := by
    intro i z g h h1
    obtain ⟨b, v, hw, hred, hg, -⟩ := exists_reduced_of_alt hdis h
    have h2 : FreeGroup.mk (b :: v) = 1 :=
      hD z _ ⟨b :: v, hw, rfl⟩ (by rw [prod_mk_eq, hg, h1])
    exact List.cons_ne_nil b v (eq_nil_of_isReduced hred h2)
  refine ⟨fun i => isSubrel_gen (D i), isSubrel_one, fun i z g h => ?_, fun z g h1 h2 => ?_, halt⟩
  · rw [h]
    exact (isSubrel_gen (D i)).one z
  · by_contra h3
    have h4 := (isSubrel_gen (D false)).inv h2
    have h5 : Alt (fun i => Gen (D i)) (fun _ g => g = 1) (!false) z g := Alt.single h1 h3
    have h6 := halt false z _ (Alt.cons h5 h4 (inv_ne_one.2 h3))
    exact h6 (inv_mul_cancel g)

/-! ### Counting classes -/

variable [Countable G] [MeasurableSpace Z] {μ : Measure Z}

omit [MulAction G Z] [Countable G] in
theorem kappa_one : kappa μ (fun (_ : Z) (g : G) => g = 1) = μ Set.univ := by
  rw [kappa, lintegral_congr fun z => by rw [size_one, inv_one], lintegral_one]

/-- A graph costs at least as much as the number of points minus the number of classes. -/
theorem le_wordCost_add_kappa [IsFiniteMeasure μ] (hF : IsFreeSpace G μ) {E : Z → G → Prop}
    (hE : ∀ g, Meas fun z => E z g) : μ Set.univ ≤ wordCost μ E + kappa μ (Gen E) := by
  obtain ⟨r, hr, hr', hr0⟩ := hF.order
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hS : ∀ g, Meas fun _ : Z => g = (1 : G) := fun g => meas_const _
  obtain ⟨F, -, -, -, h⟩ := compression hF.inv hr hr' (fun z => (hr0 z).1) hF.free
    (S := fun _ g => g = 1) (T := Gen (join (fun _ g => g = 1) E)) (E := E) isSubrel_one hS
    (isSubrel_gen _) (meas_gen hF.inv.measurable fun g => (hS g).or (hE g)) hE
    (fun z g h => Gen.edge (Or.inl h)) (fun _ _ h => h) (ENNReal.coe_pos.2 hε)
  rw [kappa_one] at h
  refine (le_add_self.trans h).trans (add_le_add (add_le_add le_rfl (kappa_anti ?_)) le_rfl)
  exact fun z g h => h.mono fun _ _ h => Or.inr h

omit [Group G] [Countable G] in
/-- The powers of a generator are different. -/
theorem of_pow_injective (g : G) : Function.Injective fun n : ℕ => (FreeGroup.of g) ^ n := by
  intro a b h
  have h1 := congrArg (FreeGroup.lift fun _ : G => Multiplicative.ofAdd (1 : ℤ)) h
  simp only [map_pow, FreeGroup.lift_apply_of, ← ofAdd_nsmul] at h1
  have h2 := Multiplicative.ofAdd.injective h1
  simpa using h2

/-- The edges `z → g • z` with one fixed `g` cost at most as much as every graph that generates
them, if they form a forest. -/
theorem piece_le [IsFiniteMeasure μ] (hF : IsFreeSpace G μ) {p : Z → Prop} (hp : Meas p) {g : G}
    (hT : IsForest fun z k => p z ∧ k = g) {E : Z → G → Prop} (hE : ∀ g, Meas fun z => E z g)
    (h : ∀ z, p z → Gen E z g) : μ {z | p z} ≤ wordCost μ E := by
  let S : Z → G → Prop := Gen fun z k => p z ∧ k = g
  have hS : IsSubrel S := isSubrel_gen _
  have hSm : ∀ k, Meas fun z => S z k :=
    meas_gen hF.inv.measurable fun k => hp.and (meas_const _)
  have h1 : kappa μ S ≤ μ {z | ¬ p z} := by
    refine lintegral_le_of_complete hF.inv hS hSm hp.not (fun _ => le_rfl) fun z hz => ?_
    by_contra! h2
    -- otherwise the class is infinite
    have h3 : ∀ n : ℕ, Path (fun z k => p z ∧ k = g) z (FreeGroup.of g ^ n) := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero]
        exact Path.one _ z
      | succ n ih =>
        rw [pow_succ']
        exact ih.mul (Path.edge ⟨h2 _ ⟨_, ih, rfl⟩, rfl⟩)
    have h4 : Function.Injective fun n : ℕ => FreeGroup.prod (FreeGroup.of g ^ n) := fun a b hab =>
      of_pow_injective g (hT.unique (h3 a) (h3 b) hab)
    have h5 : ({k | S z k} : Set G).Infinite := by
      refine (Set.infinite_range_of_injective h4).mono ?_
      rintro _ ⟨n, rfl⟩
      exact ⟨_, h3 n, rfl⟩
    refine hz ?_
    rw [size, Set.encard_eq_top_iff.2 h5, ENat.toENNReal_top, ENNReal.inv_top]
  have h2 : kappa μ (Gen E) ≤ kappa μ S := by
    refine kappa_anti fun z k hk => Gen.le (isSubrel_gen E) ?_ hk
    rintro z k ⟨h3, rfl⟩
    exact h z h3
  have hk : μ {z | ¬ p z} ≠ ∞ := measure_ne_top μ _
  refine (ENNReal.add_le_add_iff_right hk).1 ?_
  calc μ {z | p z} + μ {z | ¬ p z} = μ Set.univ := measure_add_measure_compl hp.measurableSet
    _ ≤ wordCost μ E + kappa μ (Gen E) := le_wordCost_add_kappa hF hE
    _ ≤ wordCost μ E + μ {z | ¬ p z} := add_le_add le_rfl (h2.trans h1)

/-! ### The theorem -/

theorem sum_le_wordCost [IsFiniteMeasure μ] (hF : IsFreeSpace G μ) {T : Z → G → Prop}
    (hTm : ∀ g, Meas fun z => T z g) (hT : IsForest T) (Θ : Finset G) :
    ∀ {E : Z → G → Prop}, (∀ g, Meas fun z => E z g) →
      (∀ z g, E z g → Gen (fun z g => g ∈ Θ ∧ T z g) z g) →
      (∀ z g, g ∈ Θ → T z g → Gen E z g) → ∑ g ∈ Θ, μ {z | T z g} ≤ wordCost μ E := by
  classical
  induction Θ using Finset.induction_on with
  | empty =>
    intro E _ _ _
    rw [Finset.sum_empty]
    exact zero_le
  | @insert a Θ ha ih =>
    intro E hE hE1 hE2
    let D : Bool → Z → G → Prop := fun i z g => (if i = true then g = a else g ∈ Θ) ∧ T z g
    have hDt : ∀ z g, D true z g ↔ g = a ∧ T z g := fun _ _ => Iff.rfl
    have hDf : ∀ z g, D false z g ↔ g ∈ Θ ∧ T z g := by
      intro z g
      change (if false = true then g = a else g ∈ Θ) ∧ T z g ↔ _
      rw [ite_eq_right Bool.false_ne_true]
    have hdis : ∀ z g, D true z g → ¬ D false z g := by
      intro z g h1 h2
      rw [hDt] at h1
      rw [hDf] at h2
      exact ha (h1.1 ▸ h2.1)
    have hP := isAmalgam_forest hdis (hT.mono fun z g h => h.elim fun i hi => hi.2)
    -- the letters
    let ι := {g // g ∈ insert a Θ}
    let l : ι → Bool × G := fun n => (decide (n.1 = a), n.1)
    have hlet : ∀ z g, Gen (fun z g => g ∈ insert a Θ ∧ T z g) z g →
        Gen (fun z g => ∃ n : ι, T z n.1 ∧ (l n).2 = g) z g := fun z g h =>
      h.mono fun z g h => ⟨⟨g, h.1⟩, h.2, rfl⟩
    have hAP : ∀ (n : ι) z, T z n.1 → Gen (D (l n).1) z (l n).2 := by
      intro n z hz
      refine Gen.edge ?_
      change D (decide (n.1 = a)) z n.1
      by_cases h : n.1 = a
      · rw [decide_eq_true h]
        exact (hDt z n.1).2 ⟨h, hz⟩
      · rw [decide_eq_false h]
        exact (hDf z n.1).2 ⟨(Finset.mem_insert.1 n.2).resolve_left h, hz⟩
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨F, hFm, hFP, hFg, hFc⟩ := deploy_graph (ι := ι) (A := fun n z => T z n.1) hF hP
      (fun g => meas_const _) (fun n => hTm n.1) l hAP hE (fun z g h => hlet z g (hE1 z g h))
      (fun n z hz => hE2 z n.1 n.2 hz) (ENNReal.coe_pos.2 hε)
    -- the two graphs generate the two parts
    have hgen : ∀ i z g, D i z g → Gen (F i) z g := by
      intro i z g h
      have h1 : g ∈ insert a Θ := by
        cases i with
        | true => exact Finset.mem_insert.2 (Or.inl h.1)
        | false => exact Finset.mem_insert.2 (Or.inr ((hDf z g).1 h).1)
      have h2 : Gen (fun z g => ∃ i, Gen (F i) z g) z g := by
        refine Gen.le (isSubrel_gen _) ?_ (hFg ⟨g, h1⟩ z h.2)
        rintro z g (h3 | ⟨j, h3⟩)
        · rw [h3]
          exact (isSubrel_gen _).one z
        · exact Gen.edge ⟨j, Gen.edge h3⟩
      exact hP.mem_factor (U := fun i => Gen (F i)) (U₀ := fun _ g => g = 1)
        (fun i z g h => Gen.le (isSubrel_gen (D i)) (hFP i) h) (fun i => isSubrel_gen (F i))
        isSubrel_one (fun i z g h => by rw [h]; exact (isSubrel_gen (F i)).one z) (fun _ _ h => h)
        (fun _ _ _ _ h => h) h2 (Gen.edge h)
    have h1 : μ {z | T z a} ≤ wordCost μ (F true) := by
      refine piece_le hF (hTm a) (hT.mono ?_) (hFm true) fun z hz => hgen true z a ⟨rfl, hz⟩
      rintro z k ⟨h2, rfl⟩
      exact h2
    have h2 : ∑ g ∈ Θ, μ {z | T z g} ≤ wordCost μ (F false) :=
      ih (hFm false) (fun z g h => (hFP false z g h).mono fun z g h => (hDf z g).1 h)
        fun z g hg hz => hgen false z g ((hDf z g).2 ⟨hg, hz⟩)
    have h3 : kappa μ (fun z g => g = 1 ∧ Gen E z g) ≤ μ Set.univ :=
      kappa_le (isSubrel_inter isSubrel_one (isSubrel_gen E))
    have h4 : wordCost μ (F true) + wordCost μ (F false) + μ Set.univ
        ≤ wordCost μ E + ε + μ Set.univ :=
      hFc.trans (by
        rw [add_right_comm]
        exact add_le_add le_rfl h3)
    rw [Finset.sum_insert ha]
    exact (add_le_add h1 h2).trans ((ENNReal.add_le_add_iff_right (measure_ne_top μ _)).1 h4)

/-- **Treeings have minimal cost.** -/
theorem IsForest.wordCost_le [IsFiniteMeasure μ] (hF : IsFreeSpace G μ) {T E : Z → G → Prop}
    (hT : IsForest T) (hTm : ∀ g, Meas fun z => T z g) (hE : ∀ g, Meas fun z => E z g)
    (hET : ∀ z g, E z g → Gen T z g) (hTE : ∀ z g, T z g → Gen E z g) :
    wordCost μ T ≤ wordCost μ E := by
  classical
  rw [wordCost, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun N => ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  -- finitely many pieces that generate the edges with displacement in `N`
  obtain ⟨L, M, hNM, hLm, hLc, hLg, hLs⟩ := exists_pieces (μ := μ) hF.inv.measurable
    (A := fun g z => T z g) hTm (fun g => (true, g)) hE
    (fun z g h => (hET z g h).mono fun z g h => ⟨g, h, rfl⟩) N (fun g _ z hz => hTE z g hz)
    (ENNReal.coe_pos.2 hε)
  let E₁ : Z → G → Prop := tot (fun _ _ _ => False) L
  let E₂ : Z → G → Prop := fun z g => g ∈ M \ N ∧ T z g
  have hE₁ : ∀ g, Meas fun z => E₁ z g := meas_tot (fun _ _ => meas_const _) hLm
  have hE₂ : ∀ g, Meas fun z => E₂ z g := fun g => (meas_const _).and (hTm g)
  have h1 : ∑ g ∈ M, μ {z | T z g} ≤ wordCost μ fun z g => E₁ z g ∨ E₂ z g := by
    refine sum_le_wordCost hF hTm hT M (fun g => (hE₁ g).or (hE₂ g)) ?_ ?_
    · rintro z g (h | h)
      · obtain ⟨_, h⟩ | ⟨p, hp, h2, rfl⟩ := h
        · exact h.elim
        · exact steps_chain (isSubrel_gen _) _ z (hLs (fun _ => Gen fun z g => g ∈ M ∧ T z g)
            (fun _ => isSubrel_gen _) (fun g hg z hz => Gen.edge ⟨hg, hz⟩) p hp z h2)
      · exact Gen.edge ⟨(Finset.mem_sdiff.1 h.1).1, h.2⟩
    · intro z g hg hz
      by_cases h : g ∈ N
      · exact (hLg g h z hz).mono fun _ _ h => Or.inl h
      · exact Gen.edge (Or.inr ⟨Finset.mem_sdiff.2 ⟨hg, h⟩, hz⟩)
  have h2 : wordCost μ E₂ = ∑ g ∈ M \ N, μ {z | T z g} := by
    rw [wordCost, tsum_eq_sum (s := M \ N)]
    · refine Finset.sum_congr rfl fun g hg => congrArg μ (Set.ext fun z => ?_)
      exact ⟨fun h => h.2, fun h => ⟨hg, h⟩⟩
    · intro g hg
      have e : {z | E₂ z g} = ∅ := Set.eq_empty_of_forall_notMem fun z hz => hg hz.1
      rw [e, measure_empty]
  have h3 : ∑ g ∈ M \ N, μ {z | T z g} ≠ ∞ :=
    ENNReal.sum_ne_top.2 fun g _ => measure_ne_top μ _
  refine (ENNReal.add_le_add_iff_left h3).1 ?_
  calc ∑ g ∈ M \ N, μ {z | T z g} + ∑ g ∈ N, μ {z | T z g}
      = ∑ g ∈ M, μ {z | T z g} := Finset.sum_sdiff hNM
    _ ≤ wordCost μ E₁ + wordCost μ E₂ := h1.trans (wordCost_or_le _ _)
    _ ≤ (wordCost μ E + ε) + ∑ g ∈ M \ N, μ {z | T z g} :=
        add_le_add ((wordCost_tot_le L).trans hLc) h2.le
    _ = _ := add_comm _ _

end TreeableNotStronglyTreeable
