/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.MeasureSpace
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Sum

/-!
# Ekeland's variational principle, and limits of maps to a countable set

* `exists_no_better`: let `J` be a cost with values in `[0, ∞]`, and `d` a distance with values in
  `[0, ∞]`. If every sequence along which `J` drops by at least the distance travelled has a limit
  that respects these drops, then there is a point `y` that no other point improves by more than the
  distance to it. This is I. Ekeland, *On the variational principle*, J. Math. Anal. Appl. 47
  (1974), in the form used here.
* `exists_ae_eventually_eq`: a sequence of measurable maps to a countable set in which consecutive
  maps differ on sets with a finite sum of measures is almost everywhere eventually constant, and
  the limit is measurable.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace QuaternionicCayleyMERigidity.Lib.Taut.Integrable

/-- **Ekeland's principle.** -/
theorem exists_no_better {α : Type*} (J : α → ℝ≥0∞) (d : α → α → ℝ≥0∞) (z₀ : α)
    (hself : ∀ z, d z z = 0) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hlim : ∀ z : ℕ → α, z 0 = z₀ → (∀ n, J (z (n + 1)) + d (z n) (z (n + 1)) ≤ J (z n)) →
      ∃ y, ∀ n, J y + d (z n) y ≤ J (z n)) :
    ∃ y, J y + d z₀ y ≤ J z₀ ∧ ∀ w, J y ≤ J w + d y w := by
  -- the best value that can be reached from `z`
  let m : α → ℝ≥0∞ := fun z => ⨅ w, ⨅ _ : J w + d z w ≤ J z, J w
  have hnext : ∀ (n : ℕ) (z : α), ∃ w, J w + d z w ≤ J z ∧ J w ≤ m z + (n : ℝ≥0∞)⁻¹ := by
    intro n z
    by_cases hz : m z = ∞
    · refine ⟨z, ?_, ?_⟩
      · rw [hself, add_zero]
      · rw [hz, top_add]
        exact le_top
    · have h0 : (n : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n)
      have h1 : m z < m z + (n : ℝ≥0∞)⁻¹ := ENNReal.lt_add_right hz h0
      obtain ⟨w, hw⟩ := iInf_lt_iff.1 h1
      obtain ⟨hw1, hw2⟩ := iInf_lt_iff.1 hw
      exact ⟨w, hw1, hw2.le⟩
  choose next hnext1 hnext2 using hnext
  let z : ℕ → α := fun n => Nat.rec z₀ (fun n x => next n x) n
  have hz1 : ∀ n, J (z (n + 1)) + d (z n) (z (n + 1)) ≤ J (z n) := fun n => hnext1 n (z n)
  have hz2 : ∀ n, J (z (n + 1)) ≤ m (z n) + (n : ℝ≥0∞)⁻¹ := fun n => hnext2 n (z n)
  obtain ⟨y, hy⟩ := hlim z rfl hz1
  refine ⟨y, hy 0, fun w => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hw : ∀ n, J w + d (z n) w ≤ J (z n) := by
    intro n
    calc J w + d (z n) w ≤ J w + (d (z n) y + d y w) := by gcongr; exact htri _ _ _
      _ = (J w + d y w) + d (z n) y := by rw [add_comm (d (z n) y), add_assoc]
      _ ≤ J y + d (z n) y := by gcongr
      _ ≤ J (z n) := hy n
  have h1 : ∀ n : ℕ, J y ≤ J w + (n : ℝ≥0∞)⁻¹ := by
    intro n
    calc J y ≤ J y + d (z (n + 1)) y := le_self_add
      _ ≤ J (z (n + 1)) := hy (n + 1)
      _ ≤ m (z n) + (n : ℝ≥0∞)⁻¹ := hz2 n
      _ ≤ J w + (n : ℝ≥0∞)⁻¹ := by
          gcongr
          exact iInf₂_le w (hw n)
  have h2 : Tendsto (fun n : ℕ => J w + (n : ℝ≥0∞)⁻¹) atTop (𝓝 (J w + 0)) :=
    tendsto_const_nhds.add ENNReal.tendsto_inv_nat_nhds_zero
  rw [add_zero] at h2
  have h3 : J y ≤ J w := ge_of_tendsto' h2 h1
  exact absurd (hlt.trans_le h3) (not_lt.2 le_self_add)

/-- **Limits of maps to a countable set.** -/
theorem exists_ae_eventually_eq {X H : Type*} [MeasurableSpace X] {μ : Measure X} [Countable H]
    (z : ℕ → X → H) (hz : ∀ n h, MeasurableSet {x | z n x = h})
    (hsum : ∑' n, μ {x | z n x ≠ z (n + 1) x} ≠ ∞) (h₀ : H) :
    ∃ y : X → H, (∀ h, MeasurableSet {x | y x = h}) ∧ ∀ᵐ x ∂μ, ∀ᶠ n in atTop, z n x = y x := by
  classical
  -- the set where the limit is `h`
  let A : H → Set X := fun h => {x | ∀ᶠ n in atTop, z n x = h}
  have hA : ∀ h, MeasurableSet (A h) := by
    intro h
    have h1 : A h = ⋃ N : ℕ, ⋂ n : ℕ, ⋂ _ : N ≤ n, {x | z n x = h} := by
      ext x
      simp only [A, mem_setOf_eq, eventually_atTop, mem_iUnion, mem_iInter]
    rw [h1]
    exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => hz n h
  have huniq : ∀ {x h h'}, x ∈ A h → x ∈ A h' → h = h' := by
    intro x h h' h1 h2
    obtain ⟨n, h3, h4⟩ := (h1.and h2).exists
    exact h3.symm.trans h4
  let y : X → H := fun x => if h : ∃ a, x ∈ A a then h.choose else h₀
  have hy : ∀ {x a}, x ∈ A a → y x = a := by
    intro x a hx
    have hex : ∃ a, x ∈ A a := ⟨a, hx⟩
    have h1 : y x = hex.choose := dif_pos hex
    rw [h1]
    exact huniq hex.choose_spec hx
  refine ⟨y, fun h => ?_, ?_⟩
  · have h1 : {x | y x = h} = A h ∪ ({x | h₀ = h} ∩ (⋃ a, A a)ᶜ) := by
      ext x
      simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff, mem_iUnion]
      constructor
      · intro hx
        by_cases hex : ∃ a, x ∈ A a
        · obtain ⟨a, ha⟩ := hex
          left
          rw [← hx, hy ha]
          exact ha
        · right
          have h2 : y x = h₀ := dif_neg hex
          exact ⟨h2.symm.trans hx, hex⟩
      · rintro (hx | ⟨hx, hex⟩)
        · exact hy hx
        · have h2 : y x = h₀ := dif_neg hex
          exact h2.trans hx
    rw [h1]
    exact (hA h).union ((MeasurableSet.const _).inter (MeasurableSet.iUnion hA).compl)
  · filter_upwards [ae_eventually_notMem hsum] with x hx
    obtain ⟨N, hN⟩ := eventually_atTop.1 hx
    have h1 : ∀ n, N ≤ n → z n x = z N x := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n hn ih =>
        have h2 := hN n hn
        simp only [not_not] at h2
        exact h2.symm.trans ih
    have h2 : x ∈ A (z N x) := eventually_atTop.2 ⟨N, h1⟩
    rw [hy h2]
    exact h2

end QuaternionicCayleyMERigidity.Lib.Taut.Integrable
