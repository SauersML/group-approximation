/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Bridge.Ring
public import FiniteRangeExclusion.Growth.Window.ClosedPaths

/-!
# A uniform closed path looks like fair coins

The mean over the closed paths of a function of finitely many sites tends to its mean under the
fair law (`tendsto_ringAverage`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset Filter
open FiniteRangeExclusion.Growth FiniteRangeExclusion.Growth.Window
open scoped ENNReal NNReal Topology

namespace FiniteRangeExclusion.Bridge

/-- The configuration that is empty exactly on `P`. -/
def emptyOn (P : Finset ℤ) : Config := fun y => decide (y ∉ P)

open Classical in
/-- The empty sites among `W`. -/
noncomputable def emptySites (W : Finset ℤ) (η : Config) : Finset ℤ := W.filter fun y => η y = false

theorem eq_emptyOn_emptySites {W : Finset ℤ} (η : Config) :
    ∀ y ∈ W, η y = emptyOn (emptySites W η) y := by
  intro y hy
  unfold emptyOn emptySites
  cases h : η y <;> simp [hy, h]

theorem emptySites_eq_iff {W P : Finset ℤ} (hP : P ⊆ W) (η : Config) :
    emptySites W η = P ↔ ∀ y ∈ W, η y = decide (y ∉ P) := by
  constructor
  · rintro rfl y hy
    exact eq_emptyOn_emptySites η y hy
  · intro h
    ext y
    unfold emptySites
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hy, e⟩
      rw [h y hy] at e
      simpa using e
    · intro hy
      refine ⟨hP hy, ?_⟩
      rw [h y (hP hy)]
      simpa using hy

theorem siteLaw_zero_singleton (b : Bool) : siteLaw 0 {b} = 2⁻¹ := by
  have e : ENNReal.ofReal (Real.exp (-0) / (2 * Real.cosh 0)) = 2⁻¹ ∧
      ENNReal.ofReal (Real.exp 0 / (2 * Real.cosh 0)) = 2⁻¹ := by
    rw [neg_zero, Real.exp_zero, Real.cosh_zero, mul_one, one_div,
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    exact ⟨rfl, rfl⟩
  unfold siteLaw
  rw [e.1, e.2]
  cases b <;> simp

instance : IsProbabilityMeasure (siteLaw 0) := by
  refine ⟨?_⟩
  have : (univ : Set Bool) = {true} ∪ {false} := by
    ext b; cases b <;> simp
  rw [this, measure_union (by simp) (measurableSet_singleton _), siteLaw_zero_singleton,
    siteLaw_zero_singleton, ENNReal.inv_two_add_inv_two]

theorem measurableSet_emptySites {W P : Finset ℤ} (hP : P ⊆ W) :
    MeasurableSet {η : Config | emptySites W η = P} := by
  have e : {η : Config | emptySites W η = P} =
      Set.pi (W : Set ℤ) fun y => {decide (y ∉ P)} := by
    ext η
    simp [emptySites_eq_iff hP, Set.mem_pi]
  rw [e]
  exact MeasurableSet.pi W.countable_toSet fun _ _ => measurableSet_singleton _

theorem fairLaw_emptySites {W P : Finset ℤ} (hP : P ⊆ W) :
    fairLaw {η : Config | emptySites W η = P} = 2⁻¹ ^ W.card := by
  have e : {η : Config | emptySites W η = P} =
      Set.pi (W : Set ℤ) fun y => {decide (y ∉ P)} := by
    ext η
    simp [emptySites_eq_iff hP, Set.mem_pi]
  rw [e]
  unfold fairLaw
  rw [Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _]
  simp only [siteLaw_zero_singleton, prod_const]

/-- The mean under the fair law of a function of the sites in `W`. -/
theorem integral_fairLaw {W : Finset ℤ} {G : Config → ℝ}
    (hG : ∀ η η' : Config, (∀ y ∈ W, η y = η' y) → G η = G η') :
    ∫ η, G η ∂fairLaw = ∑ P ∈ W.powerset, (1 / 2) ^ W.card * G (emptyOn P) := by
  have e : G = fun η => ∑ P ∈ W.powerset,
      {η : Config | emptySites W η = P}.indicator (fun _ => G (emptyOn P)) η := by
    funext η
    rw [sum_eq_single (emptySites W η)]
    · rw [indicator_of_mem (show η ∈ {η' : Config | emptySites W η' = emptySites W η} from rfl)]
      exact hG _ _ (eq_emptyOn_emptySites η)
    · intro P _ hP
      exact indicator_of_notMem (show η ∉ {η' : Config | emptySites W η' = P} from Ne.symm hP) _
    · intro h
      exact absurd (Finset.mem_powerset.2 (Finset.filter_subset _ _)) h
  haveI : IsProbabilityMeasure fairLaw := by unfold fairLaw; infer_instance
  conv_lhs => rw [e]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun P hP => ?_
    rw [Finset.mem_powerset] at hP
    rw [integral_indicator_const _ (measurableSet_emptySites hP), measureReal_def,
      fairLaw_emptySites hP, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      smul_eq_mul, one_div]
  · intro P hP
    rw [Finset.mem_powerset] at hP
    exact (integrable_const _).indicator (measurableSet_emptySites hP)

/-- The mean over the closed paths with the height `0` at `0`. -/
noncomputable def ringAverage (N : ℕ) [NeZero N] (F : RingHeight N → ℝ) : ℝ :=
  (shapes N)⁻¹ * ∑' h : RingHeight N, if h.1 0 = 0 then F h else 0

theorem ringAverage_config {m : ℕ} [NeZero (2 * m)] {W : Finset ℤ}
    (hW : ∀ y ∈ W, -(m : ℤ) ≤ y ∧ y < m) {G : Config → ℝ}
    (hG : ∀ η η' : Config, (∀ y ∈ W, η y = η' y) → G η = G η') (hm : W.card ≤ m) :
    ringAverage (2 * m) (fun h => G (proj h).1) =
      ∑ P ∈ W.powerset, (((2 * m).choose m : ℕ) : ℝ)⁻¹ *
        (((2 * m - W.card).choose (m - P.card) : ℕ) : ℝ) * G (emptyOn P) := by
  classical
  have inj : Set.InjOn (fun y : ℤ => (y : ZMod (2 * m))) (W : Set ℤ) := by
    intro a ha b hb e
    have h1 := rep_of_mem (hW a ha).1 (hW a ha).2
    have h2 := rep_of_mem (hW b hb).1 (hW b hb).2
    rw [← h1, ← h2]
    exact rep_congr e
  set c : ℤ → ZMod (2 * m) := fun y => (y : ZMod (2 * m)) with hc
  set Q : RingHeight (2 * m) → Finset ℤ := fun h => emptySites W (proj h).1 with hQ
  have key : ∀ P ⊆ W, ∀ h : RingHeight (2 * m), Q h = P ↔ ups h ∩ W.image c = P.image c := by
    intro P hP h
    have down : ∀ y : ℤ, (proj h).1 y = false ↔ c y ∈ ups h := by
      intro y
      simp only [proj, decide_eq_false_iff_not]
      rw [← h.2.not_up, not_not]
      simp only [ups, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    have e : ups h ∩ W.image c = (Q h).image c := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_image, hQ, emptySites, Finset.mem_filter]
      constructor
      · rintro ⟨h1, y, hy, rfl⟩
        exact ⟨y, ⟨hy, (down y).2 h1⟩, rfl⟩
      · rintro ⟨y, ⟨hy, h1⟩, rfl⟩
        exact ⟨(down y).1 h1, y, hy, rfl⟩
    rw [e]
    constructor
    · rintro rfl; rfl
    · intro h'
      have sub : Q h ⊆ W := Finset.filter_subset _ _
      ext y
      constructor
      · intro hy
        have : c y ∈ P.image c := h' ▸ Finset.mem_image_of_mem c hy
        obtain ⟨z, hz, e'⟩ := Finset.mem_image.1 this
        rw [← inj (hP hz) (sub hy) e']
        exact hz
      · intro hy
        have : c y ∈ (Q h).image c := h'.symm ▸ Finset.mem_image_of_mem c hy
        obtain ⟨z, hz, e'⟩ := Finset.mem_image.1 this
        rw [← inj (sub hz) (hP hy) e']
        exact hz
  have fin : {h : RingHeight (2 * m) | h.1 0 = 0}.Finite :=
    (finite_heights (N := 2 * m) 0).subset fun h hh => by
      change |h.1 0| ≤ 0
      rw [show h.1 0 = 0 from hh, abs_zero]
  unfold ringAverage
  dsimp only
  rw [tsum_eq_sum (s := fin.toFinset)
    (f := fun h : RingHeight (2 * m) => if h.1 0 = 0 then G (proj h).1 else 0)
    (fun h hh => if_neg fun a => hh (fin.mem_toFinset.2 a))]
  have e0 : ∀ h ∈ fin.toFinset,
      (if h.1 0 = 0 then G (proj h).1 else 0) = G (proj h).1 :=
    fun h hh => if_pos (show h.1 0 = 0 from fin.mem_toFinset.1 hh)
  rw [sum_congr rfl e0]
  rw [← sum_fiberwise_of_maps_to (g := Q) (t := W.powerset)
    (fun h _ => Finset.mem_powerset.2 (Finset.filter_subset _ _)), mul_sum]
  refine sum_congr rfl fun P hP => ?_
  rw [Finset.mem_powerset] at hP
  have e1 : ∀ h ∈ fin.toFinset.filter (fun h => Q h = P), G (proj h).1 = G (emptyOn P) := by
    intro h hh
    refine hG _ _ fun y hy => ?_
    have := eq_emptyOn_emptySites (W := W) (proj h).1 y hy
    rwa [show emptySites W (proj h).1 = P from (Finset.mem_filter.1 hh).2] at this
  rw [sum_congr rfl e1, sum_const, nsmul_eq_mul, shapes_eq (N := 2 * m) rfl, ← mul_assoc]
  congr 2
  have hPM : (P.image c).card ≤ m := by
    rw [Finset.card_image_of_injOn (inj.mono (by exact_mod_cast hP))]
    exact (Finset.card_le_card hP).trans hm
  have h := card_paths (N := 2 * m) (u := 0) ⟨0, rfl⟩ rfl (Finset.image_subset_image hP) hPM
  rw [Finset.card_image_of_injOn inj,
    Finset.card_image_of_injOn (inj.mono (by exact_mod_cast hP))] at h
  rw [← h]
  congr 1
  refine (Nat.subtype_card _ fun h => ?_).symm
  rw [Finset.mem_filter, fin.mem_toFinset, mem_setOf_eq, key P hP]

/-- **A uniform closed path looks like fair coins.** -/
theorem tendsto_ringAverage {W : Finset ℤ} {G : Config → ℝ}
    (hG : ∀ η η' : Config, (∀ y ∈ W, η y = η' y) → G η = G η') :
    Tendsto (fun M : ℕ =>
      haveI : NeZero (2 * (M + 1)) := ⟨by omega⟩
      ringAverage (2 * (M + 1)) (fun h => G (proj h).1)) atTop (𝓝 (∫ η, G η ∂fairLaw)) := by
  rw [integral_fairLaw hG]
  have lim : ∀ P ∈ W.powerset, Tendsto (fun M : ℕ => (((2 * M).choose M : ℕ) : ℝ)⁻¹ *
      (((2 * M - W.card).choose (M - P.card) : ℕ) : ℝ) * G (emptyOn P)) atTop
      (𝓝 ((1 / 2) ^ W.card * G (emptyOn P))) := by
    intro P hP
    exact (tendsto_ratio (Finset.card_le_card (Finset.mem_powerset.1 hP))).mul_const _
  have h := (tendsto_finsetSum _ lim).comp (tendsto_add_atTop_nat 1)
  refine h.congr' ?_
  have far : ∀ᶠ M : ℕ in atTop, (∀ y ∈ W, -((M + 1 : ℕ) : ℤ) ≤ y ∧ y < (M + 1 : ℕ)) ∧
      W.card ≤ M + 1 := by
    refine Eventually.and ?_ ?_
    · rw [eventually_all_finset]
      intro y _
      filter_upwards [eventually_ge_atTop y.natAbs] with M hM
      omega
    · filter_upwards [eventually_ge_atTop W.card] with M hM
      omega
  filter_upwards [far] with M hM
  haveI : NeZero (2 * (M + 1)) := ⟨by omega⟩
  exact (ringAverage_config hM.1 hG hM.2).symm

end FiniteRangeExclusion.Bridge
