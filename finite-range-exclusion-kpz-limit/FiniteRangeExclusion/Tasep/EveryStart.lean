/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Front
public import FiniteRangeExclusion.Bridge.Finite
public import FiniteRangeExclusion.Bridge.State
public import FiniteRangeExclusion.Bridge.Line
public import FiniteRangeExclusion.Donsker.Start

/-!
# TASEP from every converging start, at one time

`everyStartN_one`: for nearest neighbour TASEP started from configurations whose rescaled heights
converge uniformly on compact sets, with linear growth, the heights at one time converge in law to
the KPZ fixed point of `Challenge`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset FiniteRangeExclusion.Growth
open scoped ENNReal NNReal Topology Nat BoundedContinuousFunction

namespace FiniteRangeExclusion.Tasep

open Donsker

/-! ## Fredholm's series of `Challenge` -/

theorem fredholm_reindex {m : ℕ} (σ : Fin m ≃ Fin m) (K : Fin m → ℝ → Fin m → ℝ → ℝ)
    (a : Fin m → ℝ) :
    fredholm m (fun i u j u' => K (σ i) u (σ j) u') (fun i => a (σ i)) = fredholm m K a := by
  unfold fredholm
  refine tsum_congr fun n => ?_
  congr 1
  exact Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin n => σ) _ _ fun i => rfl

theorem fredholm_swap {m : ℕ} (K : Fin m → ℝ → Fin m → ℝ → ℝ) (a : Fin m → ℝ) :
    fredholm m (fun i u j u' => K j u' i u) a = fredholm m K a := by
  unfold fredholm
  refine tsum_congr fun n => ?_
  congr 1
  refine sum_congr rfl fun i _ => ?_
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [← Matrix.det_transpose]
  rfl

theorem heatKernel_comm (x u u' : ℝ) : heatKernel x u u' = heatKernel x u' u := by
  unfold heatKernel
  rw [show (u - u') ^ 2 = (u' - u) ^ 2 by ring]

/-- Reflecting the data transposes the extended kernel. -/
theorem extKernel_mirror {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (g : ℝ → ℝ) (t x u x' u' : ℝ) :
    extKernel P W (fun z => g (-z)) t (-x) u (-x') u' = extKernel P W g t x' u' x u := by
  unfold extKernel
  have e : (fun y : ℝ => g (- -y)) = g := funext fun y => by rw [neg_neg]
  congr 1
  · refine if_congr neg_lt_neg_iff ?_ rfl
    rw [heatKernel_comm, show -x' - -x = x - x' by ring]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  rw [e, neg_neg, neg_neg]
  ring

/-! ## Convergence of distribution functions -/

set_option maxHeartbeats 1600000 in
theorem tendsto_of_cdf {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {d : ℕ}
    (μ : α → ProbabilityMeasure (Fin d → ℝ)) (ν : ProbabilityMeasure (Fin d → ℝ))
    (h : ∀ s : Fin d → ℝ, Tendsto (fun i => (μ i : Measure (Fin d → ℝ)).real
      {x | ∀ p, x p ≤ s p}) l (𝓝 ((ν : Measure (Fin d → ℝ)).real {x | ∀ p, x p ≤ s p}))) :
    Tendsto μ l (𝓝 ν) := by
  classical
  set S : Set (Set (Fin d → ℝ)) :=
    {s | ∃ a b : Fin d → ℝ, s = univ.pi fun p => Ioc (a p) (b p)} with hS
  have pi : IsPiSystem S := by
    rintro s ⟨a, b, rfl⟩ t ⟨a', b', rfl⟩ _
    refine ⟨fun p => max (a p) (a' p), fun p => min (b p) (b' p), ?_⟩
    rw [← Set.pi_inter_distrib]
    exact Set.pi_congr rfl fun p _ => Ioc_inter_Ioc
  have meas : ∀ s ∈ S, MeasurableSet s := by
    rintro s ⟨a, b, rfl⟩
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have nb : ∀ u : Set (Fin d → ℝ), IsOpen u → ∀ x ∈ u, ∃ s ∈ S, s ∈ 𝓝 x ∧ s ⊆ u := by
    intro u hu x hx
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hu x hx
    refine ⟨univ.pi fun p => Ioc (x p - r / 2) (x p + r / 2), ⟨_, _, rfl⟩, ?_, ?_⟩
    · exact set_pi_mem_nhds finite_univ fun p _ => Ioc_mem_nhds (by linarith) (by linarith)
    refine fun y hy => hb ?_
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro p
    have := hy p (mem_univ p)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [this.1, this.2]
  have box : ∀ (κ : Measure (Fin d → ℝ)) [IsProbabilityMeasure κ] (a b : Fin d → ℝ),
      (∀ p, a p ≤ b p) →
      κ.real (univ.pi fun p => Ioc (a p) (b p))
        = ∑ t ∈ (univ : Finset (Fin d)).powerset, (-1 : ℝ) ^ t.card
            * κ.real {x | ∀ p, x p ≤ if p ∈ t then a p else b p} := by
    intro κ _ a b hab
    have hm : ∀ c : Fin d → ℝ, MeasurableSet {x : Fin d → ℝ | ∀ p, x p ≤ c p} := by
      intro c
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun p => measurableSet_le (measurable_pi_apply p)
        measurable_const
    have ind : ∀ x : Fin d → ℝ, (univ.pi fun p => Ioc (a p) (b p)).indicator (1 : _ → ℝ) x
        = ∑ t ∈ (univ : Finset (Fin d)).powerset, (-1 : ℝ) ^ t.card
            * {x : Fin d → ℝ | ∀ p, x p ≤ if p ∈ t then a p else b p}.indicator 1 x := by
      intro x
      have e1 : (univ.pi fun p => Ioc (a p) (b p)).indicator (1 : _ → ℝ) x
          = ∏ p, ((if x p ≤ b p then (1 : ℝ) else 0) + -(if x p ≤ a p then 1 else 0)) := by
        have f : ∀ p, ((if x p ≤ b p then (1 : ℝ) else 0) + -(if x p ≤ a p then 1 else 0))
            = if x p ∈ Ioc (a p) (b p) then 1 else 0 := by
          intro p
          have := hab p
          simp only [mem_Ioc]
          split_ifs <;> first | norm_num | (exfalso; grind)
        simp only [f, Finset.prod_boole, Finset.mem_univ, true_implies, indicator_apply,
          Set.mem_univ_pi, Pi.one_apply]
      rw [e1, Finset.prod_add]
      have e2 : ∀ t ∈ (univ : Finset (Fin d)).powerset,
          (∏ p ∈ t, (if x p ≤ b p then (1 : ℝ) else 0))
              * ∏ p ∈ univ \ t, -(if x p ≤ a p then (1 : ℝ) else 0)
            = (∏ p ∈ t, (if x p ≤ b p then (1 : ℝ) else 0))
              * ∏ p ∈ univ \ t, -(if x p ≤ a p then (1 : ℝ) else 0) := fun _ _ => rfl
      refine sum_bij' (fun t _ => univ \ t) (fun t _ => univ \ t)
        (fun t _ => mem_powerset.2 sdiff_subset) (fun t _ => mem_powerset.2 sdiff_subset)
        (fun t _ => sdiff_sdiff_eq_self (subset_univ t))
        (fun t _ => sdiff_sdiff_eq_self (subset_univ t)) (fun t _ => ?_)
      rw [prod_neg, indicator_apply]
      simp only [Pi.one_apply, mem_ofPred_eq, Finset.prod_boole]
      have key : (∀ p, x p ≤ if p ∈ univ \ t then a p else b p)
          ↔ (∀ p ∈ t, x p ≤ b p) ∧ ∀ p ∈ univ \ t, x p ≤ a p := by
        constructor
        · intro H
          refine ⟨fun p hp => ?_, fun p hp => ?_⟩
          · have := H p
            rwa [if_neg (fun c => (mem_sdiff.1 c).2 hp)] at this
          · have := H p
            rwa [if_pos hp] at this
        · intro H p
          split_ifs with hp
          · exact H.2 p hp
          refine H.1 p ?_
          by_contra c
          exact hp (mem_sdiff.2 ⟨mem_univ p, c⟩)
      by_cases h1 : ∀ p ∈ t, x p ≤ b p
      · by_cases h2 : ∀ p ∈ univ \ t, x p ≤ a p
        · rw [if_pos h1, if_pos h2, if_pos (key.2 ⟨h1, h2⟩)]
          ring
        · rw [if_neg h2, if_neg (fun c => h2 (key.1 c).2)]
          ring
      · rw [if_neg h1, if_neg (fun c => h1 (key.1 c).1)]
        ring
    have hb : MeasurableSet (univ.pi fun p => Ioc (a p) (b p)) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ioc
    rw [← integral_indicator_one hb]
    simp only [ind]
    rw [integral_finsetSum]
    · refine sum_congr rfl fun t _ => ?_
      rw [integral_const_mul, integral_indicator_one (hm _)]
    · exact fun t _ => ((integrable_const (1 : ℝ)).indicator (hm _)).const_mul _
  refine pi.tendsto_probabilityMeasure_of_tendsto_of_mem meas nb fun s hs => ?_
  obtain ⟨a, b, rfl⟩ := hs
  set b' : Fin d → ℝ := fun p => max (a p) (b p) with hb'
  have e : (univ.pi fun p => Ioc (a p) (b p)) = univ.pi fun p => Ioc (a p) (b' p) := by
    refine Set.pi_congr rfl fun p _ => ?_
    simp only [hb']
    rcases le_total (a p) (b p) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, Ioc_eq_empty (not_lt.2 h), Ioc_self]
  rw [e, ← NNReal.tendsto_coe]
  change Tendsto (fun i => (μ i : Measure (Fin d → ℝ)).real (univ.pi fun p => Ioc (a p) (b' p)))
    l (𝓝 ((ν : Measure (Fin d → ℝ)).real (univ.pi fun p => Ioc (a p) (b' p))))
  have hab : ∀ p, a p ≤ b' p := fun p => le_max_left _ _
  rw [box _ a b' hab]
  simp only [box _ a b' hab]
  exact tendsto_finsetSum _ fun t _ => (h _).const_mul _

/-! ## Finitely many particles of a configuration -/

/-- The occupied sites in `[-M, M]`. -/
def occupied (η : Config) (M : ℕ) : Finset ℤ := (Finset.Icc (-(M : ℤ)) M).filter fun z => η z

/-- The configuration without the particles outside `[-M, M]`. -/
def windowed (η : Config) (M : ℕ) : Config := fun z => decide (z ∈ occupied η M)

theorem windowed_eq {η : Config} {M : ℕ} {z : ℤ} (hz : z.natAbs ≤ M) : windowed η M z = η z := by
  have : z ∈ Finset.Icc (-(M : ℤ)) M := Finset.mem_Icc.2 (by omega)
  unfold windowed occupied
  simp only [mem_filter, this, true_and, Bool.decide_eq_true]

/-- The positions of the particles, the rightmost first. -/
def positions (η : Config) (M : ℕ) : Fin (occupied η M).card → ℤ :=
  fun j => (occupied η M).orderEmbOfFin rfl (Fin.rev j)

theorem strictAnti_positions (η : Config) (M : ℕ) : StrictAnti (positions η M) := fun _ _ h =>
  ((occupied η M).orderEmbOfFin rfl).strictMono (Fin.rev_lt_rev.2 h)

theorem positions_mem (η : Config) (M : ℕ) (j : Fin (occupied η M).card) :
    positions η M j ∈ occupied η M := orderEmbOfFin_mem _ _ _

theorem exists_positions {η : Config} {M : ℕ} {z : ℤ} (hz : z ∈ occupied η M) :
    ∃ j, positions η M j = z := by
  have : z ∈ Set.range ((occupied η M).orderEmbOfFin rfl) := by
    rw [range_orderEmbOfFin]
    exact hz
  obtain ⟨i, hi⟩ := this
  exact ⟨Fin.rev i, by unfold positions; rw [Fin.rev_rev, hi]⟩

/-- The number of particles at or to the right of a particle is its label plus one. -/
theorem card_filter_ge {n : ℕ} {y : Fin n → ℤ} (hy : StrictAnti y) (j : Fin n) :
    (univ.filter fun i => y j ≤ y i).card = (j : ℕ) + 1 := by
  have e : (univ.filter fun i => y j ≤ y i) = Finset.Iic j := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Finset.mem_Iic]
    exact hy.le_iff_ge
  rw [e, Fin.card_Iic]

theorem lt_card_filter_iff {n : ℕ} {y : Fin n → ℤ} (hy : StrictAnti y) (z : ℤ) (j : Fin n) :
    (j : ℕ) < (univ.filter fun i => z ≤ y i).card ↔ z ≤ y j := by
  constructor
  · intro h
    by_contra c
    have sub : (univ.filter fun i => z ≤ y i) ⊆ Finset.Iio j := by
      intro i hi
      rw [Finset.mem_Iio]
      have := (mem_filter.1 hi).2
      exact hy.lt_iff_gt.1 (by omega)
    have := card_le_card sub
    rw [Fin.card_Iio] at this
    omega
  · intro h
    have sub : (univ.filter fun i => y j ≤ y i) ⊆ univ.filter fun i => z ≤ y i := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact h.trans hi
    have := card_le_card sub
    rw [card_filter_ge hy] at this
    omega

/-- The height counts the particles, if they are the finitely many points of `U` from `lo` on. -/
theorem heightOf_count {η : Config} {a z lo : ℤ} {U : Finset ℤ} (hz : lo ≤ z) (h0 : lo ≤ 0)
    (hU : ∀ w, lo ≤ w → (η w = true ↔ w ∈ U)) :
    heightOf η a z = a + z + 2 * ((U.filter (z ≤ ·)).card : ℤ)
      - 2 * ((U.filter (0 ≤ ·)).card : ℤ) := by
  have step : ∀ p q : ℤ, lo ≤ p → p ≤ q →
      ∑ w ∈ Finset.Ico p q, stepOf (η w)
        = (q - p) - 2 * (((U.filter (p ≤ ·)).card : ℤ) - (U.filter (q ≤ ·)).card) := by
    intro p q hp hpq
    have e1 : ∀ w, stepOf (η w) = 1 - 2 * (if η w = true then 1 else 0) := by
      intro w
      unfold stepOf
      cases η w <;> norm_num
    simp only [e1]
    rw [sum_sub_distrib, ← mul_sum, Finset.sum_boole, sum_const, Int.card_Ico, nsmul_eq_mul,
      mul_one, Int.toNat_of_nonneg (by omega)]
    have e2 : (Finset.Ico p q).filter (fun w => η w = true)
        = (U.filter (p ≤ ·)) \ (U.filter (q ≤ ·)) := by
      ext w
      simp only [mem_filter, Finset.mem_Ico, mem_sdiff, not_and, not_le]
      constructor
      · rintro ⟨⟨a1, a2⟩, a3⟩
        exact ⟨⟨(hU w (by omega)).1 a3, a1⟩, fun _ => a2⟩
      · rintro ⟨⟨a1, a2⟩, a3⟩
        exact ⟨⟨a2, a3 a1⟩, (hU w (by omega)).2 a1⟩
    have sub : U.filter (q ≤ ·) ⊆ U.filter (p ≤ ·) := by
      intro w hw
      rw [mem_filter] at hw ⊢
      exact ⟨hw.1, hpq.trans hw.2⟩
    rw [e2, card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)]
  unfold heightOf
  split_ifs with h
  · rw [step 0 z h0 h]
    ring
  · rw [step z 0 hz (by omega)]
    ring

theorem card_positions_filter (η : Config) (M : ℕ) (z : ℤ) :
    ((occupied η M).filter (z ≤ ·)).card
      = (univ.filter fun i => z ≤ positions η M i).card := by
  refine (card_bij (fun i _ => positions η M i) (fun i hi => ?_) (fun a _ b _ h => ?_)
    (fun w hw => ?_)).symm
  · exact mem_filter.2 ⟨positions_mem η M i, (mem_filter.1 hi).2⟩
  · exact (strictAnti_positions η M).injective h
  · obtain ⟨h1, h2⟩ := mem_filter.1 hw
    obtain ⟨j, hj⟩ := exists_positions h1
    exact ⟨j, mem_filter.2 ⟨mem_univ _, hj.symm ▸ h2⟩, hj⟩

set_option maxHeartbeats 1600000 in
/-- A free clock does not carry the last particle far. -/
theorem semi_far_le {m : ℕ} {y : Fin (m + 1) → ℤ} (hy : StrictAnti y) (K : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    (tasepRings (m + 1)).semi t (lastPassed (y (Fin.last m) + K)) y
      ≤ Real.exp t / 2 ^ K := by
  set c : ℤ := y (Fin.last m) + K with hc
  rw [semi_tasep_eq_cut hy]
  have h1 : (cutRings (m + 1) 0).semi t (lastPassed c) y
      ≤ (cutRings (m + 1) m).semi t (lastPassed c) y := by
    have hs : ∀ J : ℕ, HasSum (fun l => (cutRings (m + 1) 0).weight t l
        * lastPassed c ((cutRings (m + 1) J).run y l))
        ((cutRings (m + 1) J).semi t (lastPassed c) y) := by
      intro J
      have tame : (cutRings (m + 1) J).Tame (lastPassed c) :=
        Rings.tame_of_bounded (abs_lastPassed_le c)
      exact (tame.summable t y).hasSum
    refine hasSum_le (fun l => ?_) (hs 0) (hs m)
    refine mul_le_mul_of_nonneg_left ?_ (Rings.weight_nonneg (cutRings_nonneg _ _) ht l)
    have le := run_cut_le m l (x := y) (y := y) (fun _ _ => le_rfl) (Fin.last m) (by simp)
    unfold lastPassed
    split_ifs with a b
    · exact le_rfl
    · exact absurd (a.trans le) b
    · exact zero_le_one
    · exact le_rfl
  refine h1.trans ?_
  set g : (Fin 1 → ℤ) → ℝ := fun x => if c ≤ x 0 then 1 else 0 with hg
  have hg1 : ∀ x, |g x| ≤ 1 := by
    intro x
    simp only [hg]
    split_ifs <;> norm_num
  have e : lastPassed (M := m) c = fun x => g (window m 1 le_rfl x) := by
    funext x
    have : window m 1 le_rfl x 0 = x (Fin.last m) :=
      congrArg x (Fin.ext (show (0 : ℕ) + m = m by omega))
    simp only [lastPassed, hg, this]
  rw [e, semi_window le_rfl hg1]
  set x₀ : Fin 1 → ℤ := window m 1 le_rfl y with hx₀
  have hx : x₀ 0 = y (Fin.last m) := congrArg y (Fin.ext (show (0 : ℕ) + m = m by omega))
  have run : ∀ (l : List (Fin 1)) (x : Fin 1 → ℤ), (cutRings 1 0).run x l 0 = x 0 + l.length := by
    intro l
    induction l with
    | nil => intro x; simp [Rings.run]
    | cons i l ih =>
      intro x
      change (cutRings 1 0).run ((cutRings 1 0).move i x) l 0 = _
      rw [ih]
      have hm : (cutRings 1 0).move i x 0 = x 0 + 1 := by
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        simp only [cutRings]
        rw [if_pos ⟨Nat.zero_le _, fun h hh _ => by simp at hh⟩, Function.update_self]
      rw [hm, List.length_cons]
      push_cast
      ring
  set E : List (Fin 1) ≃ ℕ :=
    { toFun := List.length
      invFun := fun n => List.replicate n 0
      left_inv := fun l =>
        (List.eq_replicate_iff.2 ⟨rfl, fun b _ => Subsingleton.elim b 0⟩).symm
      right_inv := fun n => List.length_replicate } with hE
  have w : ∀ l : List (Fin 1), (cutRings 1 0).weight t l
      = Real.exp (-t) * (t ^ l.length / l.length !) := by
    intro l
    unfold Rings.weight Rings.total
    have p : (l.map (cutRings 1 0).rate).prod = 1 := by
      refine List.prod_eq_one fun r hr => ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hr
      rfl
    have tot : ∑ i : Fin 1, (cutRings 1 0).rate i = 1 := by simp [cutRings]
    rw [p, tot, mul_one, mul_one]
  have hsum : HasSum (fun n : ℕ => Real.exp (-t) * ((2 * t) ^ n / n !) / 2 ^ K)
      (Real.exp t / 2 ^ K) := by
    have h2 : HasSum (fun n : ℕ => (2 * t) ^ n / (n ! : ℝ)) (Real.exp (2 * t)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (2 * t)
    have h3 := (h2.mul_left (Real.exp (-t))).div_const (2 ^ K)
    rwa [← Real.exp_add, show -t + 2 * t = t by ring] at h3
  have hsum' := (Equiv.hasSum_iff E).2 hsum
  have tame : (cutRings 1 0).Tame g := Rings.tame_of_bounded hg1
  refine hasSum_le (fun l => ?_) (tame.summable t x₀).hasSum hsum'
  rw [w]
  change _ ≤ Real.exp (-t) * ((2 * t) ^ l.length / l.length !) / 2 ^ K
  have key : g ((cutRings 1 0).run x₀ l) ≤ 2 ^ l.length / 2 ^ K := by
    simp only [hg, run, hx]
    split_ifs with h
    · have : K ≤ l.length := by omega
      rw [one_le_div (by positivity)]
      exact pow_le_pow_right₀ one_le_two this
    · positivity
  refine (mul_le_mul_of_nonneg_left key (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

/-- Particles are determined by the configuration they tag. -/
theorem tagged_unique {m : ℕ} {x x' : Fin (m + 1) → ℤ} {η : Config} (h : Bridge.Tagged x η)
    (h' : Bridge.Tagged x' η) : x = x' := by
  have key : ∀ u v : Fin (m + 1) → ℤ, Bridge.Tagged u η → Bridge.Tagged v η →
      u (Fin.last m) ≤ v (Fin.last m) → u = v := by
    intro u v hu hv huv
    have sub : univ.image v ⊆ univ.image u := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := mem_image.1 hz
      have hl : v (Fin.last m) ≤ v i := hv.1.antitone (Fin.le_last i)
      have occ : η (v i) = true := (hv.2 _ hl).2 ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := (hu.2 _ (huv.trans hl)).1 occ
      exact mem_image.2 ⟨j, mem_univ _, hj⟩
    have e : univ.image v = univ.image u := eq_of_subset_of_card_le sub (by
      rw [card_image_of_injective _ hu.1.injective, card_image_of_injective _ hv.1.injective])
    have er : Set.range u = Set.range v := by
      have := congrArg (fun A : Finset ℤ => (A : Set ℤ)) e.symm
      simpa only [coe_image, coe_univ, Set.image_univ] using this
    exact Set.range_injOn_strictAnti hu.1 hv.1 er
  rcases le_total (x (Fin.last m)) (x' (Fin.last m)) with c | c
  · exact key x x' h h' c
  · exact (key x' x h' h c).symm

theorem drift_tasep : drift Bridge.tasep = 1 := by
  unfold drift
  rw [Bridge.tasep_support, sum_singleton]
  simp [Bridge.tasep]

/-- `interp` of a height differs from its value at the site below by at most `1`. -/
theorem abs_interp_heightOf_sub (η : Config) (a : ℤ) (z : ℝ) :
    |interp (fun x => (heightOf η a x : ℝ)) z - heightOf η a ⌊z⌋| ≤ 1 := by
  have h1 : |(heightOf η a (⌊z⌋ + 1) : ℝ) - heightOf η a ⌊z⌋| = 1 := by
    rw [← Int.cast_sub, ← Int.cast_abs, Bridge.abs_heightOf_succ, Int.cast_one]
  have f0 := Int.fract_nonneg z
  have f1 := (Int.fract_lt_one z).le
  unfold interp
  rw [Int.self_sub_floor, add_sub_cancel_left, abs_mul, h1, mul_one, abs_of_nonneg f0]
  exact f1

/-! ## The heights at one time -/

section

variable (η : ℝ → Config) (a : ℝ → ℤ)

/-- The height above the mean at the site below `2 X (T/2)^(2/3)`, with the sign of `Challenge`. -/
noncomputable def gridHeight (T t X : ℝ) (ω : Marks ℤ) : ℝ :=
  (T / 2) ^ (-(1 / 3 : ℝ)) * (t * T / 2
    - heightOf (state (exclusion Bridge.tasep) ω (t * T) (η T)).1
        (a T + 2 * (state (exclusion Bridge.tasep) ω (t * T) (η T)).2)
        ⌊2 * X * (T / 2) ^ (2 / 3 : ℝ)⌋)

theorem measurable_gridHeight (T t X : ℝ) : Measurable (gridHeight η a T t X) := by
  have h := (measurable_heightOf_state Bridge.tasep (t * T) ⌊2 * X * (T / 2) ^ (2 / 3 : ℝ)⌋).comp
    (show Measurable fun ω : Marks ℤ => (((η T, a T) : Config × ℤ), ω) from
      measurable_const.prodMk measurable_id)
  exact measurable_const.mul (measurable_const.sub h)

theorem abs_scaledHeight_sub_gridHeight {T : ℝ} (hT : 0 < T) (t X : ℝ) (ω : Marks ℤ) :
    |(-scaledHeight (exclusion Bridge.tasep) (drift Bridge.tasep) T ω (η T) (a T) t X)
        - gridHeight η a T t X ω| ≤ (T / 2) ^ (-(1 / 3 : ℝ)) := by
  have hδ : 0 ≤ (T / 2) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (by positivity) _
  unfold scaledHeight gridHeight rescale
  rw [drift_tasep, div_one]
  have h := abs_interp_heightOf_sub (state (exclusion Bridge.tasep) ω (t * T) (η T)).1
    (a T + 2 * (state (exclusion Bridge.tasep) ω (t * T) (η T)).2)
    (2 * X * (T / 2) ^ (2 / 3 : ℝ))
  rw [show ∀ c u v : ℝ, -(c * (u - t * T / 2)) - c * (t * T / 2 - v) = -(c * (u - v)) from
    fun c u v => by ring, abs_neg, abs_mul, abs_of_nonneg hδ]
  exact mul_le_of_le_one_right hδ h

end

set_option maxHeartbeats 6000000 in
/-- **The distribution function of the heights at one time.** -/
theorem tendsto_cdf_heights {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (η : ℝ → Config) (a : ℝ → ℤ) {A : ℝ}
    (hA : ∀ᶠ T in atTop, ∀ X, |rescale T 0 (heightOf (η T) (a T)) X| ≤ A * (1 + |X|))
    (h₀ : C(ℝ, ℝ)) (hconv : ∀ K : ℝ, TendstoUniformlyOn
      (fun T => rescale T 0 (heightOf (η T) (a T))) h₀ atTop (Icc (-K) K))
    {t : ℝ} (ht : 0 < t) {k : ℕ} {X s : Fin (k + 1) → ℝ} (hX : StrictAnti X) :
    Tendsto (fun T => (clockLaw ℤ).real {ω | ∀ p, gridHeight η a T t (X p) ω ≤ s p}) atTop
      (𝓝 (fredholm (k + 1)
        (fun i u j u' => extKernel P W (fun z => -h₀ z) t (X i) u (X j) u') s)) := by
  -- the scale
  set δ : ℝ → ℝ := fun T => (T / 2) ^ (-(1 / 3 : ℝ)) with hδ
  have hδ0 : Tendsto δ atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (tendsto_id.atTop_div_const two_pos)
  have hδpos : ∀ T, 0 < T → 0 < δ T := fun T hT => Real.rpow_pos_of_pos (by positivity) _
  have hδ3 : ∀ T, 0 < T → δ T ^ 3 * T = 2 := by
    intro T hT
    have h1 : δ T ^ 3 = (T / 2)⁻¹ := by
      simp only [hδ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
      rw [Real.rpow_neg_one, inv_div]
    rw [h1]
    field_simp
  have hδ2 : ∀ T, 0 < T → (T / 2) ^ (2 / 3 : ℝ) = (δ T ^ 2)⁻¹ := by
    intro T hT
    simp only [hδ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
    norm_num
  set Z : ℝ → Fin (k + 1) → ℤ := fun T p => ⌊2 * X p * (T / 2) ^ (2 / 3 : ℝ)⌋ with hZ
  set L : ℝ → ℕ := fun T => ⌈(δ T)⁻¹ ^ 3⌉₊ with hL
  -- a box outside which the configuration does not matter
  have box : ∀ T : ℝ, ∃ M : ℕ, 0 < T →
      (clockLaw ℤ {ω | ¬ Bridge.AgreeOn (L T) (state (exclusion Bridge.tasep) ω (t * T) (η T))
        (state (exclusion Bridge.tasep) ω (t * T) (windowed (η T) M))}
          ≤ ENNReal.ofReal (2 * δ T)) ∧ (δ T)⁻¹ ^ 8 ≤ M := by
    intro T
    by_cases hT : 0 < T
    swap
    · exact ⟨0, fun h => absurd h hT⟩
    have hsupp : Bridge.tasep.support.Nonempty := by
      rw [Bridge.tasep_support]
      exact singleton_nonempty 1
    obtain ⟨C, hC, hne⟩ := Bridge.measure_state_ne hsupp (mul_nonneg ht.le hT.le) (L T)
    have hev : ∀ᶠ N : ℕ in atTop, C * Real.exp (-(N : ℝ)) ≤ δ T := by
      have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
      rw [mul_zero] at h1
      exact h1.eventually_le_const (hδpos T hT)
    obtain ⟨N, hN⟩ := hev.exists
    set M : ℕ := max (N + Bridge.range Bridge.tasep) ⌈(δ T)⁻¹ ^ 8⌉₊ with hM
    refine ⟨M, fun _ => ⟨?_, (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)⟩⟩
    have sub : {ω | ¬ Bridge.AgreeOn (L T) (state (exclusion Bridge.tasep) ω (t * T) (η T))
          (state (exclusion Bridge.tasep) ω (t * T) (windowed (η T) M))}
        ⊆ {ω | ¬ Bridge.AgreeOn (L T) (runFinite (exclusion Bridge.tasep) ω N (t * T) (η T))
              (state (exclusion Bridge.tasep) ω (t * T) (η T))}
          ∪ {ω | ¬ Bridge.AgreeOn (L T)
              (runFinite (exclusion Bridge.tasep) ω N (t * T) (windowed (η T) M))
              (state (exclusion Bridge.tasep) ω (t * T) (windowed (η T) M))}
          ∪ {ω | ¬ Bridge.AgreeOn (L T) (runFinite (exclusion Bridge.tasep) ω N (t * T) (η T))
              (runFinite (exclusion Bridge.tasep) ω N (t * T) (windowed (η T) M))} := by
      intro ω hω
      by_contra c
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at c
      obtain ⟨⟨c1, c2⟩, c3⟩ := c
      have s1 : Bridge.AgreeOn (L T) (state (exclusion Bridge.tasep) ω (t * T) (η T))
          (runFinite (exclusion Bridge.tasep) ω N (t * T) (η T)) :=
        ⟨fun y hy => (c1.1 y hy).symm, c1.2.symm⟩
      exact hω ((s1.trans c3).trans c2)
    have local0 : ∀ ω, (∀ y : ℤ, y.natAbs ≤ M →
          (runFinite (exclusion Bridge.tasep) ω N (t * T) (η T)).1 y
            = (runFinite (exclusion Bridge.tasep) ω N (t * T) (windowed (η T) M)).1 y) ∧
        (runFinite (exclusion Bridge.tasep) ω N (t * T) (η T)).2
          = (runFinite (exclusion Bridge.tasep) ω N (t * T) (windowed (η T) M)).2 := fun ω =>
      Bridge.runFinite_local Bridge.tasep ω N (t * T) (le_max_left _ _)
        (fun y hy => (windowed_eq hy).symm)
    have LM : L T ≤ M := by
      refine le_trans ?_ (le_max_right _ _)
      rcases le_or_gt 1 (δ T)⁻¹ with h | h
      · exact Nat.ceil_mono (pow_le_pow_right₀ h (by norm_num))
      have h1 : L T ≤ 1 := Nat.ceil_le.2 (by
        exact_mod_cast pow_le_one₀ (inv_nonneg.2 (hδpos T hT).le) h.le)
      have h2 : 0 < ⌈(δ T)⁻¹ ^ 8⌉₊ := Nat.ceil_pos.2 (pow_pos (inv_pos.2 (hδpos T hT)) _)
      omega
    have third : {ω | ¬ Bridge.AgreeOn (L T)
        (runFinite (exclusion Bridge.tasep) ω N (t * T) (η T))
        (runFinite (exclusion Bridge.tasep) ω N (t * T) (windowed (η T) M))} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω => hω ⟨fun y hy => ?_, (local0 ω).2⟩
      refine (local0 ω).1 y ?_
      have h1 : (y.natAbs : ℝ) ≤ L T := by
        rw [Nat.cast_natAbs, Int.cast_abs]
        exact hy
      have h2 : y.natAbs ≤ L T := by exact_mod_cast h1
      exact h2.trans LM
    refine (measure_mono sub).trans ?_
    rw [third, union_empty]
    refine (measure_union_le _ _).trans ?_
    rw [two_mul, ENNReal.ofReal_add (hδpos T hT).le (hδpos T hT).le]
    exact add_le_add ((hne (η T) N).trans (ENNReal.ofReal_le_ofReal hN))
      ((hne (windowed (η T) M) N).trans (ENNReal.ofReal_le_ofReal hN))
  choose M hM using box
  -- the particles
  set n : ℝ → ℕ := fun T => (occupied (η T) (M T)).card with hn
  set y : (T : ℝ) → Fin (n T) → ℤ := fun T => positions (η T) (M T) with hy
  have hya : ∀ T, StrictAnti (y T) := fun T => strictAnti_positions _ _
  set j₀ : ℝ → ℕ := fun T => ((occupied (η T) (M T)).filter (0 ≤ ·)).card with hj₀
  set c : ℝ → ℤ := fun T => 2 * j₀ T - 2 - a T with hc
  -- the height of the configuration through its particles
  have occ : ∀ T (w : ℤ), windowed (η T) (M T) w = true ↔ w ∈ occupied (η T) (M T) :=
    fun T w => decide_eq_true_iff
  have hcount : ∀ T (z : ℤ), z.natAbs ≤ M T → heightOf (η T) (a T) z
      = a T + z + 2 * ((univ.filter fun i => z ≤ y T i).card : ℤ) - 2 * j₀ T := by
    intro T z hz
    have e : heightOf (η T) (a T) z = heightOf (windowed (η T) (M T)) (a T) z := by
      refine Bridge.heightOf_congr (L := (M T : ℝ)) ?_ fun w hw => ?_
      · rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact_mod_cast hz
      refine (windowed_eq ?_).symm
      rw [← Int.cast_abs, ← Nat.cast_natAbs] at hw
      exact_mod_cast hw
    rw [e, heightOf_count (lo := -(M T : ℤ)) (U := occupied (η T) (M T)) (by omega) (by omega)
      (fun w _ => occ T w), card_positions_filter]
  have hpart : ∀ T (j : Fin (n T)), (y T j).natAbs ≤ M T
      ∧ heightOf (η T) (a T) (y T j) = y T j + 2 * (j : ℕ) - c T := by
    intro T j
    have m1 := positions_mem (η T) (M T) j
    have m2 := (Finset.mem_filter.1 m1).1
    rw [Finset.mem_Icc] at m2
    have hb : (y T j).natAbs ≤ M T := by
      change (positions (η T) (M T) j).natAbs ≤ M T
      omega
    refine ⟨hb, ?_⟩
    rw [hcount T _ hb, card_filter_ge (hya T)]
    simp only [hc]
    push_cast
    ring
  -- the height at the sites, scaled
  have hres : ∀ T, 0 < T → ∀ z : ℤ,
      rescale T 0 (heightOf (η T) (a T)) ((z : ℝ) * δ T ^ 2 / 2)
        = δ T * heightOf (η T) (a T) z := by
    intro T hT z
    have hd := (hδpos T hT).ne'
    unfold rescale
    have e : 2 * ((z : ℝ) * δ T ^ 2 / 2) * (T / 2) ^ (2 / 3 : ℝ) = (z : ℝ) := by
      rw [hδ2 T hT]
      field_simp
    rw [e, sub_zero, ← hδ]
    unfold interp
    rw [Int.floor_intCast, sub_self, zero_mul, add_zero]
  -- constants
  have hA0 : 0 ≤ A := by
    obtain ⟨T, hT⟩ := hA.exists
    have := (abs_nonneg _).trans (hT 0)
    simpa using this
  have hbound0 : ∀ z, |h₀ z| ≤ A * (1 + |z|) := by
    intro z
    have h1 : Tendsto (fun T => rescale T 0 (heightOf (η T) (a T)) z) atTop (𝓝 (h₀ z)) :=
      (hconv |z|).tendsto_at ⟨neg_abs_le z, le_abs_self z⟩
    exact le_of_tendsto h1.abs (hA.mono fun T hT => hT z)
  set h : ℝ → ℝ := fun z => h₀ (-z) with hh
  have hhc : Continuous h := h₀.continuous.comp continuous_neg
  have hhb : ∀ z, |h z| ≤ 2 * A * (1 + |z|) := by
    intro z
    have h1 := hbound0 (-z)
    rw [abs_neg] at h1
    refine h1.trans ?_
    have : 0 ≤ A * (1 + |z|) := mul_nonneg hA0 (by positivity)
    nlinarith
  have hsmall : ∀ e : ℝ, 0 < e → ∀ᶠ T in atTop, 0 < T ∧ δ T ≤ e := by
    intro e he
    exact (eventually_gt_atTop (0 : ℝ)).and (hδ0.eventually_le_const he)
  have hC1 : ∀ᶠ T in atTop, 0 < T ∧ δ T ≤ 1 ∧ δ T * (8 * A + 8) ≤ 1 := by
    filter_upwards [hsmall (1 / (8 * A + 8)) (by positivity)] with T hT
    have h1 : δ T * (8 * A + 8) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hT.2 (by positivity : (0 : ℝ) ≤ 8 * A + 8)
      rwa [one_div_mul_cancel (by positivity : (8 * A + 8 : ℝ) ≠ 0)] at this
    refine ⟨hT.1, ?_, h1⟩
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 8 * A + 8 by linarith)
      (hδpos T hT.1).le
    linarith
  have ha0 : ∀ᶠ T in atTop, |δ T * a T| ≤ A := by
    filter_upwards [hA, eventually_gt_atTop (0 : ℝ)] with T hT hT0
    have h1 := hres T hT0 0
    have h2 := hT (((0 : ℤ) : ℝ) * δ T ^ 2 / 2)
    rw [h1] at h2
    have e : heightOf (η T) (a T) 0 = a T := by simp [heightOf]
    rw [e] at h2
    simpa using h2
  -- the positions of the particles at the macroscopic scale
  have hpos : ∀ᶠ T in atTop, ∀ j : Fin (n T),
      |(y T j : ℝ) * δ T ^ 2 / 2 + δ T ^ 2 * ((j : ℕ) - (j₀ T : ℝ))|
        ≤ δ T * (A * (1 + |(y T j : ℝ) * δ T ^ 2 / 2|) + A + 2) / 2 := by
    filter_upwards [hA, ha0, hC1] with T h1 h2 h3 j
    have hd := hδpos T h3.1
    set Y : ℝ := (y T j : ℝ) * δ T ^ 2 / 2 with hY
    have h4 := h1 Y
    rw [hres T h3.1] at h4
    have e : Y + δ T ^ 2 * ((j : ℕ) - (j₀ T : ℝ))
        = δ T * (δ T * heightOf (η T) (a T) (y T j) - δ T * a T - 2 * δ T) / 2 := by
      rw [(hpart T j).2]
      simp only [hc, hY]
      push_cast
      ring
    rw [e, abs_div, abs_mul, abs_of_pos hd, abs_two]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hd.le) two_pos.le
    have t1 := abs_sub (δ T * heightOf (η T) (a T) (y T j) - δ T * a T) (2 * δ T)
    have t2 := abs_sub (δ T * heightOf (η T) (a T) (y T j)) (δ T * a T)
    rw [abs_of_nonneg (show 0 ≤ 2 * δ T by linarith)] at t1
    linarith [h3.2.1]
  have hpos2 : ∀ᶠ T in atTop, ∀ j : Fin (n T),
      |(y T j : ℝ) * δ T ^ 2 / 2| ≤ 2 * |δ T ^ 2 * ((j : ℕ) - (j₀ T : ℝ))| + 1 := by
    filter_upwards [hpos, hC1] with T h1 h3 j
    have hd := hδpos T h3.1
    set Y : ℝ := (y T j : ℝ) * δ T ^ 2 / 2 with hY
    set J : ℝ := δ T ^ 2 * ((j : ℕ) - (j₀ T : ℝ)) with hJ
    have t1 : |Y| ≤ |Y + J| + |J| := by
      have := abs_sub (Y + J) J
      rwa [add_sub_cancel_right] at this
    have t2 := h1 j
    rw [← hY, ← hJ] at t2
    have t3 : δ T * A ≤ 1 / 8 := by nlinarith [h3.2.2]
    have t4 : δ T * A * |Y| ≤ 1 / 8 * |Y| := mul_le_mul_of_nonneg_right t3 (abs_nonneg _)
    nlinarith [h3.2.1, abs_nonneg Y, abs_nonneg J]
  -- the number of particles
  have hM8 : ∀ T, 0 < T → (δ T)⁻¹ ^ 8 ≤ M T := fun T hT => (hM T hT).2
  have hcounts : ∀ᶠ T in atTop, (M T : ℝ) / 4 ≤ j₀ T ∧ (M T : ℝ) / 4 ≤ (n T : ℝ) - j₀ T := by
    filter_upwards [hA, ha0, hC1] with T h1 h2 h3
    have hd := hδpos T h3.1
    have hM1 : (δ T)⁻¹ ≤ M T := by
      refine le_trans ?_ (hM8 T h3.1)
      exact le_self_pow₀ ((one_le_inv₀ hd).2 h3.2.1) (by norm_num)
    have h8 : 1 ≤ δ T * M T := by
      have := mul_le_mul_of_nonneg_left hM1 hd.le
      rwa [mul_inv_cancel₀ hd.ne'] at this
    have hb : ∀ z : ℤ, z.natAbs = M T →
        |δ T * heightOf (η T) (a T) z| ≤ δ T * M T / 4 := by
      intro z hz
      have h4 := h1 ((z : ℝ) * δ T ^ 2 / 2)
      rw [hres T h3.1] at h4
      have e : |(z : ℝ) * δ T ^ 2 / 2| = M T * δ T ^ 2 / 2 := by
        rw [abs_div, abs_mul, abs_two, abs_of_nonneg (sq_nonneg (δ T)), ← Int.cast_abs,
          ← Nat.cast_natAbs, hz]
      rw [e] at h4
      refine h4.trans ?_
      have t3 : δ T * A ≤ 1 / 8 := by nlinarith [h3.2.2]
      have t4 : A ≤ δ T * M T / 8 := by
        have := mul_le_mul_of_nonneg_right t3 (show (0 : ℝ) ≤ M T from Nat.cast_nonneg _)
        have h5 : A * 1 ≤ A * (δ T * M T) := mul_le_mul_of_nonneg_left h8 hA0
        nlinarith
      have t5 : A * (M T * δ T ^ 2 / 2) ≤ δ T * M T / 16 := by
        have e' : A * (M T * δ T ^ 2 / 2) = (δ T * A) * (δ T * M T / 2) := by ring
        rw [e']
        have := mul_le_mul_of_nonneg_right t3 (show 0 ≤ δ T * M T / 2 by positivity)
        linarith
      nlinarith
    have haM : |δ T * a T| ≤ δ T * M T / 8 := by
      have t3 : δ T * A ≤ 1 / 8 := by nlinarith [h3.2.2]
      have h5 : A * 1 ≤ A * (δ T * M T) := mul_le_mul_of_nonneg_left h8 hA0
      have := mul_le_mul_of_nonneg_right t3 (show (0 : ℝ) ≤ M T from Nat.cast_nonneg _)
      nlinarith
    have unscale : ∀ u v : ℝ, |δ T * u| ≤ δ T * v → |u| ≤ v := by
      intro u v huv
      rw [abs_mul, abs_of_pos hd] at huv
      exact le_of_mul_le_mul_left huv hd
    have a1 := unscale (a T) (M T / 8) (by rw [mul_div_assoc']; exact haM)
    have p1 := unscale (heightOf (η T) (a T) (M T)) (M T / 4)
      (by rw [mul_div_assoc']; exact hb _ (by omega))
    have p2 := unscale (heightOf (η T) (a T) (-(M T : ℤ))) (M T / 4)
      (by rw [mul_div_assoc']; exact hb _ (by omega))
    have c1 := hcount T (M T) (by omega)
    have c2 := hcount T (-(M T : ℤ)) (by omega)
    have all : (univ.filter fun i => -(M T : ℤ) ≤ y T i).card = n T := by
      rw [filter_true_of_mem fun i _ => ?_, card_univ, Fintype.card_fin]
      have := (hpart T i).1
      omega
    have top : (univ.filter fun i => (M T : ℤ) ≤ y T i).card ≤ 1 := by
      refine card_le_one.2 fun i hi j hj => (hya T).injective ?_
      have a' := (mem_filter.1 hi).2
      have b' := (mem_filter.1 hj).2
      have c' := (hpart T i).1
      have d' := (hpart T j).1
      omega
    rw [all] at c2
    have r1 : ((heightOf (η T) (a T) (M T) : ℤ) : ℝ)
        = a T + M T + 2 * ((univ.filter fun i => (M T : ℤ) ≤ y T i).card : ℝ) - 2 * j₀ T := by
      rw [c1]
      push_cast
      ring
    have r2 : ((heightOf (η T) (a T) (-(M T : ℤ)) : ℤ) : ℝ)
        = a T - M T + 2 * (n T : ℝ) - 2 * j₀ T := by
      rw [c2]
      push_cast
      ring
    have top' : ((univ.filter fun i => (M T : ℤ) ≤ y T i).card : ℝ) ≤ 1 := by exact_mod_cast top
    have hM8' : (8 : ℝ) ≤ M T := by
      have t3 : 8 ≤ (δ T)⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hd, ← one_div, le_div_iff₀ (by norm_num)]
        nlinarith [h3.2.2, mul_nonneg hd.le hA0]
      exact t3.trans hM1
    have b1 := abs_le.1 a1
    have b2 := abs_le.1 p1
    have b3 := abs_le.1 p2
    constructor
    · linarith [b1.1, b2.2]
    · linarith [b1.2, b3.1]
  -- the observed particles
  set H : ℝ → Fin (k + 1) → ℝ := fun T p => t * T / 2 - s p / δ T with hH
  set q : ℝ → Fin (k + 1) → ℤ := fun T p =>
    ⌈(H T p - a T - Z T p) / 2⌉ - 1 with hq
  set Good : Set ℝ := {T | 0 < T ∧ ∀ p, (q T p + j₀ T).toNat < n T
      ∧ ((((q T p + j₀ T).toNat : ℕ)) : ℤ) = q T p + j₀ T} with hGood
  have hqb : ∀ p, ∀ᶠ T in atTop,
      |(q T p : ℝ)| ≤ (δ T)⁻¹ ^ 3 * (t + |s p| + |X p| + A + 3) := by
    intro p
    filter_upwards [ha0, hC1] with T h2 h3
    have hd := hδpos T h3.1
    have hi1 : 1 ≤ (δ T)⁻¹ := (one_le_inv₀ hd).2 h3.2.1
    set I : ℝ := (δ T)⁻¹ with hI
    have hI2 : I ^ 2 ≤ I ^ 3 := pow_le_pow_right₀ hi1 (by norm_num)
    have hI1 : I ≤ I ^ 3 := le_self_pow₀ hi1 (by norm_num)
    have hI0 : 1 ≤ I ^ 3 := hi1.trans hI1
    have eT : t * T / 2 = t * I ^ 3 := by
      have h1 := hδ3 T h3.1
      have : T = 2 * I ^ 3 := by
        rw [hI, inv_pow]
        field_simp
        linarith
      rw [this]
      ring
    have es : s p / δ T = s p * I := by rw [hI, div_eq_mul_inv]
    have eZ : |(Z T p : ℝ)| ≤ 2 * |X p| * I ^ 2 + 1 := by
      have e : 2 * X p * (T / 2) ^ (2 / 3 : ℝ) = 2 * X p * I ^ 2 := by
        rw [hδ2 T h3.1, hI, inv_pow]
      have f1 := Int.floor_le (2 * X p * I ^ 2)
      have f2 := Int.lt_floor_add_one (2 * X p * I ^ 2)
      have f3 : |2 * X p * I ^ 2| = 2 * |X p| * I ^ 2 := by
        rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg I)]
      have f4 := abs_le.1 f3.le
      simp only [hZ, e]
      rw [abs_le]
      constructor <;> linarith [f4.1, f4.2]
    have ea : |(a T : ℝ)| ≤ A * I := by
      rw [hI, ← div_eq_mul_inv, le_div_iff₀ hd, mul_comm]
      rwa [abs_mul, abs_of_pos hd] at h2
    have c1 := Int.le_ceil ((H T p - a T - Z T p) / 2)
    have c2 := Int.ceil_lt_add_one ((H T p - a T - Z T p) / 2)
    have eH : H T p = t * I ^ 3 - s p * I := by simp only [hH, eT, es]
    have s1 := mul_le_mul_of_nonneg_left hI1 (abs_nonneg (s p))
    have s2 := mul_le_mul_of_nonneg_left hI2 (abs_nonneg (X p))
    have s3 := mul_le_mul_of_nonneg_left hI1 hA0
    have s4 : |s p * I| = |s p| * I := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ I)]
    have s5 := abs_le.1 s4.le
    have s6 : 0 ≤ t * I ^ 3 := by positivity
    have s7 := abs_le.1 eZ
    have s8 := abs_le.1 ea
    have e : (q T p : ℝ) = (⌈(H T p - a T - Z T p) / 2⌉ : ℝ) - 1 := by
      simp only [hq]
      push_cast
      ring
    rw [abs_le, e]
    rw [eH] at c1 c2 ⊢
    constructor <;> nlinarith
  have hGoodm : Good ∈ atTop := by
    have big : ∀ᶠ T in atTop, ∀ p, |(q T p : ℝ)| < (M T : ℝ) / 4 := by
      refine eventually_all.2 fun p => ?_
      set K : ℝ := t + |s p| + |X p| + A + 3 with hK
      have hK0 : 0 < K := by
        have := abs_nonneg (s p)
        have := abs_nonneg (X p)
        linarith
      filter_upwards [hqb p, hC1, hsmall (1 / (8 * K)) (by positivity)] with T h1 h3 h4
      have hd := hδpos T h3.1
      have hi1 : 1 ≤ (δ T)⁻¹ := (one_le_inv₀ hd).2 h3.2.1
      have hiK : 8 * K ≤ (δ T)⁻¹ := by
        rw [le_inv_comm₀ (by positivity) hd, ← one_div]
        exact h4.2
      set I : ℝ := (δ T)⁻¹ with hI
      have h5 : I ^ 3 * (8 * K) ≤ I ^ 8 := by
        have h6 : I ^ 3 * (8 * K) ≤ I ^ 3 * I := mul_le_mul_of_nonneg_left hiK (by positivity)
        rw [← pow_succ] at h6
        exact h6.trans (pow_le_pow_right₀ hi1 (by norm_num))
      have h7 : 0 < I ^ 3 * K := mul_pos (pow_pos (lt_of_lt_of_le one_pos hi1) 3) hK0
      have h8 := hM8 T h3.1
      rw [← hK] at h1
      linarith
    filter_upwards [big, hcounts, eventually_gt_atTop (0 : ℝ)] with T h1 h2 h3
    refine ⟨h3, fun p => ?_⟩
    have h4 := abs_lt.1 (h1 p)
    have h5 : (0 : ℝ) ≤ (q T p : ℝ) + j₀ T := by linarith [h4.1, h2.1]
    have h6 : (0 : ℤ) ≤ q T p + j₀ T := by exact_mod_cast h5
    have h7 : (((q T p + j₀ T).toNat : ℕ) : ℤ) = q T p + j₀ T := Int.toNat_of_nonneg h6
    refine ⟨?_, h7⟩
    have h8 : (q T p : ℝ) + j₀ T < (n T : ℝ) := by linarith [h4.2, h2.2]
    have h9 : q T p + (j₀ T : ℤ) < (n T : ℤ) := by exact_mod_cast h8
    omega
  set l : Filter Good := comap Subtype.val atTop with hl
  have hmap : map Subtype.val l = atTop := by
    rw [hl, Filter.map_comap_of_mem]
    rwa [Subtype.range_coe]
  have hval : Tendsto (Subtype.val : Good → ℝ) l atTop := tendsto_comap
  set m : (T : Good) → Fin (k + 1) → Fin (n T) := fun T p =>
    ⟨(q T p + j₀ T).toNat, (T.2.2 p).1⟩ with hm
  have hmr : ∀ (T : Good) p, ((m T p : ℕ) : ℝ) - j₀ T = q T p := by
    intro T p
    have h1 := (T.2.2 p).2
    have h2 : (((m T p : ℕ)) : ℝ) = (q T p : ℝ) + (j₀ T : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) h1
      simpa only [hm, Int.cast_natCast, Int.cast_add] using this
    rw [h2]
    ring
  -- the particle form of the theorem
  have hδl : Tendsto (fun T : Good => δ T) l (𝓝 0) := hδ0.comp hval
  have hZδ : ∀ p, Tendsto (fun T : Good => δ T ^ 2 * (Z T p : ℝ)) l (𝓝 (2 * X p)) := by
    intro p
    have h1 : Tendsto (fun T : Good => 2 * X p - δ T ^ 2) l (𝓝 (2 * X p)) := by
      simpa using (hδl.pow 2).const_sub (2 * X p)
    have key : ∀ T : Good, 2 * X p - δ T ^ 2 ≤ δ T ^ 2 * (Z T p : ℝ)
        ∧ δ T ^ 2 * (Z T p : ℝ) ≤ 2 * X p := by
      intro T
      have hd := hδpos T T.2.1
      have e : 2 * X p * ((T : ℝ) / 2) ^ (2 / 3 : ℝ) = 2 * X p / δ T ^ 2 := by
        rw [hδ2 T T.2.1, div_eq_mul_inv]
      have f1 := Int.floor_le (2 * X p / δ T ^ 2)
      have f2 := Int.lt_floor_add_one (2 * X p / δ T ^ 2)
      have hd2 : 0 < δ (T : ℝ) ^ 2 := pow_pos hd 2
      rw [le_div_iff₀ hd2] at f1
      rw [div_lt_iff₀ hd2] at f2
      simp only [hZ, e]
      constructor <;> nlinarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
      (fun T => (key T).1) (fun T => (key T).2)
  have hqc : ∀ (T : Good) p, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
      (q T p : ℝ) = (H T p - a T - Z T p) / 2 + r - 1 := by
    intro T p
    have c1 := Int.le_ceil ((H T p - a T - Z T p) / 2)
    have c2 := Int.ceil_lt_add_one ((H T p - a T - Z T p) / 2)
    refine ⟨(⌈(H T p - a T - Z T p) / 2⌉ : ℝ) - (H T p - a T - Z T p) / 2, by linarith,
      by linarith, ?_⟩
    simp only [hq]
    push_cast
    ring
  choose r hr0 hr1 hrq using hqc
  have htimeT : ∀ T : Good, δ T ^ 3 * (t * (T : ℝ)) = 2 * t := by
    intro T
    have := hδ3 T T.2.1
    linear_combination t * this
  have haδ : Tendsto (fun T : Good => δ T ^ 2 * (a T : ℝ)) l (𝓝 0) := by
    have h1 : Tendsto (fun T : Good => δ T * A) l (𝓝 0) := by
      simpa using hδl.mul_const A
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hval.eventually ha0] with T hT
    have hd := hδpos T T.2.1
    rw [Real.norm_eq_abs, show δ T ^ 2 * (a T : ℝ) = δ T * (δ T * a T) by ring, abs_mul,
      abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left hT hd.le
  have hXlim : ∀ p, Tendsto (fun T : Good =>
      δ T ^ 2 * (t * T / 4 - ((m T p : ℕ) - (j₀ T : ℝ)))) l (𝓝 (-(-X p))) := by
    intro p
    have h1 : Tendsto (fun T : Good => δ T * s p / 2 + δ T ^ 2 * (a T : ℝ) / 2
        + δ T ^ 2 * (Z T p : ℝ) / 2 + δ T ^ 2 * (1 - r T p)) l
        (𝓝 (0 * s p / 2 + 0 / 2 + 2 * X p / 2 + 0)) := by
      refine (((hδl.mul_const (s p)).div_const 2).add (haδ.div_const 2)).add
        ((hZδ p).div_const 2) |>.add ?_
      have h2 : Tendsto (fun T : Good => δ T ^ 2) l (𝓝 0) := by simpa using hδl.pow 2
      refine squeeze_zero (fun T => mul_nonneg (sq_nonneg _) (by linarith [hr1 T p])) (fun T => ?_)
        h2
      exact mul_le_of_le_one_right (sq_nonneg _) (by linarith [hr0 T p])
    have e : 0 * s p / 2 + 0 / 2 + 2 * X p / 2 + 0 = -(-X p) := by ring
    rw [e] at h1
    refine h1.congr fun T => ?_
    have hd := (hδpos T T.2.1).ne'
    rw [hmr, hrq]
    simp only [hH]
    field_simp
    ring
  have hslim : ∀ p, Tendsto (fun T : Good =>
      δ T * (t * T / 2 - 2 * (m T p : ℕ) + c T - Z T p)) l (𝓝 (s p)) := by
    intro p
    have h1 : Tendsto (fun T : Good => s p + δ T * (-2 * r T p)) l (𝓝 (s p + 0)) := by
      refine tendsto_const_nhds.add ?_
      have h2 : Tendsto (fun T : Good => 2 * δ T) l (𝓝 0) := by simpa using hδl.const_mul 2
      refine squeeze_zero_norm (fun T => ?_) h2
      have hd := hδpos T T.2.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hd, abs_mul, abs_neg, abs_two,
        abs_of_nonneg (hr0 T p)]
      have := mul_le_mul_of_nonneg_left (hr1 T p) hd.le
      nlinarith
    rw [add_zero] at h1
    refine h1.congr fun T => ?_
    have hd := (hδpos T T.2.1).ne'
    have e1 : ((m T p : ℕ) : ℝ) = q T p + j₀ T := by
      have := hmr T p
      linarith
    rw [e1, hrq]
    simp only [hH, hc]
    push_cast
    field_simp
    ring
  have hmono : ∀ᶠ T in l, StrictMono (m T) := by
    have h1 : ∀ᶠ T in l, ∀ p p' : Fin (k + 1), p < p' → m T p < m T p' := by
      refine eventually_all.2 fun p => eventually_all.2 fun p' => ?_
      by_cases hpp : p < p'
      swap
      · exact .of_forall fun _ h => absurd h hpp
      have hlt : -(-X p') < -(-X p) := by
        rw [neg_neg, neg_neg]
        exact hX hpp
      filter_upwards [(hXlim p').eventually_lt (hXlim p) hlt] with T hT _
      have hd2 : 0 < δ (T : ℝ) ^ 2 := pow_pos (hδpos T T.2.1) 2
      have h2 := lt_of_mul_lt_mul_left hT hd2.le
      have h3 : ((m T p : ℕ) : ℝ) < (m T p' : ℕ) := by linarith
      exact Fin.lt_def.2 (by exact_mod_cast h3)
    exact h1.mono fun T hT p p' h => hT p p' h
  have hj₀top : Tendsto (fun T : Good => δ T ^ 2 * (j₀ T : ℝ)) l atTop := by
    have hi : Tendsto (fun T : Good => (δ T)⁻¹) l atTop :=
      (tendsto_nhdsWithin_iff.2 ⟨hδl, .of_forall fun T => hδpos T T.2.1⟩).inv_tendsto_nhdsGT_zero
    have h1 : Tendsto (fun T : Good => (δ T)⁻¹ / 4) l atTop := hi.atTop_div_const (by norm_num)
    refine tendsto_atTop_mono' l ?_ h1
    filter_upwards [hval.eventually hcounts, hval.eventually hC1] with T h2 h3
    have hd := hδpos T T.2.1
    have hi1 : 1 ≤ (δ (T : ℝ))⁻¹ := (one_le_inv₀ hd).2 h3.2.1
    have h4 : (δ (T : ℝ))⁻¹ ^ 3 ≤ M T :=
      (pow_le_pow_right₀ hi1 (by norm_num)).trans (hM8 T T.2.1)
    have h5 : (δ (T : ℝ))⁻¹ = δ T ^ 2 * (δ T)⁻¹ ^ 3 := by field_simp
    have h6 := mul_le_mul_of_nonneg_left (show (δ (T : ℝ))⁻¹ ^ 3 / 4 ≤ j₀ T by linarith [h2.1])
      (sq_nonneg (δ (T : ℝ)))
    rw [mul_div_assoc', ← h5] at h6
    exact h6
  have hprof : ∀ b : ℝ, ∀ e > 0, ∀ᶠ T in l, ∀ j : Fin (n T),
      |δ T ^ 2 * ((j : ℕ) - (j₀ T : ℝ))| ≤ b →
        |δ T * (y T j + 2 * (j : ℕ) - c T) - h (δ T ^ 2 * ((j : ℕ) - (j₀ T : ℝ)))| < e := by
    intro b e he
    set R : ℝ := 2 * |b| + 1 with hR
    have hbR : |b| ≤ R := by
      have := abs_nonneg b
      linarith
    have huc := (isCompact_Icc (a := -R) (b := R)).uniformContinuousOn_of_continuous
      h₀.continuous.continuousOn
    obtain ⟨d, hd0, hd⟩ := Metric.uniformContinuousOn_iff.1 huc (e / 2) (by positivity)
    have hu := Metric.tendstoUniformlyOn_iff.1 (hconv R) (e / 2) (by positivity)
    have hw : Tendsto (fun T : Good => δ T * (A * (1 + R) + A + 2) / 2) l (𝓝 0) := by
      simpa using (hδl.mul_const (A * (1 + R) + A + 2)).div_const 2
    filter_upwards [hval.eventually hpos, hval.eventually hpos2, hval.eventually hu,
      hw.eventually_lt_const hd0] with T h1 h2 h3 h4 j hj
    have hd' := hδpos T T.2.1
    set Y : ℝ := (y T j : ℝ) * δ T ^ 2 / 2 with hY
    set J : ℝ := δ T ^ 2 * ((j : ℕ) - (j₀ T : ℝ)) with hJ
    have hJb : |J| ≤ |b| := hj.trans (le_abs_self b)
    have hYR : |Y| ≤ R := by
      have := h2 j
      rw [← hY, ← hJ] at this
      linarith
    have m1 : Y ∈ Icc (-R) R := abs_le.1 hYR
    have m2 : -J ∈ Icc (-R) R := abs_le.1 (by rw [abs_neg]; exact hJb.trans hbR)
    have dz : dist Y (-J) < d := by
      rw [Real.dist_eq, sub_neg_eq_add]
      have := h1 j
      rw [← hY, ← hJ] at this
      refine lt_of_le_of_lt (this.trans ?_) h4
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hd'.le) two_pos.le
      have := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hYR) hA0
      linarith
    have u1 := hd Y m1 (-J) m2 dz
    have u2 := h3 Y m1
    rw [Real.dist_eq] at u1 u2
    rw [hres T T.2.1] at u2
    have ev : δ T * (y T j + 2 * (j : ℕ) - c T) = δ T * heightOf (η T) (a T) (y T j) := by
      rw [(hpart T j).2]
      push_cast
      ring
    have eh : h J = h₀ (-J) := rfl
    rw [ev, eh]
    have t1 := abs_sub_le (δ T * heightOf (η T) (a T) (y T j)) (h₀ Y) (h₀ (-J))
    rw [abs_sub_comm] at u2
    linarith
  have hgrow : ∀ᶠ T in l, ∀ j : Fin (n T),
      |δ T * (y T j + 2 * (j : ℕ) - c T)|
        ≤ 2 * A * (1 + |δ T ^ 2 * ((j : ℕ) - (j₀ T : ℝ))|) := by
    filter_upwards [hval.eventually hA, hval.eventually hpos2] with T h1 h2 j
    have ev : δ T * (y T j + 2 * (j : ℕ) - c T) = δ T * heightOf (η T) (a T) (y T j) := by
      rw [(hpart T j).2]
      push_cast
      ring
    rw [ev, ← hres T T.2.1]
    refine (h1 _).trans ?_
    have := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) (h2 j)) hA0
    nlinarith
  have hXmono : StrictMono fun p => -X p := fun p p' hpp => neg_lt_neg (hX hpp)
  have front := tendsto_front_prob (α := Good) (l := l) (k := k) (P := P) (W := W) hW
    (t₀ := t) ht (δ := fun T : Good => δ T) (t := fun T : Good => t * (T : ℝ))
    (fun T => mul_nonneg ht.le T.2.1.le) (fun T => hδpos T T.2.1) hδl
    (by simp only [htimeT]; exact tendsto_const_nhds)
    (n := fun T : Good => n T) (y := fun T : Good => y T) (fun T => hya T)
    (c := fun T : Good => c T) (j₀ := fun T : Good => j₀ T) hj₀top (m := m) hmono
    (thr := fun T p => Z T p) (x := fun p => -X p) (s := s) hXmono (h := h) hhc
    (A := 2 * A) hhb hprof hgrow hXlim hslim
  -- the limit is the one of `Challenge`
  have elim : fredholm (k + 1)
        (fun i u j u' => extKernel P W (fun z => -h z) t (-X i) u (-X j) u') s
      = fredholm (k + 1)
        (fun i u j u' => extKernel P W (fun z => -h₀ z) t (X i) u (X j) u') s := by
    have e : ∀ (i : Fin (k + 1)) (u : ℝ) (j : Fin (k + 1)) (u' : ℝ),
        extKernel P W (fun z => -h z) t (-X i) u (-X j) u'
          = extKernel P W (fun z => -h₀ z) t (X j) u' (X i) u := fun i u j u' =>
      extKernel_mirror P W (fun z => -h₀ z) t (X i) u (X j) u'
    simp only [e]
    exact fredholm_swap (fun i u j u' => extKernel P W (fun z => -h₀ z) t (X i) u (X j) u') s
  rw [elim] at front
  rw [← hmap, tendsto_map'_iff]
  -- the probabilities of the heights and of the particles differ little
  set far : Good → ℕ := fun T => ⌈(M T : ℝ) / 8⌉₊ with hfar
  set e : Good → ℝ := fun T => 2 * δ T + Real.exp (t * (T : ℝ)) / 2 ^ far T with he
  have he0 : Tendsto e l (𝓝 0) := by
    have h1 : Tendsto (fun T : Good => 2 * δ T) l (𝓝 0) := by simpa using hδl.const_mul 2
    have h2 : Tendsto (fun T : Good => Real.exp (t * (T : ℝ)) / 2 ^ far T) l (𝓝 0) := by
      have h3 : Tendsto (fun T : Good => Real.exp (-(δ T)⁻¹)) l (𝓝 0) := by
        have hi : Tendsto (fun T : Good => (δ T)⁻¹) l atTop :=
          (tendsto_nhdsWithin_iff.2
            ⟨hδl, .of_forall fun T => hδpos T T.2.1⟩).inv_tendsto_nhdsGT_zero
        exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hi
      refine squeeze_zero' (.of_forall fun T => by positivity) ?_ h3
      filter_upwards [hval.eventually hC1,
        hval.eventually (hsmall (1 / (16 * (2 * t + 1) * 2)) (by positivity))] with T h4 h5
      have hd := hδpos T T.2.1
      have hi1 : 1 ≤ (δ (T : ℝ))⁻¹ := (one_le_inv₀ hd).2 h4.2.1
      have hiK : 16 * (2 * t + 1) * 2 ≤ (δ (T : ℝ))⁻¹ := by
        rw [le_inv_comm₀ (by positivity) hd, ← one_div]
        exact h5.2
      set I : ℝ := (δ (T : ℝ))⁻¹ with hI
      have eT : t * (T : ℝ) = 2 * t * I ^ 3 := by
        have : (T : ℝ) = 2 * I ^ 3 := by
          have h6 := hδ3 T T.2.1
          rw [hI, inv_pow]
          field_simp
          linarith
        rw [this]
        ring
      have h7 : (M T : ℝ) / 8 ≤ far T := Nat.le_ceil _
      have h8 := hM8 T T.2.1
      rw [← hI] at h8
      have h9 : (2 : ℝ) ^ far T = Real.exp (far T * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log two_pos]
      have hlog : 1 / 2 ≤ Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have h10 : 2 * t * I ^ 3 + I ≤ far T * Real.log 2 := by
        have h11 : I ^ 3 * (16 * (2 * t + 1) * 2) ≤ I ^ 8 := by
          have h12 : I ^ 3 * (16 * (2 * t + 1) * 2) ≤ I ^ 3 * I :=
            mul_le_mul_of_nonneg_left hiK (by positivity)
          rw [← pow_succ] at h12
          exact h12.trans (pow_le_pow_right₀ hi1 (by norm_num))
        have h13 : I ≤ I ^ 3 := le_self_pow₀ hi1 (by norm_num)
        have h14 : (far T : ℝ) * (1 / 2) ≤ far T * Real.log 2 :=
          mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
        nlinarith
      rw [h9, eT, ← Real.exp_sub]
      exact Real.exp_le_exp.2 (by linarith)
    simpa using h1.add h2
  have close : ∀ᶠ T in l,
      |(clockLaw ℤ).real {ω | ∀ p, gridHeight η a T t (X p) ω ≤ s p}
        - (tasepRings (n T)).semi (t * (T : ℝ)) (passed (m T) fun p => Z T p) (y T)| ≤ e T := by
    have hZsmall : ∀ᶠ T : Good in l, ∀ p, (Z T p).natAbs ≤ L T ∧ -((M T : ℤ) / 8) ≤ Z T p := by
      refine eventually_all.2 fun p => ?_
      filter_upwards [hval.eventually hC1,
        hval.eventually (hsmall (1 / (16 * (|X p| + 1))) (by positivity))] with T h4 h5
      have hd := hδpos T T.2.1
      have hi1 : 1 ≤ (δ (T : ℝ))⁻¹ := (one_le_inv₀ hd).2 h4.2.1
      have hiK : 16 * (|X p| + 1) ≤ (δ (T : ℝ))⁻¹ := by
        have := abs_nonneg (X p)
        rw [le_inv_comm₀ (by positivity) hd, ← one_div]
        exact h5.2
      set I : ℝ := (δ (T : ℝ))⁻¹ with hI
      have eZ : |(Z T p : ℝ)| ≤ 2 * |X p| * I ^ 2 + 1 := by
        have e' : 2 * X p * ((T : ℝ) / 2) ^ (2 / 3 : ℝ) = 2 * X p * I ^ 2 := by
          rw [hδ2 T T.2.1, hI, inv_pow]
        have f1 := Int.floor_le (2 * X p * I ^ 2)
        have f2 := Int.lt_floor_add_one (2 * X p * I ^ 2)
        have f3 : |2 * X p * I ^ 2| = 2 * |X p| * I ^ 2 := by
          rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg I)]
        have f4 := abs_le.1 f3.le
        simp only [hZ, e']
        rw [abs_le]
        constructor <;> linarith [f4.1, f4.2]
      have hI2 : 1 ≤ I ^ 2 := one_le_pow₀ hi1
      have h6 : 2 * |X p| * I ^ 2 + 1 ≤ I ^ 3 := by
        have h7 : I ^ 2 * (16 * (|X p| + 1)) ≤ I ^ 2 * I :=
          mul_le_mul_of_nonneg_left hiK (by positivity)
        rw [← pow_succ] at h7
        have := mul_nonneg (abs_nonneg (X p)) (sq_nonneg I)
        nlinarith
      have h8 : |(Z T p : ℝ)| ≤ (L T : ℝ) := (eZ.trans h6).trans (Nat.le_ceil _)
      have h9 : ((Z T p).natAbs : ℝ) ≤ (L T : ℝ) := by
        rwa [Nat.cast_natAbs, Int.cast_abs]
      refine ⟨by exact_mod_cast h9, ?_⟩
      have h10 : I ^ 3 * 16 ≤ M T := by
        have h11 : I ^ 3 * 16 ≤ I ^ 3 * I := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := abs_nonneg (X p)
          linarith
        rw [← pow_succ] at h11
        exact (h11.trans (pow_le_pow_right₀ hi1 (by norm_num))).trans (hM8 T T.2.1)
      have h12 : (16 : ℝ) * |(Z T p : ℝ)| ≤ M T := by linarith
      have h13 : 16 * |Z T p| ≤ (M T : ℤ) := by exact_mod_cast h12
      have h14 := neg_abs_le (Z T p)
      omega
    filter_upwards [hZsmall, hval.eventually hcounts, hval.eventually hpos2,
      hval.eventually hC1, hval.eventually hA, hval.eventually ha0] with T hZs hct _ h3 hAT ha0T
    have hd := hδpos T T.2.1
    have hnpos : 0 < n T := lt_of_le_of_lt (Nat.zero_le _) (m T 0).isLt
    obtain ⟨m', hm'⟩ : ∃ m', n T = m' + 1 := ⟨n T - 1, by omega⟩
    set yc : Fin (m' + 1) → ℤ := fun i => y T (Fin.cast hm'.symm i) with hyc
    have hyca : StrictAnti yc := fun i j hij => hya T (by exact hij)
    have tagged : Bridge.Tagged yc (windowed (η T) (M T)) := by
      refine ⟨hyca, fun z _ => ?_⟩
      rw [occ]
      constructor
      · intro hz
        obtain ⟨j, hj⟩ := exists_positions hz
        exact ⟨Fin.cast hm' j, hj⟩
      · rintro ⟨i, rfl⟩
        exact positions_mem _ _ _
    -- the last particle stays far to the left
    have hlast : yc (Fin.last m') + far T ≤ -((M T : ℤ) / 8) := by
      have hb : (yc (Fin.last m') : ℝ) ≤ -(M T : ℝ) / 4 - 2 := by
        set j : Fin (n T) := Fin.cast hm'.symm (Fin.last m') with hj
        have ej : ((j : ℕ) : ℝ) = (n T : ℝ) - 1 := by
          have : (j : ℕ) + 1 = n T := by simp [hj, hm']
          have := congrArg (fun k : ℕ => (k : ℝ)) this
          push_cast at this ⊢
          linarith
        have h4 := (hpart T j).2
        have h5 : (yc (Fin.last m') : ℝ) = heightOf (η T) (a T) (y T j)
            - 2 * (j : ℕ) + (2 * j₀ T - 2 - a T) := by
          change (y T j : ℝ) = _
          rw [h4]
          simp only [hc]
          push_cast
          ring
        have hI1 : 1 ≤ (δ (T : ℝ))⁻¹ := (one_le_inv₀ hd).2 h3.2.1
        have hM1 : (δ (T : ℝ))⁻¹ ≤ M T :=
          (le_self_pow₀ hI1 (by norm_num)).trans (hM8 T T.2.1)
        have h8 : 1 ≤ δ T * M T := by
          have := mul_le_mul_of_nonneg_left hM1 hd.le
          rwa [mul_inv_cancel₀ hd.ne'] at this
        have hyM : |(y T j : ℝ)| ≤ M T := by
          have := (hpart T j).1
          rw [← Int.cast_abs, ← Nat.cast_natAbs]
          exact_mod_cast this
        have h9 : |δ T * heightOf (η T) (a T) (y T j)| ≤ δ T * ((M T : ℝ) / 8) := by
          rw [← hres T T.2.1]
          refine (hAT _).trans ?_
          have e' : |(y T j : ℝ) * δ T ^ 2 / 2| ≤ M T * δ T ^ 2 / 2 := by
            rw [abs_div, abs_mul, abs_two, abs_of_nonneg (sq_nonneg (δ (T : ℝ)))]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hyM (sq_nonneg _))
              two_pos.le
          have t3 : δ T * (8 * A + 8) ≤ 1 := h3.2.2
          have t4 : 16 * A ≤ δ T * M T * 2 := by
            have u1 := mul_le_mul_of_nonneg_right t3
              (show (0 : ℝ) ≤ M T from Nat.cast_nonneg _)
            have u2 : A * 1 ≤ A * (δ T * M T) := mul_le_mul_of_nonneg_left h8 hA0
            have u3 : 0 ≤ δ T * M T := by linarith
            nlinarith
          have t5 : A * (M T * δ T ^ 2 / 2) ≤ δ T * M T / 16 := by
            have e'' : A * (M T * δ T ^ 2 / 2) = (δ T * A) * (δ T * M T / 2) := by ring
            rw [e'']
            have t6 : δ T * A ≤ 1 / 8 := by nlinarith
            have := mul_le_mul_of_nonneg_right t6 (show 0 ≤ δ T * M T / 2 by positivity)
            linarith
          have t7 := mul_le_mul_of_nonneg_left e' hA0
          nlinarith
        have h10 : |(heightOf (η T) (a T) (y T j) : ℝ)| ≤ (M T : ℝ) / 8 := by
          rw [abs_mul, abs_of_pos hd] at h9
          exact le_of_mul_le_mul_left h9 hd
        have h11 : |(a T : ℝ)| ≤ (M T : ℝ) / 8 := by
          have t6 : δ T * A ≤ δ T * ((M T : ℝ) / 8) := by
            have t7 : δ T * A ≤ 1 / 8 := by nlinarith [h3.2.2]
            linarith
          have := ha0T.trans (le_of_mul_le_mul_left t6 hd)
          have t8 : A ≤ (M T : ℝ) / 8 := le_of_mul_le_mul_left t6 hd
          rw [abs_mul, abs_of_pos hd] at ha0T
          have t9 : |(a T : ℝ)| ≤ A * (δ T)⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ hd, mul_comm]
            exact ha0T
          refine t9.trans ?_
          have t10 : A * (δ T)⁻¹ ≤ (δ T)⁻¹ ^ 8 / 8 := by
            have u1 : 8 * A ≤ (δ (T : ℝ))⁻¹ := by
              have : (δ (T : ℝ)) * (8 * A) ≤ 1 := by nlinarith [h3.2.2]
              rw [← one_div, le_div_iff₀ hd, mul_comm]
              exact this
            have u2 : (δ (T : ℝ))⁻¹ * (δ T)⁻¹ ≤ (δ T)⁻¹ ^ 8 := by
              rw [← pow_two]
              exact pow_le_pow_right₀ hI1 (by norm_num)
            have u3 := mul_le_mul_of_nonneg_right u1 (inv_nonneg.2 hd.le)
            nlinarith
          have := hM8 T T.2.1
          linarith
        have h12 := (abs_le.1 h10).2
        have h13 := (abs_le.1 h11).1
        have h14 := hct.2
        have hMbig : (64 : ℝ) ≤ M T := by
          have t3 : 64 ≤ (δ (T : ℝ))⁻¹ ^ 8 := by
            have t4 : 8 ≤ (δ (T : ℝ))⁻¹ := by
              rw [le_inv_comm₀ (by norm_num) hd, ← one_div, le_div_iff₀ (by norm_num)]
              nlinarith [h3.2.2, mul_nonneg hd.le hA0]
            have t5 := pow_le_pow_left₀ (by norm_num) t4 8
            linarith [show (64 : ℝ) ≤ 8 ^ 8 by norm_num]
          exact t3.trans (hM8 T T.2.1)
        rw [h5, ej]
        linarith
      have h15 : (far T : ℝ) < (M T : ℝ) / 8 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h16 : (yc (Fin.last m') : ℝ) + far T ≤ -(M T : ℝ) / 8 - 1 := by linarith
      have h17 : 8 * (yc (Fin.last m') + (far T : ℤ)) ≤ -(M T : ℤ) - 8 := by
        have : (8 : ℝ) * ((yc (Fin.last m') : ℝ) + far T) ≤ -(M T : ℝ) - 8 := by linarith
        exact_mod_cast this
      omega
    set mc : Fin (k + 1) → Fin (m' + 1) := fun p => Fin.cast hm' (m T p) with hmc
    set Ac : Set (Fin (m' + 1) → ℤ) := {x | ∀ p, Z T p ≤ x (mc p)} with hAc
    obtain ⟨Xm, hXm, hlaw, hae⟩ := Bridge.tasep_law hyca tagged
      (mul_nonneg ht.le T.2.1.le) Ac
    obtain ⟨Xf, _, hlawf, haeF⟩ := Bridge.tasep_law hyca tagged (mul_nonneg ht.le T.2.1.le)
      {x | yc (Fin.last m') + far T ≤ x (Fin.last m')}
    -- the semigroups
    have esemi : (tasepRings (n T)).semi (t * (T : ℝ)) (passed (m T) fun p => Z T p) (y T)
        = (tasepRings (m' + 1)).semi (t * (T : ℝ)) (Ac.indicator 1) yc := by
      have key : ∀ (N : ℕ) (h : n T = N), (tasepRings (n T)).semi (t * (T : ℝ))
            (passed (m T) fun p => Z T p) (y T)
          = (tasepRings N).semi (t * (T : ℝ))
              (passed (fun p => Fin.cast h (m T p)) fun p => Z T p)
              (fun i => y T (Fin.cast h.symm i)) := by
        intro N h
        subst h
        rfl
      rw [key _ hm']
      refine congrArg (fun f => (tasepRings (m' + 1)).semi (t * (T : ℝ)) f yc) ?_
      funext x
      rw [indicator_apply]
      rfl
    have nonneg : ∀ f : (Fin (m' + 1) → ℤ) → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
        0 ≤ (tasepRings (m' + 1)).semi (t * (T : ℝ)) f yc := fun f hf =>
      (Rings.semi_mem (R := tasepRings (m' + 1)) (fun _ => zero_le_one)
        (mul_nonneg ht.le T.2.1.le) hf yc).1
    have ind01 : ∀ (B : Set (Fin (m' + 1) → ℤ)) x,
        0 ≤ B.indicator (1 : _ → ℝ) x ∧ B.indicator (1 : _ → ℝ) x ≤ 1 := by
      intro B x
      rw [indicator_apply]
      split_ifs <;> norm_num
    have hfarp : (clockLaw ℤ).real {ω | Xf ω ∈ {x | yc (Fin.last m') + far T ≤ x (Fin.last m')}}
        ≤ Real.exp (t * (T : ℝ)) / 2 ^ far T := by
      rw [measureReal_def, hlawf, ENNReal.toReal_ofReal (nonneg _ (ind01 _))]
      have e' : ({x : Fin (m' + 1) → ℤ | yc (Fin.last m') + far T ≤ x (Fin.last m')}.indicator 1
          : _ → ℝ) = lastPassed (yc (Fin.last m') + far T) := by
        funext x
        rw [indicator_apply]
        rfl
      rw [e']
      exact semi_far_le hyca (far T) (mul_nonneg ht.le T.2.1.le)
    have same : ∀ᵐ ω ∂(clockLaw ℤ), Xf ω = Xm ω := by
      filter_upwards [hae, haeF] with ω h1 h2
      exact tagged_unique h2.1 h1.1
    set bad : Set (Marks ℤ) := {ω | ¬ Bridge.AgreeOn (L T)
        (state (exclusion Bridge.tasep) ω (t * (T : ℝ)) (η T))
        (state (exclusion Bridge.tasep) ω (t * (T : ℝ)) (windowed (η T) (M T)))} with hbad
    set far' : Set (Marks ℤ) :=
      {ω | Xf ω ∈ {x | yc (Fin.last m') + far T ≤ x (Fin.last m')}} with hfar'
    have pbad : (clockLaw ℤ).real bad ≤ 2 * δ T :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (hM T T.2.1).1
    have pX : (clockLaw ℤ).real {ω | Xm ω ∈ Ac}
        = (tasepRings (m' + 1)).semi (t * (T : ℝ)) (Ac.indicator 1) yc := by
      rw [measureReal_def, hlaw, ENNReal.toReal_ofReal (nonneg _ (ind01 _))]
    have iff : ∀ᵐ ω ∂(clockLaw ℤ), ω ∉ bad ∪ far' →
        ((∀ p, gridHeight η a T t (X p) ω ≤ s p) ↔ Xm ω ∈ Ac) := by
      filter_upwards [hae, same] with ω h1 h2 hω
      rw [mem_union, not_or] at hω
      obtain ⟨o1, o2⟩ := hω
      obtain ⟨tg, ct⟩ := h1
      have agree := not_not.1 o1
      have o3 : Xm ω (Fin.last m') < yc (Fin.last m') + far T := by
        have := not_le.1 o2
        rwa [h2] at this
      set S := state (exclusion Bridge.tasep) ω (t * (T : ℝ)) (windowed (η T) (M T)) with hS
      have hXa := tg.1
      set U : Finset ℤ := univ.image (Xm ω) with hU
      have hXlo : Xm ω (Fin.last m') ≤ -((M T : ℤ) / 8) := by omega
      have cardU : ∀ z : ℤ, (U.filter (z ≤ ·)).card = (univ.filter fun i => z ≤ Xm ω i).card := by
        intro z
        rw [hU, filter_image, card_image_of_injective _ hXa.injective]
      have mem : ∀ w, Xm ω (Fin.last m') ≤ w → (S.1 w = true ↔ w ∈ U) := by
        intro w hw
        rw [tg.2 w hw, hU, mem_image]
        exact ⟨fun ⟨i, hi⟩ => ⟨i, mem_univ _, hi⟩, fun ⟨i, _, hi⟩ => ⟨i, hi⟩⟩
      have flux : ((univ.filter fun i => 0 ≤ Xm ω i).card : ℤ) = j₀ T + S.2 := by
        have e1 : {z : ℤ | 0 ≤ z ∧ S.1 z = true} = (U.filter (0 ≤ ·) : Set ℤ) := by
          ext z
          simp only [mem_ofPred_eq, coe_filter]
          constructor
          · rintro ⟨a1, a2⟩
            exact ⟨(mem z (by omega)).1 a2, a1⟩
          · rintro ⟨a1, a2⟩
            exact ⟨a2, (mem z (by omega)).2 a1⟩
        have e2 : {z : ℤ | 0 ≤ z ∧ windowed (η T) (M T) z = true}
            = ((occupied (η T) (M T)).filter (0 ≤ ·) : Set ℤ) := by
          ext z
          simp only [mem_ofPred_eq, coe_filter, occ]
          exact and_comm
        have := ct.2
        rw [e1, e2, ncard_coe_finset, ncard_coe_finset, cardU] at this
        exact this
      have hh' : ∀ p, heightOf (state (exclusion Bridge.tasep) ω (t * (T : ℝ)) (η T)).1
            (a T + 2 * (state (exclusion Bridge.tasep) ω (t * (T : ℝ)) (η T)).2) (Z T p)
          = a T + Z T p + 2 * ((univ.filter fun i => Z T p ≤ Xm ω i).card : ℤ) - 2 * j₀ T := by
        intro p
        have hz := (hZs p).1
        have hz2 := (hZs p).2
        rw [agree.2, ← hS]
        have e1 : heightOf (state (exclusion Bridge.tasep) ω (t * (T : ℝ)) (η T)).1
            (a T + 2 * S.2) (Z T p) = heightOf S.1 (a T + 2 * S.2) (Z T p) := by
          refine Bridge.heightOf_congr (L := (L T : ℝ)) ?_ fun w hw => agree.1 w hw
          rw [← Int.cast_abs, ← Nat.cast_natAbs]
          exact_mod_cast hz
        rw [e1, heightOf_count (lo := Xm ω (Fin.last m')) (U := U) (by omega) (by omega) mem,
          cardU, cardU, flux]
        ring
      refine forall_congr' fun p => ?_
      set N : ℕ := (univ.filter fun i => Z T p ≤ Xm ω i).card with hN
      have emc : ((mc p : ℕ) : ℤ) = q T p + j₀ T := (T.2.2 p).2
      have h3 : Z T p ≤ Xm ω (mc p) ↔ (mc p : ℕ) < N := (lt_card_filter_iff hXa _ _).symm
      have h4 : (mc p : ℕ) < N ↔ ⌈(H T p - a T - Z T p) / 2⌉ ≤ (N : ℤ) - j₀ T := by
        have : q T p = ⌈(H T p - a T - Z T p) / 2⌉ - 1 := rfl
        omega
      have h5 : ⌈(H T p - a T - Z T p) / 2⌉ ≤ (N : ℤ) - j₀ T
          ↔ H T p ≤ a T + Z T p + 2 * (N : ℝ) - 2 * j₀ T := by
        rw [Int.ceil_le]
        push_cast
        constructor <;> intro h <;> linarith
      rw [h3, h4, h5]
      have eg : gridHeight η a T t (X p) ω
          = δ T * (t * (T : ℝ) / 2 - (a T + Z T p + 2 * (N : ℝ) - 2 * j₀ T)) := by
        unfold gridHeight
        have := congrArg (fun z : ℤ => (z : ℝ)) (hh' p)
        push_cast at this
        change δ T * (t * (T : ℝ) / 2 - (heightOf _ _ (Z T p) : ℝ)) = _
        rw [this]
      rw [eg]
      simp only [hH]
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
      constructor
      · intro h
        have := (div_le_div_iff_of_pos_right hd).2 h
        rw [mul_div_cancel_left₀ _ hd.ne'] at this
        linarith
      · intro h
        have h' : t * (T : ℝ) / 2 - (a T + Z T p + 2 * (N : ℝ) - 2 * j₀ T) ≤ s p / δ T := by
          linarith
        rw [le_div_iff₀ hd, mul_comm] at h'
        linarith
    rw [esemi, ← pX]
    have diff : ∀ (E F : Set (Marks ℤ)), (∀ᵐ ω ∂(clockLaw ℤ), ω ∉ bad ∪ far' → (ω ∈ E ↔ ω ∈ F)) →
        (clockLaw ℤ).real E ≤ (clockLaw ℤ).real F + (clockLaw ℤ).real (bad ∪ far') := by
      intro E F hEF
      have : IsProbabilityMeasure (clockLaw ℤ) := by unfold clockLaw; infer_instance
      refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
        (measureReal_union_le _ _)
      filter_upwards [hEF] with ω h1 hω
      by_cases hb : ω ∈ bad ∪ far'
      · exact Or.inr hb
      · exact Or.inl ((h1 hb).1 hω)
    have have_prob : IsProbabilityMeasure (clockLaw ℤ) := by unfold clockLaw; infer_instance
    have tot : (clockLaw ℤ).real (bad ∪ far') ≤ e T :=
      (measureReal_union_le _ _).trans (add_le_add pbad hfarp)
    have d1 := diff {ω | ∀ p, gridHeight η a T t (X p) ω ≤ s p} {ω | Xm ω ∈ Ac} iff
    have d2 := diff {ω | Xm ω ∈ Ac} {ω | ∀ p, gridHeight η a T t (X p) ω ≤ s p}
      (iff.mono fun ω h hω => (h hω).symm)
    rw [abs_le]
    constructor <;> linarith
  have := front.sub (f := fun T : Good => (tasepRings (n T)).semi (t * (T : ℝ))
      (passed (m T) fun p => Z T p) (y T)) (g := fun T : Good =>
    (tasepRings (n T)).semi (t * (T : ℝ)) (passed (m T) fun p => Z T p) (y T)
      - (clockLaw ℤ).real {ω | ∀ p, gridHeight η a T t (X p) ω ≤ s p}) (b := 0) (by
    refine squeeze_zero_norm' (close.mono fun T hT => ?_) he0
    rwa [Real.norm_eq_abs, abs_sub_comm])
  simp only [sub_zero] at this
  refine this.congr fun T => ?_
  simp only [Function.comp]
  ring

set_option maxHeartbeats 1600000 in
/-- **TASEP from every converging start, finitely many points, one time.** -/
theorem everyStartN_one : EveryStartN Bridge.tasep 1 := by
  intro η a _ A hA h₀ hconv κ hκ n t ht _ τ X F
  set g : C(ℝ, ℝ) := -h₀ with hg
  have hτ : ∀ i, τ i = 0 := fun i => Subsingleton.elim _ _
  have ht0 : 0 < t 0 := ht 0
  have hM := (hκ (t 0) ht0).markov
  have emean : pathMeanFrom κ t g (fun r => F (fun i => r (τ i).succ (X i)))
      = ∫ f, F (fun i => f (X i)) ∂(κ (t 0) g) := by
    have einc : increments t 0 = t 0 := by simp [increments]
    unfold pathMeanFrom
    simp only [chainMean]
    rw [einc]
    refine integral_congr_ae (ae_of_all _ fun f => ?_)
    refine congrArg F (funext fun i => ?_)
    rw [hτ i]
    rfl
  rw [emean]
  have e1 : ∀ T, (∫ ω, F (fun i => -scaledHeight (exclusion Bridge.tasep) (drift Bridge.tasep) T ω
        (η T) (a T) (t (τ i)) (X i)) ∂(clockLaw ℤ))
      = ∫ ω, F (fun i => -scaledHeight (exclusion Bridge.tasep) (drift Bridge.tasep) T ω
        (η T) (a T) (t 0) (X i)) ∂(clockLaw ℤ) := by
    intro T
    simp only [hτ]
  change Tendsto (fun T => ∫ ω, F (fun i => -scaledHeight (exclusion Bridge.tasep)
    (drift Bridge.tasep) T ω (η T) (a T) (t (τ i)) (X i)) ∂(clockLaw ℤ)) atTop _
  simp only [e1]
  have hclock : IsProbabilityMeasure (clockLaw ℤ) := by unfold clockLaw; infer_instance
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have e : ∀ v : Fin 0 → ℝ, F v = F Fin.elim0 := fun v => congrArg F (Subsingleton.elim _ _)
    have e2 : ∀ T, (∫ ω, F (fun i => -scaledHeight (exclusion Bridge.tasep) (drift Bridge.tasep)
        T ω (η T) (a T) (t 0) (X i)) ∂(clockLaw ℤ)) = F Fin.elim0 := by
      intro T
      simp only [e, integral_const, probReal_univ, one_smul]
    simp only [e2, e, integral_const, probReal_univ, one_smul]
    exact tendsto_const_nhds
  -- the distinct points, the largest first
  set U : Finset ℝ := univ.image X with hU
  have hUne : U.Nonempty := ⟨X ⟨0, hn⟩, mem_image_of_mem _ (mem_univ _)⟩
  obtain ⟨k, hk⟩ : ∃ k, U.card = k + 1 := ⟨U.card - 1, by have := hUne.card_pos; omega⟩
  set Z : Fin (k + 1) → ℝ := fun p => U.orderEmbOfFin hk (Fin.rev p) with hZ
  have hZa : StrictAnti Z := fun _ _ h => (U.orderEmbOfFin hk).strictMono (Fin.rev_lt_rev.2 h)
  have hidx : ∀ i, ∃ p, Z p = X i := by
    intro i
    have : X i ∈ Set.range (U.orderEmbOfFin hk) := by
      rw [range_orderEmbOfFin]
      exact mem_image_of_mem _ (mem_univ _)
    obtain ⟨j, hj⟩ := this
    exact ⟨Fin.rev j, by simp only [hZ, Fin.rev_rev, hj]⟩
  choose idx hidx using hidx
  obtain ⟨Ω, _, P, W, hP, hW⟩ := exists_standardBM
  have hBM : IsBrownianReal W P := ⟨hW.pre, ae_of_all _ hW.continuous⟩
  have hgrow : LinearGrowth g := by
    refine ⟨A, fun z => ?_⟩
    have h1 : Tendsto (fun T => rescale T 0 (heightOf (η T) (a T)) z) atTop (𝓝 (h₀ z)) :=
      (hconv |z|).tendsto_at ⟨neg_abs_le z, le_abs_self z⟩
    rw [hg, ContinuousMap.neg_apply, abs_neg]
    exact le_of_tendsto h1.abs (hA.mono fun T hT => hT z)
  -- the laws
  set V : ℝ → Marks ℤ → Fin (k + 1) → ℝ := fun T ω p => gridHeight η a T (t 0) (Z p) ω with hV
  have hVm : ∀ T, Measurable (V T) := fun T =>
    Measurable.of_eval fun p => measurable_gridHeight η a T (t 0) (Z p)
  set E : C(ℝ, ℝ) → Fin (k + 1) → ℝ := fun f p => f (Z p) with hE
  have hEm : Measurable E :=
    Measurable.of_eval fun p => (continuous_eval_const (Z p)).measurable
  set μ : ℝ → ProbabilityMeasure (Fin (k + 1) → ℝ) := fun T =>
    ⟨(clockLaw ℤ).map (V T), (Measure.isProbabilityMeasure_map_iff (hVm T).aemeasurable).2 inferInstance⟩ with hμ
  set ν : ProbabilityMeasure (Fin (k + 1) → ℝ) :=
    ⟨(κ (t 0) g).map E, (Measure.isProbabilityMeasure_map_iff hEm.aemeasurable).2 inferInstance⟩ with hν
  have weak : Tendsto μ atTop (𝓝 ν) := by
    refine tendsto_of_cdf μ ν fun s => ?_
    have hm : MeasurableSet {x : Fin (k + 1) → ℝ | ∀ p, x p ≤ s p} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun p => measurableSet_le (measurable_pi_apply p)
        measurable_const
    have e2 : ∀ T, (μ T : Measure (Fin (k + 1) → ℝ)).real {x | ∀ p, x p ≤ s p}
        = (clockLaw ℤ).real {ω | ∀ p, gridHeight η a T (t 0) (Z p) ω ≤ s p} := by
      intro T
      simp only [hμ, ProbabilityMeasure.coe_mk]
      rw [map_measureReal_apply (hVm T) hm]
      rfl
    simp only [e2]
    -- the fixed point at the points in increasing order
    have e3 : (ν : Measure (Fin (k + 1) → ℝ)).real {x | ∀ p, x p ≤ s p}
        = fredholm (k + 1)
          (fun i u j u' => extKernel P W g (t 0) (Z i) u (Z j) u') s := by
      simp only [hν, ProbabilityMeasure.coe_mk]
      rw [map_measureReal_apply hEm hm]
      have hZr : StrictMono fun p : Fin (k + 1) => Z (Fin.rev p) := fun p p' h =>
        hZa (Fin.rev_lt_rev.2 h)
      have f := (hκ (t 0) ht0).fdd g hgrow Ω P W hBM (k + 1) (fun p => Z (Fin.rev p)) hZr
        (fun p => s (Fin.rev p))
      have es : E ⁻¹' {x | ∀ p, x p ≤ s p}
          = {f : C(ℝ, ℝ) | ∀ i, f (Z (Fin.rev i)) ≤ s (Fin.rev i)} := by
        ext f'
        simp only [mem_preimage, mem_ofPred_eq, hE]
        exact ⟨fun h i => h _, fun h p => by simpa only [Fin.rev_rev] using h (Fin.rev p)⟩
      rw [es, measureReal_def, f]
      exact fredholm_reindex Fin.revPerm
        (fun i u j u' => extKernel P W g (t 0) (Z i) u (Z j) u') s
    rw [e3]
    have := tendsto_cdf_heights (P := P) (W := W) hBM η a hA h₀ hconv ht0 (k := k) (X := Z)
      (s := s) hZa
    exact this
  -- from the grid to the interpolated heights
  set H : ℝ → Marks ℤ → Fin (k + 1) → ℝ := fun T ω p =>
    -scaledHeight (exclusion Bridge.tasep) (drift Bridge.tasep) T ω (η T) (a T) (t 0) (Z p) with hH
  have hHm : ∀ T, Measurable (H T) := by
    intro T
    refine Measurable.of_eval fun p => Measurable.neg ?_
    have hc : ∀ x : ℤ, Measurable fun ω : Marks ℤ =>
        (heightOf (state (exclusion Bridge.tasep) ω (t 0 * T / drift Bridge.tasep) (η T)).1
          (a T + 2 * (state (exclusion Bridge.tasep) ω (t 0 * T / drift Bridge.tasep)
            (η T)).2) x : ℝ) := fun x =>
      (measurable_heightOf_state Bridge.tasep (t 0 * T / drift Bridge.tasep) x).comp
        (show Measurable fun ω : Marks ℤ => (((η T, a T) : Config × ℤ), ω) from
          measurable_const.prodMk measurable_id)
    unfold scaledHeight rescale interp
    exact (((hc _).add (measurable_const.mul ((hc _).sub (hc _)))).sub measurable_const).const_mul _
  set μ' : ℝ → ProbabilityMeasure (Fin (k + 1) → ℝ) := fun T =>
    ⟨(clockLaw ℤ).map (H T), (Measure.isProbabilityMeasure_map_iff (hHm T).aemeasurable).2 inferInstance⟩ with hμ'
  have weak' : Tendsto μ' atTop (𝓝 ν) := by
    refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun f ⟨C, hC⟩ ⟨K, hK⟩ => ?_
    have h1 := (tendsto_iff_forall_lipschitz_integral_tendsto.1 weak) f ⟨C, hC⟩ ⟨K, hK⟩
    have hfc : Continuous f := hK.continuous
    have int : ∀ G : Marks ℤ → Fin (k + 1) → ℝ, Measurable G →
        Integrable (fun ω => f (G ω)) (clockLaw ℤ) := by
      intro G hG
      refine Integrable.of_bound (hfc.measurable.comp hG).aestronglyMeasurable (|f 0| + C)
        (ae_of_all _ fun ω => ?_)
      have := hC (G ω) 0
      rw [Real.dist_eq] at this
      rw [Real.norm_eq_abs]
      have t1 := abs_sub_abs_le_abs_sub (f (G ω)) (f 0)
      linarith
    have m1 : ∀ T, ∫ x, f x ∂(μ' T : Measure (Fin (k + 1) → ℝ))
        = ∫ ω, f (H T ω) ∂(clockLaw ℤ) := by
      intro T
      simp only [hμ', ProbabilityMeasure.coe_mk]
      exact integral_map (hHm T).aemeasurable hfc.aestronglyMeasurable
    have m2 : ∀ T, ∫ x, f x ∂(μ T : Measure (Fin (k + 1) → ℝ))
        = ∫ ω, f (V T ω) ∂(clockLaw ℤ) := by
      intro T
      simp only [hμ, ProbabilityMeasure.coe_mk]
      exact integral_map (hVm T).aemeasurable hfc.aestronglyMeasurable
    simp only [m1]
    simp only [m2] at h1
    have hδ0 : Tendsto (fun T : ℝ => (K : ℝ) * (T / 2) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        (tendsto_id.atTop_div_const (two_pos : (0 : ℝ) < 2))).const_mul (K : ℝ)
      simpa using this
    have h2 : Tendsto (fun T => (∫ ω, f (H T ω) ∂(clockLaw ℤ))
        - ∫ ω, f (V T ω) ∂(clockLaw ℤ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hδ0
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [← integral_sub (int _ (hHm T)) (int _ (hVm T))]
      refine (norm_integral_le_of_norm_le_const (C := (K : ℝ) * (T / 2) ^ (-(1 / 3 : ℝ)))
        (ae_of_all _ fun ω => ?_)).trans_eq (by rw [probReal_univ, mul_one])
      rw [← dist_eq_norm]
      refine (hK.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
      refine (dist_pi_le_iff (Real.rpow_nonneg (by positivity) _)).2 fun p => ?_
      rw [Real.dist_eq]
      exact abs_scaledHeight_sub_gridHeight η a hT (t 0) (Z p) ω
    have := h2.add h1
    rw [zero_add] at this
    exact this.congr fun T => sub_add_cancel _ _
  -- the test function on the distinct points
  set G : (Fin (k + 1) → ℝ) →ᵇ ℝ := F.compContinuous
    ⟨fun x i => x (idx i), continuous_pi fun i => continuous_apply _⟩ with hG
  have final := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 weak') G
  have f1 : ∀ T, ∫ x, G x ∂(μ' T : Measure (Fin (k + 1) → ℝ))
      = ∫ ω, F (fun i => -scaledHeight (exclusion Bridge.tasep) (drift Bridge.tasep) T ω
        (η T) (a T) (t 0) (X i)) ∂(clockLaw ℤ) := by
    intro T
    simp only [hμ', ProbabilityMeasure.coe_mk]
    rw [integral_map (hHm T).aemeasurable G.continuous.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    refine congrArg F (funext fun i => ?_)
    change H T ω (idx i) = _
    simp only [hH, hidx]
  have f2 : ∫ x, G x ∂(ν : Measure (Fin (k + 1) → ℝ))
      = ∫ f, F (fun i => f (X i)) ∂(κ (t 0) g) := by
    simp only [hν, ProbabilityMeasure.coe_mk]
    rw [integral_map hEm.aemeasurable G.continuous.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun f => ?_)
    refine congrArg F (funext fun i => ?_)
    change E f (idx i) = _
    simp only [hE, hidx]
  simp only [f1, f2] at final
  exact final

end FiniteRangeExclusion.Tasep
