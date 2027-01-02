/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.General.Invariance
public import FiniteRangeExclusion.Growth.General.RuleLate
public import FiniteRangeExclusion.Donsker.Stationary

/-!
# The rule `L + V`: means on large rings are means over the process on the line
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset Filter
open FiniteRangeExclusion.Growth FiniteRangeExclusion.Growth.Window
open FiniteRangeExclusion.Growth.General
open scoped ENNReal NNReal Topology Nat

namespace FiniteRangeExclusion.Bridge.Dep

variable {m : ℕ} {V : Pattern m → Pattern m → ℝ} {M n : ℕ}
  (c : Fin (n + 1) → ℤ × Lex (Pattern m))

/-- The state of the ring at the cumulative time `s`. -/
noncomputable def ringState (V : Pattern m → Pattern m → ℝ) (R : ℝ) (h : RingHeight (2 * M)) (w : Waits n)
    (s : ℝ) : Config × ℤ :=
  proj (stateAt (accept V c) (ringMove c M) (ringSeen c M) ((generalRule m V).bound * (s * R ^ 3)) h w)

theorem prodAt_plan (R : ℝ) (h : RingHeight (2 * M)) (w : Waits n) {P : List Look}
    (hP : ∀ r ∈ P, ∀ u, 0 ≤ r.test u) (s : ℝ) :
    prodAt (accept V c) (ringMove c M) (ringSeen c M) (generalRule m V).bound h (plan (2 * M) R s P)
        (s * R ^ 3) w =
      ENNReal.ofReal (lookProd R (ringState c V R h w) s P) := by
  induction P generalizing s with
  | nil => simp [plan, prodAt, lookProd]
  | cons r P ih =>
    have e : s * R ^ 3 + r.wait * R ^ 3 = (s + r.wait) * R ^ 3 := by ring
    simp only [plan, prodAt, lookProd]
    rw [e, ih (fun q hq => hP q (List.mem_cons_of_mem r hq))]
    have v : r.value R (s + r.wait) (unroll (stateAt (accept V c) (ringMove c M) (ringSeen c M)
          ((generalRule m V).bound * ((s + r.wait) * R ^ 3)) h w)) =
        lookValue R r (s + r.wait) (ringState c V R h w (s + r.wait)) := by
      unfold Look.value lookValue ringState
      rw [proj_height]
    rw [v]
    refine (ENNReal.ofReal_mul ?_).symm
    exact hP r (List.mem_cons_self ..) _

/-- **A ring mean is an integral over the clocks.** -/
theorem later_eq_integral [NeZero (2 * M)] (hc : IsLoop c M) (hV : Admissible m V)
    {R B : ℝ} (hR : 0 ≤ R) {P : List Look} (hw : ∀ r ∈ P, 0 ≤ r.wait)
    (hm : ∀ r ∈ P, Measurable r.test) (hP : ∀ r ∈ P, ∀ u, 0 ≤ r.test u ∧ r.test u ≤ B)
    (hB : 1 ≤ B) (h : RingHeight (2 * M)) :
    (rulesOf (accept V c) (ringMove c M) (ringSeen c M) (generalRule m V).bound).later
        (plan (2 * M) R 0 P) 1 h =
      ∫ ω, lookProd R (ringState c V R h (pick c ω)) 0 P ∂(clockLaw (Lex (Pattern m))) := by
  have bpos := bound_pos (m := m) (V := V)
  set β := (generalRule m V).bound with hβ
  have β0 : 0 ≤ β := bpos.le
  have ha : ∀ k q, 0 ≤ accept V c k q ∧ accept V c k q ≤ 1 := fun k q =>
    accept_mem c hV (fun k => ((hc.mem (c k)).1 ⟨k, rfl⟩).2) k q
  have hl : ∀ x ∈ plan (2 * M) R 0 P, 0 ≤ x.1 ∧ ∀ y, 0 ≤ x.2 y ∧ x.2 y ≤ B := by
    intro x hx
    obtain ⟨r, hr, s', rfl⟩ := mem_plan hx
    exact ⟨mul_nonneg (hw r hr) (pow_nonneg hR 3), fun y => hP r hr _⟩
  have i := lintegral_walk (accept V c) (ringMove c M) (ringSeen c M) ha β0 hB (g := 1)
    (fun _ => ⟨zero_le_one, hB⟩) _ hl h
  have a := ae_walk_eq_prodAt (accept V c) (ringMove c M) (ringSeen c M) β0 h (plan (2 * M) R 0 P)
    (fun x hx => (hl x hx).1)
  have key : ∫⁻ w, ENNReal.ofReal (lookProd R (ringState c V R h w) 0 P) ∂(waitLaw n) =
      ENNReal.ofReal ((rulesOf (accept V c) (ringMove c M) (ringSeen c M) β).later (plan (2 * M) R 0 P) 1 h) := by
    rw [← i]
    refine lintegral_congr_ae ?_
    filter_upwards [a] with w hw'
    have e := prodAt_plan c (V := V) R h w (fun r hr u => (hP r hr u).1) 0
    rw [zero_mul] at e
    rw [show (1 : RingHeight (2 * M) → ℝ) = 1 from rfl] at hw'
    rw [hw', e]
  have Sm : ∀ s, Measurable fun w : Waits n => ringState c V R h w s := by
    intro s
    letI : MeasurableSpace (RingHeight (2 * M)) := ⊤
    exact (measurable_from_top (f := proj)).comp (measurable_stateAt _ _ _ _ _)
  have Fm := measurable_lookProd (R := R) hm Sm 0
  have nn : ∀ w, 0 ≤ lookProd R (ringState c V R h w) 0 P := fun w =>
    (lookProd_bounds hP (zero_le_one.trans hB) _ _).1
  have later0 := (later_bounds (accept V c) (ringMove c M) (ringSeen c M) (fun k q => (ha k q).1) β0 hB
    (g := 1) (fun _ => ⟨zero_le_one, hB⟩) _ hl h).1
  have e1 : ∫ w, lookProd R (ringState c V R h w) 0 P ∂(waitLaw n) =
      (rulesOf (accept V c) (ringMove c M) (ringSeen c M) β).later (plan (2 * M) R 0 P) 1 h := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ nn) Fm.aestronglyMeasurable, key,
      ENNReal.toReal_ofReal later0]
  have mp := measurePreserving_pick c hc.injective
  rw [← e1, ← mp.map_eq, integral_map mp.measurable.aemeasurable]
  exact Fm.aestronglyMeasurable

theorem runFinite_local (hV : Admissible m V) (ω : Marks (Lex (Pattern m))) (N : ℕ) (t : ℝ) {K : ℕ}
    (hM : N + m ≤ K) {η η' : Config} (h : ∀ y : ℤ, y.natAbs ≤ K → η y = η' y) :
    (∀ y : ℤ, y.natAbs ≤ K → (runFinite (generalRule m V) ω N t η).1 y =
        (runFinite (generalRule m V) ω N t η').1 y) ∧
      (runFinite (generalRule m V) ω N t η).2 = (runFinite (generalRule m V) ω N t η').2 := by
  have mem : ∀ e ∈ (rings (generalRule m V) ω N t).sort (· ≤ ·),
      e.place.natAbs ≤ N ∧ e.type ∈ moveTypes m := by
    intro e he
    rw [Finset.mem_sort] at he
    unfold rings at he
    split at he
    · rw [Set.Finite.mem_toFinset] at he
      exact ⟨he.2.2.1, he.2.2.2⟩
    · simp at he
  unfold runFinite
  revert mem
  generalize (rings (generalRule m V) ω N t).sort (· ≤ ·) = l
  intro mem
  suffices H : ∀ (l : List (Ring (Lex (Pattern m)))), (∀ e ∈ l, e.place.natAbs ≤ N ∧ e.type ∈ moveTypes m) →
      ∀ S T : Config × ℤ, (∀ y : ℤ, y.natAbs ≤ K → S.1 y = T.1 y) → S.2 = T.2 →
      (∀ y : ℤ, y.natAbs ≤ K → (l.foldl (ringStep (generalRule m V) ω) S).1 y =
          (l.foldl (ringStep (generalRule m V) ω) T).1 y) ∧
        (l.foldl (ringStep (generalRule m V) ω) S).2 = (l.foldl (ringStep (generalRule m V) ω) T).2 from
    H l mem (η, 0) (η', 0) h rfl
  intro l
  induction l with
  | nil => exact fun _ S T h1 h2 => ⟨h1, h2⟩
  | cons e l ih =>
    intro mem S T h1 h2
    have he := mem e (List.mem_cons_self ..)
    have sites : ∀ y ∈ (moveSites m e.type).image (fun d => e.place + d), y.natAbs ≤ K := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz
      have := i.isLt
      omega
    have rt : (generalRule m V).rate e.type (fun y => S.1 (e.place + y)) =
        (generalRule m V).rate e.type (fun y => T.1 (e.place + y)) :=
      Growth.General.generalRate_congr hV.one_le fun y _ _ => h1 _ (by omega)
    have eg : gain S.1 ((moveSites m e.type).image (fun d => e.place + d)) =
        gain T.1 ((moveSites m e.type).image (fun d => e.place + d)) := by
      unfold gain
      exact Finset.sum_congr rfl fun y hy => by rw [h1 y (sites y (Finset.mem_filter.1 hy).1)]
    have flip : (generalRule m V).flip e.type = moveSites m e.type := rfl
    refine ih (fun x hx => mem x (List.mem_cons_of_mem e hx)) _ _ ?_ ?_
    · intro y hy
      unfold ringStep
      rw [rt, flip]
      split
      · change flipSites S.1 _ y = flipSites T.1 _ y
        unfold flipSites
        rw [h1 y hy]
      · exact h1 y hy
    · unfold ringStep
      rw [rt, flip]
      split
      · change S.2 + gain S.1 _ = T.2 + gain T.1 _
        rw [eg, h2]
      · exact h2

/-- The state of the ring of length `2 M` at the time `t`, with the clocks of the line. -/
noncomputable def ringAt (V : Pattern m → Pattern m → ℝ)
    (c : Fin (n + 1) → ℤ × Lex (Pattern m)) (h : RingHeight (2 * M))
    (ω : Marks (Lex (Pattern m))) (t : ℝ) : Config × ℤ :=
  proj (stateAt (accept V c) (ringMove c M) (ringSeen c M) ((generalRule m V).bound * t) h
    (pick c ω))

theorem measurable_ringAt [NeZero (2 * M)] (h : RingHeight (2 * M)) (t : ℝ) :
    Measurable fun ω : Marks (Lex (Pattern m)) => ringAt V c h ω t := by
  letI : MeasurableSpace (RingHeight (2 * M)) := ⊤
  exact ((measurable_from_top (f := proj)).comp (measurable_stateAt _ _ _ _ _)).comp
    (measurable_pick c)

/-- The rates of `L + V` are measurable. -/
theorem measurable_rate_general (hV : Admissible m V) (w : Lex (Pattern m)) :
    Measurable ((generalRule m V).rate w) := by
  have e : (generalRule m V).rate w = (fun q : Seen m => generalRate m V w (localCfg q)) ∘
      fun η : Config => fun j : Fin (2 * m + 1) => η (((j : ℕ) : ℤ) - m) := by
    funext η
    refine Growth.General.generalRate_congr hV.one_le fun y a b => ?_
    have h := localCfg_seenAt (fun _ : Fin 1 => ((0 : ℤ), w)) 0 (η, 0) a b
    have h2 : seenAt (fun _ : Fin 1 => ((0 : ℤ), w)) 0 (η, 0) =
        fun j : Fin (2 * m + 1) => η (((j : ℕ) : ℤ) - m) := by
      funext j
      unfold seenAt
      simp only [zero_add]
    rw [h2] at h
    first
      | exact (congrArg η (zero_add y)).symm.trans h.symm
      | exact h.trans (congrArg η (zero_add y))
  rw [e]
  exact (measurable_of_countable _).comp
    (measurable_pi_iff.2 fun j => measurable_pi_apply _)

set_option maxHeartbeats 2000000 in
-- one long estimate with many local definitions
/-- **From the rings to the line.** -/
theorem tendsto_ring_line (hV : Admissible m V) {Φ : (ℝ → Config × ℤ) → ℝ} {T : List ℝ}
    {L Λ : ℝ} (H : LocalFunctional Φ T L Λ) :
    Tendsto (fun M : ℕ =>
      haveI : NeZero (2 * (M + 1)) := ⟨by omega⟩
      ringAverage (2 * (M + 1)) (fun h =>
        ∫ ω, Φ (ringAt V (loopClock m (Nat.succ_pos M)) h ω) ∂(clockLaw (Lex (Pattern m))))) atTop
      (𝓝 (∫ x, Φ (fun t => state (generalRule m V) x.2 t x.1) ∂(fairLaw.prod (clockLaw (Lex (Pattern m)))))) := by
  have Λ0 : 0 ≤ Λ := (H.nonneg fun _ => (fun _ => false, 0)).trans (H.le _)
  -- ring against box
  obtain ⟨C1, c1, h1⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∀ t ∈ T,
      ∀ (M n : ℕ) (c : Fin (n + 1) → ℤ × Lex (Pattern m)), IsLoop c M → N + m + 1 < M → L < M →
        4 * m + 4 < 2 * M → ∀ [NeZero (2 * M)] (h : RingHeight (2 * M)), h.1 0 = 0 →
        clockLaw (Lex (Pattern m)) {ω | ¬ AgreeOn L (runFinite (generalRule m V) ω N t (proj h).1)
          (ringAt V c h ω t)} ≤ ENNReal.ofReal (C * Real.exp (-(N : ℝ) / 2)) := by
    have one : ∀ t ∈ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ (M N n : ℕ) (c : Fin (n + 1) → ℤ × Lex (Pattern m)),
        IsLoop c M → N + m + 1 < M → L < M → 4 * m + 4 < 2 * M → ∀ [NeZero (2 * M)]
        (h : RingHeight (2 * M)), h.1 0 = 0 →
        clockLaw (Lex (Pattern m)) {ω | ¬ AgreeOn L (runFinite (generalRule m V) ω N t (proj h).1)
          (ringAt V c h ω t)} ≤ ENNReal.ofReal (C * Real.exp (-(N : ℝ) / 2)) := by
      intro t ht
      obtain ⟨C, C0, h⟩ := measure_ring_ne (V := V) hV (H.times t ht) L
      exact ⟨C, C0, fun M N n c a b d f _ g g0 => h M N n c a b d f g g0⟩
    choose! C C0 h using one
    refine ⟨(T.map C).sum, List.sum_nonneg fun x hx => ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact C0 y hy
    intro N t ht M n c a b d f _ g g0
    refine (h t ht M N n c a b d f g g0).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le))
    refine List.single_le_sum (fun x hx => ?_) _ (List.mem_map_of_mem ht)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact C0 y hy
  -- line against box
  obtain ⟨C2, c2, h2⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∀ t ∈ T, ∀ η : Config,
      clockLaw (Lex (Pattern m)) {ω | ¬ AgreeOn L (runFinite (generalRule m V) ω N t η)
        (state (generalRule m V) ω t η)} ≤ ENNReal.ofReal (C * Real.exp (-(N : ℝ) / 2)) := by
    have one : ∀ t ∈ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : Config) (N : ℕ),
        clockLaw (Lex (Pattern m)) {ω | ¬ AgreeOn L (runFinite (generalRule m V) ω N t η)
          (state (generalRule m V) ω t η)} ≤ ENNReal.ofReal (C * Real.exp (-(N : ℝ))) := fun t ht =>
      measure_state_ne (V := V) hV (H.times t ht) L
    choose! C C0 h using one
    refine ⟨(T.map C).sum, List.sum_nonneg fun x hx => ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact C0 y hy
    intro N t ht η
    refine (h t ht η N).trans (ENNReal.ofReal_le_ofReal (mul_le_mul ?_ ?_ (Real.exp_pos _).le
      (List.sum_nonneg fun x hx => ?_)))
    · refine List.single_le_sum (fun x hx => ?_) _ (List.mem_map_of_mem ht)
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact C0 y hy
    · refine Real.exp_le_exp.2 ?_
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      linarith
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact C0 y hy
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (T.length : ℝ) := ⟨_, rfl⟩
  have union : ∀ (N : ℕ) (C : ℝ), 0 ≤ C → ∀ E : ℝ → Set (Marks (Lex (Pattern m))),
      (∀ t ∈ T, clockLaw (Lex (Pattern m)) (E t) ≤ ENNReal.ofReal (C * Real.exp (-(N : ℝ) / 2))) →
      clockLaw (Lex (Pattern m)) {ω | ∃ t ∈ T, ω ∈ E t} ≤
        ENNReal.ofReal (K * (C * Real.exp (-(N : ℝ) / 2))) := by
    intro N C C0 E hE
    have e : {ω | ∃ t ∈ T, ω ∈ E t} = ⋃ t ∈ T.toFinset, E t := by
      ext ω; simp
    rw [e]
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (sum_le_card_nsmul _ _ _ fun t ht => hE t (List.mem_toFinset.1 ht)).trans ?_
    rw [nsmul_eq_mul, hK, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    gcongr
    exact List.toFinset_card_le _
  set δ : ℕ → ℝ := fun N => Λ * (K * (C1 * Real.exp (-(N : ℝ) / 2))) with hδ
  set ε : ℕ → ℝ := fun N => Λ * (K * (C2 * Real.exp (-(N : ℝ) / 2))) with hε
  have K0 : 0 ≤ K := by
    rw [hK]
    exact Nat.cast_nonneg _
  set box : ℕ → Config → Marks (Lex (Pattern m)) → ℝ := fun N η ω =>
    Φ (fun t => runFinite (generalRule m V) ω N t η) with hbox
  set line : Config → Marks (Lex (Pattern m)) → ℝ := fun η ω => Φ (fun t => state (generalRule m V) ω t η) with hline
  set G : ℕ → Config → ℝ := fun N η => ∫ ω, box N η ω ∂(clockLaw (Lex (Pattern m))) with hG
  have bj : ∀ N, Measurable fun x : Config × Marks (Lex (Pattern m)) => box N x.1 x.2 := fun N =>
    H.measurable (fun t (x : Config × Marks (Lex (Pattern m))) => runFinite (generalRule m V) x.2 N t x.1) fun t =>
      Donsker.measurable_runFinite _ (measurable_rate_general hV) _ _
  have lj : Measurable fun x : Config × Marks (Lex (Pattern m)) => line x.1 x.2 :=
    H.measurable (fun t (x : Config × Marks (Lex (Pattern m))) => state (generalRule m V) x.2 t x.1) fun t =>
      Donsker.measurable_state _ (measurable_rate_general hV) _
  have bm : ∀ N η, Measurable (box N η) := fun N η => (bj N).comp measurable_prodMk_left
  have lm : ∀ η, Measurable (line η) := fun η => lj.comp measurable_prodMk_left
  have := Donsker.isProbabilityMeasure_fairLaw
  have := Donsker.isProbabilityMeasure_clockLaw (Lex (Pattern m))
  have bnd : ∀ S : ℝ → Config × ℤ, 0 ≤ Φ S ∧ Φ S ≤ Λ := fun S => ⟨H.nonneg S, H.le S⟩
  have ibnd : ∀ {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
      (f : A → ℝ), Measurable f → (∀ a, 0 ≤ f a ∧ f a ≤ Λ) → Integrable f μ := by
    intro A _ μ _ f fm fb
    exact Integrable.of_bound fm.aestronglyMeasurable Λ (ae_of_all _ fun a => by
      rw [Real.norm_of_nonneg (fb a).1]; exact (fb a).2)
  set I : ℝ := ∫ x, line x.1 x.2 ∂(fairLaw.prod (clockLaw (Lex (Pattern m)))) with hI
  have line_box : ∀ N, |I - ∫ η, G N η ∂fairLaw| ≤ ε N := by
    intro N
    have e1 : I = ∫ η, ∫ ω, line η ω ∂(clockLaw (Lex (Pattern m))) ∂fairLaw :=
      integral_prod _ (ibnd _ _ lj fun x => bnd _)
    have i1 : Integrable (fun η => ∫ ω, line η ω ∂(clockLaw (Lex (Pattern m)))) fairLaw :=
      (ibnd (fairLaw.prod (clockLaw (Lex (Pattern m)))) _ lj fun x => bnd _).integral_prod_left
    have i2 : Integrable (G N) fairLaw :=
      (ibnd (fairLaw.prod (clockLaw (Lex (Pattern m)))) _ (bj N) fun x => bnd _).integral_prod_left
    rw [e1, ← integral_sub i1 i2, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := ε N) (ae_of_all _ fun η => ?_)).trans
      (le_of_eq (by simp))
    rw [Real.norm_eq_abs, abs_sub_comm]
    refine abs_integral_sub_le_of_ne (bm N η).aestronglyMeasurable (lm η).aestronglyMeasurable
      (fun ω => bnd _) (fun ω => bnd _) (mul_nonneg K0 (mul_nonneg c2 (Real.exp_pos _).le))
      {ω | ∃ t ∈ T, ω ∈ {ω | ¬ AgreeOn L (runFinite (generalRule m V) ω N t η)
        (state (generalRule m V) ω t η)}}
      (ae_of_all _ fun ω hω => ?_) (union N C2 c2 _ fun t ht => h2 N t ht η)
    refine H.congr _ _ fun t ht => ?_
    by_contra hc
    exact hω ⟨t, ht, hc⟩
  obtain ⟨M0, hM0⟩ := exists_nat_gt L
  have ring_box : ∀ N, 2 * m < N → ∀ M, N + m + 1 + M0 ≤ M →
      |ringAverage (2 * (M + 1)) (fun h =>
            ∫ ω, Φ (ringAt V (loopClock m (Nat.succ_pos M)) h ω) ∂(clockLaw (Lex (Pattern m)))) -
        ringAverage (2 * (M + 1)) (fun h => G N (proj h).1)| ≤ δ N := by
    intro N hN M hM
    haveI : NeZero (2 * (M + 1)) := ⟨by omega⟩
    have hm1 : N + m + 1 < M + 1 := by omega
    have Lm : L < ((M + 1 : ℕ) : ℝ) :=
      hM0.trans (by exact_mod_cast (show M0 < M + 1 by omega))
    set c := loopClock m (Nat.succ_pos M) with hcdef
    have hc : IsLoop c (M + 1) := isLoop m (Nat.succ_pos M)
    have big : 4 * m + 4 < 2 * (M + 1) := by omega
    have each : ∀ h : RingHeight (2 * (M + 1)), h.1 0 = 0 →
        |∫ ω, Φ (ringAt V c h ω) ∂(clockLaw (Lex (Pattern m))) - G N (proj h).1| ≤ δ N := by
      intro h h0
      have rm : Measurable fun ω => Φ (ringAt V c h ω) :=
        H.measurable (fun t ω => ringAt V c h ω t) fun t => measurable_ringAt c h t
      rw [abs_sub_comm]
      refine abs_integral_sub_le_of_ne (bm N _).aestronglyMeasurable rm.aestronglyMeasurable
        (fun ω => bnd _) (fun ω => bnd _) (mul_nonneg K0 (mul_nonneg c1 (Real.exp_pos _).le))
        {ω | ∃ t ∈ T, ω ∈ {ω | ¬ AgreeOn L (runFinite (generalRule m V) ω N t (proj h).1)
          (ringAt V c h ω t)}}
        (ae_of_all _ fun ω hω => ?_)
        (union N C1 c1 _ fun t ht => h1 N t ht _ _ c hc hm1 Lm big h h0)
      refine H.congr _ _ fun t ht => ?_
      by_contra hc'
      exact hω ⟨t, ht, hc'⟩
    exact abs_ringAverage_sub_le _ _ each
  have key : ∀ N, 2 * m < N → ∀ e > 0, ∀ᶠ M : ℕ in atTop,
      |ringAverage (2 * (M + 1)) (fun h =>
            ∫ ω, Φ (ringAt V (loopClock m (Nat.succ_pos M)) h ω) ∂(clockLaw (Lex (Pattern m)))) - I|
        ≤ δ N + ε N + e := by
    intro N hN e he
    have loc : ∀ η η' : Config,
        (∀ y ∈ Finset.Icc (-((N + m + M0 : ℕ) : ℤ)) (N + m + M0 : ℕ), η y = η' y) →
        G N η = G N η' := by
      intro η η' h
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      refine H.congr _ _ fun t _ => ?_
      have r := runFinite_local hV ω N t (K := N + m + M0) (by omega)
        (η := η) (η' := η') fun y hy => h y (Finset.mem_Icc.2 (by omega))
      refine ⟨fun y hy => r.1 y ?_, r.2⟩
      have : |(y : ℝ)| < M0 := hy.trans_lt hM0
      have : |y| < (M0 : ℤ) := by exact_mod_cast this
      rw [abs_lt] at this
      omega
    have t1 := Metric.tendsto_nhds.1 (tendsto_ringAverage loc) e he
    filter_upwards [t1, eventually_ge_atTop (N + m + 1 + M0)] with M a hM
    rw [Real.dist_eq] at a
    have b := ring_box N hN M hM
    have d := line_box N
    rw [abs_sub_comm] at d
    refine (abs_sub_le _ _ _).trans ((add_le_add b ((abs_sub_le _ (∫ η, G N η ∂fairLaw) _).trans
      (add_le_add a.le d))).trans (le_of_eq (by ring)))
  have zero : Tendsto (fun N : ℕ => δ N + ε N) atTop (𝓝 0) := by
    have e : Tendsto (fun N : ℕ => Real.exp (-(N : ℝ) / 2)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      refine Tendsto.atBot_div_const two_pos ?_
      exact tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    have h := (((e.const_mul C1).const_mul K).const_mul Λ).add
      (((e.const_mul C2).const_mul K).const_mul Λ)
    simpa only [mul_zero, add_zero] using h
  refine Metric.tendsto_nhds.2 fun a ha => ?_
  obtain ⟨N, hN, hs⟩ := ((eventually_gt_atTop (2 * m)).and
    (zero.eventually_lt_const (show (0 : ℝ) < a / 2 by positivity))).exists
  filter_upwards [key N hN (a / 4) (by positivity)] with M hM
  rw [Real.dist_eq]
  exact hM.trans_lt (by linarith)

/-- The product of looks is a local functional of the states. -/
theorem localFunctional_looks {R B : ℝ} (hR : 0 ≤ R) {P : List Look}
    (hw : ∀ r ∈ P, 0 ≤ r.wait) (hm : ∀ r ∈ P, Measurable r.test)
    (hP : ∀ r ∈ P, ∀ u, 0 ≤ r.test u ∧ r.test u ≤ B) (hB : 0 ≤ B) :
    LocalFunctional (fun S => lookProd R (fun s => S (s * R ^ 3)) 0 P)
      ((timesOf 0 P).map fun s => s * R ^ 3)
      (P.map fun r => |((r.site R : ℤ) : ℝ)|).sum (B ^ P.length) := by
  have hLs : ∀ r ∈ P, |((r.site R : ℤ) : ℝ)| ≤ (P.map fun r => |((r.site R : ℤ) : ℝ)|).sum := by
    intro r hr
    refine List.single_le_sum (fun x hx => ?_) _ (List.mem_map_of_mem hr)
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
    exact abs_nonneg _
  refine ⟨fun S => (lookProd_bounds hP hB _ _).1, fun S => (lookProd_bounds hP hB _ _).2,
    fun S S' h => ?_, fun S hS => ?_, fun t ht => ?_⟩
  · exact lookProd_congr hLs fun s hs => h _ (List.mem_map_of_mem hs)
  · exact measurable_lookProd hm (S := fun s a => S (s * R ^ 3) a) (fun s => hS _) 0
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact mul_nonneg (timesOf_nonneg hw le_rfl s hs) (pow_nonneg hR 3)

/-! ## Comparison with the generator on the ring -/

set_option maxHeartbeats 2000000 in
/-- Rings with the same generator have the same semigroup. -/
theorem semi_of_gen {Ω I J : Type*} [Fintype I] [Fintype J] (A : Rings Ω I) (B : Rings Ω J)
    (hg : A.gen = B.gen) {f : Ω → ℝ} {K : ℝ} (hf : ∀ x, |f x| ≤ K) (t : ℝ) :
    A.semi t f = B.semi t f := by
  funext x
  have hA : A.once = (A.total - B.total) • (1 : Module.End ℝ (Ω → ℝ)) + B.once := by
    have h := hg
    rw [A.gen_eq, B.gen_eq] at h
    calc A.once = A.total • (1 : Module.End ℝ (Ω → ℝ)) +
          ((-A.total) • (1 : Module.End ℝ (Ω → ℝ)) + A.once) := by
            module
      _ = (A.total - B.total) • (1 : Module.End ℝ (Ω → ℝ)) + B.once := by
            rw [h]
            module
  have tameA : A.Tame f := Rings.tame_of_bounded hf
  have tameB : B.Tame f := Rings.tame_of_bounded hf
  have series : ∀ {L : Type*} [Fintype L] (C : Rings Ω L), C.Tame f →
      HasSum (fun k : ℕ => t ^ k / (k ! : ℝ) * (C.once ^ k) f x)
        (Real.exp (t * C.total) * C.semi t f x) := by
    intro L _ C tame
    have := (Rings.hasSum_semi_once tame t x).mul_left (Real.exp (t * C.total))
    refine this.congr_fun fun k => ?_
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  obtain ⟨C, D, _, _, hb⟩ := tameB x
  have h2 := Rings.hasSum_exp_add (Rings.abs_once_pow_le hb) (series B tameB) (A.total - B.total)
  rw [← hA] at h2
  have h3 := (series A tameA).unique h2
  rw [← mul_assoc, ← Real.exp_add] at h3
  have e : (A.total - B.total) * t + t * B.total = t * A.total := by ring
  rw [e] at h3
  exact mul_left_cancel₀ (Real.exp_pos _).ne' h3

theorem gen_rulesOf [NeZero (2 * M)] (hc : IsLoop c M) (hV : Admissible m V)
    (hmM : 4 * m + 4 < 2 * M) :
    (windowRings (2 * M) (ruleK V)).gen =
      (rulesOf (accept V c) (ringMove c M) (ringSeen c M) (generalRule m V).bound).gen := by
  have hm := hV.one_le
  refine LinearMap.ext fun G => funext fun h => ?_
  rw [window_gen_eq hV hmM,
    ← sum_loop c hc (fun x w => generalRate m V w (seen h x) * (G (moveH x w h) - G h)),
    Rings.gen_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_eq_single (ringSeen c M k h)]
  · change _ = (generalRule m V).bound * accept V c k (ringSeen c M k h) *
      (G (if ringSeen c M k h = ringSeen c M k h then ringMove c M k h else h) - G h)
    rw [if_pos rfl]
    unfold accept
    rw [mul_div_cancel₀ _ (bound_pos (V := V)).ne']
    congr 1
    refine generalRate_congr hm fun y a b => ?_
    rw [seen_eq_proj]
    exact (localCfg_seenAt c k (proj h) a b).symm
  · intro q _ hq
    change _ * (G (if ringSeen c M k h = q then ringMove c M k h else h) - G h) = 0
    rw [if_neg (Ne.symm hq), sub_self, mul_zero]
  · exact fun x => absurd (Finset.mem_univ _) x

/-- **A mean of looks on the ring is an integral over the clocks.** -/
theorem meanOf_eq [NeZero (2 * M)] (hc : IsLoop c M) (hV : Admissible m V)
    (hmM : 4 * m + 4 < 2 * M) {R B : ℝ} (hR : 0 ≤ R) {P : List Look} (hw : ∀ r ∈ P, 0 ≤ r.wait)
    (hm : ∀ r ∈ P, Measurable r.test) (hP : ∀ r ∈ P, ∀ u, 0 ≤ r.test u ∧ r.test u ≤ B)
    (hB : 1 ≤ B) :
    Window.Local.meanOf (2 * M) (windowRings (2 * M) (ruleK V)) R P =
      ringAverage (2 * M) (fun h =>
        ∫ ω, lookProd R (ringState c V R h (pick c ω)) 0 P ∂(clockLaw (Lex (Pattern m)))) := by
  set A := windowRings (2 * M) (ruleK V) with hA
  set T := rulesOf (accept V c) (ringMove c M) (ringSeen c M) (generalRule m V).bound with hT
  have hl : ∀ x ∈ plan (2 * M) R 0 P, 0 ≤ x.1 ∧ ∀ y, 0 ≤ x.2 y ∧ x.2 y ≤ B := by
    intro x hx
    obtain ⟨r, hr, s', rfl⟩ := mem_plan hx
    exact ⟨mul_nonneg (hw r hr) (pow_nonneg hR 3), fun y => hP r hr _⟩
  have ha : ∀ k q, 0 ≤ accept V c k q := fun k q => (accept_mem c hV (fun k => ((hc.mem (c k)).1 ⟨k, rfl⟩).2) k q).1
  have same : ∀ l : List (ℝ × (RingHeight (2 * M) → ℝ)),
      (∀ x ∈ l, 0 ≤ x.1 ∧ ∀ y, 0 ≤ x.2 y ∧ x.2 y ≤ B) → A.later l 1 = T.later l 1 := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons q l ih =>
      intro hl
      have hl' := fun x hx => hl x (List.mem_cons_of_mem q hx)
      have hq := (hl q (List.mem_cons_self ..)).2
      change A.semi q.1 (fun x => q.2 x * A.later l 1 x) =
        T.semi q.1 (fun x => q.2 x * T.later l 1 x)
      rw [ih hl']
      refine semi_of_gen A T (gen_rulesOf c hc hV hmM) (K := B * B ^ (l.length + 1))
        (fun x => ?_) _
      have b := later_bounds (accept V c) (ringMove c M) (ringSeen c M) ha
        (bound_pos (V := V)).le hB (g := 1) (fun _ => ⟨zero_le_one, hB⟩) l hl' x
      rw [abs_of_nonneg (mul_nonneg (hq x).1 b.1)]
      exact mul_le_mul (hq x).2 b.2 b.1 (zero_le_one.trans hB)
  change _ * _ = _ * _
  congr 1
  refine tsum_congr fun h => ?_
  split
  · change A.later (plan (2 * M) R 0 P) 1 h = _
    rw [same _ hl, later_eq_integral c hc hV hR hw hm hP hB h]
  · rfl

/-- **The mean on the line is the mean over the process.** -/
theorem lineOf_eq (hV : Admissible m V) {R B : ℝ} (hR : 0 ≤ R) {P : List Look}
    (hw : ∀ r ∈ P, 0 ≤ r.wait) (hm : ∀ r ∈ P, Measurable r.test)
    (hP : ∀ r ∈ P, ∀ u, 0 ≤ r.test u ∧ r.test u ≤ B) (hB : 1 ≤ B) :
    Window.Local.lineOf (ruleK V) R P =
      ∫ x, lookProd R (fun s => state (generalRule m V) x.2 (s * R ^ 3) x.1) 0 P
        ∂(fairLaw.prod (clockLaw (Lex (Pattern m)))) := by
  have t1 := tendsto_ring_line hV (localFunctional_looks hR hw hm hP (zero_le_one.trans hB))
  have t2 : Tendsto (fun M : ℕ =>
      haveI : NeZero (2 * (M + 1)) := ⟨by omega⟩
      Window.Local.meanOf (2 * (M + 1)) (windowRings (2 * (M + 1)) (ruleK V)) R P) atTop
      (𝓝 (Window.Local.lineOf (ruleK V) R P)) := by
    refine Metric.tendsto_atTop.2 fun e he => ?_
    obtain ⟨N₀, h⟩ := Window.Local.lineOf_spec (ruleK_nonneg hV) (B := B) (P := P)
      (fun r hr => ⟨hw r hr, fun u => by
        rw [abs_of_nonneg (hP r hr u).1]; exact (hP r hr u).2⟩) hR (half_pos he)
    refine ⟨N₀, fun M hM => ?_⟩
    haveI : NeZero (2 * (M + 1)) := ⟨by omega⟩
    rw [Real.dist_eq]
    exact (h (2 * (M + 1)) (by omega) (even_two_mul _)).trans_lt (half_lt_self he)
  refine tendsto_nhds_unique t2 (t1.congr' ?_)
  filter_upwards [eventually_ge_atTop (2 * m + 2)] with M hM
  haveI : NeZero (2 * (M + 1)) := ⟨by omega⟩
  exact (meanOf_eq (loopClock m (Nat.succ_pos M)) (isLoop m (Nat.succ_pos M)) hV (by omega)
    hR hw hm hP hB).symm

end FiniteRangeExclusion.Bridge.Dep
