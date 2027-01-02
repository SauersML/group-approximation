/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Bridge.Uniform
public import FiniteRangeExclusion.Bridge.Walk
public import FiniteRangeExclusion.Donsker.Measurable
public import FiniteRangeExclusion.Growth.Window.OnLine

/-!
# The mean on the line is a mean over the Harris process

`lineProduct_eq`: the limit of the ring means, `lineProduct`, is the expectation of the product of
the looks of the process `state` of the challenge, started from fair coins.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset Filter
open FiniteRangeExclusion.Growth FiniteRangeExclusion.Growth.Window
open scoped ENNReal NNReal Topology

namespace FiniteRangeExclusion.Bridge

variable {p : ℤ →₀ ℝ≥0}

/-- The value of a look at the cumulative time `s`, for the state `S`. -/
noncomputable def lookValue (R : ℝ) (r : Look) (s : ℝ) (S : Config × ℤ) : ℝ :=
  r.test (((heightOf S.1 (2 * S.2) (r.site R) : ℝ) - s * R ^ 3 / 2) / R)

/-- The product of the looks `P` for the states `S s` at the cumulative times `s`. -/
noncomputable def lookProd (R : ℝ) (S : ℝ → Config × ℤ) : ℝ → List Look → ℝ
  | _, [] => 1
  | s, r :: P => lookValue R r (s + r.wait) (S (s + r.wait)) * lookProd R S (s + r.wait) P

/-- The cumulative times of the looks. -/
def timesOf : ℝ → List Look → List ℝ
  | _, [] => []
  | s, r :: P => (s + r.wait) :: timesOf (s + r.wait) P

theorem timesOf_nonneg {P : List Look} (hP : ∀ r ∈ P, 0 ≤ r.wait) {s : ℝ} (hs : 0 ≤ s) :
    ∀ t ∈ timesOf s P, 0 ≤ t := by
  induction P generalizing s with
  | nil => simp [timesOf]
  | cons r P ih =>
    have h0 : 0 ≤ s + r.wait := add_nonneg hs (hP r (List.mem_cons_self ..))
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h0
    · exact ih (fun q hq => hP q (List.mem_cons_of_mem r hq)) h0 t ht

theorem lookProd_bounds {R B : ℝ} {P : List Look} (hP : ∀ r ∈ P, ∀ u, 0 ≤ r.test u ∧ r.test u ≤ B)
    (hB : 0 ≤ B) (S : ℝ → Config × ℤ) (s : ℝ) :
    0 ≤ lookProd R S s P ∧ lookProd R S s P ≤ B ^ P.length := by
  induction P generalizing s with
  | nil => simp [lookProd]
  | cons r P ih =>
    have h := hP r (List.mem_cons_self ..)
      (((heightOf (S (s + r.wait)).1 (2 * (S (s + r.wait)).2) (r.site R) : ℝ) -
        (s + r.wait) * R ^ 3 / 2) / R)
    have h' := ih (fun q hq => hP q (List.mem_cons_of_mem r hq)) (s + r.wait)
    refine ⟨mul_nonneg h.1 h'.1, ?_⟩
    rw [List.length_cons, pow_succ']
    exact mul_le_mul h.2 h'.2 h'.1 hB

theorem heightOf_congr {η η' : Config} {a x : ℤ} {L : ℝ} (hx : |(x : ℝ)| ≤ L)
    (h : ∀ y : ℤ, |(y : ℝ)| ≤ L → η y = η' y) : heightOf η a x = heightOf η' a x := by
  have key : ∀ y : ℤ, |y| ≤ |x| → η y = η' y := by
    intro y hy
    refine h y (le_trans ?_ hx)
    exact_mod_cast hy
  unfold heightOf
  split
  · refine congrArg (a + ·) (Finset.sum_congr rfl fun y hy => ?_)
    rw [Finset.mem_Ico] at hy
    rw [key y (by rw [abs_of_nonneg hy.1]; exact hy.2.le.trans (le_abs_self x))]
  · refine congrArg (a - ·) (Finset.sum_congr rfl fun y hy => ?_)
    rw [Finset.mem_Ico] at hy
    rw [key y (by rw [abs_of_neg hy.2, abs_of_neg (by omega : x < 0)]; omega)]

theorem lookProd_congr {R L : ℝ} {P : List Look} (hL : ∀ r ∈ P, |((r.site R : ℤ) : ℝ)| ≤ L)
    {S S' : ℝ → Config × ℤ} {s : ℝ} (h : ∀ t ∈ timesOf s P, AgreeOn L (S t) (S' t)) :
    lookProd R S s P = lookProd R S' s P := by
  induction P generalizing s with
  | nil => rfl
  | cons r P ih =>
    have h0 := h (s + r.wait) (List.mem_cons_self ..)
    simp only [lookProd]
    rw [ih (fun q hq => hL q (List.mem_cons_of_mem r hq))
      (fun t ht => h t (List.mem_cons_of_mem _ ht))]
    unfold lookValue
    rw [heightOf_congr (hL r (List.mem_cons_self ..)) h0.1, h0.2]

theorem measurable_heightOf (x : ℤ) :
    Measurable fun S : Config × ℤ => (heightOf S.1 (2 * S.2) x : ℝ) := by
  have hs : ∀ y : ℤ, Measurable fun S : Config × ℤ => stepOf (S.1 y) := fun y =>
    (measurable_of_countable (fun b : Bool => stepOf b)).comp ((measurable_pi_apply y).comp measurable_fst)
  have ha : Measurable fun S : Config × ℤ => 2 * S.2 :=
    (measurable_of_countable (fun z : ℤ => 2 * z)).comp measurable_snd
  refine (measurable_of_countable (α := ℤ) (fun z : ℤ => (z : ℝ))).comp ?_
  unfold heightOf
  split
  · exact ha.add (Finset.measurable_sum _ fun y _ => hs y)
  · exact ha.sub (Finset.measurable_sum _ fun y _ => hs y)

theorem measurable_lookProd {A : Type*} [MeasurableSpace A] {R : ℝ} {P : List Look}
    (hP : ∀ r ∈ P, Measurable r.test) {S : ℝ → A → Config × ℤ} (hS : ∀ t, Measurable (S t))
    (s : ℝ) : Measurable fun a => lookProd R (fun t => S t a) s P := by
  induction P generalizing s with
  | nil => exact measurable_const
  | cons r P ih =>
    refine Measurable.mul ?_ (ih (fun q hq => hP q (List.mem_cons_of_mem r hq)) _)
    exact (hP r (List.mem_cons_self ..)).comp
      ((((measurable_heightOf _).comp (hS _)).sub_const _).div_const _)

/-! ## Two integrals that differ rarely -/

theorem abs_integral_sub_le_of_ne {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {F G : A → ℝ} {M δ : ℝ} (hF : AEStronglyMeasurable F μ)
    (hG : AEStronglyMeasurable G μ) (bF : ∀ a, 0 ≤ F a ∧ F a ≤ M) (bG : ∀ a, 0 ≤ G a ∧ G a ≤ M)
    (hδ : 0 ≤ δ) (E : Set A) (hE : ∀ᵐ a ∂μ, a ∉ E → F a = G a) (h : μ E ≤ ENNReal.ofReal δ) :
    |∫ a, F a ∂μ - ∫ a, G a ∂μ| ≤ M * δ := by
  have M0 : 0 ≤ M := by
    obtain ⟨a⟩ : Nonempty A := nonempty_of_isProbabilityMeasure μ
    exact (bF a).1.trans (bF a).2
  have iF : Integrable F μ := Integrable.of_bound hF M (ae_of_all _ fun a => by
    rw [Real.norm_of_nonneg (bF a).1]; exact (bF a).2)
  have iG : Integrable G μ := Integrable.of_bound hG M (ae_of_all _ fun a => by
    rw [Real.norm_of_nonneg (bG a).1]; exact (bG a).2)
  set E' := toMeasurable μ E with hE'
  rw [← integral_sub iF iG]
  have le : ∀ᵐ a ∂μ, ‖F a - G a‖ ≤ E'.indicator (fun _ => M) a := by
    filter_upwards [hE] with a ha
    by_cases c : a ∈ E'
    · rw [indicator_of_mem c, Real.norm_eq_abs, abs_le]
      have := bF a
      have := bG a
      exact ⟨by linarith, by linarith⟩
    · rw [indicator_of_notMem c, ha fun m => c (subset_toMeasurable _ _ m), sub_self, norm_zero]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_const M).indicator
    (measurableSet_toMeasurable _ _)) le).trans ?_
  rw [integral_indicator_const _ (measurableSet_toMeasurable _ _), smul_eq_mul, mul_comm,
    measureReal_def]
  refine mul_le_mul_of_nonneg_left ?_ M0
  refine ENNReal.toReal_le_of_le_ofReal hδ ?_
  rw [measure_toMeasurable]
  exact h

theorem measure_exists_le {A : Type*} [MeasurableSpace A] {μ : Measure A} (T : List ℝ)
    (E : ℝ → ℕ → Set A)
    (h : ∀ t ∈ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, μ (E t N) ≤ ENNReal.ofReal (C * Real.exp (-(N : ℝ) / 2))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, μ {a | ∃ t ∈ T, a ∈ E t N} ≤
      ENNReal.ofReal (C * Real.exp (-(N : ℝ) / 2)) := by
  induction T with
  | nil => exact ⟨0, le_rfl, fun N => by simp⟩
  | cons t T ih =>
    obtain ⟨C1, c1, h1⟩ := h t (List.mem_cons_self ..)
    obtain ⟨C2, c2, h2⟩ := ih fun u hu => h u (List.mem_cons_of_mem t hu)
    refine ⟨C1 + C2, add_nonneg c1 c2, fun N => ?_⟩
    have e : {a | ∃ u ∈ t :: T, a ∈ E u N} = E t N ∪ {a | ∃ u ∈ T, a ∈ E u N} := by
      ext a; simp
    rw [e, add_mul, ENNReal.ofReal_add (mul_nonneg c1 (Real.exp_pos _).le)
      (mul_nonneg c2 (Real.exp_pos _).le)]
    exact (measure_union_le _ _).trans (add_le_add (h1 N) (h2 N))

/-! ## The ring means -/

theorem semi_reindex {Ω I J : Type*} [Fintype I] [Fintype J] (A : Rings Ω I) (B : Rings Ω J)
    (e : I ≃ J) (hr : ∀ i, B.rate (e i) = A.rate i) (hm : ∀ i, B.move (e i) = A.move i)
    (t : ℝ) (f : Ω → ℝ) : B.semi t f = A.semi t f := by
  funext x
  have tot : B.total = A.total := by
    unfold Rings.total
    rw [← e.sum_comp]
    exact sum_congr rfl fun i _ => hr i
  unfold Rings.semi
  rw [← (Equiv.listEquivOfEquiv e).tsum_eq]
  refine tsum_congr fun l => ?_
  have h1 : Equiv.listEquivOfEquiv e l = l.map e := rfl
  have h2 : (l.map e).map B.rate = l.map A.rate := by
    rw [List.map_map]
    exact List.map_congr_left fun i _ => hr i
  have h3 : B.run x (l.map e) = A.run x l := by
    unfold Rings.run
    rw [List.foldl_map]
    congr 1
    funext y i
    rw [hm]
  unfold Rings.weight
  rw [h1, tot, h2, List.length_map, h3]

theorem later_reindex {Ω I J : Type*} [Fintype I] [Fintype J] (A : Rings Ω I) (B : Rings Ω J)
    (e : I ≃ J) (hr : ∀ i, B.rate (e i) = A.rate i) (hm : ∀ i, B.move (e i) = A.move i)
    (l : List (ℝ × (Ω → ℝ))) (g : Ω → ℝ) : B.later l g = A.later l g := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    change B.semi q.1 _ = A.semi q.1 _
    rw [ih, semi_reindex A B e hr hm]

theorem proj_height {m : ℕ} (y : RingHeight (2 * m)) (x : ℤ) :
    unroll y x = heightOf (proj y).1 (2 * (proj y).2) x := by
  have even0 : 2 * (proj y).2 = unroll y 0 := by
    have h := y.2.1
    rw [unroll_apply, Int.cast_zero]
    change 2 * (y.1 0 / 2) = y.1 0
    obtain ⟨k, hk⟩ := h
    omega
  have step : ∀ z : ℤ, unroll y (z + 1) = unroll y z + stepOf ((proj y).1 z) := by
    intro z
    have h := y.2.2 (z : ZMod (2 * m))
    simp only [unroll_apply, proj, Int.cast_add, Int.cast_one, stepOf, decide_eq_true_eq]
    by_cases d : Loops.Down y.1 (z : ZMod (2 * m))
    · rw [if_pos d]
      unfold Loops.Down at d
      omega
    · rw [if_neg d]
      unfold Loops.Down at d
      omega
  have up : ∀ n : ℕ, unroll y n = unroll y 0 + ∑ z ∈ Finset.Ico (0 : ℤ) n, stepOf ((proj y).1 z) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : Finset.Ico (0 : ℤ) ((n + 1 : ℕ) : ℤ) = insert (n : ℤ) (Finset.Ico (0 : ℤ) n) := by
        ext z
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [e, Finset.sum_insert (by simp), Nat.cast_add, Nat.cast_one, step, ih]
      ring
  have down : ∀ n : ℕ, unroll y (-(n : ℤ)) =
      unroll y 0 - ∑ z ∈ Finset.Ico (-(n : ℤ)) 0, stepOf ((proj y).1 z) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : Finset.Ico (-((n + 1 : ℕ) : ℤ)) 0 =
          insert (-((n + 1 : ℕ) : ℤ)) (Finset.Ico (-(n : ℤ)) 0) := by
        ext z
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have s := step (-((n + 1 : ℕ) : ℤ))
      have e' : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
      rw [e'] at s
      rw [e, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
      omega
  unfold heightOf
  rw [even0]
  split
  case isTrue h =>
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact up n
  case isFalse h =>
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ -x by omega)
    have : x = -(n : ℤ) := by omega
    rw [this]
    exact down n

variable {n : ℕ} {m : ℕ} (c : Fin (n + 1) → ℤ × ℤ)

/-- The clocks of a numbering of the ring, as clocks of the ring rule. -/
noncomputable def loopEquiv [NeZero (2 * m)] (hc : IsLoop c p m) (q : ℤ →₀ ℝ)
    (hq : q.support = p.support) : Fin (n + 1) ≃ ZMod (2 * m) × q.support := by
  refine Equiv.ofBijective (fun k => (((c k).1 : ZMod (2 * m)),
    ⟨(c k).2, hq.symm ▸ ((hc.mem (c k)).1 ⟨k, rfl⟩).2⟩)) ⟨fun a b h => ?_, fun z => ?_⟩
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun w => (w.2 : ℤ)) h
    have a1 := ((hc.mem (c a)).1 ⟨a, rfl⟩).1
    have b1 := ((hc.mem (c b)).1 ⟨b, rfl⟩).1
    refine hc.injective (Prod.ext ?_ h2)
    rw [← rep_of_mem a1.1 a1.2, ← rep_of_mem b1.1 b1.2]
    exact rep_congr h1
  · obtain ⟨i, v⟩ := z
    have m0 : 0 < m := by
      have := NeZero.ne (2 * m)
      omega
    have r : -(m : ℤ) ≤ rep m i.val ∧ rep m i.val < m := by
      unfold rep
      have h1 := Int.emod_nonneg ((i.val : ℤ) + m) (b := ((2 * m : ℕ) : ℤ)) (by omega)
      have h2 := Int.emod_lt_of_pos ((i.val : ℤ) + m) (b := ((2 * m : ℕ) : ℤ)) (by omega)
      omega
    obtain ⟨k, hk⟩ := (hc.mem (rep m i.val, (v : ℤ))).2 ⟨r, hq ▸ v.2⟩
    refine ⟨k, Prod.ext ?_ (Subtype.ext ?_)⟩
    · change (((c k).1 : ℤ) : ZMod (2 * m)) = i
      rw [hk]
      change ((rep m i.val : ℤ) : ZMod (2 * m)) = i
      rw [rep_cast, Int.cast_natCast, ZMod.natCast_zmod_val]
    · change (c k).2 = v
      rw [hk]

/-- The state of the ring at the cumulative time `s`. -/
noncomputable def ringState (p : ℤ →₀ ℝ≥0) (d R : ℝ) (h : RingHeight (2 * m)) (w : Waits n)
    (s : ℝ) : Config × ℤ :=
  proj (stateAt (accept c p) (ringMove c m) ((exclusion p).bound * (s * R ^ 3 / d)) h w)

theorem prodAt_plan (d R : ℝ) (h : RingHeight (2 * m)) (w : Waits n) {P : List Look}
    (hP : ∀ r ∈ P, ∀ u, 0 ≤ r.test u) (s : ℝ) :
    prodAt (accept c p) (ringMove c m) ((exclusion p).bound / d) h (plan (2 * m) R s P)
        (s * R ^ 3) w =
      ENNReal.ofReal (lookProd R (ringState c p d R h w) s P) := by
  induction P generalizing s with
  | nil => simp [plan, prodAt, lookProd]
  | cons r P ih =>
    have e : s * R ^ 3 + r.wait * R ^ 3 = (s + r.wait) * R ^ 3 := by ring
    have et : (exclusion p).bound / d * ((s + r.wait) * R ^ 3) =
        (exclusion p).bound * ((s + r.wait) * R ^ 3 / d) := by ring
    simp only [plan, prodAt, lookProd]
    rw [e, ih (fun q hq => hP q (List.mem_cons_of_mem r hq)), et]
    have v : r.value R (s + r.wait) (unroll (stateAt (accept c p) (ringMove c m)
          ((exclusion p).bound * ((s + r.wait) * R ^ 3 / d)) h w)) =
        lookValue R r (s + r.wait) (ringState c p d R h w (s + r.wait)) := by
      unfold Look.value lookValue ringState
      rw [proj_height]
    rw [v]
    refine (ENNReal.ofReal_mul ?_).symm
    exact hP r (List.mem_cons_self ..) _

/-- **A ring mean is an integral over the clocks.** -/
theorem later_eq_integral [NeZero (2 * m)] (hc : IsLoop c p m) (hp : p.support.Nonempty)
    {d : ℝ} (hd : 0 < d) {q : ℤ →₀ ℝ} (hq : ∀ v, q v = p v / d) {R B : ℝ} (hR : 0 ≤ R)
    {P : List Look} (hw : ∀ r ∈ P, 0 ≤ r.wait) (hm : ∀ r ∈ P, Measurable r.test)
    (hP : ∀ r ∈ P, ∀ u, 0 ≤ r.test u ∧ r.test u ≤ B) (hB : 1 ≤ B) (h : RingHeight (2 * m)) :
    (exclusionRings (2 * m) q).later (plan (2 * m) R 0 P) 1 h =
      ∫ ω, lookProd R (ringState c p d R h (pick c ω)) 0 P ∂(clockLaw ℤ) := by
  have hsupp : q.support = p.support := by
    ext v
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, hq v, ne_eq, ne_eq,
      div_eq_zero_iff, NNReal.coe_eq_zero]
    simp [hd.ne']
  have bpos := bound_pos hp
  set β := (exclusion p).bound / d with hβ
  have β0 : 0 ≤ β := div_nonneg bpos.le hd.le
  have ha : ∀ k, 0 ≤ accept c p k ∧ accept c p k ≤ 1 := by
    intro k
    refine ⟨div_nonneg (NNReal.coe_nonneg _) bpos.le, (div_le_one bpos).2 ?_⟩
    exact single_le_sum (f := fun v => (p v : ℝ)) (fun _ _ => NNReal.coe_nonneg _)
      ((hc.mem (c k)).1 ⟨k, rfl⟩).2
  have hl : ∀ x ∈ plan (2 * m) R 0 P, 0 ≤ x.1 ∧ ∀ y, 0 ≤ x.2 y ∧ x.2 y ≤ B := by
    intro x hx
    obtain ⟨r, hr, s', rfl⟩ := mem_plan hx
    exact ⟨mul_nonneg (hw r hr) (pow_nonneg hR 3), fun y => hP r hr _⟩
  have re : (exclusionRings (2 * m) q).later (plan (2 * m) R 0 P) 1 =
      (rulesOf (accept c p) (ringMove c m) β).later (plan (2 * m) R 0 P) 1 := by
    refine later_reindex _ _ (loopEquiv c hc q hsupp) (fun k => ?_) (fun k => rfl) _ _
    change q (c k).2 = β * accept c p k
    rw [hq, hβ]
    unfold accept
    field_simp
  rw [re]
  have i := lintegral_walk (accept c p) (ringMove c m) ha β0 hB (g := 1)
    (fun _ => ⟨zero_le_one, hB⟩) _ hl h
  have a := ae_walk_eq_prodAt (accept c p) (ringMove c m) β0 h (plan (2 * m) R 0 P)
    (fun x hx => (hl x hx).1)
  have key : ∫⁻ w, ENNReal.ofReal (lookProd R (ringState c p d R h w) 0 P) ∂(waitLaw n) =
      ENNReal.ofReal ((rulesOf (accept c p) (ringMove c m) β).later (plan (2 * m) R 0 P) 1 h) := by
    rw [← i]
    refine lintegral_congr_ae ?_
    filter_upwards [a] with w hw'
    have e := prodAt_plan c (p := p) d R h w (fun r hr u => (hP r hr u).1) 0
    rw [zero_mul] at e
    rw [show (1 : RingHeight (2 * m) → ℝ) = 1 from rfl] at hw'
    rw [hw', e]
  have Sm : ∀ s, Measurable fun w : Waits n => ringState c p d R h w s := by
    intro s
    letI : MeasurableSpace (RingHeight (2 * m)) := ⊤
    exact (measurable_from_top (f := proj)).comp (measurable_stateAt _ _ _ _)
  have Fm := measurable_lookProd (R := R) hm Sm 0
  have nn : ∀ w, 0 ≤ lookProd R (ringState c p d R h w) 0 P := fun w =>
    (lookProd_bounds hP (zero_le_one.trans hB) _ _).1
  have later0 := (later_bounds (accept c p) (ringMove c m) (fun k => (ha k).1) β0 hB
    (g := 1) (fun _ => ⟨zero_le_one, hB⟩) _ hl h).1
  have e1 : ∫ w, lookProd R (ringState c p d R h w) 0 P ∂(waitLaw n) =
      (rulesOf (accept c p) (ringMove c m) β).later (plan (2 * m) R 0 P) 1 h := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ nn) Fm.aestronglyMeasurable, key,
      ENNReal.toReal_ofReal later0]
  have mp := measurePreserving_pick c hc.injective
  rw [← e1, ← mp.map_eq, integral_map mp.measurable.aemeasurable]
  exact Fm.aestronglyMeasurable

/-! ## The line -/

theorem runFinite_local (p : ℤ →₀ ℝ≥0) (ω : Marks ℤ) (N : ℕ) (t : ℝ) {M : ℕ}
    (hM : N + range p ≤ M) {η η' : Config} (h : ∀ y : ℤ, y.natAbs ≤ M → η y = η' y) :
    (∀ y : ℤ, y.natAbs ≤ M → (runFinite (exclusion p) ω N t η).1 y =
        (runFinite (exclusion p) ω N t η').1 y) ∧
      (runFinite (exclusion p) ω N t η).2 = (runFinite (exclusion p) ω N t η').2 := by
  have mem : ∀ e ∈ (rings (exclusion p) ω N t).sort (· ≤ ·),
      e.place.natAbs ≤ N ∧ e.type ∈ p.support := by
    intro e he
    rw [Finset.mem_sort] at he
    unfold rings at he
    split at he
    · rw [Set.Finite.mem_toFinset] at he
      exact ⟨he.2.2.1, he.2.2.2⟩
    · simp at he
  unfold runFinite
  revert mem
  generalize (rings (exclusion p) ω N t).sort (· ≤ ·) = l
  intro mem
  suffices H : ∀ (l : List (Ring ℤ)), (∀ e ∈ l, e.place.natAbs ≤ N ∧ e.type ∈ p.support) →
      ∀ S T : Config × ℤ, (∀ y : ℤ, y.natAbs ≤ M → S.1 y = T.1 y) → S.2 = T.2 →
      (∀ y : ℤ, y.natAbs ≤ M → (l.foldl (ringStep (exclusion p) ω) S).1 y =
          (l.foldl (ringStep (exclusion p) ω) T).1 y) ∧
        (l.foldl (ringStep (exclusion p) ω) S).2 = (l.foldl (ringStep (exclusion p) ω) T).2 from
    H l mem (η, 0) (η', 0) h rfl
  intro l
  induction l with
  | nil => exact fun _ S T h1 h2 => ⟨h1, h2⟩
  | cons e l ih =>
    intro mem S T h1 h2
    have he := mem e (List.mem_cons_self ..)
    have hv := natAbs_le_range he.2
    have sites : ∀ y ∈ (({0, e.type} : Finset ℤ)).image (fun d => e.place + d), y.natAbs ≤ M := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> omega
    have a0 : S.1 (e.place + 0) = T.1 (e.place + 0) := h1 _ (by omega)
    have av : S.1 (e.place + e.type) = T.1 (e.place + e.type) := h1 _ (by omega)
    have rt : (exclusion p).rate e.type (fun y => S.1 (e.place + y)) =
        (exclusion p).rate e.type (fun y => T.1 (e.place + y)) := by
      change (if S.1 (e.place + 0) = true ∧ S.1 (e.place + e.type) = false then _ else _) =
        (if T.1 (e.place + 0) = true ∧ T.1 (e.place + e.type) = false then _ else _)
      rw [a0, av]
    have eg : gain S.1 ((({0, e.type} : Finset ℤ)).image (fun d => e.place + d)) =
        gain T.1 ((({0, e.type} : Finset ℤ)).image (fun d => e.place + d)) := by
      unfold gain
      exact Finset.sum_congr rfl fun y hy => by rw [h1 y (sites y (Finset.mem_filter.1 hy).1)]
    have flip : (exclusion p).flip e.type = {0, e.type} := rfl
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

instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

instance : IsProbabilityMeasure (clockLaw ℤ) := by unfold clockLaw; infer_instance

instance : IsProbabilityMeasure fairLaw := by unfold fairLaw; infer_instance

theorem abs_ringAverage_sub_le {m : ℕ} [NeZero (2 * m)] {δ : ℝ} (F G : RingHeight (2 * m) → ℝ)
    (each : ∀ h : RingHeight (2 * m), h.1 0 = 0 → |F h - G h| ≤ δ) :
    |ringAverage (2 * m) F - ringAverage (2 * m) G| ≤ δ := by
  have fin : {h : RingHeight (2 * m) | h.1 0 = 0}.Finite :=
    (finite_heights (N := 2 * m) 0).subset fun h hh => by
      change |h.1 0| ≤ 0
      rw [show h.1 0 = 0 from hh, abs_zero]
  have sums : ∀ F : RingHeight (2 * m) → ℝ,
      (∑' h : RingHeight (2 * m), if h.1 0 = 0 then F h else 0) = ∑ h ∈ fin.toFinset, F h := by
    intro F
    rw [tsum_eq_sum (s := fin.toFinset)
      (f := fun h : RingHeight (2 * m) => if h.1 0 = 0 then F h else 0)
      (fun h hh => if_neg fun a => hh (fin.mem_toFinset.2 a))]
    have e0 : ∀ h ∈ fin.toFinset, (if h.1 0 = 0 then F h else 0) = F h :=
      fun h hh => if_pos (show h.1 0 = 0 from fin.mem_toFinset.1 hh)
    exact sum_congr rfl e0
  have card : shapes (2 * m) = fin.toFinset.card := by
    rw [← tsum_shapes, sums, sum_const, nsmul_eq_mul, mul_one]
  have pos : (0 : ℝ) < shapes (2 * m) := by
    rw [shapes_eq (N := 2 * m) rfl]
    exact Nat.cast_pos.2 (Nat.choose_pos (by omega))
  unfold ringAverage
  rw [sums, sums, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_inv, abs_of_pos pos,
    inv_mul_le_iff₀ pos, card, ← nsmul_eq_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ fun h hh => ?_)
  exact each h (fin.mem_toFinset.1 hh)

/-- The state of the ring of length `2 m` at the time `t`, with the clocks of the line. -/
noncomputable def ringAt (p : ℤ →₀ ℝ≥0) (c : Fin (n + 1) → ℤ × ℤ) (h : RingHeight (2 * m))
    (ω : Marks ℤ) (t : ℝ) : Config × ℤ :=
  proj (stateAt (accept c p) (ringMove c m) ((exclusion p).bound * t) h (pick c ω))

theorem measurable_ringAt (p : ℤ →₀ ℝ≥0) (c : Fin (n + 1) → ℤ × ℤ) [NeZero (2 * m)]
    (h : RingHeight (2 * m)) (t : ℝ) : Measurable fun ω : Marks ℤ => ringAt p c h ω t := by
  letI : MeasurableSpace (RingHeight (2 * m)) := ⊤
  exact ((measurable_from_top (f := proj)).comp (measurable_stateAt _ _ _ _)).comp
    (measurable_pick c)

/-- A bounded quantity that depends on the states at finitely many times, on `[-L, L]` only. -/
structure LocalFunctional (Φ : (ℝ → Config × ℤ) → ℝ) (T : List ℝ) (L Λ : ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ Φ S
  le : ∀ S, Φ S ≤ Λ
  congr : ∀ S S' : ℝ → Config × ℤ, (∀ t ∈ T, AgreeOn L (S t) (S' t)) → Φ S = Φ S'
  measurable : ∀ {A : Type} [MeasurableSpace A] (S : ℝ → A → Config × ℤ),
    (∀ t, Measurable (S t)) → Measurable fun a => Φ fun t => S t a
  times : ∀ t ∈ T, 0 ≤ t

set_option maxHeartbeats 2000000 in
-- one long estimate with many local definitions
/-- **From the rings to the line.** -/
theorem tendsto_ring_line (hp : p.support.Nonempty) {Φ : (ℝ → Config × ℤ) → ℝ} {T : List ℝ}
    {L Λ : ℝ} (H : LocalFunctional Φ T L Λ) :
    Tendsto (fun M : ℕ =>
      haveI : NeZero (2 * (M + 1)) := ⟨by omega⟩
      ringAverage (2 * (M + 1)) (fun h =>
        ∫ ω, Φ (ringAt p (loopClock hp (Nat.succ_pos M)) h ω) ∂(clockLaw ℤ))) atTop
      (𝓝 (∫ x, Φ (fun t => state (exclusion p) x.2 t x.1) ∂(fairLaw.prod (clockLaw ℤ)))) := by
  have Λ0 : 0 ≤ Λ := (H.nonneg fun _ => (fun _ => false, 0)).trans (H.le _)
  -- ring against box
  obtain ⟨C1, c1, h1⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∀ t ∈ T,
      ∀ (m n : ℕ) (c : Fin (n + 1) → ℤ × ℤ), IsLoop c p m → N + range p + 1 < m → L < m →
        range p < N → ∀ [NeZero (2 * m)] (h : RingHeight (2 * m)), h.1 0 = 0 →
        clockLaw ℤ {ω | ¬ AgreeOn L (runFinite (exclusion p) ω N t (proj h).1)
          (ringAt p c h ω t)} ≤ ENNReal.ofReal (C * Real.exp (-(N : ℝ) / 2)) := by
    have one : ∀ t ∈ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ (N m n : ℕ) (c : Fin (n + 1) → ℤ × ℤ),
        IsLoop c p m → N + range p + 1 < m → L < m → range p < N → ∀ [NeZero (2 * m)]
        (h : RingHeight (2 * m)), h.1 0 = 0 →
        clockLaw ℤ {ω | ¬ AgreeOn L (runFinite (exclusion p) ω N t (proj h).1)
          (ringAt p c h ω t)} ≤ ENNReal.ofReal (C * Real.exp (-(N : ℝ) / 2)) := by
      intro t ht
      obtain ⟨C, C0, h⟩ := measure_ring_ne hp (H.times t ht) L
      exact ⟨C, C0, fun N m n c a b e f _ g g0 => h m N n c a b e f g g0⟩
    choose! C C0 h using one
    refine ⟨(T.map C).sum, List.sum_nonneg fun x hx => ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact C0 y hy
    intro N t ht m n c a b e f _ g g0
    refine (h t ht N m n c a b e f g g0).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le))
    refine List.single_le_sum (fun x hx => ?_) _ (List.mem_map_of_mem ht)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact C0 y hy
  -- line against box
  obtain ⟨C2, c2, h2⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∀ t ∈ T, ∀ η : Config,
      clockLaw ℤ {ω | ¬ AgreeOn L (runFinite (exclusion p) ω N t η)
        (state (exclusion p) ω t η)} ≤ ENNReal.ofReal (C * Real.exp (-(N : ℝ) / 2)) := by
    have one : ∀ t ∈ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : Config) (N : ℕ),
        clockLaw ℤ {ω | ¬ AgreeOn L (runFinite (exclusion p) ω N t η)
          (state (exclusion p) ω t η)} ≤ ENNReal.ofReal (C * Real.exp (-(N : ℝ))) := fun t ht =>
      measure_state_ne hp (H.times t ht) L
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
  have union : ∀ (N : ℕ) (C : ℝ), 0 ≤ C → ∀ E : ℝ → Set (Marks ℤ),
      (∀ t ∈ T, clockLaw ℤ (E t) ≤ ENNReal.ofReal (C * Real.exp (-(N : ℝ) / 2))) →
      clockLaw ℤ {ω | ∃ t ∈ T, ω ∈ E t} ≤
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
  set box : ℕ → Config → Marks ℤ → ℝ := fun N η ω =>
    Φ (fun t => runFinite (exclusion p) ω N t η) with hbox
  set line : Config → Marks ℤ → ℝ := fun η ω => Φ (fun t => state (exclusion p) ω t η) with hline
  set G : ℕ → Config → ℝ := fun N η => ∫ ω, box N η ω ∂(clockLaw ℤ) with hG
  have bj : ∀ N, Measurable fun x : Config × Marks ℤ => box N x.1 x.2 := fun N =>
    H.measurable (fun t (x : Config × Marks ℤ) => runFinite (exclusion p) x.2 N t x.1) fun t =>
      Donsker.measurable_runFinite _ (Donsker.measurable_rate_exclusion p) _ _
  have lj : Measurable fun x : Config × Marks ℤ => line x.1 x.2 :=
    H.measurable (fun t (x : Config × Marks ℤ) => state (exclusion p) x.2 t x.1) fun t =>
      Donsker.measurable_state _ (Donsker.measurable_rate_exclusion p) _
  have bm : ∀ N η, Measurable (box N η) := fun N η => (bj N).comp measurable_prodMk_left
  have lm : ∀ η, Measurable (line η) := fun η => lj.comp measurable_prodMk_left
  have bnd : ∀ S : ℝ → Config × ℤ, 0 ≤ Φ S ∧ Φ S ≤ Λ := fun S => ⟨H.nonneg S, H.le S⟩
  have ibnd : ∀ {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
      (f : A → ℝ), Measurable f → (∀ a, 0 ≤ f a ∧ f a ≤ Λ) → Integrable f μ := by
    intro A _ μ _ f fm fb
    exact Integrable.of_bound fm.aestronglyMeasurable Λ (ae_of_all _ fun a => by
      rw [Real.norm_of_nonneg (fb a).1]; exact (fb a).2)
  set I : ℝ := ∫ x, line x.1 x.2 ∂(fairLaw.prod (clockLaw ℤ)) with hI
  have line_box : ∀ N, |I - ∫ η, G N η ∂fairLaw| ≤ ε N := by
    intro N
    have e1 : I = ∫ η, ∫ ω, line η ω ∂(clockLaw ℤ) ∂fairLaw :=
      integral_prod _ (ibnd _ _ lj fun x => bnd _)
    have i1 : Integrable (fun η => ∫ ω, line η ω ∂(clockLaw ℤ)) fairLaw :=
      (ibnd (fairLaw.prod (clockLaw ℤ)) _ lj fun x => bnd _).integral_prod_left
    have i2 : Integrable (G N) fairLaw :=
      (ibnd (fairLaw.prod (clockLaw ℤ)) _ (bj N) fun x => bnd _).integral_prod_left
    rw [e1, ← integral_sub i1 i2, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := ε N) (ae_of_all _ fun η => ?_)).trans
      (le_of_eq (by simp))
    rw [Real.norm_eq_abs, abs_sub_comm]
    refine abs_integral_sub_le_of_ne (bm N η).aestronglyMeasurable (lm η).aestronglyMeasurable
      (fun ω => bnd _) (fun ω => bnd _) (mul_nonneg K0 (mul_nonneg c2 (Real.exp_pos _).le))
      {ω | ∃ t ∈ T, ω ∈ {ω | ¬ AgreeOn L (runFinite (exclusion p) ω N t η)
        (state (exclusion p) ω t η)}}
      (ae_of_all _ fun ω hω => ?_) (union N C2 c2 _ fun t ht => h2 N t ht η)
    refine H.congr _ _ fun t ht => ?_
    by_contra hc
    exact hω ⟨t, ht, hc⟩
  obtain ⟨M0, hM0⟩ := exists_nat_gt L
  have ring_box : ∀ N, range p < N → ∀ M, N + range p + 1 + M0 ≤ M →
      |ringAverage (2 * (M + 1)) (fun h =>
            ∫ ω, Φ (ringAt p (loopClock hp (Nat.succ_pos M)) h ω) ∂(clockLaw ℤ)) -
        ringAverage (2 * (M + 1)) (fun h => G N (proj h).1)| ≤ δ N := by
    intro N hN M hM
    haveI : NeZero (2 * (M + 1)) := ⟨by omega⟩
    have hm1 : N + range p + 1 < M + 1 := by omega
    have Lm : L < ((M + 1 : ℕ) : ℝ) :=
      hM0.trans (by exact_mod_cast (show M0 < M + 1 by omega))
    set c := loopClock hp (Nat.succ_pos M) with hcdef
    have hc : IsLoop c p (M + 1) := isLoop hp (Nat.succ_pos M)
    have each : ∀ h : RingHeight (2 * (M + 1)), h.1 0 = 0 →
        |∫ ω, Φ (ringAt p c h ω) ∂(clockLaw ℤ) - G N (proj h).1| ≤ δ N := by
      intro h h0
      have rm : Measurable fun ω => Φ (ringAt p c h ω) :=
        H.measurable (fun t ω => ringAt p c h ω t) fun t => measurable_ringAt p c h t
      rw [abs_sub_comm]
      refine abs_integral_sub_le_of_ne (bm N _).aestronglyMeasurable rm.aestronglyMeasurable
        (fun ω => bnd _) (fun ω => bnd _) (mul_nonneg K0 (mul_nonneg c1 (Real.exp_pos _).le))
        {ω | ∃ t ∈ T, ω ∈ {ω | ¬ AgreeOn L (runFinite (exclusion p) ω N t (proj h).1)
          (ringAt p c h ω t)}}
        (ae_of_all _ fun ω hω => ?_)
        (union N C1 c1 _ fun t ht => h1 N t ht _ _ c hc hm1 Lm hN h h0)
      refine H.congr _ _ fun t ht => ?_
      by_contra hc'
      exact hω ⟨t, ht, hc'⟩
    exact abs_ringAverage_sub_le _ _ each
  have key : ∀ N, range p < N → ∀ e > 0, ∀ᶠ M : ℕ in atTop,
      |ringAverage (2 * (M + 1)) (fun h =>
            ∫ ω, Φ (ringAt p (loopClock hp (Nat.succ_pos M)) h ω) ∂(clockLaw ℤ)) - I|
        ≤ δ N + ε N + e := by
    intro N hN e he
    have loc : ∀ η η' : Config,
        (∀ y ∈ Finset.Icc (-((N + range p + M0 : ℕ) : ℤ)) (N + range p + M0 : ℕ), η y = η' y) →
        G N η = G N η' := by
      intro η η' h
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      refine H.congr _ _ fun t _ => ?_
      have r := runFinite_local p ω N t (M := N + range p + M0) (by omega)
        (η := η) (η' := η') fun y hy => h y (Finset.mem_Icc.2 (by omega))
      refine ⟨fun y hy => r.1 y ?_, r.2⟩
      have : |(y : ℝ)| < M0 := hy.trans_lt hM0
      have : |y| < (M0 : ℤ) := by exact_mod_cast this
      rw [abs_lt] at this
      omega
    have t1 := Metric.tendsto_nhds.1 (tendsto_ringAverage loc) e he
    filter_upwards [t1, eventually_ge_atTop (N + range p + 1 + M0)] with M a hM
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
  obtain ⟨N, hN, hs⟩ := ((eventually_gt_atTop (range p)).and
    (zero.eventually_lt_const (show (0 : ℝ) < a / 2 by positivity))).exists
  filter_upwards [key N hN (a / 4) (by positivity)] with M hM
  rw [Real.dist_eq]
  exact hM.trans_lt (by linarith)

/-- The product of looks is a local functional of the states. -/
theorem localFunctional_lookProd {d : ℝ} (hd : 0 < d) {R B : ℝ} (hR : 0 ≤ R) {P : List Look}
    (hw : ∀ r ∈ P, 0 ≤ r.wait) (hm : ∀ r ∈ P, Measurable r.test)
    (hP : ∀ r ∈ P, ∀ u, 0 ≤ r.test u ∧ r.test u ≤ B) (hB : 0 ≤ B) :
    LocalFunctional (fun S => lookProd R (fun s => S (s * R ^ 3 / d)) 0 P)
      ((timesOf 0 P).map fun s => s * R ^ 3 / d)
      (P.map fun r => |((r.site R : ℤ) : ℝ)|).sum (B ^ P.length) := by
  have hLs : ∀ r ∈ P, |((r.site R : ℤ) : ℝ)| ≤ (P.map fun r => |((r.site R : ℤ) : ℝ)|).sum := by
    intro r hr
    refine List.single_le_sum (fun x hx => ?_) _ (List.mem_map_of_mem hr)
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
    exact abs_nonneg _
  refine ⟨fun S => (lookProd_bounds hP hB _ _).1, fun S => (lookProd_bounds hP hB _ _).2,
    fun S S' h => ?_, fun S hS => ?_, fun t ht => ?_⟩
  · exact lookProd_congr hLs fun s hs => h _ (List.mem_map_of_mem hs)
  · exact measurable_lookProd hm (S := fun s a => S (s * R ^ 3 / d) a) (fun s => hS _) 0
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact div_nonneg (mul_nonneg (timesOf_nonneg hw le_rfl s hs) (pow_nonneg hR 3)) hd.le

/-- **The mean on the line is the mean over the process.** -/
theorem lineProduct_eq (hp : p.support.Nonempty) {d : ℝ} (hd : 0 < d) {q : ℤ →₀ ℝ}
    (hq : ∀ v, q v = p v / d) {R B : ℝ} (hR : 0 ≤ R) {P : List Look} (hw : ∀ r ∈ P, 0 ≤ r.wait)
    (hm : ∀ r ∈ P, Measurable r.test) (hP : ∀ r ∈ P, ∀ u, 0 ≤ r.test u ∧ r.test u ≤ B)
    (hB : 1 ≤ B) :
    lineProduct q R P =
      ∫ x, lookProd R (fun s => state (exclusion p) x.2 (s * R ^ 3 / d) x.1) 0 P
        ∂(fairLaw.prod (clockLaw ℤ)) := by
  have q0 : ∀ v, 0 ≤ q v := fun v => by rw [hq]; exact div_nonneg (NNReal.coe_nonneg _) hd.le
  have t1 := tendsto_ring_line hp (localFunctional_lookProd hd hR hw hm hP (zero_le_one.trans hB))
  have t2 : Tendsto (fun M : ℕ =>
      haveI : NeZero (2 * (M + 1)) := ⟨by omega⟩
      ringMean (2 * (M + 1)) q R P) atTop (𝓝 (lineProduct q R P)) := by
    refine Metric.tendsto_atTop.2 fun e he => ?_
    obtain ⟨N₀, h⟩ := lineProduct_spec q0 (B := B) (P := P)
      (fun r hr => ⟨hw r hr, fun u => by
        rw [abs_of_nonneg (hP r hr u).1]; exact (hP r hr u).2⟩) hR (half_pos he)
    refine ⟨N₀, fun M hM => ?_⟩
    haveI : NeZero (2 * (M + 1)) := ⟨by omega⟩
    rw [Real.dist_eq]
    exact (h (2 * (M + 1)) (by omega) (even_two_mul _)).trans_lt (half_lt_self he)
  refine tendsto_nhds_unique t2 (t1.congr fun M => ?_)
  haveI : NeZero (2 * (M + 1)) := ⟨by omega⟩
  unfold ringMean ringAverage
  congr 1
  refine tsum_congr fun h => ?_
  split
  · exact (later_eq_integral (loopClock hp (Nat.succ_pos M)) (isLoop hp (Nat.succ_pos M)) hp hd hq
      hR hw hm hP hB h).symm
  · rfl

end FiniteRangeExclusion.Bridge
