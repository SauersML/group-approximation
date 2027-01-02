/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.General.RuleRing
public import FiniteRangeExclusion.Bridge.Box
public import FiniteRangeExclusion.General.Walk

/-!
# The moves of a rule `L + V` in the graphical construction

A ring of the graphical construction of `generalRule m V` is a ring with an acceptance
probability that depends on the window around the place of the move.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Bridge.Dep

open Growth.General (moveBal moveBal_eq_zero generalRate_congr)

variable {m : ℕ} {V : Pattern m → Pattern m → ℝ} {n : ℕ}
  (c : Fin (n + 1) → ℤ × Lex (Pattern m))

/-- The sites that a move of type `w` at `x` changes. -/
def flipSet (x : ℤ) (w : Lex (Pattern m)) : Finset ℤ := (moveSites m w).image fun d => x + d

theorem mem_flipSet_bounds {x : ℤ} {w : Lex (Pattern m)} {y : ℤ} (h : y ∈ flipSet x w) :
    x ≤ y ∧ y ≤ x + m := by
  obtain ⟨d, hd, rfl⟩ := mem_image.1 h
  obtain ⟨i, _, rfl⟩ := mem_image.1 hd
  have := i.isLt
  omega

/-- The sites that the clock `k` reads or changes. -/
def sites (k : Fin (n + 1)) : Finset ℤ := Icc ((c k).1 - m) ((c k).1 + m)

theorem flipSet_subset_sites (k : Fin (n + 1)) : flipSet (c k).1 (c k).2 ⊆ sites c k := by
  intro y hy
  have := mem_flipSet_bounds hy
  exact mem_Icc.2 (by omega)

/-- The occupations of the window around a clock. -/
abbrev Seen (m : ℕ) : Type := Fin (2 * m + 1) → Bool

/-- The configuration that shows the window `q` around `0`. -/
def localCfg (q : Seen m) : Config := fun y =>
  decide (∃ j : Fin (2 * m + 1), ((j : ℕ) : ℤ) - m = y ∧ q j = true)

/-- The window around the place of clock `k`. -/
def seenAt (k : Fin (n + 1)) (S : Config × ℤ) : Seen m := fun j =>
  S.1 ((c k).1 + (((j : ℕ) : ℤ) - m))

theorem localCfg_seenAt (k : Fin (n + 1)) (S : Config × ℤ) {y : ℤ} (hy : -(m : ℤ) ≤ y)
    (hy' : y ≤ m) : localCfg (seenAt c k S) y = S.1 ((c k).1 + y) := by
  obtain ⟨j, hj⟩ : ∃ j : Fin (2 * m + 1), ((j : ℕ) : ℤ) - m = y :=
    ⟨⟨(y + m).toNat, by omega⟩, by
      change (((y + m).toNat : ℕ) : ℤ) - m = y
      omega⟩
  unfold localCfg
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, e⟩
    unfold seenAt at e
    rwa [hi] at e
  · intro h
    refine ⟨j, hj, ?_⟩
    unfold seenAt
    rwa [hj]

/-- The number of particles at the changed sites is kept by the change. -/
def Keeps (x : ℤ) (w : Lex (Pattern m)) (η : Config) : Prop :=
  ∑ y ∈ flipSet x w, (if η y then (-1 : ℤ) else 1) = 0

theorem keeps_of_rate (hV : Admissible m V) {w : Lex (Pattern m)} (hw : w ∈ moveTypes m)
    (x : ℤ) (η : Config) (h : generalRate m V w (fun y => η (x + y)) ≠ 0) : Keeps x w η := by
  have b := moveBal_eq_zero hV hw h
  unfold Keeps flipSet
  rw [sum_image fun a _ b _ h => add_left_cancel h]
  unfold moveSites
  rw [sum_image fun a _ b _ h => Fin.ext (by exact_mod_cast h), sum_filter]
  exact b

open Classical in
/-- The move of clock `k`, if it keeps the number of particles. -/
noncomputable def move (k : Fin (n + 1)) (S : Config × ℤ) : Config × ℤ :=
  if Keeps (c k).1 (c k).2 S.1 then
    (flipSites S.1 (flipSet (c k).1 (c k).2), S.2 + gain S.1 (flipSet (c k).1 (c k).2))
  else S

theorem move_config (k : Fin (n + 1)) (S : Config × ℤ) {y : ℤ} (hy : y ∉ sites c k) :
    (move c k S).1 y = S.1 y := by
  unfold move
  split
  · exact if_neg fun h => hy (flipSet_subset_sites c k h)
  · rfl

/-- A move that stays away from `0` does not change the flux. -/
theorem move_flux (k : Fin (n + 1)) (S : Config × ℤ) (far : ∀ y ∈ sites c k, (m : ℤ) < |y|) :
    (move c k S).2 = S.2 := by
  unfold move
  split
  case isFalse => rfl
  case isTrue h =>
    have hx : (m : ℤ) < |(c k).1| := far _ (mem_Icc.2 (by omega))
    have side : (∀ y ∈ flipSet (c k).1 (c k).2, 0 ≤ y) ∨
        (∀ y ∈ flipSet (c k).1 (c k).2, ¬ 0 ≤ y) := by
      rcases lt_abs.1 hx with a | a
      · exact Or.inl fun y hy => by
          have := mem_flipSet_bounds hy
          omega
      · exact Or.inr fun y hy => by
          have := mem_flipSet_bounds hy
          omega
    have z : gain S.1 (flipSet (c k).1 (c k).2) = 0 := by
      unfold gain
      rcases side with s | s
      · rw [filter_true_of_mem s]
        exact h
      · rw [filter_false_of_mem s, sum_empty]
    change S.2 + gain S.1 (flipSet (c k).1 (c k).2) = S.2
    rw [z, add_zero]

variable (V) in
/-- The acceptance probability of a ring of clock `k`, by the window around it. -/
noncomputable def accept (k : Fin (n + 1)) (q : Seen m) : ℝ :=
  generalRate m V (c k).2 (localCfg q) / (generalRule m V).bound

theorem bound_pos : 0 < (generalRule m V).bound := by
  change (0 : ℝ) < 1 + (m + 1) * ∑ u, ∑ v, |V u v|
  have : 0 ≤ ∑ u, ∑ v, |V u v| := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  positivity

theorem generalRate_le (w : Lex (Pattern m)) (η : Config) :
    generalRate m V w η ≤ (generalRule m V).bound := by
  change _ ≤ 1 + (m + 1) * ∑ u, ∑ v, |V u v|
  unfold generalRate
  refine add_le_add ?_ ?_
  · split_ifs
    · exact le_rfl
    · exact zero_le_one
  · have one : ∀ u v : Pattern m, V u v ≤ ∑ u, ∑ v, |V u v| := fun u v =>
      (le_abs_self _).trans ((single_le_sum (f := fun v => |V u v|) (fun _ _ => abs_nonneg _)
        (mem_univ v)).trans (single_le_sum (f := fun u => ∑ v, |V u v|)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ u)))
    have h0 : 0 ≤ ∑ u, ∑ v, |V u v| := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
    have card : #(Icc (-(m : ℤ)) 0) = m + 1 := by
      rw [Int.card_Icc]
      omega
    refine (sum_le_card_nsmul _ _ (∑ u, ∑ v, |V u v|) fun y _ => ?_).trans_eq ?_
    · split_ifs
      · exact one _ _
      · exact h0
    · rw [card, nsmul_eq_mul]
      push_cast
      rfl

theorem accept_mem (hV : Admissible m V) (hc : ∀ k, (c k).2 ∈ moveTypes m) (k : Fin (n + 1))
    (q : Seen m) : 0 ≤ accept V c k q ∧ accept V c k q ≤ 1 :=
  ⟨div_nonneg (hV.nonneg _ (hc k) _) bound_pos.le,
    div_le_one_of_le₀ (generalRate_le _ _) bound_pos.le⟩

theorem rate_seen (hV : Admissible m V) (k : Fin (n + 1)) (S : Config × ℤ) :
    generalRate m V (c k).2 (localCfg (seenAt c k S)) =
      generalRate m V (c k).2 (fun y => S.1 ((c k).1 + y)) :=
  generalRate_congr hV.one_le fun _ h1 h2 => localCfg_seenAt c k S h1 h2

/-- The waiting times and marks of the clocks `c k`. -/
def pick (ω : Marks (Lex (Pattern m))) : Waits n := fun k j => ω ((c k).1, (c k).2, j)

theorem measurable_pick : Measurable (pick c) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _

theorem measurePreserving_pick (hc : Function.Injective c) :
    MeasurePreserving (pick c) (clockLaw (Lex (Pattern m))) (waitLaw n) := by
  refine ⟨measurable_pick c, ?_⟩
  set f : Fin (n + 1) × ℕ → ℤ × Lex (Pattern m) × ℕ :=
    fun q => ((c q.1).1, (c q.1).2, q.2) with hf
  have finj : Function.Injective f := by
    rintro ⟨k, j⟩ ⟨k', j'⟩ h
    simp only [hf, Prod.mk.injEq] at h
    rw [hc (Prod.ext h.1 h.2.1), h.2.2]
  have h1 : (clockLaw (Lex (Pattern m))).map (fun ω q => ω (f q)) =
      Measure.infinitePi fun _ : Fin (n + 1) × ℕ => oneLaw :=
    map_infinitePi_of_injective oneLaw finj
  have hm1 : Measurable fun ω : Marks (Lex (Pattern m)) => fun q => ω (f q) :=
    Measurable.of_eval fun q => measurable_pi_apply (f q)
  have hm2 : Measurable fun w : Fin (n + 1) × ℕ → ℝ × unitInterval => fun k j => w (k, j) :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _
  have e : pick c = (fun w : Fin (n + 1) × ℕ → ℝ × unitInterval => fun k j => w (k, j)) ∘
      fun ω q => ω (f q) := rfl
  have h2 : (Measure.infinitePi fun _ : Fin (n + 1) × ℕ => oneLaw).map (fun w k j => w (k, j)) =
      Measure.infinitePi fun _ : Fin (n + 1) => Measure.infinitePi fun _ : ℕ => oneLaw :=
    Measure.infinitePi_map_curry (fun (_ : Fin (n + 1)) (_ : ℕ) => oneLaw)
  rw [e, ← Measure.map_map hm2 hm1, h1, h2, Measure.infinitePi_eq_pi]
  rfl

/-- The ring of the clock `q.1` with the number `q.2`. -/
noncomputable def ringOf (V : Pattern m → Pattern m → ℝ) (ω : Marks (Lex (Pattern m)))
    (q : Fin (n + 1) × ℕ) : Ring (Lex (Pattern m)) :=
  toLex (ringTime (generalRule m V) ω (c q.1).1 (c q.1).2 q.2,
    toLex ((c q.1).1, toLex ((c q.1).2, q.2)))

theorem ringTime_eq (ω : Marks (Lex (Pattern m))) (q : Fin (n + 1) × ℕ) :
    ringTime (generalRule m V) ω (c q.1).1 (c q.1).2 q.2 =
      timeOf (pick c ω) q / (generalRule m V).bound := rfl

open Classical in
theorem ringStep_ringOf (hV : Admissible m V) (hc : ∀ k, (c k).2 ∈ moveTypes m)
    (ω : Marks (Lex (Pattern m))) (q : Fin (n + 1) × ℕ) (S : Config × ℤ) :
    ringStep (generalRule m V) ω S (ringOf c V ω q) =
      step (accept V c) (move c) (seenAt c) q.1 (pick c ω q.1 q.2).2 S := by
  have hB := bound_pos (V := V)
  set U : ℝ := ((pick c ω q.1 q.2).2 : ℝ) with hU
  have U0 : 0 ≤ U := (pick c ω q.1 q.2).2.2.1
  have cond : (U * (generalRule m V).bound <
        (generalRule m V).rate (c q.1).2 (fun y => S.1 ((c q.1).1 + y))) ↔
      U < accept V c q.1 (seenAt c q.1 S) := by
    unfold accept
    rw [rate_seen c hV]
    exact (lt_div_iff₀ hB).symm
  change (if U * (generalRule m V).bound <
        (generalRule m V).rate (c q.1).2 (fun y => S.1 ((c q.1).1 + y)) then
      (flipSites S.1 (flipSet (c q.1).1 (c q.1).2),
        S.2 + gain S.1 (flipSet (c q.1).1 (c q.1).2)) else S) =
    if U < accept V c q.1 (seenAt c q.1 S) then move c q.1 S else S
  by_cases h1 : U < accept V c q.1 (seenAt c q.1 S)
  · rw [if_pos h1, if_pos (cond.2 h1)]
    have pos : generalRate m V (c q.1).2 (fun y => S.1 ((c q.1).1 + y)) ≠ 0 := by
      intro z
      have := cond.2 h1
      change _ < generalRate m V (c q.1).2 (fun y => S.1 ((c q.1).1 + y)) at this
      rw [z] at this
      exact absurd this (not_lt.2 (mul_nonneg U0 hB.le))
    unfold move
    rw [if_pos (keeps_of_rate hV (hc q.1) _ _ pos)]
  · rw [if_neg h1, if_neg fun h => h1 (cond.1 h)]

/-- The clocks `c` are those of the places `x` with `|x| ≤ N`. -/
structure IsBox (N : ℕ) : Prop where
  injective : Function.Injective c
  mem : ∀ z : ℤ × Lex (Pattern m), (∃ k, c k = z) ↔ z.1.natAbs ≤ N ∧ z.2 ∈ moveTypes m

/-- The moves of the places `|x| ≤ N` only. -/
noncomputable def innerMove (N : ℕ) (k : Fin (n + 1)) (S : Config × ℤ) : Config × ℤ :=
  if (c k).1.natAbs ≤ N then move c k S else S

/-- The box process `N`, written with any finite set of clocks that contains those of the box. -/
theorem runFinite_inner (hV : Admissible m V) {N : ℕ} (hsupp : ∀ k, (c k).2 ∈ moveTypes m)
    (hcov : ∀ z : ℤ × Lex (Pattern m), z.1.natAbs ≤ N → z.2 ∈ moveTypes m → ∃ k, c k = z)
    (ω : Marks (Lex (Pattern m))) (hpos : Positive (pick c ω)) {t : ℝ} {l : List (Fin (n + 1))}
    (h : Hist ((generalRule m V).bound * t) l (pick c ω)) (η : Config) :
    runFinite (generalRule m V) ω N t η =
      runW (accept V c) (innerMove c N) (seenAt c) l (marks l (pick c ω)) (η, 0) := by
  classical
  have hB := bound_pos (V := V)
  set P := (positions l).filter fun q => (c q.1).1.natAbs ≤ N with hP
  set L := P.map (ringOf c V ω) with hL
  have hlt : L.Pairwise (· < ·) := by
    refine List.pairwise_map.2 (((pairwise_positions hpos h).filter _).imp fun {q q'} hq => ?_)
    refine Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)
    rw [ringTime_eq, ringTime_eq]
    exact div_lt_div_of_pos_right hq hB
  have hset : ringSet (generalRule m V) ω N t = (L.toFinset : Set (Ring (Lex (Pattern m)))) := by
    ext e
    simp only [ringSet, mem_setOf_eq, List.coe_toFinset, hL, List.mem_map, hP, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨k, hk⟩ := hcov (e.place, e.type) h3 h4
      have hk1 : (c k).1 = e.place := by rw [hk]
      have hk2 : (c k).2 = e.type := by rw [hk]
      refine ⟨(k, e.number), ⟨?_, by rw [hk1]; exact h3⟩, ?_⟩
      · rw [mem_positions hpos h]
        rw [h1] at h2
        have := ringTime_eq (V := V) c ω (k, e.number)
        simp only [hk1, hk2] at this
        rw [this, div_le_iff₀ hB] at h2
        linarith
      · unfold ringOf
        simp only [hk1, hk2]
        rw [← h1]
        rfl
    · rintro ⟨q, ⟨hq, hqN⟩, rfl⟩
      rw [mem_positions hpos h] at hq
      refine ⟨rfl, ?_, hqN, hsupp q.1⟩
      change ringTime (generalRule m V) ω (c q.1).1 (c q.1).2 q.2 ≤ t
      rw [ringTime_eq, div_le_iff₀ hB]
      linarith
  have hr : rings (generalRule m V) ω N t = L.toFinset := by
    unfold rings
    have hf : (ringSet (generalRule m V) ω N t).Finite := by
      rw [hset]; exact L.toFinset.finite_toSet
    rw [dif_pos hf]
    apply Finset.coe_injective
    rw [hf.coe_toFinset, hset]
  have hsort : (rings (generalRule m V) ω N t).sort (· ≤ ·) = L := by
    rw [hr]
    exact (List.toFinset_sort (· ≤ ·) (hlt.imp fun h => ne_of_lt h)).2 (hlt.imp fun h => le_of_lt h)
  unfold runFinite
  rw [hsort, hL, List.foldl_map, hP, List.foldl_filter, ← foldl_positions]
  congr 1
  funext S q
  simp only [decide_eq_true_eq]
  rw [ringStep_ringOf c hV hsupp]
  unfold step innerMove
  by_cases h1 : (c q.1).1.natAbs ≤ N <;> simp [h1]

/-- **The box process is the run along the rings.** -/
theorem runFinite_eq (hV : Admissible m V) {N : ℕ} (hc : IsBox c N)
    (ω : Marks (Lex (Pattern m))) (hpos : Positive (pick c ω)) {t : ℝ} {l : List (Fin (n + 1))}
    (h : Hist ((generalRule m V).bound * t) l (pick c ω)) (η : Config) :
    runFinite (generalRule m V) ω N t η =
      runW (accept V c) (move c) (seenAt c) l (marks l (pick c ω)) (η, 0) := by
  have hm : ∀ k, (c k).1.natAbs ≤ N ∧ (c k).2 ∈ moveTypes m := fun k => (hc.mem _).1 ⟨k, rfl⟩
  have e : innerMove c N = move c := by
    funext k S
    exact if_pos (hm k).1
  rw [← e]
  exact runFinite_inner c hV (fun k => (hm k).2) (fun z h1 h2 => (hc.mem z).2 ⟨h1, h2⟩) ω hpos
    h η

/-! ## Two families of moves with the same rings -/

theorem seenAt_congr (k : Fin (n + 1)) (S T : Config × ℤ) (h : ∀ y ∈ sites c k, S.1 y = T.1 y) :
    seenAt c k S = seenAt c k T := by
  funext j
  have := j.isLt
  exact h _ (mem_Icc.2 (by omega))

end FiniteRangeExclusion.Bridge.Dep
