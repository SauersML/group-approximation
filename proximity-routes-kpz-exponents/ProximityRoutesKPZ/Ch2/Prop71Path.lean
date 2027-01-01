/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Routes
public import ProximityRoutesKPZ.Peierls

/-!
# Cutting a route into pieces, and walks through rare squares

A route as a curve of speed at most `1`; the times at which it leaves discs of radius `r` for the
last time; and the probability that a walk on the grid meets many of independent rare events.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace P71

/-! ### The curve of a route -/

/-- The curve along the polygonal line, for `0 ≤ t`. -/
noncomputable def poly : List ℂ → ℝ → ℂ
  | [], _ => 0
  | [a], _ => a
  | a :: b :: l, t =>
    if t ≤ dist a b then AffineMap.lineMap a b (t / dist a b) else poly (b :: l) (t - dist a b)

lemma poly_zero : ∀ (a : ℂ) (l : List ℂ), poly (a :: l) 0 = a
  | a, [] => rfl
  | a, b :: l => by
    rw [poly, if_pos dist_nonneg, zero_div, AffineMap.lineMap_apply_zero]

lemma dist_lineMap_time {a b : ℂ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ dist a b) :
    dist (AffineMap.lineMap a b (s / dist a b)) (AffineMap.lineMap a b (t / dist a b))
      ≤ t - s := by
  rcases (dist_nonneg (x := a) (y := b)).lt_or_eq with h | h
  swap
  · have : a = b := dist_eq_zero.1 h.symm
    subst this
    rw [AffineMap.lineMap_same_apply, AffineMap.lineMap_same_apply, dist_self]
    linarith
  rw [dist_lineMap_lineMap, Real.dist_eq, ← sub_div, abs_div, abs_of_pos h, abs_sub_comm,
    abs_of_nonneg (by linarith), div_mul_cancel₀ _ h.ne']

lemma dist_poly_le : ∀ (l : List ℂ) (s t : ℝ), 0 ≤ s → s ≤ t →
    dist (poly l s) (poly l t) ≤ t - s
  | [], s, t, _, h => by simp [poly, h]
  | [a], s, t, _, h => by simp [poly, h]
  | a :: b :: l, s, t, hs, h => by
    rw [poly, poly]
    split_ifs with h1 h2 h2
    · exact dist_lineMap_time hs h h2
    · rw [not_le] at h2
      have i := dist_poly_le (b :: l) 0 (t - dist a b) le_rfl (by linarith)
      rw [poly_zero] at i
      have j := dist_lineMap_time (a := a) (b := b) hs h1 le_rfl
      have e : AffineMap.lineMap a b (dist a b / dist a b) = b := by
        rcases eq_or_ne (dist a b) 0 with h0 | h0
        · rw [h0, div_zero, AffineMap.lineMap_apply_zero]
          exact dist_eq_zero.1 h0
        · rw [div_self h0, AffineMap.lineMap_apply_one]
      rw [e] at j
      have := dist_triangle (AffineMap.lineMap a b (s / dist a b)) b
        (poly (b :: l) (t - dist a b))
      linarith
    · exact (h1 (h.trans h2)).elim
    · rw [not_le] at h1
      have i := dist_poly_le (b :: l) (s - dist a b) (t - dist a b) (by linarith) (by linarith)
      linarith

/-- The curve of a route, defined for all times. -/
noncomputable def curve (g : List ℂ) (t : ℝ) : ℂ := poly g (max t 0)

lemma dist_curve_le (g : List ℂ) (s t : ℝ) : dist (curve g s) (curve g t) ≤ |s - t| := by
  have key : ∀ s t : ℝ, s ≤ t → dist (curve g s) (curve g t) ≤ t - s := by
    intro s t h
    refine (dist_poly_le g _ _ (le_max_right _ _) (max_le_max_right 0 h)).trans ?_
    have := abs_max_sub_max_le_abs t s 0
    rw [abs_of_nonneg (sub_nonneg.2 h)] at this
    exact (le_abs_self _).trans this
  rcases le_total s t with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact key s t h
  · rw [dist_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact key t s h

lemma continuous_curve (g : List ℂ) : Continuous (curve g) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun s t => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact dist_curve_le g s t).continuous

/-- The time of the vertex number `i`. -/
noncomputable def time (g : List ℂ) (i : ℕ) : ℝ := pathLength (g.take (i + 1))

lemma time_zero (g : List ℂ) : time g 0 = 0 := by
  cases g <;> simp [time, pathLength]

lemma time_cons (a b : ℂ) (l : List ℂ) (i : ℕ) :
    time (a :: b :: l) (i + 1) = dist a b + time (b :: l) i := by
  simp [time, pathLength, List.take_succ_cons]

lemma time_nonneg (g : List ℂ) (i : ℕ) : 0 ≤ time g i := pathLength_nonneg _

/-- Every time lies on an edge. -/
lemma exists_edge : ∀ (g : List ℂ) (t : ℝ), 2 ≤ g.length → 0 ≤ t → t ≤ pathLength g →
    ∃ i, ∃ h : i + 1 < g.length, time g i ≤ t ∧ t ≤ time g (i + 1) ∧
      time g (i + 1) = time g i + dist (g[i]'(by omega)) (g[i + 1]) ∧
      poly g t ∈ segment ℝ (g[i]'(by omega)) (g[i + 1])
  | [], _, h, _, _ => by simp at h
  | [_], _, h, _, _ => by simp at h
  | a :: b :: l, t, _, t0, tL => by
    have seg : ∀ s : ℝ, 0 ≤ s → s ≤ dist a b →
        AffineMap.lineMap a b (s / dist a b) ∈ segment ℝ a b := by
      intro s s0 s1
      rw [segment_eq_image_lineMap]
      exact ⟨_, ⟨div_nonneg s0 dist_nonneg, div_le_one_of_le₀ s1 dist_nonneg⟩, rfl⟩
    have t1 : time (a :: b :: l) 1 = dist a b := by
      rw [time_cons, time_zero, add_zero]
    by_cases h : t ≤ dist a b
    · refine ⟨0, by simp, by rw [time_zero]; exact t0, by rw [t1]; exact h, ?_, ?_⟩
      · rw [t1, time_zero, zero_add]; rfl
      · rw [poly, if_pos h]
        exact seg t t0 h
    rw [not_le] at h
    have e : pathLength (a :: b :: l) = dist a b + pathLength (b :: l) := rfl
    cases l with
    | nil =>
      simp only [pathLength, add_zero] at tL
      exact absurd tL (not_le.2 h)
    | cons c l =>
      obtain ⟨i, hi, h1, h2, h3, h4⟩ := exists_edge (b :: c :: l) (t - dist a b)
        (by simp) (by linarith) (by linarith)
      refine ⟨i + 1, by simpa using hi, ?_, ?_, ?_, ?_⟩
      · rw [time_cons]; linarith
      · rw [time_cons]; linarith
      · rw [time_cons a b, h3, time_cons a b, add_assoc]; rfl
      · rw [poly, if_neg (not_le.2 h)]
        exact h4

lemma pathLength_split : ∀ (g : List ℂ) (i : ℕ), i < g.length →
    pathLength g = time g i + pathLength (g.drop i)
  | [], i, h => by simp at h
  | [a], i, h => by
    obtain rfl : i = 0 := by simpa using h
    simp [time, pathLength]
  | a :: b :: l, 0, _ => by simp [time_zero]
  | a :: b :: l, i + 1, h => by
    rw [time_cons, List.drop_succ_cons, add_assoc,
      ← pathLength_split (b :: l) i (by simpa using h)]
    rfl

lemma curve_zero (a : ℂ) (l : List ℂ) : curve (a :: l) 0 = a := by
  rw [curve, max_self, poly_zero]

lemma curve_end (g : List ℂ) (b : ℂ) (h : g.getLast? = some b) :
    curve g (pathLength g) = b := by
  have key : ∀ g : List ℂ, g.getLast? = some b → poly g (pathLength g) = b := by
    intro g
    induction g with
    | nil => simp
    | cons a g ih =>
      intro h
      cases g with
      | nil => simpa [poly] using h
      | cons c g =>
        have h' : (c :: g).getLast? = some b := by simpa [List.getLast?_cons_cons] using h
        have e : pathLength (a :: c :: g) = dist a c + pathLength (c :: g) := rfl
        rw [poly, e]
        split_ifs with h1
        · have p0 : pathLength (c :: g) = 0 :=
            le_antisymm (by linarith) (pathLength_nonneg _)
          have cb : c = b := by
            have := dist_le_pathLength (c :: g) c b rfl h'
            rw [p0] at this
            exact dist_le_zero.1 this
          rw [p0, add_zero, ← cb]
          rcases eq_or_ne (dist a c) 0 with h0 | h0
          · rw [h0, div_zero, AffineMap.lineMap_apply_zero]
            exact dist_eq_zero.1 h0
          · rw [div_self h0, AffineMap.lineMap_apply_one]
        · rw [add_sub_cancel_left]
          exact ih h'
  rw [curve, max_eq_left (pathLength_nonneg g)]
  exact key g h

/-! ### The cutting times -/

/-- The last time within `r` of the point at time `s`. -/
lemma exists_last {γ : ℝ → ℂ} (hγ : Continuous γ) {L r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (hsL : s ≤ L) :
    ∃ t, s ≤ t ∧ t ≤ L ∧ dist (γ t) (γ s) ≤ r ∧ (∀ u, t < u → u ≤ L → r < dist (γ u) (γ s)) ∧
      (t < L → dist (γ t) (γ s) = r) := by
  set A : Set ℝ := Icc 0 L ∩ {t | dist (γ t) (γ s) ≤ r} with hA
  have Ac : IsCompact A :=
    isCompact_Icc.inter_right (isClosed_le (hγ.dist continuous_const) continuous_const)
  have sA : s ∈ A := ⟨⟨hs, hsL⟩, by change dist (γ s) (γ s) ≤ r; rw [dist_self]; exact hr.le⟩
  obtain ⟨t, tA, tmax⟩ := Ac.exists_isGreatest ⟨s, sA⟩
  have far : ∀ u, t < u → u ≤ L → r < dist (γ u) (γ s) := by
    intro u tu uL
    by_contra h
    exact absurd (tmax ⟨⟨tA.1.1.trans tu.le, uL⟩, not_lt.1 h⟩) (not_le.2 tu)
  refine ⟨t, tmax sA, tA.1.2, tA.2, far, fun tL => le_antisymm tA.2 ?_⟩
  by_contra h
  rw [not_le] at h
  have c : Continuous fun u => dist (γ u) (γ s) := hγ.dist continuous_const
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuous_iff.1 c t (r - dist (γ t) (γ s)) (by linarith)
  set u := min L (t + δ / 2) with hu
  have tu : t < u := lt_min tL (by linarith)
  have du : dist u t < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    have := min_le_right L (t + δ / 2)
    linarith
  have h1 := hδ u du
  rw [Real.dist_eq, abs_lt] at h1
  have h2 := far u tu (min_le_left _ _)
  linarith [h1.2]

/-- **Cutting a curve** into pieces whose ends have distance `r`, such that the ends of different
pieces are at least `r` apart. -/
lemma exists_cut {γ : ℝ → ℂ} (hγ : ∀ s t, dist (γ s) (γ t) ≤ |s - t|) {L r : ℝ} (hr : 0 < r)
    (hL : 0 ≤ L) :
    ∃ (n : ℕ) (s : ℕ → ℝ), s 0 = 0 ∧ (∀ k ≤ n, 0 ≤ s k ∧ s k ≤ L) ∧
      (∀ k < n, s k + r ≤ s (k + 1) ∧ dist (γ (s (k + 1))) (γ (s k)) = r) ∧
      (∀ j ≤ n, ∀ k ≤ n, j ≠ k → r ≤ dist (γ (s j)) (γ (s k))) ∧
      dist (γ L) (γ (s n)) ≤ r := by
  classical
  have hc : Continuous γ := (LipschitzWith.of_dist_le_mul (K := 1) fun s t => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]; exact hγ s t).continuous
  have step : ∀ x : ℝ, ∃ t, 0 ≤ x → x ≤ L → x ≤ t ∧ t ≤ L ∧ dist (γ t) (γ x) ≤ r ∧
      (∀ u, t < u → u ≤ L → r < dist (γ u) (γ x)) ∧ (t < L → dist (γ t) (γ x) = r) := by
    intro x
    by_cases h : 0 ≤ x ∧ x ≤ L
    · obtain ⟨t, ht⟩ := exists_last hc hr h.1 h.2
      exact ⟨t, fun _ _ => ht⟩
    · exact ⟨0, fun a b => (h ⟨a, b⟩).elim⟩
  choose nx hnx using step
  set s : ℕ → ℝ := fun k => nx^[k] 0 with hs
  have ss : ∀ k, s (k + 1) = nx (s k) := fun k => Function.iterate_succ_apply' nx k 0
  have range : ∀ k, 0 ≤ s k ∧ s k ≤ L := by
    intro k
    induction k with
    | zero => exact ⟨le_rfl, hL⟩
    | succ k ih =>
      have h := hnx (s k) ih.1 ih.2
      rw [ss]
      exact ⟨ih.1.trans h.1, h.2.1⟩
  have sp : ∀ k, s (k + 1) < L → s k + r ≤ s (k + 1) ∧ dist (γ (s (k + 1))) (γ (s k)) = r := by
    intro k hk
    have h := hnx (s k) (range k).1 (range k).2
    rw [← ss] at h
    have d := h.2.2.2.2 hk
    have := hγ (s (k + 1)) (s k)
    rw [d, abs_of_nonneg (sub_nonneg.2 h.1)] at this
    exact ⟨by linarith, d⟩
  have ex : ∃ k, s (k + 1) = L := by
    by_contra h
    push Not at h
    have lt : ∀ k, s (k + 1) < L := fun k => lt_of_le_of_ne (range _).2 (h k)
    have grow : ∀ k : ℕ, (k : ℝ) * r ≤ s k := by
      intro k
      induction k with
      | zero => simp [hs]
      | succ k ih =>
        have := (sp k (lt k)).1
        push_cast
        linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (L / r)
    rw [div_lt_iff₀ hr] at hk
    exact absurd ((grow k).trans (range k).2) (not_le.2 hk)
  set n := Nat.find ex with hn
  have en : s (n + 1) = L := Nat.find_spec ex
  have lt : ∀ k < n, s (k + 1) < L := fun k hk =>
    lt_of_le_of_ne (range _).2 (Nat.find_min ex hk)
  have mono : ∀ j k, j ≤ k → k ≤ n → s j ≤ s k := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ k _ ih =>
      intro hk
      exact (ih (by omega)).trans (by linarith [(sp k (lt k (by omega))).1])
  have sep : ∀ j ≤ n, ∀ k, j < k → k ≤ n → r ≤ dist (γ (s k)) (γ (s j)) := by
    intro j _ k hjk hk
    rcases (Nat.succ_le_of_lt hjk).eq_or_lt with h | h
    · rw [← h]
      exact (sp j (lt j (by omega))).2.ge
    have h1 : s (j + 1) < s k := by
      have := (sp (j + 1) (lt (j + 1) (by omega))).1
      have := mono (j + 2) k (by omega) hk
      change s (j + 1) + r ≤ s (j + 2) at *
      linarith
    have h2 := hnx (s j) (range j).1 (range j).2
    rw [← ss] at h2
    exact (h2.2.2.2.1 _ h1 (range k).2).le
  refine ⟨n, s, rfl, fun k _ => range k, fun k hk => sp k (lt k hk), fun j hj k hk hjk => ?_, ?_⟩
  · rcases lt_or_gt_of_ne hjk with h | h
    · rw [dist_comm]; exact sep j hj k h hk
    · exact sep k hk j h hj
  · have h := hnx (s n) (range n).1 (range n).2
    rw [← ss, en] at h
    exact h.2.2.1

/-! ### Counting the good pieces -/

/-- There are many pieces which point forward and are not bad. -/
lemma count_good {n : ℕ} {c : ℕ → ℂ} {B : Finset ℕ} {X r μ L a ε δ M : ℝ} (hμ : 1 ≤ μ)
    (hM : 1 ≤ M) (hr : 0 < r) (hc : ∀ k < n, ‖c k‖ ≤ r)
    (hre : X - 3 * r ≤ ∑ k ∈ Finset.range n, (c k).re) (hL : L ≤ μ * X * (1 + δ))
    (hB : B ⊆ Finset.range n) (hBc : (B.card : ℝ) ≤ ε * n)
    (hsum : μ * (n - B.card) * (r - a) + B.card * r ≤ L) (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hδ : 0 ≤ δ) (hκ : δ + a / r + ε ≤ 1 / (100 * M ^ 2)) (hX : 400 * M ^ 2 * r ≤ X) :
    X / (2 * r)
      ≤ (((Finset.range n \ B).filter fun k => r - (c k).re ≤ r / M ^ 2).card : ℝ) := by
  have M2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have M0 : 0 < M ^ 2 := by linarith
  have μ0 : 0 < μ := by linarith
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  set κ := δ + a / r + ε with hκd
  have ar : 0 ≤ a / r := div_nonneg ha hr.le
  have κ0 : 0 ≤ κ := by positivity
  have κ1 : κ ≤ 1 / 100 := by
    refine hκ.trans (one_div_le_one_div_of_le (by norm_num) ?_)
    linarith
  have b0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have re : ∀ k < n, (c k).re ≤ r := fun k hk => (Complex.re_le_norm _).trans (hc k hk)
  have sre : ∑ k ∈ Finset.range n, (c k).re ≤ n * r := by
    refine (Finset.sum_le_sum fun k hk => re k (Finset.mem_range.1 hk)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have ar' : a = a / r * r := (div_mul_cancel₀ a hr.ne').symm
  -- the number of pieces
  have h1 : (n - B.card) * (r - a) + B.card * r / μ ≤ X * (1 + δ) := by
    have e : (n - B.card) * (r - a) + B.card * r / μ
        = (μ * (n - B.card) * (r - a) + B.card * r) / μ := by field_simp
    rw [e, div_le_iff₀ μ0]
    exact hsum.trans (hL.trans_eq (by ring))
  have h2 : (n : ℝ) * r * (1 - a / r - ε) ≤ X * (1 + δ) := by
    have p : 0 ≤ B.card * r / μ := by positivity
    have q : (B.card : ℝ) * (r - a) ≤ ε * n * r := by
      have e1 : (B.card : ℝ) * (r - a) ≤ B.card * r :=
        mul_le_mul_of_nonneg_left (by linarith) b0
      exact e1.trans (mul_le_mul_of_nonneg_right hBc hr.le)
    have e : (n : ℝ) * r * (1 - a / r - ε) = n * (r - a) - ε * n * r := by
      have : a / r * r = a := ar'.symm
      linear_combination -(n : ℝ) * this
    rw [e]
    have e2 : ((n : ℝ) - B.card) * (r - a) = n * (r - a) - B.card * (r - a) := by ring
    linarith
  have h3 : (n : ℝ) * r ≤ X * (1 + 3 * κ) := by
    have pos : 0 < 1 - a / r - ε := by linarith
    refine le_of_mul_le_mul_right (h2.trans ?_) pos
    have : 1 + δ ≤ (1 + 3 * κ) * (1 - a / r - ε) := by
      have s : a / r + ε = κ - δ := by rw [hκd]; ring
      have e : (1 + 3 * κ) * (1 - a / r - ε) = (1 + 3 * κ) * (1 - (κ - δ)) := by
        rw [← s]; ring
      rw [e]
      have : 0 ≤ κ * (1 - 3 * κ) := mul_nonneg κ0 (by linarith)
      have : 0 ≤ δ * (3 * κ) := by positivity
      nlinarith
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left this X0.le
  have h4 : X - 3 * r ≤ n * r := hre.trans sre
  -- the pieces which point badly
  set F := (Finset.range n).filter fun k => ¬ r - (c k).re ≤ r / M ^ 2 with hF
  have h5 : (F.card : ℝ) * (r / M ^ 2) ≤ 3 * κ * X + 3 * r := by
    have e : (F.card : ℝ) * (r / M ^ 2) = ∑ _k ∈ F, r / M ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have s : ∑ _k ∈ F, r / M ^ 2 ≤ ∑ k ∈ F, (r - (c k).re) :=
      Finset.sum_le_sum fun k hk => (not_le.1 (Finset.mem_filter.1 hk).2).le
    have t : ∑ k ∈ F, (r - (c k).re) ≤ ∑ k ∈ Finset.range n, (r - (c k).re) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k hk _ =>
        sub_nonneg.2 (re k (Finset.mem_range.1 hk))
    have u : ∑ k ∈ Finset.range n, (r - (c k).re)
        = n * r - ∑ k ∈ Finset.range n, (c k).re := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  have h6 : (F.card : ℝ) ≤ X / (10 * r) := by
    have k1 : 3 * κ * X * M ^ 2 ≤ 3 * X / 100 := by
      have : κ * M ^ 2 ≤ 1 / 100 := by
        have := mul_le_mul_of_nonneg_right hκ M0.le
        refine this.trans_eq ?_
        field_simp
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ 3 * X by linarith)
      linarith
    have k2 : 3 * r * M ^ 2 ≤ 3 * X / 400 := by linarith
    have : (F.card : ℝ) * r ≤ X / 10 := by
      have := mul_le_mul_of_nonneg_right h5 M0.le
      have e : (F.card : ℝ) * (r / M ^ 2) * M ^ 2 = F.card * r := by field_simp
      rw [e] at this
      linarith
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h7 : (B.card : ℝ) ≤ X / (10 * r) := by
    have e1 : (n : ℝ) * r ≤ 2 * X := by
      have : X * (3 * κ) ≤ X * 1 := mul_le_mul_of_nonneg_left (by linarith) X0.le
      linarith
    have e2 : (B.card : ℝ) * r ≤ X / 10 := by
      have a1 := mul_le_mul_of_nonneg_right hBc hr.le
      have a2 : ε ≤ 1 / 100 := by linarith
      have a3 : ε * (n * r) ≤ 1 / 100 * (2 * X) :=
        mul_le_mul a2 e1 (by positivity) (by norm_num)
      linarith
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h8 : n ≤ ((Finset.range n \ B).filter fun k => r - (c k).re ≤ r / M ^ 2).card
      + F.card + B.card := by
    have sub : Finset.range n ⊆ ((Finset.range n \ B).filter fun k => r - (c k).re ≤ r / M ^ 2)
        ∪ F ∪ B := by
      intro k hk
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, hF]
      by_cases kb : k ∈ B
      · exact Or.inr kb
      by_cases kf : r - (c k).re ≤ r / M ^ 2
      · exact Or.inl (Or.inl ⟨⟨hk, kb⟩, kf⟩)
      · exact Or.inl (Or.inr ⟨hk, kf⟩)
    have := Finset.card_le_card sub
    rw [Finset.card_range] at this
    exact this.trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have h9 : X / r - 3 ≤ n := by
    rw [sub_le_iff_le_add, div_le_iff₀ hr]
    linarith
  have h10 : (100 : ℝ) ≤ X / r := by
    rw [le_div_iff₀ hr]
    have : 400 * 1 * r ≤ 400 * M ^ 2 * r :=
      mul_le_mul_of_nonneg_right (by linarith) hr.le
    linarith
  have h11 : (n : ℝ) ≤ ((((Finset.range n \ B).filter
      fun k => r - (c k).re ≤ r / M ^ 2).card : ℕ) : ℝ) + F.card + B.card := by
    exact_mod_cast h8
  have e1 : X / (10 * r) = X / r / 10 := by field_simp
  have e2 : X / (2 * r) = X / r / 2 := by field_simp
  rw [e1] at h6 h7
  rw [e2]
  linarith

/-! ### Walks through rare squares -/

/-- The walk with start `w.1` and steps `w.2`. -/
noncomputable def walk {n : ℕ} (w : (ℤ × ℤ) × (Fin n → ℤ × ℤ)) (k : ℕ) : ℤ × ℤ :=
  w.1 + ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), w.2 i

/-- Every sequence is such a walk. -/
lemma walk_steps {n : ℕ} (u : ℕ → ℤ × ℤ) {k : ℕ} (hk : k ≤ n) :
    walk (u 0, fun i : Fin n => u (i + 1) - u i) k = u k := by
  unfold walk
  dsimp only
  have e : ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), (u (i + 1) - u i)
      = ∑ i ∈ Finset.range k, (u (i + 1) - u i) := by
    refine Finset.sum_bij (fun i _ => (i : ℕ)) (fun i hi => ?_) (fun i _ j _ h => Fin.ext h)
      (fun j hj => ?_) (fun _ _ => rfl)
    · exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2
    · rw [Finset.mem_range] at hj
      exact ⟨⟨j, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, rfl⟩
  rw [e, Finset.sum_range_sub, add_sub_cancel]

/-- A fixed set of distinct sites, and the union over its large subsets. -/
lemma measure_many_bad {α : Type*} [MeasurableSpace α] {μ : Measure α} (bad : ℤ × ℤ → Set α)
    (p : ℝ≥0∞) (hp : p ≤ 1) (R : ℕ)
    (hind : ∀ T : Finset (ℤ × ℤ), (T : Set (ℤ × ℤ)).Pairwise (fun a b => ¬ Grid.Near R a b) →
      μ (⋂ q ∈ T, bad q) ≤ p ^ T.card)
    {n : ℕ} (v : ℕ → ℤ × ℤ) (hv : ∀ j < n, ∀ k < n, v j = v k → j = k) (m : ℕ) :
    μ {a | ∃ T ⊆ Finset.range n, m ≤ T.card ∧ ∀ k ∈ T, a ∈ bad (v k)}
      ≤ 2 ^ n * p ^ (m / (2 * R + 1) ^ 2) := by
  classical
  set F := (Finset.range n).powerset.filter fun T => m ≤ T.card with hF
  have sub : {a | ∃ T ⊆ Finset.range n, m ≤ T.card ∧ ∀ k ∈ T, a ∈ bad (v k)}
      ⊆ ⋃ T ∈ F, ⋂ q ∈ T.image v, bad q := by
    rintro a ⟨T, hT, hm, hb⟩
    refine mem_iUnion₂.2 ⟨T, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hT, hm⟩, ?_⟩
    refine mem_iInter₂.2 fun q hq => ?_
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hq
    exact hb k hk
  have one : ∀ T ∈ F, μ (⋂ q ∈ T.image v, bad q) ≤ p ^ (m / (2 * R + 1) ^ 2) := by
    intro T hT
    obtain ⟨hT, hm⟩ := Finset.mem_filter.1 hT
    rw [Finset.mem_powerset] at hT
    obtain ⟨T', h1, h2, h3⟩ := Grid.exists_separated R (T.image v)
    have card : (T.image v).card = T.card := by
      refine Finset.card_image_of_injOn fun j hj k hk h => ?_
      exact hv j (Finset.mem_range.1 (hT hj)) k (Finset.mem_range.1 (hT hk)) h
    refine (measure_mono (biInter_subset_biInter_left h1)).trans ((hind T' h2).trans ?_)
    refine pow_le_pow_of_le_one zero_le hp ?_
    refine Nat.div_le_of_le_mul ?_
    rw [mul_comm]
    exact hm.trans (card ▸ h3)
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum one).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_left ?_ _
  have : F.card ≤ 2 ^ n := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_powerset, Finset.card_range]
  exact_mod_cast this

end P71
end ProximityRoutesKPZ
