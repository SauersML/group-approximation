/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Analytic.Ring
public import FiniteRangeExclusion.Growth.Line.Box
public import FiniteRangeExclusion.Growth.Sign.Window
public import FiniteRangeExclusion.Growth.Window.Unroll

/-!
# Growth with window moves on a large ring, near one site

On a ring a window move takes a uniform path with the same ends in the window (`meanMat`).  On the line,
and in a box, the new path comes from a uniform permutation of the steps (`windowMean`).  Both are the
uniform mean over all fronts that agree with the old one outside the window (`act_mean_unroll`).

So on functions of the heights at finitely many sites the generator of growth with window moves on a
large ring is the one on the line (`op_unroll`), and the same holds for its powers
(`exists_pow_unroll`).  How large the ring has to be depends on these sites and on the power only.  For
boxes the same is known (`Line.exists_agree`).
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix

namespace FiniteRangeExclusion.Growth.Window

open Line (Sees)

variable {N m : ℕ}

/-! ### The steps of a front in a window -/

/-- The steps of the front `g` from the site `y` to the site `y + m + 1`. -/
def stepsOf (m : ℕ) (y : ℤ) (g : Front) : Steps m := fun i ↦
  decide (g (y + ((i : ℕ) : ℤ) + 1) = g (y + ((i : ℕ) : ℤ)) + 1)

theorem inc_stepsOf (y : ℤ) (g : Front) (i : Fin (m + 1)) :
    g (y + ((i : ℕ) : ℤ) + 1) = g (y + ((i : ℕ) : ℤ)) + inc (stepsOf m y g i) := by
  rcases inc_cases (stepsOf m y g i) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2]
    exact of_decide_eq_true h1
  · rw [h2]
    have h3 : ¬ g (y + ((i : ℕ) : ℤ) + 1) = g (y + ((i : ℕ) : ℤ)) + 1 := of_decide_eq_false h1
    have h4 := g.step (y + ((i : ℕ) : ℤ))
    omega

theorem eq_add_height (y : ℤ) (g : Front) (k : ℕ) (hk : k ≤ m + 1) :
    g (y + (k : ℤ)) = g y + height (stepsOf m y g) k := by
  induction k with
  | zero => rw [height_zero, Nat.cast_zero, add_zero, add_zero]
  | succ k ih =>
    have h1 : g (y + (k : ℤ) + 1) = g (y + (k : ℤ)) + inc (stepsOf m y g ⟨k, hk⟩) :=
      inc_stepsOf y g ⟨k, hk⟩
    have h2 : height (stepsOf m y g) (k + 1) =
        height (stepsOf m y g) k + inc (stepsOf m y g ⟨k, hk⟩) := height_succ _ ⟨k, hk⟩
    have h3 : y + ((k + 1 : ℕ) : ℤ) = y + (k : ℤ) + 1 := by
      push_cast
      ring
    rw [h3, h1, h2, ih (by omega)]
    ring

/-- The steps are determined by the heights. -/
theorem stepsOf_eq {y : ℤ} {g : Front} {s : Steps m} (c : ℤ)
    (h : ∀ r : ℕ, r ≤ m + 1 → g (y + (r : ℤ)) = c + height s r) : stepsOf m y g = s := by
  funext i
  have h1 := h (i : ℕ) i.isLt.le
  have h2 := h ((i : ℕ) + 1) i.isLt
  have h3 := height_succ s i
  have h4 : y + (((i : ℕ) + 1 : ℕ) : ℤ) = y + ((i : ℕ) : ℤ) + 1 := by
    push_cast
    ring
  rw [h4] at h2
  have h5 := inc_stepsOf y g i
  have h6 : inc (stepsOf m y g i) = inc (s i) := by omega
  rcases inc_cases (stepsOf m y g i) with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases inc_cases (s i) with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · rw [a1, b1]
  · omega
  · omega
  · rw [a1, b1]

/-- A path with the same ends can be put into the window. -/
theorem exists_insert {y : ℤ} {s : Steps m} {f : Front} (e : SameEnds (stepsOf m y f) s) :
    ∃ g : Front, (∀ z, ¬ (y < z ∧ z ≤ y + m) → g z = f z) ∧
      ∀ r : ℕ, r ≤ m + 1 → g (y + (r : ℤ)) = f y + height s r := by
  obtain ⟨v, hv⟩ : ∃ v : ℤ → ℤ, ∀ z, v z =
      if y ≤ z ∧ z ≤ y + m then f y + height s (z - y).toNat else f z := ⟨_, fun _ ↦ rfl⟩
  have e' : height (stepsOf m y f) (m + 1) = height s (m + 1) := e
  have inside : ∀ r : ℕ, r ≤ m + 1 → v (y + (r : ℤ)) = f y + height s r := by
    intro r hr
    rw [hv]
    by_cases h1 : r ≤ m
    · have h2 : (y + (r : ℤ) - y).toNat = r := by omega
      rw [if_pos (by omega), h2]
    · obtain rfl : r = m + 1 := by omega
      rw [if_neg (by omega), eq_add_height y f (m + 1) le_rfl, e']
  have outside : ∀ z, ¬ (y ≤ z ∧ z ≤ y + m) → v z = f z := fun z hz ↦ by rw [hv, if_neg hz]
  have base : v y = f y := by
    have h1 := inside 0 (Nat.zero_le _)
    rw [height_zero, Nat.cast_zero, add_zero, add_zero] at h1
    exact h1
  have even0 : Even (v 0) := by
    have h1 : Even (v 0 - f 0) := by
      by_cases hz : y ≤ 0 ∧ 0 ≤ y + m
      · obtain ⟨r, hr⟩ : ∃ r : ℕ, (0 : ℤ) = y + (r : ℤ) := ⟨(-y).toNat, by omega⟩
        have hr' : r ≤ m + 1 := by omega
        have h2 : v 0 = f y + height s r := (congrArg v hr).trans (inside r hr')
        have h3 : f 0 = f y + height (stepsOf m y f) r :=
          (congrArg (fun z : ℤ ↦ f z) hr).trans (eq_add_height y f r hr')
        rw [h2, h3, add_sub_add_left_eq_sub]
        exact even_height_sub _ _ _
      · rw [outside 0 hz, sub_self]
        exact ⟨0, (add_zero 0).symm⟩
    have h2 : Even (v 0 - f 0 + f 0) := h1.add f.2.1
    rwa [sub_add_cancel] at h2
  have step : ∀ z, v (z + 1) = v z + 1 ∨ v (z + 1) = v z - 1 := by
    intro z
    by_cases hz : y ≤ z ∧ z ≤ y + m
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, z = y + (r : ℤ) := ⟨(z - y).toNat, by omega⟩
      have hr : r < m + 1 := by omega
      have h1 := inside r hr.le
      have h2 := inside (r + 1) hr
      have h3 : height s (r + 1) = height s r + inc (s ⟨r, hr⟩) := height_succ s ⟨r, hr⟩
      have h4 : y + ((r + 1 : ℕ) : ℤ) = y + (r : ℤ) + 1 := by
        push_cast
        ring
      rw [h4] at h2
      rcases inc_cases (s ⟨r, hr⟩) with ⟨-, h5⟩ | ⟨-, h5⟩
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · have h1 : v (z + 1) = f (z + 1) := by
        by_cases h2 : z + 1 = y
        · rw [h2, base]
        · exact outside _ (by omega)
      rw [outside z hz, h1]
      exact f.step z
  refine ⟨⟨v, even0, step⟩, fun z hz ↦ ?_, inside⟩
  change v z = f z
  by_cases h1 : z = y
  · rw [h1, base]
  · exact outside z (by omega)

/-! ### Windows on a large ring -/

theorem stepsAt_cast (y : ℤ) (h : RingHeight N) :
    stepsAt m (y : ZMod N) h = stepsOf m y (unroll h) := by
  refine (stepsOf_eq (h.1 (y : ZMod N)) fun r hr ↦ ?_).symm
  rw [unroll_apply, Int.cast_add, Int.cast_natCast]
  exact height_site h _ hr

variable [NeZero N]

/-- The new path in a window near `0`, seen from the line. -/
theorem insertPath_near {L K : ℕ} (hN : K + L + m + 1 < N) {y z : ℤ} (hy : -(K : ℤ) ≤ y ∧ y ≤ K)
    (hz : -(L : ℤ) ≤ z ∧ z ≤ L) {h : RingHeight N} {s : Steps m}
    (e : SameEnds (stepsAt m (y : ZMod N) h) s) {g : Front}
    (h1 : ∀ z, ¬ (y < z ∧ z ≤ y + m) → g z = unroll h z)
    (h2 : ∀ r : ℕ, r ≤ m + 1 → g (y + (r : ℤ)) = unroll h y + height s r) :
    unroll (insertPath (y : ZMod N) s h) z = g z := by
  have hm : m + 1 < N := by omega
  rw [unroll_apply, insertPath_val hm e]
  by_cases hw : y < z ∧ z ≤ y + m
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, z = y + (r : ℤ) := ⟨(z - y).toNat, by omega⟩
    have hr : r ≤ m + 1 := by omega
    rw [h2 r hr, Int.cast_add, Int.cast_natCast, Loops.put_add h.2 hm (rise_eq e) hr]
    rfl
  · rw [h1 z hw]
    by_cases hv : ((z : ZMod N) - (y : ZMod N)).val < m + 1
    · have h3 := Loops.add_val_sub (y : ZMod N) (z : ZMod N)
      obtain ⟨t, ht⟩ : ∃ t, t = ((z : ZMod N) - (y : ZMod N)).val := ⟨_, rfl⟩
      rw [← ht] at h3 hv
      have h4 : (z : ZMod N) = ((y + (t : ℤ) : ℤ) : ZMod N) := by
        rw [Int.cast_add, Int.cast_natCast, h3]
      have h5 := (cast_inj_of_lt (abs_lt.2 ⟨by omega, by omega⟩)).1 h4
      obtain rfl : z = y := by omega
      exact Loops.put_base _ _ _
    · exact Loops.put_of_ge s h.1 (not_lt.1 hv)

/-- A window far from `0` is not seen. -/
theorem insertPath_far {L K : ℕ} (hK : L + m ≤ K) (hm : m + 1 < N) {x : ZMod N}
    (hx : ∀ i : ℤ, -(K : ℤ) ≤ i → i ≤ K → (i : ZMod N) ≠ x) {z : ℤ} (hz : -(L : ℤ) ≤ z ∧ z ≤ L)
    {h : RingHeight N} {s : Steps m} (e : SameEnds (stepsAt m x h) s) :
    unroll (insertPath x s h) z = unroll h z := by
  rw [unroll_apply, insertPath_val hm e]
  refine Loops.put_of_ge s h.1 (not_lt.1 fun hv ↦ ?_)
  have h3 := Loops.add_val_sub x (z : ZMod N)
  obtain ⟨t, ht⟩ : ∃ t, t = ((z : ZMod N) - x).val := ⟨_, rfl⟩
  rw [← ht] at h3 hv
  refine hx (z - (t : ℤ)) (by omega) (by omega) ?_
  rw [Int.cast_sub, Int.cast_natCast, ← h3, add_sub_cancel_right]

omit [NeZero N] in
theorem act_mean_eq (x : ZMod N) (G : RingHeight N → ℝ) (h : RingHeight N) :
    act (meanMat m) x G h = classMean (stepsAt m x h) fun s ↦ G (insertPath x s h) :=
  meanMat_mulVec (fun s ↦ G (insertPath x s h)) (stepsAt m x h)

/-- **A window move on the ring is one on the line.** -/
theorem act_mean_unroll {L K : ℕ} (hN : K + L + m + 1 < N) {F : Front → ℝ}
    (hF : Sees (Icc (-(L : ℤ)) L) F) {y : ℤ} (hy : -(K : ℤ) ≤ y ∧ y ≤ K) (h : RingHeight N) :
    act (meanMat m) (y : ZMod N) (fun h ↦ F (unroll h)) h = windowMean m y F (unroll h) := by
  have o : stepsAt m (y : ZMod N) h = stepsOf m y (unroll h) := stepsAt_cast y h
  have same : ∀ g ∈ Sign.Front.windowClass m y (unroll h),
      SameEnds (stepsAt m (y : ZMod N) h) (stepsOf m y g) := by
    intro g hg
    have h1 := Sign.Front.mem_windowClass.1 hg
    have a1 := eq_add_height (m := m) y (unroll h) (m + 1) le_rfl
    have a2 := eq_add_height (m := m) y g (m + 1) le_rfl
    rw [h1 y (by omega), h1 (y + ((m + 1 : ℕ) : ℤ)) (by omega)] at a2
    rw [o]
    change height (stepsOf m y (unroll h)) (m + 1) = height (stepsOf m y g) (m + 1)
    omega
  have key : ∀ Φ : Steps m → ℝ, ∑ g ∈ Sign.Front.windowClass m y (unroll h), Φ (stepsOf m y g) =
      ∑ s with SameEnds (stepsAt m (y : ZMod N) h) s, Φ s := by
    intro Φ
    refine sum_bij (fun g _ ↦ stepsOf m y g) (fun g hg ↦ mem_filter.2 ⟨mem_univ _, same g hg⟩)
      (fun g hg g' hg' e ↦ ?_) (fun s hs ↦ ?_) fun _ _ ↦ rfl
    · have e' : stepsOf m y g = stepsOf m y g' := e
      have h1 := Sign.Front.mem_windowClass.1 hg
      have h2 := Sign.Front.mem_windowClass.1 hg'
      refine Front.ext_iff'.2 fun z ↦ ?_
      by_cases hz : y < z ∧ z ≤ y + m
      · obtain ⟨r, rfl⟩ : ∃ r : ℕ, z = y + (r : ℤ) := ⟨(z - y).toNat, by omega⟩
        have hr : r ≤ m + 1 := by omega
        rw [eq_add_height (m := m) y g r hr, eq_add_height (m := m) y g' r hr, e', h1 y (by omega),
          h2 y (by omega)]
      · rw [h1 z hz, h2 z hz]
    · have h1 : SameEnds (stepsOf m y (unroll h)) s := by
        rw [← o]
        exact (mem_filter.1 hs).2
      obtain ⟨g, g1, g2⟩ := exists_insert h1
      exact ⟨g, Sign.Front.mem_windowClass.2 g1, stepsOf_eq _ g2⟩
  have num : ∑ g ∈ Sign.Front.windowClass m y (unroll h), F g =
      ∑ s with SameEnds (stepsAt m (y : ZMod N) h) s, F (unroll (insertPath (y : ZMod N) s h)) := by
    refine Eq.trans (sum_congr rfl fun g hg ↦ ?_)
      (key fun s ↦ F (unroll (insertPath (y : ZMod N) s h)))
    have h1 := Sign.Front.mem_windowClass.1 hg
    refine hF _ _ fun z hz ↦ (insertPath_near hN hy (mem_Icc.1 hz) (same g hg) h1 fun r hr ↦ ?_).symm
    rw [eq_add_height (m := m) y g r hr, h1 y (by omega)]
  have den : ((Sign.Front.windowClass m y (unroll h)).card : ℝ) =
      (#{s : Steps m | SameEnds (stepsAt m (y : ZMod N) h) s} : ℝ) := by
    have h1 := key fun _ ↦ 1
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at h1
    exact h1
  have avg : (Sign.Front.windowClasses m y).avg F (unroll h) =
      (∑ g ∈ Sign.Front.windowClass m y (unroll h), F g) /
        ((Sign.Front.windowClass m y (unroll h)).card : ℝ) := rfl
  rw [act_mean_eq, Sign.Front.windowMean_eq_avg, avg, classMean, num, den]

/-! ### All windows and all sites -/

/-- **All window moves on the ring together.** -/
theorem hasSum_window {L K : ℕ} (hK : L + m ≤ K) (hN : 2 * K + m + 1 < N) {F : Front → ℝ}
    (hF : Sees (Icc (-(L : ℤ)) L) F) (h : RingHeight N) :
    HasSum (fun y : ℤ ↦ windowMean m y F (unroll h) - F (unroll h))
      (total N (meanMat m - 1) (fun h ↦ F (unroll h)) h) := by
  have hm : m + 1 < N := by omega
  have t : ∀ x : ZMod N, act (meanMat m - 1) x (fun h ↦ F (unroll h)) h =
      act (meanMat m) x (fun h ↦ F (unroll h)) h - F (unroll h) := fun x ↦ by
    rw [act_sub, act_one hm]
    rfl
  have e : ∑ y ∈ Icc (-(K : ℤ)) K, (windowMean m y F (unroll h) - F (unroll h)) =
      total N (meanMat m - 1) (fun h ↦ F (unroll h)) h := by
    rw [total_apply, Finset.sum_congr rfl fun x _ ↦ t x]
    refine sum_of_injOn (fun y : ℤ ↦ (y : ZMod N)) ?_ (fun _ _ ↦ mem_coe.2 (mem_univ _)) ?_ ?_
    · intro y hy y' hy' e
      have h1 := mem_Icc.1 (mem_coe.1 hy)
      have h2 := mem_Icc.1 (mem_coe.1 hy')
      exact (cast_inj_of_lt (abs_lt.2 ⟨by omega, by omega⟩)).1 e
    · intro x _ hx
      have h1 : act (meanMat m) x (fun h ↦ F (unroll h)) h = F (unroll h) := by
        have h2 : (#{s : Steps m | SameEnds (stepsAt m x h) s} : ℝ) ≠ 0 :=
          (lt_of_lt_of_le one_pos (one_le_card_class _)).ne'
        rw [act_mean_eq]
        refine (classMean_congr (ψ := fun _ ↦ F (unroll h)) fun s hs ↦ ?_).trans ?_
        · exact hF _ _ fun z hz ↦ insertPath_far hK hm
            (fun i h3 h4 h5 ↦ hx ⟨i, mem_coe.2 (mem_Icc.2 ⟨h3, h4⟩), h5⟩) (mem_Icc.1 hz) hs
        · rw [classMean, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ h2]
      rw [h1, sub_self]
    · intro y hy
      exact congrArg (· - F (unroll h)) (act_mean_unroll (by omega) hF (mem_Icc.1 hy) h).symm
  rw [← e]
  refine hasSum_sum_of_ne_finset_zero fun y hy ↦ ?_
  have h1 : windowMean m y F (unroll h) = F (unroll h) := Line.windowMean_unseen hF (fun x hx ↦ by
    have h2 := mem_Icc.1 hx
    rw [mem_Icc] at hy
    omega) _
  rw [h1, sub_self]

/-- A particle that jumps from step `i` to step `i + 1` raises the site `i + 1`. -/
theorem lineJump_one (i : ℤ) (f : Front) : lineJump i 1 f = f.up (i + 1) := by
  refine Front.ext_iff'.2 fun x ↦ ?_
  rw [lineJump_apply, Front.up_apply]
  have h1 : LineAllowed i 1 f ↔ f.Valley (i + 1) := by
    have h2 : i + 1 - 1 = i := add_sub_cancel_right i 1
    unfold Front.Valley
    rw [h2]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨b, by omega⟩
    · rintro ⟨a, b⟩
      exact ⟨by omega, a⟩
  by_cases h2 : f.Valley (i + 1)
  · have h3 : lineHop i 1 f.1 x = f x + (if i < x ∧ x ≤ i + 1 then 2 else 0) -
        if i + 1 < x ∧ x ≤ i then 2 else 0 := rfl
    rw [if_pos (h1.2 h2), h3, if_neg (by omega : ¬ (i + 1 < x ∧ x ≤ i))]
    by_cases h4 : x = i + 1
    · rw [if_pos (by omega), if_pos ⟨h2, h4⟩, sub_zero]
    · rw [if_neg (by omega), if_neg fun a ↦ h4 a.2, add_zero, sub_zero]
  · rw [if_neg fun a ↦ h2 (h1.1 a), if_neg fun a ↦ h2 a.1]

/-- **Growth on the ring is growth on the line.** -/
theorem hasSum_up {L K : ℕ} (hK : L + 1 ≤ K) (hN : 2 * K + 1 + 1 < N) {F : Front → ℝ}
    (hF : Sees (Icc (-(L : ℤ)) L) F) (h : RingHeight N) :
    HasSum (fun y : ℤ ↦ F ((unroll h).up y) - F (unroll h)) (grow N (fun h ↦ F (unroll h)) h) := by
  have inner : ∀ i : ℤ, ∑ v : (Finsupp.single (1 : ℤ) (1 : ℝ)).support,
      Finsupp.single (1 : ℤ) (1 : ℝ) v.1 * (F (lineJump i v.1 (unroll h)) - F (unroll h)) =
        F ((unroll h).up (i + 1)) - F (unroll h) := by
    intro i
    rw [sum_coe_sort (Finsupp.single (1 : ℤ) (1 : ℝ)).support fun v ↦
      Finsupp.single (1 : ℤ) (1 : ℝ) v * (F (lineJump i v (unroll h)) - F (unroll h)),
      Finsupp.support_single _ one_ne_zero, sum_singleton, Finsupp.single_eq_same, one_mul,
      lineJump_one]
  have e1 : (lineRings (Finsupp.single 1 1) K).gen F (unroll h) =
      ∑ i ∈ Icc (-(K : ℤ)) K, (F ((unroll h).up (i + 1)) - F (unroll h)) :=
    (Rings.gen_apply _ _ _).trans ((Fintype.sum_prod_type _).trans
      ((Finset.sum_congr rfl fun i _ ↦ inner i.1).trans
        (sum_coe_sort (Icc (-(K : ℤ)) K) fun i ↦ F ((unroll h).up (i + 1)) - F (unroll h))))
  have e2 : grow N (fun h ↦ F (unroll h)) h = (lineRings (Finsupp.single 1 1) K).gen F (unroll h) := by
    rw [← gen_exclusion_single (by omega), ← onFronts_gen]
    exact gen_agree (fun v h1 ↦ natAbs_le_of_single h1 le_rfl) hK hN hF h
  rw [e2, e1]
  have h3 : HasSum (fun i : ℤ ↦ F ((unroll h).up (i + 1)) - F (unroll h))
      (∑ i ∈ Icc (-(K : ℤ)) K, (F ((unroll h).up (i + 1)) - F (unroll h))) := by
    refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
    rw [mem_Icc] at hi
    have h4 : i + 1 ∉ Icc (-(L : ℤ)) L := fun a ↦ by
      have h5 := mem_Icc.1 a
      omega
    rw [Line.up_unseen hF h4, sub_self]
  exact (Equiv.addRight (1 : ℤ)).hasSum_iff.1 h3

/-- **On functions of the heights near `0` the generator on a large ring is the one on the line.** -/
theorem op_unroll {L : ℕ} (hN : 2 * (L + m + 1) + m + 2 < N) {F : Front → ℝ}
    (hF : Sees (Icc (-(L : ℤ)) L) F) (k : ℝ) (h : RingHeight N) :
    (grow N + k • total N (meanMat m - 1)) (fun h ↦ F (unroll h)) h =
      lineGen m 1 0 k F (unroll h) := by
  have h1 := hasSum_up (K := L + m + 1) (by omega) (by omega) hF h
  have h2 := hasSum_window (m := m) (K := L + m + 1) (by omega) (by omega) hF h
  have h3 := h1.add (h2.mul_left k)
  refine (moves_apply (meanMat m - 1) k _ h).trans (h3.tsum_eq.symm.trans ?_)
  exact tsum_congr fun y ↦ by ring

/-- **The same for the powers of the generator.**  How large the ring has to be depends on the sites and
on the power only. -/
theorem exists_pow_unroll (m : ℕ) {k : ℝ} (hk : 0 ≤ k) (S : Finset ℤ) (n : ℕ) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ F : Front → ℝ, Sees S F → ∀ h : RingHeight N,
      ((grow N + k • total N (meanMat m - 1)) ^ n) (fun h ↦ F (unroll h)) h =
        (lineGen m 1 0 k)^[n] F (unroll h) := by
  induction n with
  | zero =>
    refine ⟨0, fun N _ _ F _ h ↦ ?_⟩
    rw [pow_zero, Module.End.one_apply, Function.iterate_zero_apply]
  | succ n ih =>
    obtain ⟨N₀, ih⟩ := ih
    obtain ⟨S', _, h1⟩ := Line.exists_agree m zero_le_one le_rfl hk S n
    obtain ⟨L, hL⟩ := Line.exists_bound S'
    refine ⟨max N₀ (2 * (L + m + 1) + m + 3), fun N _ hN F hF h ↦ ?_⟩
    have h2 : ((grow N + k • total N (meanMat m - 1)) ^ n) (fun h ↦ F (unroll h)) =
        fun h ↦ (lineGen m 1 0 k)^[n] F (unroll h) :=
      funext (ih N ((le_max_left _ _).trans hN) F hF)
    rw [pow_succ', Module.End.mul_apply, h2, Function.iterate_succ_apply']
    exact op_unroll ((le_max_right _ _).trans hN)
      ((h1 F hF).1.mono fun x hx ↦ mem_Icc.2 (hL x hx)) k h

end FiniteRangeExclusion.Growth.Window
