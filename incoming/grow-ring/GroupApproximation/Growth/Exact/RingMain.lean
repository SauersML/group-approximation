import GroupApproximation.Growth.Exact.Ring
import GroupApproximation.Growth.Exact.Rises

/-!
# The fluctuations with asymmetry `c` against those with asymmetry `0`: proof

Let `u` be the mean height at the site `0` for the asymmetry `c`, and `v x` the mean height at the
site `x` for the asymmetry `0`.  The difference of the two second moments is `c` times an integral
over the time of `∑ y, ∑ s, jump u * jump (v x)`: the influence of the site `y` on the end, upside
down and backwards in time, times its influence forwards (`energy_eq`, from `hasDerivAt_cross`).

* Both influences are nonnegative (`Rises`).  So the second moment is at least as large for `c`.
* Up to a factor two, the sum over the paths `s` is a sum over the arcs at `y` (`sum_shapes`).
  There the two influences are negatively correlated (`sum_resp_mul_le`).
* The sum of the influences of all sites `y` on one site is known for every asymmetry and every time
  (`sum_resp`).  It is the balance of minima and maxima, and nothing else.  The sum over all sites
  that are influenced is the same, because the process looks the same from the other side
  (`resp_swap`).

So the sum over `x` of the products is at most a constant for every time.
-/

set_option autoImplicit false

open Finset Function

namespace GroupApproximation.Growth.Exact

open Rings Variance

/-! ### The balance of minima and maxima -/

/-- The sum over all flips of the change of a function, with the sign of the flip, does not depend
on the function. -/
theorem sum_sgn_diff {S Y : Type*} [Fintype S] [Fintype Y] (F : Flips S Y) (m : S → ℝ) :
    ∑ y, F.coef y * ∑ s, (F.sgn y s : ℝ) * F.diff m y s =
      ∑ y, F.coef y * ((F.lift y : ℝ) * ∑ s, (F.sgn y s : ℝ) ^ 2) := by
  have h : ∑ y, F.coef y * ∑ s, (F.sgn y s : ℝ) * (m (F.flip y s) - m s) = 0 :=
    F.sum_eq_zero_of_odd (fun y s ↦ (F.sgn y s : ℝ) * (m (F.flip y s) - m s)) (fun s ↦ -2 * m s)
      fun y s ↦ by
        simp only [F.sgn_flip, F.flip_flip, Int.cast_neg]
        ring
  have e : ∀ y ∈ (univ : Finset Y), F.coef y * ∑ s, (F.sgn y s : ℝ) * F.diff m y s =
      F.coef y * ((F.lift y : ℝ) * ∑ s, (F.sgn y s : ℝ) ^ 2) +
        F.coef y * ∑ s, (F.sgn y s : ℝ) * (m (F.flip y s) - m s) := fun y _ ↦ by
    rw [← mul_add, mul_sum univ _ (F.lift y : ℝ), ← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun s _ ↦ ?_)
    unfold Flips.diff
    ring
  rw [sum_congr rfl e, sum_add_distrib, h, add_zero]

/-! ### From closed paths to arcs -/

variable {N : ℕ} [NeZero N] {h : ZMod N → ℤ} {x y : ZMod N} {σ k : ℤ} {c t : ℝ}

/-- A function of closed paths that depends only on their shape, does not change if the path is
reflected at `y`, and vanishes if `y` is on a slope: its sum over all closed paths is twice its sum
over the arcs at `y`. -/
theorem sum_shapes (y : ZMod N) {W : (ZMod N → ℤ) → ℝ}
    (h1 : ∀ h, IsLoop h → ∀ k, W (pose 1 k h) = W h)
    (h2 : ∀ h, IsLoop h → bend y h = 0 → W h = 0)
    (h3 : ∀ h, IsLoop h → W (reflect y h) = W h) :
    ∑ s : Shape N, W s.1 = 2 * ∑ a ∈ arcs y, W a := by
  obtain ⟨q, hq⟩ : ∃ q : Shape N → ℝ, q = fun s ↦ if bend y s.1 = -1 then W s.1 else 0 := ⟨_, rfl⟩
  have q1 : ∀ s : Shape N, bend y s.1 = -1 → q s = W s.1 := fun s e ↦ by
    rw [hq]
    exact if_pos e
  have q0 : ∀ s : Shape N, bend y s.1 ≠ -1 → q s = 0 := fun s e ↦ by
    rw [hq]
    exact if_neg e
  have e1 : ∀ s : Shape N, W s.1 = q s + q (s.flip y) := by
    intro s
    have b := s.bend_flip y
    rcases s.2.1.bend_cases y with e | e | e
    · rw [h2 _ s.2.1 e, q0 s (by omega), q0 (s.flip y) (by omega), add_zero]
    · rw [q0 s (by omega), q1 (s.flip y) (by omega), zero_add]
      have e2 : (s.flip y).1 = pose 1 (-reflect y s.1 0) (reflect y s.1) :=
        (s.2.1.reflect y).shape_val
      rw [e2, h1 _ (s.2.1.reflect y), h3 _ s.2.1]
    · rw [q1 s e, q0 (s.flip y) (by omega), add_zero]
  have e2 : ∑ s : Shape N, q (s.flip y) = ∑ s, q s := (surface (0 : ZMod N)).sum_flip y q
  have e3 : ∑ s, q s = ∑ s ∈ ({s | bend y s.1 = -1} : Finset (Shape N)), W s.1 := by
    rw [sum_filter]
    exact sum_congr rfl fun s _ ↦ by rw [hq]
  have e4 : ∑ s ∈ ({s | bend y s.1 = -1} : Finset (Shape N)), W s.1 = ∑ a ∈ arcs y, W a := by
    refine sum_nbij (fun s ↦ pose 1 (-s.1 (y + 1)) s.1) (fun s hs ↦ ?_) (fun s _ s' _ e ↦ ?_)
      (fun a ha ↦ ?_) fun s _ ↦ (h1 _ s.2.1 _).symm
    · have b : bend y s.1 = -1 := (mem_filter.1 hs).2
      have b1 := s.2.1.two_bend y
      have b2 := s.2.1 y
      have b3 := s.2.1.step_left y
      refine mem_arcs.2 ⟨s.2.1.pose (Or.inl rfl) _, ?_, ?_, ?_⟩
      · change 1 * s.1 y + -s.1 (y + 1) = 1
        omega
      · change 1 * s.1 (y - 1) + -s.1 (y + 1) = 0
        omega
      · change 1 * s.1 (y + 1) + -s.1 (y + 1) = 0
        omega
    · have b0 : 1 * s.1 0 + -s.1 (y + 1) = 1 * s'.1 0 + -s'.1 (y + 1) := congrFun e 0
      have b1 := s.2.2
      have b2 := s'.2.2
      refine Subtype.ext (funext fun z ↦ ?_)
      have b3 : 1 * s.1 z + -s.1 (y + 1) = 1 * s'.1 z + -s'.1 (y + 1) := congrFun e z
      omega
    · have a1 : IsArc y a := mem_arcs.1 ha
      have a2 := a1.top
      have a3 := a1.right
      refine ⟨a1.step.shape, ?_, funext fun z ↦ ?_⟩
      · refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
        have a4 := a1.left
        have a5 := a1.step.two_bend y
        rw [a1.step.bend_shape]
        omega
      · change 1 * (a z - a 0) + -(a (y + 1) - a 0) = a z
        omega
  rw [sum_congr rfl fun s _ ↦ e1 s, sum_add_distrib, e2, e3, e4]
  ring

/-! ### The influence of a site -/

theorem jump_pose (k : ℤ) (h : ZMod N → ℤ) :
    jump σ c t x y (pose 1 k h) = jump σ c t x y h := by
  have e : ∀ h : ZMod N → ℤ, pose σ 0 (pose 1 k h) = pose 1 (σ * k) (pose σ 0 h) := fun h ↦ by
    funext z
    change σ * (1 * h z + k) + 0 = 1 * (σ * h z + 0) + σ * k
    ring
  unfold jump
  rw [reflect_pose, e, e, level_pose, level_pose]
  ring

theorem jump_of_flat (hh : IsLoop h) (e : bend y h = 0) : jump σ c t x y h = 0 := by
  unfold jump
  rw [hh.reflect_of_flat e, sub_self, mul_zero]

theorem jump_reflect (hh : IsLoop h) : jump σ c t x y (reflect y h) = -jump σ c t x y h := by
  unfold jump
  rw [hh.reflect_reflect]
  ring

/-- On an arc the jump is the influence of the maximum. -/
theorem jump_arc (hσ : σ = 1 ∨ σ = -1) {a : ZMod N → ℤ} (ha : IsArc y a) :
    jump σ c t x y a = -resp y (level c t x) (pose σ 0 a) := by
  have e1 : reflect y a = update a y (-1) := by
    have a1 := ha.left
    have a2 := ha.right
    have a3 := ha.top
    exact congrArg (update a y) (by omega)
  have e2 : ∀ v : ℤ, pose σ 0 (update a y v) = update (pose σ 0 a) y (σ * v) := fun v ↦ by
    funext z
    by_cases e : z = y
    · rw [e, update_self]
      change σ * update a y v y + 0 = σ * v
      rw [update_self, add_zero]
    · rw [update_of_ne e]
      change σ * update a y v z + 0 = σ * a z + 0
      rw [update_of_ne e]
  have e3 : pose σ 0 a = update (pose σ 0 a) y (σ * 1) := by
    rw [← e2, upd_same ha.top]
  unfold jump resp
  rw [e1, e2]
  rcases hσ with rfl | rfl
  · rw [one_mul] at e3
    rw [one_mul, Int.cast_one, one_mul, ← e3]
    ring
  · rw [mul_one] at e3
    rw [show (-1 : ℤ) * -1 = 1 by norm_num, Int.cast_neg, Int.cast_one, ← e3]
    ring

/-- **The influence of all sites together on the site `x`.**  It does not depend on the asymmetry or
on the time. -/
theorem sum_resp (hσ : σ = 1 ∨ σ = -1) (c t : ℝ) (x : ZMod N) :
    ∑ y, ∑ a ∈ arcs y, resp y (level c t x) (pose σ 0 a) = 2 * #(arcs x) := by
  obtain ⟨p, q, hp, hd⟩ : ∃ p q : ℝ, p + q = 1 + 2 * c ∧ p - q = σ :=
    ⟨(1 + 2 * c + σ) / 2, (1 + 2 * c - σ) / 2, by ring, by ring⟩
  have h1 := sum_sgn_diff (surface x) ((surface x).mean p q t)
  have h2 : ∀ y : ZMod N, ∑ s : Shape N, (bend y s.1 : ℝ) ^ 2 = 2 * #(arcs y) := by
    intro y
    have k := sum_shapes y (W := fun h ↦ (bend y h : ℝ) ^ 2)
      (fun h hh k ↦ by
        change (bend y (pose 1 k h) : ℝ) ^ 2 = (bend y h : ℝ) ^ 2
        rw [hh.bend_pose (Or.inl rfl), one_mul])
      (fun h _ e ↦ by
        change (bend y h : ℝ) ^ 2 = 0
        rw [e, Int.cast_zero]
        ring)
      fun h hh ↦ by
        change (bend y (reflect y h) : ℝ) ^ 2 = (bend y h : ℝ) ^ 2
        rw [hh.bend_reflect, Int.cast_neg, neg_sq]
    refine k.trans (congrArg _ ?_)
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun a ha ↦ ?_
    have a1 := mem_arcs.1 ha
    have a2 := a1.step.two_bend y
    rw [a1.left, a1.right, a1.top] at a2
    have a3 : bend y a = -1 := by omega
    change (bend y a : ℝ) ^ 2 = ((1 : ℕ) : ℝ)
    rw [a3]
    norm_num
  have h3 : ∀ y : ZMod N, ∑ s : Shape N, (bend y s.1 : ℝ) *
      (surface x).diff ((surface x).mean p q t) y s =
        2 * ∑ a ∈ arcs y, resp y (level c t x) (pose σ 0 a) := by
    intro y
    have k := sum_shapes y (W := fun h ↦ (bend y h : ℝ) * jump σ c t x y h)
      (fun h hh k ↦ by
        change (bend y (pose 1 k h) : ℝ) * jump σ c t x y (pose 1 k h) =
          (bend y h : ℝ) * jump σ c t x y h
        rw [hh.bend_pose (Or.inl rfl), one_mul, jump_pose])
      (fun h hh e ↦ by
        change (bend y h : ℝ) * jump σ c t x y h = 0
        rw [jump_of_flat hh e, mul_zero])
      fun h hh ↦ by
        change (bend y (reflect y h) : ℝ) * jump σ c t x y (reflect y h) =
          (bend y h : ℝ) * jump σ c t x y h
        rw [hh.bend_reflect, jump_reflect hh, Int.cast_neg, neg_mul_neg]
    refine Eq.trans (sum_congr rfl fun s _ ↦ ?_)
      (k.trans (congrArg _ (sum_congr rfl fun a ha ↦ ?_)))
    · have k1 := diff_mean hσ hp hd s.2.1 x y t
      rw [shape_self] at k1
      rw [k1]
    · have a1 := mem_arcs.1 ha
      have a2 := a1.step.two_bend y
      rw [a1.left, a1.right, a1.top] at a2
      have a3 : bend y a = -1 := by omega
      change (bend y a : ℝ) * jump σ c t x y a = _
      rw [jump_arc hσ a1, a3, Int.cast_neg, Int.cast_one]
      ring
  have h4 : ∑ y, 2 * ∑ a ∈ arcs y, resp y (level c t x) (pose σ 0 a) =
      ∑ y, ((if y = x then 2 else 0 : ℤ) : ℝ) * (2 * #(arcs y)) := by
    refine Eq.trans (sum_congr rfl fun y _ ↦ ?_) (h1.trans (sum_congr rfl fun y _ ↦ ?_))
    · rw [← h3 y]
      exact (one_mul _).symm
    · rw [← h2 y]
      exact one_mul _
  have h5 : ∑ y, ((if y = x then 2 else 0 : ℤ) : ℝ) * (2 * #(arcs y)) =
      ((if x = x then 2 else 0 : ℤ) : ℝ) * (2 * #(arcs x)) :=
    sum_eq_single x (fun y _ e ↦ by rw [if_neg e, Int.cast_zero, zero_mul])
      fun e ↦ absurd (mem_univ x) e
  rw [← mul_sum, h5, if_pos rfl] at h4
  push_cast at h4
  linarith

/-- **The influence of `y` on `x` is that of `x` on `y`.** -/
theorem resp_swap (c t : ℝ) (x y : ZMod N) :
    ∑ a ∈ arcs y, resp y (level c t x) a = ∑ a ∈ arcs x, resp x (level c t y) a := by
  have e1 : ∀ (x y z : ZMod N) (a : ZMod N → ℤ), about (x + y) 0 a z = a (x + y - z) :=
    fun x y z a ↦ add_zero _
  have e2 : ∀ (x y : ZMod N) (a : ZMod N → ℤ), IsArc y a → IsArc x (about (x + y) 0 a) := by
    intro x y a ha
    refine ⟨fun z ↦ ?_, ?_, ?_, ?_⟩
    · have k := ha.step.step_left (x + y - z)
      rw [e1, e1, show x + y - (z + 1) = x + y - z - 1 by ring]
      exact k
    · rw [e1, show x + y - x = y by ring, ha.top]
    · rw [e1, show x + y - (x - 1) = y + 1 by ring, ha.right]
    · rw [e1, show x + y - (x + 1) = y - 1 by ring, ha.left]
  have e3 : ∀ (x y : ZMod N) (a : ZMod N → ℤ), about (y + x) 0 (about (x + y) 0 a) = a := by
    intro x y a
    funext z
    rw [e1, e1, show x + y - (y + x - z) = z by ring]
  refine sum_nbij' (about (x + y) 0) (about (y + x) 0) (fun a ha ↦ mem_arcs.2 (e2 x y a
    (mem_arcs.1 ha))) (fun a ha ↦ mem_arcs.2 (e2 y x a (mem_arcs.1 ha))) (fun a _ ↦ e3 x y a)
    (fun a _ ↦ e3 y x a) fun a _ ↦ ?_
  have e4 : ∀ v : ℤ, level c t y (update (about (x + y) 0 a) x v) = level c t x (update a y v) := by
    intro v
    have k := update_about (x + y) y 0 v a
    rw [add_sub_cancel_right, add_zero] at k
    rw [k, level_about, add_sub_cancel_right, Int.cast_zero, add_zero]
  unfold resp
  rw [e4, e4]

/-! ### The energy -/

omit [NeZero N] in
theorem long_ring (hN : 7 ≤ N) : Long (ZMod N) := fun k h0 h7 e ↦ by
  have k1 := Nat.le_of_dvd h0 ((CharP.cast_eq_zero_iff (ZMod N) N k).1 e)
  omega

theorem resp_nonneg (hN : 7 ≤ N) (hc : 0 ≤ c) (ht : 0 ≤ t) (x : ZMod N) (σ : ℤ)
    {a : ZMod N → ℤ} (ha : IsArc y a) : 0 ≤ resp y (level c t x) (pose σ 0 a) := by
  have e1 : pose σ 0 a (y - 1) = 0 := by
    change σ * a (y - 1) + 0 = 0
    rw [ha.left]
    ring
  have e2 : pose σ 0 a (y + 1) = 0 := by
    change σ * a (y + 1) + 0 = 0
    rw [ha.right]
    ring
  have k := meanHeight_rises (long_ring hN) (fun x : ZMod N ↦ x) hc ht x e1 e2
  rw [zero_sub, zero_add] at k
  exact sub_nonneg.2 k

/-- The energy that `hasDerivAt_cross` asks for, as a sum over arcs. -/
theorem energy_eq (c r t : ℝ) (x : ZMod N) :
    (surface (0 : ZMod N)).energy ((surface (0 : ZMod N)).mean c (1 + c) r)
      (fun s ↦ (s.1 x : ℝ) + (surface x).mean 1 0 t s) =
    2 * ∑ y, ∑ a ∈ arcs y, resp y (level c r 0) (fun z ↦ -a z) * resp y (level 0 t x) a := by
  rw [mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  have k := sum_shapes y (W := fun h ↦ jump (-1) c r 0 y h * jump 1 0 t x y h)
    (fun h _ k ↦ by
      change jump (-1) c r 0 y (pose 1 k h) * jump 1 0 t x y (pose 1 k h) = _
      rw [jump_pose, jump_pose])
    (fun h hh e ↦ by
      change jump (-1) c r 0 y h * jump 1 0 t x y h = 0
      rw [jump_of_flat hh e, zero_mul])
    fun h hh ↦ by
      change jump (-1) c r 0 y (reflect y h) * jump 1 0 t x y (reflect y h) = _
      rw [jump_reflect hh, jump_reflect hh, neg_mul_neg]
  have p1 : c + (1 + c) = 1 + 2 * c := by ring
  have p2 : c - (1 + c) = ((-1 : ℤ) : ℝ) := by
    push_cast
    ring
  have p3 : (1 : ℝ) + 0 = 1 + 2 * 0 := by ring
  have p4 : (1 : ℝ) - 0 = ((1 : ℤ) : ℝ) := by norm_num
  change 1 * ∑ s : Shape N,
    (surface (0 : ZMod N)).diff ((surface (0 : ZMod N)).mean c (1 + c) r) y s *
      (surface (0 : ZMod N)).diff (fun s ↦ (s.1 x : ℝ) + (surface x).mean 1 0 t s) y s = _
  rw [one_mul]
  refine Eq.trans (sum_congr rfl fun s _ ↦ ?_) (k.trans (congrArg _ (sum_congr rfl fun a ha ↦ ?_)))
  · have k1 := diff_mean (Or.inr rfl) p1 p2 s.2.1 0 y r
    have k2 := diff_mean (Or.inl rfl) p3 p4 s.2.1 x y t
    rw [shape_self] at k1 k2
    rw [← (seenFrom x).diff_eq ((surface x).mean 1 0 t) y s, k1, k2]
  · have a1 := mem_arcs.1 ha
    change jump (-1) c r 0 y a * jump 1 0 t x y a = _
    rw [jump_arc (Or.inr rfl) a1, jump_arc (Or.inl rfl) a1, pose_neg, pose_one, neg_mul_neg]

theorem energy_nonneg (hN : 7 ≤ N) (hc : 0 ≤ c) {r : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (x : ZMod N) :
    0 ≤ (surface (0 : ZMod N)).energy ((surface (0 : ZMod N)).mean c (1 + c) r)
      (fun s ↦ (s.1 x : ℝ) + (surface x).mean 1 0 t s) := by
  rw [energy_eq]
  refine mul_nonneg zero_le_two (sum_nonneg fun y _ ↦ sum_nonneg fun a ha ↦ mul_nonneg ?_ ?_)
  · have k := resp_nonneg hN hc hr 0 (-1) (mem_arcs.1 ha)
    rwa [pose_neg] at k
  · have k := resp_nonneg hN le_rfl ht x 1 (mem_arcs.1 ha)
    rwa [pose_one] at k

/-- **The sum of the energies over all sites is bounded for every time.** -/
theorem sum_energy_le (hN : 7 ≤ N) (hc : 0 ≤ c) {r : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    ∑ x : ZMod N, (surface (0 : ZMod N)).energy ((surface (0 : ZMod N)).mean c (1 + c) r)
      (fun s ↦ (s.1 x : ℝ) + (surface x).mean 1 0 t s) ≤ 4 * Fintype.card (Shape N) := by
  have hL := long_ring hN
  have h1 : ∀ y : ZMod N, ∑ x, ∑ a ∈ arcs y, resp y (level 0 t x) a = 2 * #(arcs y) := by
    intro y
    rw [sum_congr rfl fun x _ ↦ resp_swap 0 t x y]
    have k := sum_resp (N := N) (Or.inl rfl) 0 t y
    simp only [pose_one] at k
    exact k
  have h2 : ∑ y : ZMod N, ∑ a ∈ arcs y, resp y (level c r 0) (fun z ↦ -a z) =
      2 * #(arcs (0 : ZMod N)) := by
    have k := sum_resp (N := N) (Or.inr rfl) c r 0
    simp only [pose_neg] at k
    exact k
  -- the correlation, at one site `y`
  have h3 : ∀ y : ZMod N, ∑ x, ∑ a ∈ arcs y,
      resp y (level c r 0) (fun z ↦ -a z) * resp y (level 0 t x) a ≤
        2 * ∑ a ∈ arcs y, resp y (level c r 0) fun z ↦ -a z := by
    intro y
    rcases (arcs y).eq_empty_or_nonempty with e | e
    · rw [e]
      simp only [sum_empty, sum_const_zero, mul_zero, le_refl]
    · have k1 : (0 : ℝ) < #(arcs y) := Nat.cast_pos.2 e.card_pos
      have k2 : ∀ x ∈ (univ : Finset (ZMod N)), (#(arcs y) : ℝ) * ∑ a ∈ arcs y,
          resp y (level c r 0) (fun z ↦ -a z) * resp y (level 0 t x) a ≤
            (∑ a ∈ arcs y, resp y (level c r 0) fun z ↦ -a z) *
              ∑ a ∈ arcs y, resp y (level 0 t x) a := fun x _ ↦
        sum_resp_mul_le (meanHeightValley (fun x : ZMod N ↦ x) 0 hL hc hr)
          (meanHeightValley (fun x : ZMod N ↦ x) x hL le_rfl ht) y
      have k3 := sum_le_sum k2
      rw [← mul_sum, ← mul_sum, h1 y] at k3
      refine le_of_mul_le_mul_left (k3.trans (le_of_eq ?_)) k1
      ring
  have h4 : (2 : ℝ) * #(arcs (0 : ZMod N)) ≤ Fintype.card (Shape N) := by
    have k := sum_shapes (0 : ZMod N) (W := fun h ↦ if bend 0 h = 0 then (0 : ℝ) else 1)
      (fun h hh k ↦ by
        change (if bend 0 (pose 1 k h) = 0 then (0 : ℝ) else 1) = if bend 0 h = 0 then 0 else 1
        rw [hh.bend_pose (Or.inl rfl), one_mul])
      (fun h _ e ↦ if_pos e)
      fun h hh ↦ by
        change (if bend 0 (reflect 0 h) = 0 then (0 : ℝ) else 1) = if bend 0 h = 0 then 0 else 1
        rw [hh.bend_reflect]
        exact if_congr neg_eq_zero rfl rfl
    have k1 : ∑ a ∈ arcs (0 : ZMod N), (if bend 0 a = 0 then (0 : ℝ) else 1) =
        #(arcs (0 : ZMod N)) := by
      rw [card_eq_sum_ones, Nat.cast_sum]
      refine sum_congr rfl fun a ha ↦ ?_
      have a1 := mem_arcs.1 ha
      have a2 := a1.step.two_bend 0
      rw [a1.left, a1.right, a1.top] at a2
      have a3 : ¬ bend 0 a = 0 := by omega
      rw [if_neg a3, Nat.cast_one]
    have k2 : ∑ s : Shape N, (if bend 0 s.1 = 0 then (0 : ℝ) else 1) =
        2 * #(arcs (0 : ZMod N)) := k.trans (congrArg _ k1)
    rw [← k2, ← card_univ, card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun s _ ↦ ?_
    rw [Nat.cast_one]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  rw [sum_congr rfl fun x _ ↦ energy_eq c r t x, ← mul_sum, sum_comm]
  have h5 := sum_le_sum fun y (_ : y ∈ (univ : Finset (ZMod N))) ↦ h3 y
  rw [← mul_sum, h2] at h5
  linarith

/-! ### The result -/

/-- The path turned by half a turn, so that the site `x` and the site `0` change places. -/
def Shape.spin (x : ZMod N) (s : Shape N) : Shape N :=
  ⟨about x (s.1 x) (pose (-1) 0 s.1), fun z ↦ by
    have k := s.2.1.step_left (x - z)
    change -1 * s.1 (x - (z + 1)) + 0 + s.1 x = -1 * s.1 (x - z) + 0 + s.1 x + 1 ∨
      -1 * s.1 (x - (z + 1)) + 0 + s.1 x = -1 * s.1 (x - z) + 0 + s.1 x - 1
    rw [show x - (z + 1) = x - z - 1 by ring]
    omega, by
    change -1 * s.1 (x - 0) + 0 + s.1 x = 0
    rw [sub_zero]
    ring⟩

omit [NeZero N] in
theorem Shape.spin_spin (x : ZMod N) (s : Shape N) : (s.spin x).spin x = s := by
  refine Subtype.ext (funext fun z ↦ ?_)
  change -1 * (-1 * s.1 (x - (x - z)) + 0 + s.1 x) + 0 + (-1 * s.1 (x - x) + 0 + s.1 x) = s.1 z
  rw [sub_sub_cancel, sub_self, s.2.2]
  ring

/-- The start value of `cross` is the second moment for the asymmetry `c`. -/
theorem cross_start (c T k : ℝ) (x : ZMod N) :
    cross (surface (0 : ZMod N)) (surface x) (fun s : Shape N ↦ (s.1 x : ℝ)) c T k 0 =
      ∑ s : Shape N, (exclusion N c).semi T (fun h ↦ ((h x : ℝ) - k) ^ 2) s.1 := by
  rw [cross_zero]
  refine Eq.trans (sum_congr rfl fun s _ ↦ ?_) (Equiv.sum_comp (Function.Involutive.toPerm
    (Shape.spin x) (Shape.spin_spin x)) fun s : Shape N ↦
      (exclusion N c).semi T (fun h ↦ ((h x : ℝ) - k) ^ 2) s.1)
  have p1 : c + (1 + c) = 1 + 2 * c := by ring
  have p2 : c - (1 + c) = ((-1 : ℤ) : ℝ) := by
    push_cast
    ring
  have h1 := square_shape (Or.inr rfl) p1 p2 s 0 ((s.1 x : ℝ) - k) T
  rw [s.2.2, Int.cast_zero, sub_zero] at h1
  have e : (fun h : ZMod N → ℤ ↦ (((-1 * h 0 : ℤ) : ℝ) - ((s.1 x : ℝ) - k)) ^ 2) =
      fun h ↦ (((about x (s.1 x) h x : ℤ) : ℝ) - k) ^ 2 := by
    funext h
    change _ = (((h (x - x) + s.1 x : ℤ) : ℝ) - k) ^ 2
    rw [sub_self]
    push_cast
    ring
  rw [e] at h1
  exact h1.trans (semi_about x (s.1 x) c T (fun h ↦ ((h x : ℝ) - k) ^ 2) (pose (-1) 0 s.1)).symm

/-- The end value of `cross` is the second moment for the asymmetry `0`. -/
theorem cross_finish (c T k : ℝ) (x : ZMod N) :
    cross (surface (0 : ZMod N)) (surface x) (fun s : Shape N ↦ (s.1 x : ℝ)) c T k T =
      ∑ s : Shape N, (exclusion N 0).semi T (fun h ↦ ((h x : ℝ) - k) ^ 2) s.1 := by
  rw [cross_end]
  refine sum_congr rfl fun s _ ↦ ?_
  have p3 : (1 : ℝ) + 0 = 1 + 2 * 0 := by ring
  have p4 : (1 : ℝ) - 0 = ((1 : ℤ) : ℝ) := by norm_num
  have h1 := square_shape (Or.inl rfl) p3 p4 s x k T
  rw [pose_one] at h1
  refine h1.trans ?_
  simp only [one_mul]

/-- See `RingSpread`. -/
theorem ringSpread : RingSpread := by
  intro N _ hN c T hc hT k
  obtain ⟨J, hJ⟩ : ∃ J : ZMod N → ℝ → ℝ, J = fun x ↦
      cross (surface (0 : ZMod N)) (surface x) (fun s : Shape N ↦ (s.1 x : ℝ)) c T k := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ZMod N → ℝ → ℝ, E = fun x t ↦
      (surface (0 : ZMod N)).energy ((surface (0 : ZMod N)).mean c (1 + c) (T - t))
        fun s ↦ (s.1 x : ℝ) + (surface x).mean 1 0 t s := ⟨_, rfl⟩
  have hd : ∀ x t, HasDerivAt (J x) (-(c * E x t)) t := fun x t ↦ by
    rw [hJ, hE]
    exact hasDerivAt_cross (seenFrom x) c T k t
  have s0 : ∀ x, spread N c k T x = J x 0 / Fintype.card (Shape N) := fun x ↦ by
    rw [hJ]
    exact congrArg (· / (Fintype.card (Shape N) : ℝ)) (cross_start c T k x).symm
  have s1 : ∀ x, spread N 0 k T x = J x T / Fintype.card (Shape N) := fun x ↦ by
    rw [hJ]
    exact congrArg (· / (Fintype.card (Shape N) : ℝ)) (cross_finish c T k x).symm
  have hM : (0 : ℝ) ≤ Fintype.card (Shape N) := Nat.cast_nonneg _
  constructor
  · intro x
    have k1 : AntitoneOn (J x) (Set.Icc 0 T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
        (fun t _ ↦ (hd x t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hd x t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hd x t).deriv, hE]
      exact neg_nonpos.2 (mul_nonneg hc (energy_nonneg hN hc (sub_nonneg.2 ht.2.le) ht.1.le x))
    rw [s0, s1]
    exact div_le_div_of_nonneg_right (k1 (Set.left_mem_Icc.2 hT) (Set.right_mem_Icc.2 hT) hT) hM
  · obtain ⟨M, eM⟩ : ∃ M : ℝ, M = Fintype.card (Shape N) := ⟨_, rfl⟩
    have hs : ∀ t, HasDerivAt (fun t ↦ ∑ x, J x t + 4 * c * M * t)
        (∑ x, -(c * E x t) + 4 * c * M * 1) t := fun t ↦
      (HasDerivAt.fun_sum fun x _ ↦ hd x t).add ((hasDerivAt_id' t).const_mul (4 * c * M))
    have k1 : MonotoneOn (fun t ↦ ∑ x, J x t + 4 * c * M * t) (Set.Icc 0 T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
        (fun t _ ↦ (hs t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hs t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have k2 : c * ∑ x, E x t ≤ c * (4 * M) := by
        rw [hE, eM]
        exact mul_le_mul_of_nonneg_left
          (sum_energy_le (N := N) hN hc (sub_nonneg.2 ht.2.le) ht.1.le) hc
      rw [(hs t).deriv, sum_neg_distrib, ← mul_sum]
      linarith
    have k3 : ∑ x, J x 0 + 4 * c * M * 0 ≤ ∑ x, J x T + 4 * c * M * T :=
      k1 (Set.left_mem_Icc.2 hT) (Set.right_mem_Icc.2 hT) hT
    have k4 : ∀ x ∈ (univ : Finset (ZMod N)),
        spread N c k T x - spread N 0 k T x = (J x 0 - J x T) / M := fun x _ ↦ by
      rw [s0, s1, ← sub_div, eM]
    rw [sum_congr rfl k4, ← sum_div, sum_sub_distrib]
    rw [← eM] at hM
    refine div_le_of_le_mul₀ hM (by positivity) ?_
    linarith

end GroupApproximation.Growth.Exact
