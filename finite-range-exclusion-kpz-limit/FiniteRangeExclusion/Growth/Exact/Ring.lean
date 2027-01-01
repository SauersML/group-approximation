/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Exact.RingStatement
public import FiniteRangeExclusion.Growth.Exact.TwoSites

/-!
# The exclusion process on a ring as a surface with finitely many shapes

`reflect y h` turns a minimum of the path `h` at `y` into a maximum and a maximum into a minimum,
and `bend y h` is `1` at a minimum, `-1` at a maximum and `0` on a slope.  Both are given by the two
neighbours.  With them the closed paths, up to their height, are a surface in the sense of
`Variance.Flips`, seen from any site `x` (`surface x`).

`semi_place`: the heights of this surface are those of the exclusion process, for `σ = 1`, or those
of the exclusion process upside down, for `σ = -1`.  So the mean heights and the second moments of
`surface x` are those of the process (`mean_shape`, `square_shape`), and the change of the mean
height under a flip is the change of the mean height of the process if the start is reflected at a
site (`diff_mean`).  The process looks the same from the other side (`semi_about`).
-/

@[expose] public section

set_option autoImplicit false

open Finset Function

namespace FiniteRangeExclusion.Growth.Exact

open Rings Variance

variable {N : ℕ} {h : ZMod N → ℤ} {x y : ZMod N} {σ k : ℤ} {c : ℝ}

/-! ### Reflecting a path at a site -/

/-- `1` at a minimum, `-1` at a maximum, `0` on a slope. -/
def bend (y : ZMod N) (h : ZMod N → ℤ) : ℤ :=
  (h (y - 1) + h (y + 1) - 2 * h y) / 2

/-- A minimum at `y` becomes a maximum, a maximum becomes a minimum, and a slope stays. -/
def reflect (y : ZMod N) (h : ZMod N → ℤ) : ZMod N → ℤ :=
  update h y (h (y - 1) + h (y + 1) - h y)

theorem reflect_self (y : ZMod N) (h : ZMod N → ℤ) :
    reflect y h y = h (y - 1) + h (y + 1) - h y :=
  update_self _ _ _

theorem reflect_ne (e : x ≠ y) (h : ZMod N → ℤ) : reflect y h x = h x :=
  update_of_ne e _ _

theorem IsLoop.two_bend (hh : IsLoop h) (y : ZMod N) :
    2 * bend y h = h (y - 1) + h (y + 1) - 2 * h y := by
  have h1 := hh y
  have h2 := hh.step_left y
  unfold bend
  omega

theorem IsLoop.bend_cases (hh : IsLoop h) (y : ZMod N) :
    bend y h = 0 ∨ bend y h = 1 ∨ bend y h = -1 := by
  have h1 := hh y
  have h2 := hh.step_left y
  have h3 := hh.two_bend y
  omega

theorem IsLoop.ne_left (hh : IsLoop h) (y : ZMod N) : y - 1 ≠ y := fun e ↦ by
  have h1 := hh.step_left y
  rw [e] at h1
  omega

theorem IsLoop.ne_right (hh : IsLoop h) (y : ZMod N) : y + 1 ≠ y := fun e ↦ by
  have h1 := hh y
  rw [e] at h1
  omega

/-- The height at `x` changes only if `x` is the reflected site. -/
theorem IsLoop.reflect_apply (hh : IsLoop h) (y x : ZMod N) :
    reflect y h x = h x + bend y h * (if y = x then 2 else 0) := by
  by_cases e : y = x
  · have h1 := hh.two_bend y
    rw [if_pos e, ← e, reflect_self]
    omega
  · rw [if_neg e, reflect_ne (Ne.symm e), mul_zero, add_zero]

theorem IsLoop.reflect (hh : IsLoop h) (y : ZMod N) : IsLoop (reflect y h) := by
  intro x
  have h1 := hh y
  have h2 := hh.step_left y
  by_cases e1 : x = y
  · rw [e1, reflect_ne (hh.ne_right y), reflect_self]
    omega
  by_cases e2 : x + 1 = y
  · have e3 : x = y - 1 := by rw [← e2]; ring
    rw [e2, reflect_self, reflect_ne e1, e3]
    omega
  · rw [reflect_ne e2, reflect_ne e1]
    exact hh x

theorem IsLoop.reflect_reflect (hh : IsLoop h) (y : ZMod N) :
    Exact.reflect y (Exact.reflect y h) = h := by
  funext x
  by_cases e : x = y
  · rw [e, reflect_self, reflect_self, reflect_ne (hh.ne_left y), reflect_ne (hh.ne_right y)]
    ring
  · rw [reflect_ne e, reflect_ne e]

theorem IsLoop.bend_reflect (hh : IsLoop h) (y : ZMod N) :
    bend y (Exact.reflect y h) = -bend y h := by
  have h1 := hh.two_bend y
  have h2 := (hh.reflect y).two_bend y
  rw [reflect_ne (hh.ne_left y), reflect_ne (hh.ne_right y), reflect_self] at h2
  omega

theorem IsLoop.reflect_of_flat (hh : IsLoop h) (e : bend y h = 0) : Exact.reflect y h = h := by
  have h1 := hh.two_bend y
  exact upd_same (by omega)

/-- As many minima as maxima. -/
theorem IsLoop.sum_bend [NeZero N] (hh : IsLoop h) : ∑ y, bend y h = 0 := by
  have e1 : ∑ y, h (y - 1) = ∑ y, h y := Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) h
  have e2 : ∑ y, h (y + 1) = ∑ y, h y := Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) h
  have e3 : ∑ y, 2 * bend y h = ∑ y, (h (y - 1) + h (y + 1) - 2 * h y) :=
    sum_congr rfl fun y _ ↦ hh.two_bend y
  rw [sum_sub_distrib, sum_add_distrib, e1, e2, ← mul_sum, ← mul_sum] at e3
  omega

/-! ### Moving a path up and down, and turning it upside down -/

/-- The path `h`, upside down if `σ = -1`, and moved up by `k`. -/
def pose (σ k : ℤ) (h : ZMod N → ℤ) : ZMod N → ℤ :=
  fun z ↦ σ * h z + k

theorem pose_one (h : ZMod N → ℤ) : pose 1 0 h = h := by
  funext z
  change 1 * h z + 0 = h z
  ring

theorem pose_neg (h : ZMod N → ℤ) : pose (-1) 0 h = fun z ↦ -h z := by
  funext z
  change -1 * h z + 0 = -h z
  ring

theorem IsLoop.pose (hh : IsLoop h) (hσ : σ = 1 ∨ σ = -1) (k : ℤ) : IsLoop (pose σ k h) := by
  intro x
  have h1 := hh x
  change σ * h (x + 1) + k = σ * h x + k + 1 ∨ σ * h (x + 1) + k = σ * h x + k - 1
  rcases hσ with rfl | rfl <;> omega

theorem reflect_pose (y : ZMod N) (σ k : ℤ) (h : ZMod N → ℤ) :
    reflect y (pose σ k h) = pose σ k (reflect y h) := by
  funext x
  by_cases e : x = y
  · rw [e, reflect_self]
    change σ * h (y - 1) + k + (σ * h (y + 1) + k) - (σ * h y + k) = σ * reflect y h y + k
    rw [reflect_self]
    ring
  · rw [reflect_ne e]
    exact congrArg (fun v : ℤ ↦ σ * v + k) (reflect_ne e h).symm

theorem IsLoop.bend_pose (hh : IsLoop h) (hσ : σ = 1 ∨ σ = -1) (k : ℤ) (y : ZMod N) :
    bend y (Exact.pose σ k h) = σ * bend y h := by
  have h1 := hh.two_bend y
  have h2 := (hh.pose hσ k).two_bend y
  change 2 * bend y (Exact.pose σ k h) =
    σ * h (y - 1) + k + (σ * h (y + 1) + k) - 2 * (σ * h y + k) at h2
  rcases hσ with rfl | rfl <;> omega

/-! ### The shapes -/

/-- The path moved to the height `0` at the site `0`. -/
def IsLoop.shape (hh : IsLoop h) : Shape N :=
  ⟨fun z ↦ h z - h 0, fun x ↦ by
    have h1 := hh x
    change h (x + 1) - h 0 = h x - h 0 + 1 ∨ h (x + 1) - h 0 = h x - h 0 - 1
    omega, sub_self _⟩

theorem IsLoop.shape_val (hh : IsLoop h) : hh.shape.1 = Exact.pose 1 (-h 0) h := by
  funext z
  change h z - h 0 = 1 * h z + -h 0
  ring

theorem shape_self (s : Shape N) : s.2.1.shape = s := by
  refine Subtype.ext (funext fun z ↦ ?_)
  change s.1 z - s.1 0 = s.1 z
  rw [s.2.2, sub_zero]

/-- The shape after a reflection. -/
def Shape.flip (y : ZMod N) (s : Shape N) : Shape N :=
  (s.2.1.reflect y).shape

/-- The shape upside down. -/
def Shape.opp (s : Shape N) : Shape N :=
  (s.2.1.pose (Or.inr rfl) 0).shape

theorem IsLoop.flip_shape (hh : IsLoop h) (y : ZMod N) :
    hh.shape.flip y = (hh.reflect y).shape := by
  refine Subtype.ext (funext fun z ↦ ?_)
  change Exact.reflect y hh.shape.1 z - Exact.reflect y hh.shape.1 0 =
    Exact.reflect y h z - Exact.reflect y h 0
  rw [hh.shape_val, reflect_pose]
  change 1 * Exact.reflect y h z + -h 0 - (1 * Exact.reflect y h 0 + -h 0) = _
  ring

theorem IsLoop.bend_shape (hh : IsLoop h) (y : ZMod N) : bend y hh.shape.1 = bend y h := by
  rw [hh.shape_val, hh.bend_pose (Or.inl rfl), one_mul]

theorem Shape.flip_flip (y : ZMod N) (s : Shape N) : (s.flip y).flip y = s := by
  refine ((s.2.1.reflect y).flip_shape y).trans (Subtype.ext (funext fun z ↦ ?_))
  change Exact.reflect y (Exact.reflect y s.1) z - Exact.reflect y (Exact.reflect y s.1) 0 = s.1 z
  rw [s.2.1.reflect_reflect, s.2.2, sub_zero]

theorem Shape.bend_flip (y : ZMod N) (s : Shape N) : bend y (s.flip y).1 = -bend y s.1 :=
  ((s.2.1.reflect y).bend_shape y).trans (s.2.1.bend_reflect y)

theorem Shape.flip_of_flat (s : Shape N) (e : bend y s.1 = 0) : s.flip y = s := by
  refine Subtype.ext (funext fun z ↦ ?_)
  change Exact.reflect y s.1 z - Exact.reflect y s.1 0 = s.1 z
  rw [s.2.1.reflect_of_flat e, s.2.2, sub_zero]

theorem Shape.opp_opp (s : Shape N) : s.opp.opp = s := by
  refine Subtype.ext (funext fun z ↦ ?_)
  change -1 * (-1 * s.1 z + 0 - (-1 * s.1 0 + 0)) + 0 -
    (-1 * (-1 * s.1 0 + 0 - (-1 * s.1 0 + 0)) + 0) = s.1 z
  rw [s.2.2]
  ring

theorem Shape.bend_opp (y : ZMod N) (s : Shape N) : bend y s.opp.1 = -bend y s.1 := by
  refine ((s.2.1.pose (Or.inr rfl) 0).bend_shape y).trans ?_
  rw [s.2.1.bend_pose (Or.inr rfl), neg_one_mul]

theorem Shape.flip_opp (y : ZMod N) (s : Shape N) : s.opp.flip y = (s.flip y).opp := by
  refine ((s.2.1.pose (Or.inr rfl) 0).flip_shape y).trans (Subtype.ext (funext fun z ↦ ?_))
  change Exact.reflect y (Exact.pose (-1) 0 s.1) z - Exact.reflect y (Exact.pose (-1) 0 s.1) 0 =
    -1 * (Exact.reflect y s.1 z - Exact.reflect y s.1 0) + 0 -
      (-1 * (Exact.reflect y s.1 0 - Exact.reflect y s.1 0) + 0)
  rw [reflect_pose]
  change -1 * Exact.reflect y s.1 z + 0 - (-1 * Exact.reflect y s.1 0 + 0) = _
  ring

/-- **The closed paths as a surface, seen from the site `x`.** -/
def surface [NeZero N] (x : ZMod N) : Flips (Shape N) (ZMod N) where
  flip := Shape.flip
  sgn y s := bend y s.1
  lift y := if y = x then 2 else 0
  coef _ := 1
  opp := Shape.opp
  flip_flip := Shape.flip_flip
  sgn_flip := Shape.bend_flip
  sgn_cases y s := s.2.1.bend_cases y
  flip_of_zero _ s := s.flip_of_flat
  lift_le y := by
    split_ifs <;> omega
  coef_nonneg _ := zero_le_one
  balance s := by
    have h1 : ((∑ y, bend y s.1 : ℤ) : ℝ) = 0 := by rw [s.2.1.sum_bend, Int.cast_zero]
    rw [Int.cast_sum] at h1
    exact (sum_congr rfl fun y _ ↦ one_mul _).trans h1
  opp_opp := Shape.opp_opp
  sgn_opp := Shape.bend_opp
  flip_opp := Shape.flip_opp

/-- The height of the site `x` above the site `0`. -/
theorem seenFrom [NeZero N] (x : ZMod N) :
    SeenFrom (surface (0 : ZMod N)) (surface x) fun s : Shape N ↦ (s.1 x : ℝ) where
  flip _ _ := rfl
  sgn _ _ := rfl
  coef _ := rfl
  height y s := by
    change ((Exact.reflect y s.1 x - Exact.reflect y s.1 0 : ℤ) : ℝ) - (s.1 x : ℝ) =
      (bend y s.1 : ℝ) * (((if y = x then 2 else 0 : ℤ) : ℝ) - ((if y = 0 then 2 else 0 : ℤ) : ℝ))
    rw [s.2.1.reflect_apply y x, s.2.1.reflect_apply y 0, s.2.2, Int.cast_sub, Int.cast_add,
      Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_zero]
    ring

/-! ### The process -/

/-- Functions that grow at most exponentially with the greatest height are tame. -/
theorem tame_of_growth [NeZero N] (c : ℝ) {f : (ZMod N → ℤ) → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hf : ∀ (h : ZMod N → ℤ) (K : ℤ), 0 ≤ K → (∀ r, -K ≤ h r ∧ h r ≤ K) →
      |f h| ≤ a * Real.exp (b * K)) : (ringRule N c).Tame f := by
  refine tame_of_size (S := fun (h : ZMod N → ℤ) K ↦ ∀ r, -K ≤ h r ∧ h r ≤ K) (fun h ↦ ?_)
    (fun i h K hK hh r ↦ ?_) ha hf
  · exact ⟨∑ r, |h r|, sum_nonneg fun _ _ ↦ abs_nonneg _, fun r ↦ abs_le.1
      (single_le_sum (f := fun r ↦ |h r|) (fun _ _ ↦ abs_nonneg _) (mem_univ r))⟩
  · have key : ∀ (y : ZMod N) (v : ℤ), (v = 1 ∨ v = -1) →
        -(K + 2) ≤ update h y (h (y + 1) + v) r ∧ update h y (h (y + 1) + v) r ≤ K + 2 := by
      intro y v hv
      by_cases e : r = y
      · have h1 := hh (y + 1)
        rw [e, update_self]
        omega
      · have h1 := hh r
        rw [update_of_ne e]
        omega
    have stay : -(K + 2) ≤ h r ∧ h r ≤ K + 2 := by
      have h1 := hh r
      omega
    rcases i with y | y
    · change -(K + 2) ≤ lift y h r ∧ lift y h r ≤ K + 2
      by_cases e : h (y - 1) = h (y + 1)
      · have h1 : lift y h = update h y (h (y + 1) + 1) := if_pos e
        rw [h1]
        exact key y 1 (Or.inl rfl)
      · have h1 : lift y h = h := if_neg e
        rw [h1]
        exact stay
    · change -(K + 2) ≤ drop y h r ∧ drop y h r ≤ K + 2
      by_cases e : h (y - 1) = h (y + 1)
      · have h1 : drop y h = update h y (h (y + 1) - 1) := if_pos e
        rw [h1, sub_eq_add_neg]
        exact key y (-1) (Or.inr rfl)
      · have h1 : drop y h = h := if_neg e
        rw [h1]
        exact stay

/-- Functions of the height at one site that grow at most exponentially are tame. -/
theorem tame_loops [NeZero N] (c : ℝ) (x : ZMod N) {f : ℤ → ℝ} (hf : Mild f) :
    (ringRule N c).Tame fun h ↦ f (h x) := by
  obtain ⟨a, b, ha, hf⟩ := hf
  exact tame_of_growth c ha fun h K hK hh ↦ hf _ K hK (hh x).1 (hh x).2

/-- The generator of the process on a closed path. -/
theorem gen_loop [NeZero N] (hh : IsLoop h) (c : ℝ) (g : (ZMod N → ℤ) → ℝ) :
    (ringRule N c).gen g h =
      ∑ y, ((1 + 2 * c) / 2 + 1 / 2 * (bend y h : ℝ)) * (g (reflect y h) - g h) := by
  rw [gen_apply, Fintype.sum_sum_type, ← sum_add_distrib]
  refine sum_congr rfl fun y _ ↦ ?_
  change (1 + c) * (g (lift y h) - g h) + c * (g (drop y h) - g h) = _
  have h1 := hh y
  have h2 := hh.step_left y
  have h3 := hh.two_bend y
  by_cases e : h (y - 1) = h (y + 1)
  · have l : lift y h = update h y (h (y + 1) + 1) := if_pos e
    have d : drop y h = update h y (h (y + 1) - 1) := if_pos e
    rcases h1 with h1 | h1
    · have b : bend y h = 1 := by omega
      have r : reflect y h = lift y h := by
        rw [l]
        exact congrArg (update h y) (by omega)
      have d' : drop y h = h := by
        rw [d]
        exact upd_same (by omega)
      rw [r, d', b, Int.cast_one, sub_self (g h)]
      ring
    · have b : bend y h = -1 := by omega
      have r : reflect y h = drop y h := by
        rw [d]
        exact congrArg (update h y) (by omega)
      have l' : lift y h = h := by
        rw [l]
        exact upd_same (by omega)
      rw [r, l', b, Int.cast_neg, Int.cast_one, sub_self (g h)]
      ring
  · have b : bend y h = 0 := by omega
    have l : lift y h = h := if_neg e
    have d : drop y h = h := if_neg e
    rw [l, d, hh.reflect_of_flat b, sub_self (g h)]
    ring

/-- The heights of the state `w` of `surface x`, upside down if `σ = -1`. -/
def place (σ : ℤ) (x : ZMod N) (w : Shape N × ℤ) : ZMod N → ℤ :=
  pose σ (σ * (w.2 - w.1.1 x)) w.1.1

theorem gen_place [NeZero N] (hσ : σ = 1 ∨ σ = -1) {p q : ℝ} (hp : p + q = 1 + 2 * c)
    (hd : p - q = σ) (x : ZMod N) (g : (ZMod N → ℤ) → ℝ) (w : Shape N × ℤ) :
    ((surface x).rule p q).gen (fun w ↦ g (place σ x w)) w =
      (ringRule N c).gen g (place σ x w) := by
  obtain ⟨s, v⟩ := w
  refine ((surface x).gen_rule p q (fun w ↦ g (place σ x w)) s v).trans (Eq.trans ?_
    (gen_loop (s.2.1.pose hσ (σ * (v - s.1 x))) c g).symm)
  refine sum_congr rfl fun y _ ↦ ?_
  have e1 : place σ x (s.flip y, v + bend y s.1 * (if y = x then 2 else 0)) =
      reflect y (pose σ (σ * (v - s.1 x)) s.1) := by
    funext z
    rw [reflect_pose]
    change σ * (reflect y s.1 z - reflect y s.1 0) +
        σ * (v + bend y s.1 * (if y = x then 2 else 0) - (reflect y s.1 x - reflect y s.1 0)) =
      σ * reflect y s.1 z + σ * (v - s.1 x)
    rw [s.2.1.reflect_apply y x]
    ring
  change 1 * ((p + q) / 2 + (p - q) / 2 * (bend y s.1 : ℝ)) *
      (g (place σ x (s.flip y, v + bend y s.1 * (if y = x then 2 else 0))) -
        g (pose σ (σ * (v - s.1 x)) s.1)) =
    ((1 + 2 * c) / 2 + 1 / 2 * (bend y (pose σ (σ * (v - s.1 x)) s.1) : ℝ)) *
      (g (reflect y (pose σ (σ * (v - s.1 x)) s.1)) - g (pose σ (σ * (v - s.1 x)) s.1))
  rw [e1, s.2.1.bend_pose hσ, hp, hd, Int.cast_mul]
  ring

/-- **The heights of `surface x` are those of the process**, upside down if `σ = -1`. -/
theorem semi_place [NeZero N] (hσ : σ = 1 ∨ σ = -1) {p q : ℝ} (hp : p + q = 1 + 2 * c)
    (hd : p - q = σ) (x : ZMod N) {f : ℤ → ℝ} (hf : Mild f) (t : ℝ) (w : Shape N × ℤ) :
    ((surface x).rule p q).semi t (fun w ↦ f w.2) w =
      (ringRule N c).semi t (fun h ↦ f (σ * h x)) (place σ x w) := by
  have hf' : Mild fun v ↦ f (σ * v) := by
    obtain ⟨a, b, ha, hf⟩ := hf
    exact ⟨a, b, ha, fun u K hK h1 h2 ↦ hf _ K hK (by rcases hσ with rfl | rfl <;> omega)
      (by rcases hσ with rfl | rfl <;> omega)⟩
  have e : (fun w : Shape N × ℤ ↦ f w.2) = fun w ↦ f (σ * place σ x w x) := by
    funext w
    change f w.2 = f (σ * (σ * w.1.1 x + σ * (w.2 - w.1.1 x)))
    refine congrArg f ?_
    rcases hσ with rfl | rfl <;> ring
  have hT : ((surface x).rule p q).Tame fun w ↦ f (σ * place σ x w x) := by
    rw [← e]
    exact (surface x).tame_rule p q hf
  rw [e]
  exact semi_comp (e := place σ x) (P := fun _ ↦ True) (fun _ _ ↦ trivial)
    (fun g _ w ↦ gen_place hσ hp hd x g w) (g := fun h ↦ f (σ * h x)) trivial hT
    (tame_loops c x hf') t w

/-! ### Mean heights and second moments -/

/-- The mean height at the site `x` at time `t`, as a function of the start. -/
noncomputable def level [NeZero N] (c t : ℝ) (x : ZMod N) (h : ZMod N → ℤ) : ℝ :=
  (ringRule N c).semi t (fun h ↦ (h x : ℝ)) h

theorem place_shape (hh : IsLoop h) (σ : ℤ) (x : ZMod N) :
    place σ x (hh.shape, h x) = pose σ 0 h := by
  funext z
  change σ * (h z - h 0) + σ * (h x - (h x - h 0)) = σ * h z + 0
  ring

theorem mean_shape [NeZero N] (hσ : σ = 1 ∨ σ = -1) {p q : ℝ} (hp : p + q = 1 + 2 * c)
    (hd : p - q = σ) (hh : IsLoop h) (x : ZMod N) (t : ℝ) :
    (h x : ℝ) + (surface x).mean p q t hh.shape = σ * level c t x (pose σ 0 h) := by
  have h1 := semi_place hσ hp hd x mild_id t (hh.shape, h x)
  rw [Flips.semi_height, place_shape] at h1
  have e : (fun h : ZMod N → ℤ ↦ ((σ * h x : ℤ) : ℝ)) = fun h ↦ (σ : ℝ) * (h x : ℝ) :=
    funext fun h ↦ Int.cast_mul _ _
  rw [e, semi_mul_left] at h1
  exact h1

/-- `σ` times the change of the mean height at `x` if the start, upside down for `σ = -1`, is
reflected at `y`. -/
noncomputable def jump [NeZero N] (σ : ℤ) (c t : ℝ) (x y : ZMod N) (h : ZMod N → ℤ) : ℝ :=
  σ * (level c t x (pose σ 0 (reflect y h)) - level c t x (pose σ 0 h))

/-- The change of the mean height across a flip. -/
theorem diff_mean [NeZero N] (hσ : σ = 1 ∨ σ = -1) {p q : ℝ} (hp : p + q = 1 + 2 * c)
    (hd : p - q = σ) (hh : IsLoop h) (x y : ZMod N) (t : ℝ) :
    (surface x).diff ((surface x).mean p q t) y hh.shape = jump σ c t x y h := by
  have h1 := mean_shape hσ hp hd hh x t
  have h2 := mean_shape hσ hp hd (hh.reflect y) x t
  rw [hh.reflect_apply y x, Int.cast_add, Int.cast_mul] at h2
  change (bend y hh.shape.1 : ℝ) * ((if y = x then 2 else 0 : ℤ) : ℝ) +
      (surface x).mean p q t (hh.shape.flip y) - (surface x).mean p q t hh.shape =
    σ * (level c t x (pose σ 0 (reflect y h)) - level c t x (pose σ 0 h))
  rw [hh.flip_shape, hh.bend_shape]
  linear_combination h2 - h1

/-- The second moment of the height at `x`. -/
theorem square_shape [NeZero N] (hσ : σ = 1 ∨ σ = -1) {p q : ℝ} (hp : p + q = 1 + 2 * c)
    (hd : p - q = σ) (s : Shape N) (x : ZMod N) (k t : ℝ) :
    (surface x).square p q (k - s.1 x) t s =
      (ringRule N c).semi t (fun h ↦ (((σ * h x : ℤ) : ℝ) - k) ^ 2) (pose σ 0 s.1) := by
  have h1 := semi_place hσ hp hd x (mild_sq k) t (s, s.1 x)
  have h2 : place σ x (s, s.1 x) = pose σ 0 s.1 := by
    funext z
    change σ * s.1 z + σ * (s.1 x - s.1 x) = σ * s.1 z + 0
    ring
  rw [h2, Flips.semi_shift] at h1
  refine Eq.trans ?_ h1
  have e : (fun w : Shape N × ℤ ↦ ((w.2 : ℝ) - (k - s.1 x)) ^ 2) =
      fun w ↦ (((w.2 + s.1 x : ℤ) : ℝ) - k) ^ 2 := by
    funext w
    push_cast
    ring
  exact congrArg (fun f ↦ ((surface x).rule p q).semi t f (s, (0 : ℤ))) e

/-! ### Symmetries -/

/-- The path seen from the other side: `z` and `m - z` change places, and all heights grow by
`κ`. -/
def about (m : ZMod N) (κ : ℤ) (h : ZMod N → ℤ) : ZMod N → ℤ :=
  fun z ↦ h (m - z) + κ

theorem update_about (m y : ZMod N) (κ v : ℤ) (h : ZMod N → ℤ) :
    update (about m κ h) (m - y) (v + κ) = about m κ (update h y v) := by
  funext z
  by_cases e : z = m - y
  · have e' : m - z = y := by rw [e]; ring
    rw [e, update_self, ← e]
    change v + κ = update h y v (m - z) + κ
    rw [e', update_self]
  · have e' : m - z ≠ y := fun i ↦ e (by rw [← i]; ring)
    rw [update_of_ne e]
    change h (m - z) + κ = update h y v (m - z) + κ
    rw [update_of_ne e']

/-- The process does not see the symmetry. -/
theorem semi_about [NeZero N] (m : ZMod N) (κ : ℤ) (c t : ℝ) (f : (ZMod N → ℤ) → ℝ)
    (h : ZMod N → ℤ) : (ringRule N c).semi t f (about m κ h) =
      (ringRule N c).semi t (fun h ↦ f (about m κ h)) h := by
  have key : ∀ (y : ZMod N) (v : ℤ) (h : ZMod N → ℤ),
      (if about m κ h (m - y - 1) = about m κ h (m - y + 1) then
        update (about m κ h) (m - y) (about m κ h (m - y + 1) + v) else about m κ h) =
      about m κ (if h (y - 1) = h (y + 1) then update h y (h (y + 1) + v) else h) := by
    intro y v h
    have a1 : about m κ h (m - y - 1) = h (y + 1) + κ := by
      change h (m - (m - y - 1)) + κ = _
      rw [show m - (m - y - 1) = y + 1 by ring]
    have a2 : about m κ h (m - y + 1) = h (y - 1) + κ := by
      change h (m - (m - y + 1)) + κ = _
      rw [show m - (m - y + 1) = y - 1 by ring]
    rw [a1, a2]
    by_cases e : h (y - 1) = h (y + 1)
    · have p : h (y + 1) + κ = h (y - 1) + κ := by rw [e]
      rw [if_pos p, if_pos e, ← update_about, e]
      exact congrArg (update (about m κ h) (m - y)) (by ring)
    · have p : ¬ h (y + 1) + κ = h (y - 1) + κ := fun i ↦ e (add_right_cancel i).symm
      rw [if_neg p, if_neg e]
  refine semi_symm (σ := about m κ) (e := Equiv.sumCongr (Equiv.subLeft m) (Equiv.subLeft m))
    (fun i ↦ ?_) (fun i h ↦ ?_) t f h
  · rcases i with y | y <;> rfl
  · rcases i with y | y
    · exact key y 1 h
    · have k := key y (-1) h
      rw [← sub_eq_add_neg, ← sub_eq_add_neg] at k
      exact k

theorem level_about [NeZero N] (m : ZMod N) (κ : ℤ) (c t : ℝ) (x : ZMod N) (h : ZMod N → ℤ) :
    level c t x (about m κ h) = level c t (m - x) h + κ := by
  have e : (fun h : ZMod N → ℤ ↦ ((about m κ h x : ℤ) : ℝ)) =
      fun h ↦ (h (m - x) : ℝ) + (κ : ℝ) := funext fun h ↦ Int.cast_add _ _
  refine (semi_about m κ c t (fun h ↦ (h x : ℝ)) h).trans ?_
  rw [e, semi_add_fun (tame_loops c (m - x) mild_id) (tame_const _), semi_const]
  rfl

theorem level_pose [NeZero N] (k : ℤ) (c t : ℝ) (x : ZMod N) (h : ZMod N → ℤ) :
    level c t x (pose 1 k h) = level c t x h + k := by
  have e : pose 1 k h = about x k (about x 0 h) := by
    funext z
    change 1 * h z + k = h (x - (x - z)) + 0 + k
    rw [sub_sub_cancel]
    ring
  rw [e, level_about, level_about, sub_self, sub_zero, Int.cast_zero, add_zero]

end FiniteRangeExclusion.Growth.Exact
