/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Starts.Corner
public import FiniteRangeExclusion.Growth.Starts.Side
public import FiniteRangeExclusion.Growth.Starts.Statement

/-!
# The weight of a tube as a function of finitely many heights

The weight that holds a corner close to a given function is a product: a tent for the height at the
site `0`, on each side the tents for the increments in the cells, and for every height that is read
a wide cut-off.  As a function of the rescaled heights it is Lipschitz with compact support
(`lipschitz_total`, `compact_total`).  On a corner that is given by a height and two walks it is the
product of the tent for the height, the weights of the two tubes and the cut-offs (`total_turn`).

A corner whose sides fall is a corner whose sides rise, turned over inside the box (`turn`); so one
computation serves for both.
-/

@[expose] public section


set_option autoImplicit false

open Finset
open scoped NNReal

namespace FiniteRangeExclusion.Growth.Starts

open Walk Law

/-! ### Lipschitz functions with values in `[0, 1]` -/

section Soft

variable {Z : Type} [PseudoMetricSpace Z]

/-- A Lipschitz function with values in `[0, 1]`. -/
def Soft (g : Z → ℝ) : Prop :=
  (∀ z, 0 ≤ g z ∧ g z ≤ 1) ∧ ∃ C : ℝ, ∀ x y, |g x - g y| ≤ C * dist x y

theorem soft_one : Soft fun _ : Z ↦ (1 : ℝ) :=
  ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, 0, fun x y ↦ by simp⟩

theorem Soft.mul {f g : Z → ℝ} (hf : Soft f) (hg : Soft g) : Soft fun z ↦ f z * g z := by
  obtain ⟨hf1, C, hC⟩ := hf
  obtain ⟨hg1, C', hC'⟩ := hg
  refine ⟨fun z ↦ ⟨mul_nonneg (hf1 z).1 (hg1 z).1, mul_le_one₀ (hf1 z).2 (hg1 z).1 (hg1 z).2⟩,
    C' + C, fun x y ↦ ?_⟩
  have e : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
  have h1 : |f x * (g x - g y) + (f x - f y) * g y| ≤
      |f x * (g x - g y)| + |(f x - f y) * g y| := by
    simpa only [Real.norm_eq_abs] using norm_add_le (f x * (g x - g y)) ((f x - f y) * g y)
  have h2 : |f x * (g x - g y)| ≤ |g x - g y| := by
    rw [abs_mul, abs_of_nonneg (hf1 x).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hf1 x).2
  have h3 : |(f x - f y) * g y| ≤ |f x - f y| := by
    rw [abs_mul, abs_of_nonneg (hg1 y).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg1 y).2
  rw [e, add_mul]
  linarith [hC x y, hC' x y]

theorem soft_prod {ι : Type*} (t : Finset ι) {f : ι → Z → ℝ} (h : ∀ i ∈ t, Soft (f i)) :
    Soft fun z ↦ ∏ i ∈ t, f i z := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact soft_one
  | insert i t hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self i t)).mul (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem tent_sub_le (x y : ℝ) : |tent x - tent y| ≤ |x - y| := by
  unfold tent
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self, abs_zero]
    exact abs_nonneg _
  · have e : 1 - |x| - (1 - |y|) = -(|x| - |y|) := by ring
    rw [e, abs_neg]
    exact abs_abs_sub_abs_le x y

/-- A wide cut-off: `1` up to `W`, and `0` from `2 * W` on. -/
noncomputable def cut (W t : ℝ) : ℝ :=
  max 0 (min 1 (2 - |t| / W))

theorem cut_nonneg (W t : ℝ) : 0 ≤ cut W t :=
  le_max_left _ _

theorem cut_le_one (W t : ℝ) : cut W t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem cut_eq_one {W t : ℝ} (hW : 0 < W) (h : |t| ≤ W) : cut W t = 1 := by
  have h1 : |t| / W ≤ 1 := (div_le_one hW).2 h
  unfold cut
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem abs_le_of_cut_ne {W t : ℝ} (hW : 0 < W) (h : cut W t ≠ 0) : |t| ≤ 2 * W := by
  by_contra h1
  have h2 : 2 ≤ |t| / W := (le_div_iff₀ hW).2 (not_le.1 h1).le
  exact h (max_eq_left ((min_le_right _ _).trans (by linarith)))

theorem cut_sub_le {W : ℝ} (hW : 0 < W) (x y : ℝ) : |cut W x - cut W y| ≤ 1 / W * |x - y| := by
  unfold cut
  have h0 : 0 ≤ 1 / W * |x - y| := by positivity
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self, abs_zero]
    exact h0
  · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [sub_self, abs_zero]
      exact h0
    · have e : 2 - |x| / W - (2 - |y| / W) = -(1 / W * (|x| - |y|)) := by ring
      rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 1 / W)]
      exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le x y) (by positivity)

end Soft

/-! ### The weight -/

theorem sgn_true : sgn true = 1 :=
  if_pos rfl

theorem sgn_false : sgn false = -1 :=
  if_neg Bool.false_ne_true

theorem abs_sgn_mul (s : Bool) (x : ℝ) : |sgn s * x| = |x| := by
  cases s
  · rw [sgn_false, neg_one_mul, abs_neg]
  · rw [sgn_true, one_mul]

/-- The places that a tube reads: the multiples `j / K` on the right and on the left. -/
noncomputable def spot (K J : ℕ) (p : Bool × Fin (J + 1)) : ℝ :=
  sgn p.1 * ((p.2 : ℕ) / K)

variable {S : Type} [Fintype S] {K J : ℕ} {φ : ℝ → ℝ} {D η W : ℝ}

/-- The tent for the increment in one cell. -/
noncomputable def cellTent (K J : ℕ) (φ : ℝ → ℝ) (η : ℝ) (s : Bool) (p : Bool × Fin J)
    (z : (Bool × Fin (J + 1)) ⊕ S → ℝ) : ℝ :=
  tent ((sgn s * z (Sum.inl (p.1, p.2.succ)) - sgn s * z (Sum.inl (p.1, p.2.castSucc)) -
    (φ (sgn p.1 * ((p.2 + 1 : ℕ) / K)) - φ (sgn p.1 * ((p.2 : ℕ) / K)))) / η)

/-- The weight: a tent for the height at the site `0`, tents for the increments in the cells, and
cut-offs for all heights that are read. -/
noncomputable def total (K J : ℕ) (φ : ℝ → ℝ) (D η W : ℝ) (s : Bool)
    (z : (Bool × Fin (J + 1)) ⊕ S → ℝ) : ℝ :=
  tent ((sgn s * z (Sum.inl (true, 0)) - φ 0) / D) * (∏ p, cellTent K J φ η s p z) *
    ∏ i, cut W (z i)

theorem soft_total (hD : 0 < D) (hη : 0 < η) (hW : 0 < W) (s : Bool) :
    Soft (total (S := S) K J φ D η W s) := by
  have hz : ∀ (x y : (Bool × Fin (J + 1)) ⊕ S → ℝ) (i : (Bool × Fin (J + 1)) ⊕ S),
      |x i - y i| ≤ dist x y := fun x y i ↦ by
    have h := dist_le_pi_dist x y i
    rwa [Real.dist_eq] at h
  have h1 : Soft fun z : (Bool × Fin (J + 1)) ⊕ S → ℝ ↦
      tent ((sgn s * z (Sum.inl (true, 0)) - φ 0) / D) := by
    refine ⟨fun z ↦ ⟨tent_nonneg _, tent_le_one _⟩, 1 / D, fun x y ↦ (tent_sub_le _ _).trans ?_⟩
    have e : (sgn s * x (Sum.inl (true, 0)) - φ 0) / D - (sgn s * y (Sum.inl (true, 0)) - φ 0) / D =
        1 / D * (sgn s * (x (Sum.inl (true, 0)) - y (Sum.inl (true, 0)))) := by ring
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < 1 / D), abs_sgn_mul]
    exact mul_le_mul_of_nonneg_left (hz x y _) (by positivity)
  have h2 : ∀ p : Bool × Fin J, Soft (cellTent (S := S) K J φ η s p) := by
    intro p
    refine ⟨fun z ↦ ⟨tent_nonneg _, tent_le_one _⟩, 1 / η * 2, fun x y ↦
      (tent_sub_le _ _).trans ?_⟩
    obtain ⟨i, hi⟩ : ∃ i : (Bool × Fin (J + 1)) ⊕ S, i = Sum.inl (p.1, p.2.succ) := ⟨_, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j : (Bool × Fin (J + 1)) ⊕ S, j = Sum.inl (p.1, p.2.castSucc) := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : ℝ,
        c = φ (sgn p.1 * ((p.2 + 1 : ℕ) / K)) - φ (sgn p.1 * ((p.2 : ℕ) / K)) := ⟨_, rfl⟩
    rw [← hi, ← hj, ← hc]
    have e : (sgn s * x i - sgn s * x j - c) / η - (sgn s * y i - sgn s * y j - c) / η =
        1 / η * (sgn s * ((x i - y i) - (x j - y j))) := by ring
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < 1 / η), abs_sgn_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h3 := abs_le.1 (hz x y i)
    have h4 := abs_le.1 (hz x y j)
    exact abs_le.2 ⟨by linarith [h3.1, h4.2], by linarith [h3.2, h4.1]⟩
  have h3 : ∀ i : (Bool × Fin (J + 1)) ⊕ S, Soft fun z : (Bool × Fin (J + 1)) ⊕ S → ℝ ↦
      cut W (z i) := by
    intro i
    refine ⟨fun z ↦ ⟨cut_nonneg _ _, cut_le_one _ _⟩, 1 / W, fun x y ↦ (cut_sub_le hW _ _).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (hz x y i) (by positivity)
  exact (h1.mul (soft_prod univ fun p _ ↦ h2 p)).mul (soft_prod univ fun i _ ↦ h3 i)

theorem lipschitz_total (hD : 0 < D) (hη : 0 < η) (hW : 0 < W) (s : Bool) :
    ∃ L : ℝ≥0, LipschitzWith L (total (S := S) K J φ D η W s) := by
  obtain ⟨-, C, hC⟩ := soft_total (S := S) (K := K) (J := J) (φ := φ) hD hη hW s
  exact ⟨_, LipschitzWith.of_dist_le' (K := C) fun x y ↦ by
    rw [Real.dist_eq]
    exact hC x y⟩

theorem compact_total (hW : 0 < W) (s : Bool) :
    HasCompactSupport (total (S := S) K J φ D η W s) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : (Bool × Fin (J + 1)) ⊕ S → ℝ) (2 * W))
    fun z hz ↦ ?_
  by_contra h
  unfold total at h
  refine hz ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h1 : ∏ i, cut W (z i) ≠ 0 := right_ne_zero_of_mul h
  rw [Real.norm_eq_abs]
  exact abs_le_of_cut_ne hW (prod_ne_zero_iff.1 h1 i (mem_univ i))

/-! ### The sites that are read -/

/-- The site at the distance `x` from `0`, on the right for `true`. -/
def out (p : Bool) (x : ℕ) : ℤ :=
  if p = true then (x : ℤ) else -(x : ℤ)

theorem cast_out (p : Bool) (x : ℕ) : ((out p x : ℤ) : ℝ) = sgn p * x := by
  cases p
  · have e : out false x = -(x : ℤ) := if_neg Bool.false_ne_true
    rw [e, sgn_false]
    push_cast
    ring
  · have e : out true x = (x : ℤ) := if_pos rfl
    rw [e, sgn_true, one_mul, Int.cast_natCast]

theorem abs_cast_out (p : Bool) (x : ℕ) : |((out p x : ℤ) : ℝ)| = x := by
  rw [cast_out, abs_sgn_mul, abs_of_nonneg (Nat.cast_nonneg x)]

theorem exists_out (x : ℤ) : ∃ (p : Bool) (n : ℕ), x = out p n := by
  rcases le_total 0 x with h | h
  · refine ⟨true, x.toNat, ?_⟩
    have e : out true x.toNat = (x.toNat : ℤ) := if_pos rfl
    rw [e]
    omega
  · refine ⟨false, (-x).toNat, ?_⟩
    have e : out false (-x).toNat = -((-x).toNat : ℤ) := if_neg Bool.false_ne_true
    rw [e]
    omega

/-- The distance from `0` of the site that is read for the place `j / K`. -/
noncomputable def mark (p : Bool) (K : ℕ) (ρ : ℝ) (j : ℕ) : ℕ :=
  if p = true then ⌊(j : ℝ) / K * ρ ^ 2⌋₊ else ⌈(j : ℝ) / K * ρ ^ 2⌉₊

theorem place_spot (ρ : ℝ) (p : Bool) (j : Fin (J + 1)) :
    place (spot K J) ρ (p, j) = out p (mark p K ρ j) := by
  have h0 : 0 ≤ ((j : ℕ) : ℝ) / K * ρ ^ 2 := by positivity
  have e0 : spot K J (p, j) = sgn p * (((j : ℕ) : ℝ) / K) := rfl
  unfold place
  rw [e0, Int.floor_eq_iff, cast_out]
  cases p
  · have e : mark false K ρ j = ⌈((j : ℕ) : ℝ) / K * ρ ^ 2⌉₊ := if_neg Bool.false_ne_true
    have h1 := Nat.le_ceil (((j : ℕ) : ℝ) / K * ρ ^ 2)
    have h2 := Nat.ceil_lt_add_one h0
    rw [e, sgn_false]
    exact ⟨by linarith, by linarith⟩
  · have e : mark true K ρ j = ⌊((j : ℕ) : ℝ) / K * ρ ^ 2⌋₊ := if_pos rfl
    have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one (((j : ℕ) : ℝ) / K * ρ ^ 2)
    rw [e, sgn_true]
    exact ⟨by linarith, by linarith⟩

theorem mark_mono (p : Bool) (K : ℕ) (ρ : ℝ) : Monotone (mark p K ρ) := by
  intro i j hij
  have h : (i : ℝ) / K * ρ ^ 2 ≤ (j : ℝ) / K * ρ ^ 2 :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg K)) (sq_nonneg ρ)
  unfold mark
  split_ifs
  · exact Nat.floor_mono h
  · exact Nat.ceil_mono h

theorem mark_zero (p : Bool) (K : ℕ) (ρ : ℝ) : mark p K ρ 0 = 0 := by
  unfold mark
  split_ifs <;> simp

theorem mark_near (p : Bool) (K : ℕ) (ρ : ℝ) (j : ℕ) :
    |(mark p K ρ j : ℝ) - j * (ρ ^ 2 / K)| ≤ 1 := by
  have h0 : 0 ≤ (j : ℝ) / K * ρ ^ 2 := by positivity
  have e : (j : ℝ) * (ρ ^ 2 / K) = j / K * ρ ^ 2 := by ring
  rw [e]
  unfold mark
  split_ifs
  · have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one ((j : ℝ) / K * ρ ^ 2)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h1 := Nat.le_ceil ((j : ℝ) / K * ρ ^ 2)
    have h2 := Nat.ceil_lt_add_one h0
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem mark_step (p : Bool) (K : ℕ) (ρ : ℝ) (j : ℕ) :
    |((mark p K ρ (j + 1) - mark p K ρ j : ℕ) : ℝ) - ρ ^ 2 / K| ≤ 1 := by
  have h0 : 0 ≤ (j : ℝ) / K * ρ ^ 2 := by positivity
  have h0' : 0 ≤ ((j + 1 : ℕ) : ℝ) / K * ρ ^ 2 := by positivity
  have e : ((j + 1 : ℕ) : ℝ) / K * ρ ^ 2 = (j : ℝ) / K * ρ ^ 2 + ρ ^ 2 / K := by
    rw [Nat.cast_add_one]
    ring
  rw [Nat.cast_sub (mark_mono p K ρ (Nat.le_add_right j 1))]
  unfold mark
  split_ifs
  · have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one ((j : ℝ) / K * ρ ^ 2)
    have h3 := Nat.floor_le h0'
    have h4 := Nat.lt_floor_add_one (((j + 1 : ℕ) : ℝ) / K * ρ ^ 2)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h1 := Nat.le_ceil ((j : ℝ) / K * ρ ^ 2)
    have h2 := Nat.ceil_lt_add_one h0
    have h3 := Nat.le_ceil (((j + 1 : ℕ) : ℝ) / K * ρ ^ 2)
    have h4 := Nat.ceil_lt_add_one h0'
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### Corners that rise and corners that fall -/

/-- The corner with the height `2 * u` and the steps `l` and `r`, and for `false` the same turned
over inside the box. -/
def turn (s : Bool) (u : ℤ) (l r : List Bool) : Front :=
  if s = true then corner u l r else corner (-u) (l.map not) (r.map not)

/-- The steps on one side. -/
def arm (p : Bool) (l r : List Bool) : List Bool :=
  if p = true then r else l

theorem length_arm {N : ℕ} {l r : List Bool} (hl : l.length = N) (hr : r.length = N) (p : Bool) :
    (arm p l r).length = N := by
  unfold arm
  split_ifs
  · exact hr
  · exact hl

theorem corner_out (u : ℤ) (l r : List Bool) (p : Bool) (x : ℕ) :
    corner u l r (out p x) = 2 * u + path (arm p l r) x := by
  cases p
  · have e : out false x = -(x : ℤ) := if_neg Bool.false_ne_true
    rw [e, corner_left]
    rfl
  · have e : out true x = (x : ℤ) := if_pos rfl
    rw [e, corner_right]
    rfl

theorem map_arm (p : Bool) (l r : List Bool) :
    arm p (l.map not) (r.map not) = (arm p l r).map not := by
  cases p <;> rfl

variable {N : ℕ} {l r : List Bool}

/-- Inside the box a corner that has been turned over has the opposite heights. -/
theorem turn_out (hl : l.length = N) (hr : r.length = N) (s p : Bool) (u : ℤ) {x : ℕ}
    (hx : x ≤ N) :
    sgn s * (turn s u l r (out p x) : ℝ) = 2 * u + rise ((arm p l r).take x) := by
  have hx' : x ≤ (arm p l r).length := by rwa [length_arm hl hr]
  cases s
  · have e : turn false u l r = corner (-u) (l.map not) (r.map not) := if_neg Bool.false_ne_true
    rw [e, corner_out, map_arm, path_flip hx', path_eq_rise hx', sgn_false]
    push_cast
    ring
  · have e : turn true u l r = corner u l r := if_pos rfl
    rw [e, corner_out, path_eq_rise hx', sgn_true]
    push_cast
    ring

/-- Outside the box the heights stay near the height at the end. -/
theorem turn_far (hl : l.length = N) (hr : r.length = N) (s p : Bool) (u : ℤ) {x : ℕ}
    (hx : N ≤ x) :
    |(turn s u l r (out p x) : ℝ) - turn s u l r (out p N)| ≤ 1 := by
  have h : |turn s u l r (out p x) - turn s u l r (out p N)| ≤ 1 := by
    cases s
    · have e : turn false u l r = corner (-u) (l.map not) (r.map not) := if_neg Bool.false_ne_true
      have h1 : (arm p (l.map not) (r.map not)).length = N := by
        rw [map_arm, List.length_map, length_arm hl hr]
      rw [e, corner_out, corner_out, add_sub_add_left_eq_sub]
      exact abs_path_sub_le h1 hx
    · have e : turn true u l r = corner u l r := if_pos rfl
      rw [e, corner_out, corner_out, add_sub_add_left_eq_sub]
      exact abs_path_sub_le (length_arm hl hr p) hx
  exact_mod_cast h

/-- **A sum over all corners of one kind.** -/
theorem tsum_turn (s : Bool) {q : ℝ} {F : Front → ℝ}
    (h : Summable fun g ↦ boxWeight N (-(sgn s * q)) (sgn s * q) g * F g) :
    ∑' g, boxWeight N (-(sgn s * q)) (sgn s * q) g * F g = ∑' u : ℤ, Real.exp (4 * q * u) *
      mean q N fun l ↦ mean q N fun r ↦ F (turn s u l r) := by
  rw [tsum_corner h, neg_neg]
  cases s
  · refine ((Equiv.neg ℤ).tsum_eq _).symm.trans (tsum_congr fun u ↦ ?_)
    change Real.exp (-(2 * (-(sgn false * q) - sgn false * q) * ((-u : ℤ) : ℝ))) *
      (mean (sgn false * q) N fun l ↦ mean (sgn false * q) N fun r ↦ F (corner (-u) l r)) = _
    have e1 : -(2 * (-(sgn false * q) - sgn false * q) * ((-u : ℤ) : ℝ)) = 4 * q * u := by
      rw [sgn_false]
      push_cast
      ring
    have e2 : sgn false * q = -q := by rw [sgn_false, neg_one_mul]
    have e3 : ∀ (F : List Bool → List Bool → ℝ), (mean (-q) N fun l ↦ mean (-q) N fun r ↦ F l r) =
        mean q N fun l ↦ mean q N fun r ↦ F (l.map not) (r.map not) := by
      intro F
      rw [mean_flip]
      exact congrArg (mean q N) (funext fun l ↦ mean_flip q N _)
    rw [e1, e2, e3]
    rfl
  · refine tsum_congr fun u ↦ ?_
    have e1 : -(2 * (-(sgn true * q) - sgn true * q) * (u : ℝ)) = 4 * q * u := by
      rw [sgn_true]
      ring
    have e2 : sgn true * q = q := by rw [sgn_true, one_mul]
    rw [e1, e2]
    rfl

theorem summable_turn (s : Bool) {q : ℝ} {F : Front → ℝ}
    (h : Summable fun u : ℤ ↦ Real.exp (4 * q * u) *
      mean q N fun l ↦ mean q N fun r ↦ |F (turn s u l r)|) :
    Summable fun g ↦ boxWeight N (-(sgn s * q)) (sgn s * q) g * F g := by
  refine summable_corner ?_
  rw [neg_neg]
  cases s
  · refine (Equiv.neg ℤ).summable_iff.1 ?_
    refine (summable_congr fun u ↦ ?_).2 h
    change Real.exp (-(2 * (-(sgn false * q) - sgn false * q) * ((-u : ℤ) : ℝ))) *
      (mean (sgn false * q) N fun l ↦ mean (sgn false * q) N fun r ↦ |F (corner (-u) l r)|) = _
    have e1 : -(2 * (-(sgn false * q) - sgn false * q) * ((-u : ℤ) : ℝ)) = 4 * q * u := by
      rw [sgn_false]
      push_cast
      ring
    have e2 : sgn false * q = -q := by rw [sgn_false, neg_one_mul]
    have e3 : ∀ (F : List Bool → List Bool → ℝ), (mean (-q) N fun l ↦ mean (-q) N fun r ↦ F l r) =
        mean q N fun l ↦ mean q N fun r ↦ F (l.map not) (r.map not) := by
      intro F
      rw [mean_flip]
      exact congrArg (mean q N) (funext fun l ↦ mean_flip q N _)
    rw [e1, e2, e3]
    rfl
  · refine (summable_congr fun u ↦ ?_).2 h
    have e1 : -(2 * (-(sgn true * q) - sgn true * q) * (u : ℝ)) = 4 * q * u := by
      rw [sgn_true]
      ring
    have e2 : sgn true * q = q := by rw [sgn_true, one_mul]
    rw [e1, e2]
    rfl

/-! ### The weight of a corner -/

/-- The part of the weight without the cut-offs, for the height `2 * u` and the steps `l`, `r`. -/
noncomputable def core (b K : ℕ) (φ : ℝ → ℝ) (D η ρ : ℝ) (u : ℤ) (l r : List Bool) : ℝ :=
  tent ((2 * u / ρ - φ 0) / D) *
    (tube ρ η (sideCells b K (fun t ↦ φ (sgn true * t)) (mark true K ρ)) r *
      tube ρ η (sideCells b K (fun t ↦ φ (sgn false * t)) (mark false K ρ)) l)

theorem total_turn {b : ℕ} (y : S → ℝ) {ρ : ℝ} (hl : l.length = N) (hr : r.length = N) (s : Bool)
    (u : ℤ) (hN : ∀ p, mark p K ρ ((b + 1) * K) ≤ N) :
    onFront (place (Sum.elim (spot K ((b + 1) * K)) y) ρ) ρ 0 (total K ((b + 1) * K) φ D η W s)
        (turn s u l r) =
      core b K φ D η ρ u l r * ∏ i, cut W
        ((turn s u l r (place (Sum.elim (spot K ((b + 1) * K)) y) ρ i) : ℝ) / ρ) := by
  obtain ⟨z, hz⟩ : ∃ z : (Bool × Fin ((b + 1) * K + 1)) ⊕ S → ℝ,
      z = fun i ↦ (turn s u l r (place (Sum.elim (spot K ((b + 1) * K)) y) ρ i) : ℝ) / ρ :=
    ⟨_, rfl⟩
  have e0 : onFront (place (Sum.elim (spot K ((b + 1) * K)) y) ρ) ρ 0
      (total K ((b + 1) * K) φ D η W s) (turn s u l r) = total K ((b + 1) * K) φ D η W s z := by
    unfold onFront
    congr 1
    rw [hz]
    funext i
    rw [zero_mul, zero_div, sub_zero]
  have e1 : ∀ (p : Bool) (j : Fin ((b + 1) * K + 1)), sgn s * z (Sum.inl (p, j)) =
      (2 * u + rise ((arm p l r).take (mark p K ρ j))) / ρ := by
    intro p j
    have h1 : mark p K ρ j ≤ N := (mark_mono p K ρ (Nat.lt_succ_iff.1 j.2)).trans (hN p)
    have h2 : place (Sum.elim (spot K ((b + 1) * K)) y) ρ (Sum.inl (p, j)) =
        out p (mark p K ρ j) := place_spot ρ p j
    have h3 : z (Sum.inl (p, j)) = (turn s u l r (out p (mark p K ρ j)) : ℝ) / ρ := by
      rw [hz, ← h2]
    rw [h3, ← mul_div_assoc, turn_out hl hr s p u h1]
  have e2 : tent ((sgn s * z (Sum.inl (true, 0)) - φ 0) / D) = tent ((2 * u / ρ - φ 0) / D) := by
    have h1 : mark true K ρ ((0 : Fin ((b + 1) * K + 1)) : ℕ) = 0 := mark_zero true K ρ
    rw [e1, h1, List.take_zero, rise_nil, Int.cast_zero, add_zero]
  have e3 : ∀ p : Bool, ∏ j : Fin ((b + 1) * K), cellTent K ((b + 1) * K) φ η s (p, j) z =
      tube ρ η (sideCells b K (fun t ↦ φ (sgn p * t)) (mark p K ρ)) (arm p l r) := by
    intro p
    have h1 := tube_cells (δ := fun j ↦ φ (sgn p * ((j + 1 : ℕ) / K)) - φ (sgn p * ((j : ℕ) / K)))
      (mark_mono p K ρ) ρ η (arm p l r) 0 ((b + 1) * K)
    rw [mark_zero, List.drop_zero, prod_range] at h1
    refine Eq.trans (prod_congr rfl fun j _ ↦ ?_) h1.symm
    change tent ((sgn s * z (Sum.inl (p, j.succ)) - sgn s * z (Sum.inl (p, j.castSucc)) -
      (φ (sgn p * (((j : ℕ) + 1 : ℕ) / K)) - φ (sgn p * ((j : ℕ) / K)))) / η) = _
    have v1 : ((j.succ : Fin ((b + 1) * K + 1)) : ℕ) = j + 1 := rfl
    have v2 : ((j.castSucc : Fin ((b + 1) * K + 1)) : ℕ) = j := rfl
    rw [e1, e1, v1, v2, ← sub_div, add_sub_add_left_eq_sub]
    simp only [Nat.zero_add]
  rw [e0]
  unfold total core
  rw [e2, Fintype.prod_prod_type, Fintype.prod_bool, e3, e3, hz]
  rfl

end FiniteRangeExclusion.Growth.Starts
