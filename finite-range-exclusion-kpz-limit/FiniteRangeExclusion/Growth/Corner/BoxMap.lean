/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Corner.BoxStatement
public import FiniteRangeExclusion.Growth.Corner.Speed

/-!
# Fronts of a box as height functions on finitely many sites

A front whose steps outside the box alternate is determined by its heights on the `2 * M + 3` sites
of the box of size `M + 1`.  So sums over these fronts are sums over height functions on finitely
many sites (`boxMass_eq`), whose masses are known exactly from `Slices.lean`.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace FiniteRangeExclusion.Growth

namespace Corner

/-- The nearest site of the box of size `M + 1`. -/
def clamp (M : ℕ) (x : ℤ) : ℤ :=
  max (-((M : ℤ) + 1)) (min ((M : ℤ) + 1) x)

/-- The number of this site, counted from the left end. -/
def site (M : ℕ) (x : ℤ) : Fin (2 * M + 1 + 2) :=
  ⟨(clamp M x + (M + 1)).toNat, by
    unfold clamp
    omega⟩

theorem site_val (M : ℕ) (x : ℤ) : ((site M x : ℕ) : ℤ) = clamp M x + (M + 1) := by
  change (((clamp M x + (M + 1)).toNat : ℕ) : ℤ) = _
  unfold clamp
  omega

theorem clamp_inside {M : ℕ} {x : ℤ} (h1 : -((M : ℤ) + 1) ≤ x) (h2 : x ≤ (M : ℤ) + 1) :
    clamp M x = x := by
  unfold clamp
  omega

theorem clamp_right {M : ℕ} {x : ℤ} (h : (M : ℤ) + 1 ≤ x) : clamp M x = (M : ℤ) + 1 := by
  unfold clamp
  omega

theorem clamp_left {M : ℕ} {x : ℤ} (h : x ≤ -((M : ℤ) + 1)) : clamp M x = -((M : ℤ) + 1) := by
  unfold clamp
  omega

theorem site_congr {M : ℕ} {x y : ℤ} (h : clamp M x = clamp M y) : site M x = site M y := by
  refine Fin.ext ?_
  have h1 := site_val M x
  have h2 := site_val M y
  omega

/-- The parity of a front at every site. -/
theorem front_parity (h : Front) (x : ℤ) : Even (h x - x) :=
  even_iff_two_dvd.2 (h.two_dvd_sub x)

/-- The heights of a front on the sites of the box. -/
def ofFront (M : ℕ) (h : Front) : Height (2 * M + 1) ((M : ℤ) + 1) where
  val i := h ((i : ℕ) - ((M : ℤ) + 1))
  step i := by
    change |h ((((i : ℕ) + 1 : ℕ) : ℤ) - ((M : ℤ) + 1)) - h ((i : ℕ) - ((M : ℤ) + 1))| = 1
    have e : (((i : ℕ) + 1 : ℕ) : ℤ) - ((M : ℤ) + 1) = (i : ℕ) - ((M : ℤ) + 1) + 1 := by
      push_cast
      ring
    rw [e, abs_eq zero_le_one]
    have := h.step ((i : ℕ) - ((M : ℤ) + 1))
    omega
  parity := by
    change Even (h (((0 : ℕ) : ℤ) - ((M : ℤ) + 1)) - ((M : ℤ) + 1))
    have h1 := front_parity h (((0 : ℕ) : ℤ) - ((M : ℤ) + 1))
    rw [Int.even_iff] at h1 ⊢
    omega

/-- The front with given heights in the box and alternating steps outside. -/
def toFront (M : ℕ) (g : Height (2 * M + 1) ((M : ℤ) + 1)) : Front :=
  ⟨fun x ↦ g.val (site M x) + x % 2 - clamp M x % 2, by
    constructor
    · change Even (g.val (site M 0) + 0 % 2 - clamp M 0 % 2)
      have h1 := g.parity_at (site M 0)
      rw [site_val, clamp_inside (by omega) (by omega)] at h1
      rw [clamp_inside (by omega) (by omega)]
      rw [Int.even_iff] at h1 ⊢
      omega
    · intro x
      change g.val (site M (x + 1)) + (x + 1) % 2 - clamp M (x + 1) % 2 =
          g.val (site M x) + x % 2 - clamp M x % 2 + 1 ∨
        g.val (site M (x + 1)) + (x + 1) % 2 - clamp M (x + 1) % 2 =
          g.val (site M x) + x % 2 - clamp M x % 2 - 1
      by_cases h1 : (M : ℤ) + 1 ≤ x
      · have e : clamp M (x + 1) = clamp M x := by rw [clamp_right h1, clamp_right (by omega)]
        rw [site_congr e, e]
        omega
      · by_cases h2 : x < -((M : ℤ) + 1)
        · have e : clamp M (x + 1) = clamp M x := by
            rw [clamp_left (by omega), clamp_left (by omega)]
          rw [site_congr e, e]
          omega
        · have e1 : clamp M x = x := clamp_inside (by omega) (by omega)
          have e2 : clamp M (x + 1) = x + 1 := clamp_inside (by omega) (by omega)
          have h3 : Height.Adj (site M x) (site M (x + 1)) := by
            refine Or.inl ?_
            have h4 := site_val M x
            have h5 := site_val M (x + 1)
            omega
          have h6 := (abs_eq (zero_le_one (α := ℤ))).1 (g.step_adj h3)
          rw [e1, e2]
          omega⟩

theorem toFront_apply (M : ℕ) (g : Height (2 * M + 1) ((M : ℤ) + 1)) (x : ℤ) :
    toFront M g x = g.val (site M x) + x % 2 - clamp M x % 2 :=
  rfl

theorem toFront_inside {M : ℕ} (g : Height (2 * M + 1) ((M : ℤ) + 1)) {x : ℤ}
    (h1 : -((M : ℤ) + 1) ≤ x) (h2 : x ≤ (M : ℤ) + 1) : toFront M g x = g.val (site M x) := by
  rw [toFront_apply, clamp_inside h1 h2, add_sub_cancel_right]

theorem tidy_toFront (M : ℕ) (g : Height (2 * M + 1) ((M : ℤ) + 1)) :
    Tidy (M + 1) (toFront M g) := by
  intro x hx
  push_cast at hx
  have e : clamp M (x + 1) = clamp M x := by
    unfold clamp
    omega
  rw [toFront_apply, toFront_apply, site_congr e, e]
  by_cases h1 : Even x
  · rw [if_pos h1]
    rw [Int.even_iff] at h1
    omega
  · rw [if_neg h1]
    rw [Int.even_iff] at h1
    omega

theorem tidy_step {N : ℕ} {h : Front} (ht : Tidy N h) {x : ℤ} (hx : x < -N ∨ (N : ℤ) ≤ x) :
    h (x + 1) - (x + 1) % 2 = h x - x % 2 := by
  have h1 := ht x hx
  by_cases h2 : Even x
  · rw [if_pos h2] at h1
    rw [Int.even_iff] at h2
    omega
  · rw [if_neg h2] at h1
    rw [Int.even_iff] at h2
    omega

theorem outside_right {N : ℕ} {h : Front} (ht : Tidy N h) (r : ℕ) :
    h (N + r) - (N + r) % 2 = h N - (N : ℤ) % 2 := by
  induction r with
  | zero => rw [Nat.cast_zero, add_zero]
  | succ r ih =>
    have h1 := tidy_step ht (x := N + r) (Or.inr (by omega))
    have e : (N : ℤ) + ((r + 1 : ℕ) : ℤ) = N + r + 1 := by
      push_cast
      ring
    rw [e, h1, ih]

theorem outside_left {N : ℕ} {h : Front} (ht : Tidy N h) (r : ℕ) :
    h (-N - r) - (-N - r) % 2 = h (-N) - (-(N : ℤ)) % 2 := by
  induction r with
  | zero => rw [Nat.cast_zero, sub_zero]
  | succ r ih =>
    have h1 := tidy_step ht (x := -N - ((r + 1 : ℕ) : ℤ)) (Or.inl (by omega))
    have e : -(N : ℤ) - ((r + 1 : ℕ) : ℤ) + 1 = -N - r := by
      push_cast
      ring
    rw [e] at h1
    rw [← h1, ih]

/-- The fronts whose steps outside the box alternate, and the height functions on the sites of the
box. -/
def boxEquiv (M : ℕ) : {h : Front // Tidy (M + 1) h} ≃ Height (2 * M + 1) ((M : ℤ) + 1) where
  toFun h := ofFront M h.1
  invFun g := ⟨toFront M g, tidy_toFront M g⟩
  left_inv h := by
    refine Subtype.ext (Subtype.ext (funext fun x ↦ ?_))
    change toFront M (ofFront M h.1) x = h.1 x
    have e0 : (ofFront M h.1).val (site M x) = h.1 (clamp M x) := by
      change h.1 (((site M x : ℕ) : ℤ) - ((M : ℤ) + 1)) = h.1 (clamp M x)
      rw [site_val, add_sub_cancel_right]
    rw [toFront_apply, e0]
    by_cases h1 : (M : ℤ) + 1 ≤ x
    · obtain ⟨r, hr⟩ : ∃ r : ℕ, x = ((M + 1 : ℕ) : ℤ) + r :=
        ⟨(x - (M + 1)).toNat, by push_cast; omega⟩
      have h2 := outside_right h.2 r
      rw [← hr] at h2
      push_cast at h2
      rw [clamp_right h1]
      omega
    · by_cases h2 : x ≤ -((M : ℤ) + 1)
      · obtain ⟨r, hr⟩ : ∃ r : ℕ, x = -((M + 1 : ℕ) : ℤ) - r :=
          ⟨(-(M + 1) - x).toNat, by push_cast; omega⟩
        have h3 := outside_left h.2 r
        rw [← hr] at h3
        push_cast at h3
        rw [clamp_left h2]
        omega
      · rw [clamp_inside (by omega) (by omega), add_sub_cancel_right]
  right_inv g := by
    refine Height.ext (funext fun i ↦ ?_)
    change toFront M g ((i : ℕ) - ((M : ℤ) + 1)) = g.val i
    have hi := i.isLt
    rw [toFront_inside g (by omega) (by omega)]
    congr 1
    refine Fin.ext ?_
    have h1 := site_val M ((i : ℕ) - ((M : ℤ) + 1))
    rw [clamp_inside (by omega) (by omega)] at h1
    omega

theorem site_right (M : ℕ) : site M ((M : ℤ) + 1) = Fin.last (2 * M + 1 + 1) := by
  refine Fin.ext ?_
  have h1 := site_val M ((M : ℤ) + 1)
  rw [clamp_right le_rfl] at h1
  rw [Fin.val_last]
  omega

theorem site_left (M : ℕ) : site M (-((M : ℤ) + 1)) = 0 := by
  refine Fin.ext ?_
  have h1 := site_val M (-((M : ℤ) + 1))
  rw [clamp_left le_rfl] at h1
  change (site M (-((M : ℤ) + 1)) : ℕ) = 0
  omega

theorem site_zero (M : ℕ) : ((site M 0 : Fin (2 * M + 1 + 2)) : ℕ) = M + 1 := by
  have h1 := site_val M 0
  rw [clamp_inside (by omega) (by omega)] at h1
  omega

/-- The norming constant of `boxWeight` is the slice at the site `0`. -/
theorem slice_zero (M : ℕ) (a b : ℝ) : slice (2 * M + 1) a b (site M 0) =
    (2 * Real.cosh a) ^ (M + 1) * (2 * Real.cosh b) ^ (M + 1) := by
  rw [slice, site_zero]
  congr 2
  omega

theorem boxWeight_toFront (M : ℕ) (a b : ℝ) (g : Height (2 * M + 1) ((M : ℤ) + 1)) :
    boxWeight (M + 1) a b (toFront M g) = weight a b g / slice (2 * M + 1) a b (site M 0) := by
  have e1 : toFront M g ((M + 1 : ℕ) : ℤ) = g.val (Fin.last (2 * M + 1 + 1)) := by
    rw [Nat.cast_add, Nat.cast_one, toFront_inside g (by omega) le_rfl, site_right]
  have e2 : toFront M g (-((M + 1 : ℕ) : ℤ)) = g.val 0 := by
    rw [Nat.cast_add, Nat.cast_one, toFront_inside g le_rfl (by omega), site_left]
  rw [boxWeight, if_pos (tidy_toFront M g), e1, e2, slice_zero, weight]

/-- Integrals over the box are sums over height functions on its sites. -/
theorem boxMass_eq (M : ℕ) (a b : ℝ) (f : Front → ℝ) : boxMass (M + 1) a b f =
    ∑' g : Height (2 * M + 1) ((M : ℤ) + 1), ENNReal.ofReal
      (weight a b g / slice (2 * M + 1) a b (site M 0) * f (toFront M g)) := by
  classical
  have e1 : boxMass (M + 1) a b f = ∑' h : {h : Front // Tidy (M + 1) h},
      ENNReal.ofReal (boxWeight (M + 1) a b h.1 * f h.1) := by
    rw [tsum_subtype_if (fun h : Front ↦ Tidy (M + 1) h) fun h ↦
      ENNReal.ofReal (boxWeight (M + 1) a b h * f h), boxMass]
    refine tsum_congr fun h ↦ ?_
    by_cases ht : Tidy (M + 1) h
    · rw [if_pos ht]
    · rw [if_neg ht, boxWeight, if_neg ht, zero_mul, ENNReal.ofReal_zero]
  rw [e1, ← (boxEquiv M).symm.tsum_eq]
  refine tsum_congr fun g ↦ ?_
  change ENNReal.ofReal (boxWeight (M + 1) a b (toFront M g) * f (toFront M g)) = _
  rw [boxWeight_toFront]

end Corner

end FiniteRangeExclusion.Growth
