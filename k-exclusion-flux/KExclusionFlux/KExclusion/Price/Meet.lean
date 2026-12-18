/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Flat
public import KExclusionFlux.KExclusion.Price.Monge
public import KExclusionFlux.KExclusion.Price.Several

/-!
# When two families of ways have a common best place

Best ways to a flat end start at the places `0` and `l`.  This file says when some place lies on a
best way from both at the time `t` (`meetsAt_of_good`).  There is no probability in it.

`tilted a b s ω n x` is the least price from `x` through `n` units of time, if an end at `y` costs
`s * y`.  This is a concave function of the tilt `s`, and its slope is the best end.

*The argument.*  Suppose that the flat end after the time `t` is nearly the same from all places in
a window, and that the tilted prices for `θ`, `2 * θ`, `3 * θ` and their negatives are bent enough.
Then the best places at the time `t` are between the best ends for the tilts `3 * θ` and `-3 * θ`.
The difference of the prices from `0` and from `l` is monotone in the end (`ae_exchange`), and it
moves in whole steps (`ae_whole`).  If it moves by less than one between the two outer ends, then
it doesn't move at all.  So what is best for one start is best for the other.

The plan of the proof that rows of K-exclusion are rough, of which this is a part, is that of
S. Armstrong, hexagon:2612.02098, for first passage percolation.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory

namespace KExclusionFlux.KExclusion.Price

/-! ### Tilted ends -/

section Tilted

variable {a b s : ℝ} {n : ℕ}

theorem toll_tilt (a b s : ℝ) (x y : ℤ) :
    toll a b x y + s * ((y : ℝ) - x) = toll (a + s) (b - s) x y := by
  unfold toll
  rw [← max_add_add_right]
  exact congrArg₂ max (by ring) (by ring)

/-- The least price from the place `x` through `n` units of time, if an end at `y` costs
`s * y`. -/
noncomputable def tilted (a b s : ℝ) (ω : Blocks) (n : ℕ) (x : ℤ) : ℝ :=
  toEnds a b (fun y ↦ s * (y : ℝ)) ω n x

theorem measurable_tilted (a b s : ℝ) (n : ℕ) (x : ℤ) :
    Measurable fun ω : Blocks ↦ tilted a b s ω n x :=
  measurable_toEnds a b (fun y ↦ s * (y : ℝ)) n x

/-- If the tilt is smaller than the prices of the steps, then some end is the best one. -/
theorem exists_tilted (ha : 0 ≤ a) (hb : 0 ≤ b) (has : 0 < a + s) (hbs : 0 < b - s) (ω : Blocks)
    (n : ℕ) (x : ℤ) :
    ∃ v : ℤ, price a b Set.univ ω 0 n x v + s * (v : ℝ) = tilted a b s ω n x ∧
      ∀ z : ℤ, tilted a b s ω n x ≤ price a b Set.univ ω 0 n x z + s * (z : ℝ) := by
  have h0 : ∀ y : ℤ, toll (a + s) (b - s) x y ≤
      price a b Set.univ ω 0 n x y + s * (y : ℝ) - s * (x : ℝ) := by
    intro y
    have h1 := toll_le_price ha hb mem_all ω 0 n x y
    have h2 := toll_tilt a b s x y
    rw [mul_sub] at h2
    linarith
  obtain ⟨v, hv⟩ := exists_least has hbs x h0
  have h1 : ∀ z : ℤ, price a b Set.univ ω 0 n x v + s * (v : ℝ) ≤
      price a b Set.univ ω 0 n x z + s * (z : ℝ) := by
    intro z
    have h2 : price a b Set.univ ω 0 n x v + s * (v : ℝ) - s * (x : ℝ) ≤
        price a b Set.univ ω 0 n x z + s * (z : ℝ) - s * (x : ℝ) := hv z
    linarith
  have h2 : BddBelow (Set.range fun z : ℤ ↦ price a b Set.univ ω 0 n x z + s * (z : ℝ)) := by
    refine ⟨price a b Set.univ ω 0 n x v + s * (v : ℝ), ?_⟩
    rintro _ ⟨z, rfl⟩
    exact h1 z
  have h3 : tilted a b s ω n x = price a b Set.univ ω 0 n x v + s * (v : ℝ) :=
    le_antisymm (ciInf_le h2 v) (le_ciInf h1)
  exact ⟨v, h3.symm, fun z ↦ h3.trans_le (h1 z)⟩

/-- A best end for a small tilt is not farther away than the price of waiting allows. -/
theorem abs_end_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : |s| ≤ min a b / 2) {ω : Blocks} {x v : ℤ}
    (h : price a b Set.univ ω 0 n x v + s * (v : ℝ) ≤
      price a b Set.univ ω 0 n x x + s * (x : ℝ)) :
    min a b / 2 * |(v : ℝ) - x| ≤ price a b Set.univ ω 0 n x x := by
  have h1 := (min_mul_le_toll a b x v).trans (toll_le_price ha hb mem_all ω 0 n x v)
  have h2 := neg_abs_le (s * ((v : ℝ) - x))
  have h3 := mul_le_mul_of_nonneg_right hs (abs_nonneg ((v : ℝ) - x))
  rw [abs_mul] at h2
  rw [mul_sub] at h2
  linarith

end Tilted

/-! ### Two starts -/

variable {K p θ : ℝ} {ω : Blocks} {l : ℤ} {t : ℕ}

theorem toll_le_mul (hp : 0 ≤ p) (hpK : p ≤ K) (hl : 0 ≤ l) :
    toll (K - p) p 0 l ≤ K * l ∧ toll (K - p) p l 0 ≤ K * l := by
  have hl' : (0 : ℝ) ≤ l := Int.cast_nonneg hl
  have h1 := mul_nonneg hp hl'
  have h2 := mul_nonneg (sub_nonneg.2 hpK) hl'
  have h3 : (K - p) * (l : ℝ) = K * l - p * l := sub_mul _ _ _
  unfold toll
  rw [Int.cast_zero, zero_sub, sub_zero, mul_neg, mul_neg]
  exact ⟨max_le (by linarith) (by linarith), max_le (by linarith) (by linarith)⟩

/-- If the tilt of the ends grows, then the price from `0` minus the price from `l` doesn't grow:
the advantage of the start `0` over the start `l` doesn't fall. -/
theorem tilted_gap_nonneg (hp : 0 < p) (hpK : p < K) (hl : 0 ≤ l) (hθ : 0 ≤ θ)
    (hθa : θ < K - p) (hθp : θ < p) (hE : Exchange (K - p) p ω) :
    0 ≤ tilted (K - p) p (-θ) ω t 0 - tilted (K - p) p (-θ) ω t l -
      (tilted (K - p) p θ ω t 0 - tilted (K - p) p θ ω t l) := by
  have ha : 0 < K - p := sub_pos.2 hpK
  obtain ⟨y, hy, -⟩ := exists_tilted (s := -θ) ha.le hp.le (by linarith) (by linarith) ω t 0
  obtain ⟨-, -, hA⟩ := exists_tilted (s := -θ) ha.le hp.le (by linarith) (by linarith) ω t l
  obtain ⟨-, -, hB⟩ := exists_tilted (s := θ) ha.le hp.le (by linarith) (by linarith) ω t 0
  obtain ⟨y', hy', -⟩ := exists_tilted (s := θ) ha.le hp.le (by linarith) (by linarith) ω t l
  rcases le_total y' y with h | h
  · have h1 := hE 0 t 0 l y' y hl h
    have h2 := hA y
    have h3 := hB y'
    linarith
  · have h1 : (y : ℝ) ≤ y' := Int.cast_le.2 h
    have h2 := mul_le_mul_of_nonneg_left h1 hθ
    have h3 := hA y'
    have h4 := hB y
    linarith

/-- **A common best place.**  At the time `t` some place lies on a best way from `0` and on a best
way from `l`, if

* prices can be exchanged, and are whole numbers in the tilted frame;
* waiting is not too dear, and best ways don't leave the window of the size `W`;
* the flat end is the same from all places in the window, up to `lam`;
* the tilted prices are bent enough;
* between the outer tilts the advantage of the start `0` over `l` changes by less than one. -/
theorem meetsAt_of_good {N : ℕ} {lam W : ℝ} (hp : 0 < p) (hpK : p < K) (hl : 0 ≤ l) (hθ : 0 < θ)
    (hθ3 : 3 * θ ≤ min (K - p) p / 2) (htN : t ≤ N) (hE : Exchange (K - p) p ω)
    (hw : ∀ x y : ℤ, ∃ k : ℤ,
      price (K - p) p Set.univ ω 0 t x y = k + (K - p) * ((y : ℝ) - x))
    (hW₀ : price (K - p) p Set.univ ω 0 t 0 0 ≤ min (K - p) p / 2 * W)
    (hWl : price (K - p) p Set.univ ω 0 t l l + min (K - p) p / 2 * l ≤ min (K - p) p / 2 * W)
    (hs₀ : ∀ y : ℤ, price (K - p) p Set.univ ω 0 t 0 y + flat K p ω t (N - t) y =
      flat K p ω 0 N 0 → |(y : ℝ)| ≤ W)
    (hsl : ∀ y : ℤ, price (K - p) p Set.univ ω 0 t l y + flat K p ω t (N - t) y =
      flat K p ω 0 N l → |(y : ℝ)| ≤ W)
    (hF : ∀ y : ℤ, |(y : ℝ)| ≤ W →
      |flat K p ω t (N - t) 0 - flat K p ω t (N - t) y| ≤ lam)
    (hb₀ : 2 * (K * l) + 2 * lam ≤ 2 * tilted (K - p) p (-(2 * θ)) ω t 0 -
      tilted (K - p) p (-θ) ω t 0 - tilted (K - p) p (-(3 * θ)) ω t 0)
    (hbl : 2 * (K * l) + 2 * lam ≤ 2 * tilted (K - p) p (2 * θ) ω t l -
      tilted (K - p) p θ ω t l - tilted (K - p) p (3 * θ) ω t l)
    (hd : tilted (K - p) p (-(3 * θ)) ω t 0 - tilted (K - p) p (-(3 * θ)) ω t l -
      (tilted (K - p) p (3 * θ) ω t 0 - tilted (K - p) p (3 * θ) ω t l) < 1) :
    MeetsAt K p ω l N t := by
  have ha : 0 < K - p := sub_pos.2 hpK
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = min (K - p) p := ⟨_, rfl⟩
  have hμa : μ ≤ K - p := hμ.trans_le (min_le_left _ _)
  have hμp : μ ≤ p := hμ.trans_le (min_le_right _ _)
  have hμ0 : 0 < μ := by
    rw [hμ]
    exact lt_min ha hp
  rw [← hμ] at hθ3 hW₀ hWl
  -- the best ends for the tilts
  obtain ⟨v₁, hv₁, hv₁'⟩ :=
    exists_tilted (s := -θ) ha.le hp.le (by linarith) (by linarith) ω t 0
  obtain ⟨-, -, hm₀⟩ :=
    exists_tilted (s := -(2 * θ)) ha.le hp.le (by linarith) (by linarith) ω t 0
  obtain ⟨v₃, hv₃, -⟩ :=
    exists_tilted (s := -(3 * θ)) ha.le hp.le (by linarith) (by linarith) ω t 0
  obtain ⟨-, -, hA⟩ :=
    exists_tilted (s := -(3 * θ)) ha.le hp.le (by linarith) (by linarith) ω t l
  obtain ⟨u₁, hu₁, hu₁'⟩ :=
    exists_tilted (s := θ) ha.le hp.le (by linarith) (by linarith) ω t l
  obtain ⟨-, -, hml⟩ :=
    exists_tilted (s := 2 * θ) ha.le hp.le (by linarith) (by linarith) ω t l
  obtain ⟨u₃, hu₃, -⟩ :=
    exists_tilted (s := 3 * θ) ha.le hp.le (by linarith) (by linarith) ω t l
  obtain ⟨-, -, hB⟩ :=
    exists_tilted (s := 3 * θ) ha.le hp.le (by linarith) (by linarith) ω t 0
  -- the best places at the time `t`
  have hbest : ∀ x : ℤ, (∃ y, price (K - p) p Set.univ ω 0 t x y + flat K p ω t (N - t) y =
      flat K p ω 0 N x) ∧ ∀ z, flat K p ω 0 N x ≤
        price (K - p) p Set.univ ω 0 t x z + flat K p ω t (N - t) z := by
    intro x
    obtain ⟨y, hy⟩ := exists_best hp hpK ω 0 t (N - t) x
    rw [Nat.zero_add, Nat.add_sub_cancel' htN] at hy
    refine ⟨⟨y, hy⟩, fun z ↦ ?_⟩
    have h1 := flat_le_add hp hpK ω 0 t (N - t) x z
    rwa [Nat.zero_add, Nat.add_sub_cancel' htN] at h1
  obtain ⟨⟨y₀, hy₀⟩, hL₀⟩ := hbest 0
  obtain ⟨⟨y₁, hy₁⟩, hLl⟩ := hbest l
  -- everything is in the window
  have hv₁W : |(v₁ : ℝ)| ≤ W := by
    have h1 := abs_end_le (s := -θ) ha.le hp.le (by
      rw [abs_neg, abs_of_pos hθ, ← hμ]
      linarith) (hv₁.trans_le (hv₁' 0))
    rw [← hμ, Int.cast_zero, sub_zero] at h1
    exact le_of_mul_le_mul_left (h1.trans hW₀) (half_pos hμ0)
  have hu₁W : |(u₁ : ℝ)| ≤ W := by
    have h1 := abs_end_le (s := θ) ha.le hp.le (by
      rw [abs_of_pos hθ, ← hμ]
      linarith) (hu₁.trans_le (hu₁' l))
    rw [← hμ] at h1
    have h2 : |(u₁ : ℝ)| ≤ |(u₁ : ℝ) - l| + l := by
      have h3 := abs_add_le ((u₁ : ℝ) - l) l
      rwa [sub_add_cancel, abs_of_nonneg (Int.cast_nonneg hl : (0 : ℝ) ≤ l)] at h3
    have h3 := mul_le_mul_of_nonneg_left h2 (half_pos hμ0).le
    rw [mul_add] at h3
    exact le_of_mul_le_mul_left (h3.trans (by linarith)) (half_pos hμ0)
  have f1 := abs_le.1 (hF v₁ hv₁W)
  have f2 := abs_le.1 (hF u₁ hu₁W)
  have f3 := abs_le.1 (hF y₀ (hs₀ y₀ hy₀))
  have f4 := abs_le.1 (hF y₁ (hsl y₁ hy₁))
  -- the prices from the two starts differ by at most `K * l`
  obtain ⟨t1, t2⟩ := toll_le_mul hp.le hpK.le hl
  have hD : ∀ y, price (K - p) p Set.univ ω 0 t 0 y ≤
      K * l + price (K - p) p Set.univ ω 0 t l y := fun y ↦
    (price_le_toll_add ha.le hp.le mem_all ω 0 t 0 l y).trans (add_le_add t1 le_rfl)
  have hD' : ∀ y, price (K - p) p Set.univ ω 0 t l y ≤
      K * l + price (K - p) p Set.univ ω 0 t 0 y := fun y ↦
    (price_le_toll_add ha.le hp.le mem_all ω 0 t l 0 y).trans (add_le_add t2 le_rfl)
  -- the best places are between the outer ends
  have e1 : θ * (y₁ : ℝ) ≤ θ * v₃ := by
    have g1 := hv₁' y₁
    have g2 := hm₀ v₁
    have g3 := hm₀ v₃
    have g4 := hLl v₁
    have g5 := hD y₁
    have g6 := hD' v₁
    linarith [f1.1, f1.2, f4.1, f4.2]
  have e2 : θ * (u₃ : ℝ) ≤ θ * y₀ := by
    have g1 := hu₁' y₀
    have g2 := hml u₁
    have g3 := hml u₃
    have g4 := hL₀ u₁
    have g5 := hD' y₀
    have g6 := hD u₁
    linarith [f2.1, f2.2, f3.1, f3.2]
  have e3 : y₁ ≤ v₃ := Int.cast_le.1 (le_of_mul_le_mul_left e1 hθ)
  have e4 : u₃ ≤ y₀ := Int.cast_le.1 (le_of_mul_le_mul_left e2 hθ)
  -- so the advantage of the start `0` is the same at both
  have m1 := hE 0 t 0 l y₁ v₃ hl e3
  have m2 := hE 0 t 0 l u₃ y₀ hl e4
  have m3 := hA v₃
  have m4 := hB u₃
  obtain ⟨k₁, hk₁⟩ := hw 0 y₁
  obtain ⟨k₂, hk₂⟩ := hw l y₁
  obtain ⟨k₃, hk₃⟩ := hw 0 y₀
  obtain ⟨k₄, hk₄⟩ := hw l y₀
  have h1 : price (K - p) p Set.univ ω 0 t 0 y₁ - price (K - p) p Set.univ ω 0 t l y₁ -
      (price (K - p) p Set.univ ω 0 t 0 y₀ - price (K - p) p Set.univ ω 0 t l y₀) < 1 := by
    linarith
  have h2 : price (K - p) p Set.univ ω 0 t 0 y₁ - price (K - p) p Set.univ ω 0 t l y₁ -
      (price (K - p) p Set.univ ω 0 t 0 y₀ - price (K - p) p Set.univ ω 0 t l y₀) =
        ((k₁ - k₂ - (k₃ - k₄) : ℤ) : ℝ) := by
    rw [hk₁, hk₂, hk₃, hk₄]
    push_cast
    ring
  rw [h2] at h1
  have h3 : k₁ - k₂ - (k₃ - k₄) < 1 := by exact_mod_cast h1
  have h3' : k₁ - k₂ - (k₃ - k₄) ≤ 0 := by omega
  have h4 : ((k₁ - k₂ - (k₃ - k₄) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h3'
  rw [← h2] at h4
  refine ⟨y₀, hy₀, le_antisymm ?_ (hLl y₀)⟩
  have h5 := hL₀ y₁
  linarith

end KExclusionFlux.KExclusion.Price
