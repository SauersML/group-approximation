/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Rule

/-!
# The gain in a strip of silent places

A border runs through the places of `ℤ`, at the moment `k` it is at `f k`, and it moves by at most
one place at a time.  To its right lies a strip of `m` places where no clock rings.  A path pays
nothing for waiting in the strip, as long as the strip stays around it.  `N k y` is the least price
of a path to `y` in this picture.  `P k` and `Q k` are the least prices to the two sides of the
border in the old picture, without the strip.  What is known about them is collected in
`Strip a b m n N f P Q`.  In the old picture everything has to be paid for: if the border goes to
the right by `r`, the price `P` rises by at least `a * r`, and if it goes to the left by `r`, the
price `Q` rises by at least `b * r`.

* `Strip.climb`: if the border climbs by `m` at some time, the strip saves `a * m`, up to a
  constant.  The path waits at the place that the border is going to reach, lets it come, and then
  gives way to the left only as far as it has to.
* `Strip.drop`: if the border falls by `m`, the strip saves `b * m`, up to a constant.
* `Strip.calm`, `Strip.calm'`: if the border never climbs by `m`, a path can stay in the strip all
  the time and pays for steps to the left only; the same with left and right exchanged.

The second and the last statement are mirror images of the others (`Strip.mirror`).

*Credits.*  The plan, to put fresh places between two families of paths and to lead a path through
them where they are cheap, is S. Armstrong's (*Fluctuations and curvature in planar first-passage
percolation*, hexagon:2612.02098, 2026).  The strip that follows the border is different there.
-/

@[expose] public section

set_option autoImplicit false

namespace KExclusionFlux.KExclusion.Noisy

variable {a b : ℝ} {m n : ℕ} {N : ℕ → ℤ → ℝ} {f : ℕ → ℤ} {P Q : ℕ → ℝ}

/-- A border `f` with a strip of `m` silent places to its right, during `n` rings.  The prices in
the new picture are `N`, the old prices at the two sides of the border are `P` and `Q`. -/
structure Strip (a b : ℝ) (m n : ℕ) (N : ℕ → ℤ → ℝ) (f : ℕ → ℤ) (P Q : ℕ → ℝ) : Prop where
  fair : ∀ k ≤ n, Fair a b (N k)
  quiet : ∀ k < n, ∀ y, f k < y → y ≤ f k + m → N (k + 1) y = N k y
  up : ∀ k < n, f (k + 1) ≤ f k + 1
  down : ∀ k < n, f k ≤ f (k + 1) + 1
  left : ∀ k ≤ n, N k (f k) ≤ P k
  right : ∀ k ≤ n, N k (f k + 1 + m) ≤ Q k
  rise : ∀ j k, j ≤ k → k ≤ n → P j + a * ((f k : ℝ) - f j) ≤ P k
  fall : ∀ j k, j ≤ k → k ≤ n → Q j + b * ((f j : ℝ) - f k) ≤ Q k
  near : ∀ k ≤ n, Q k ≤ P k + a
  near' : ∀ k ≤ n, P k ≤ Q k + b

/-! ### The mirror image -/

theorem fair_mirror {A : ℤ → ℝ} (hA : Fair a b A) : Fair b a fun z ↦ A (-z) := by
  constructor
  · intro z
    have h1 := hA.left (-z)
    have h2 : -z + 1 = -(z - 1) := by omega
    rw [h2] at h1
    exact h1
  · intro z
    have h1 := hA.right (-z)
    have h2 : -z - 1 = -(z + 1) := by omega
    rw [h2] at h1
    exact h1

/-- Seen in a mirror the strip lies to the right of the border again, if the border is now the last
place before the strip. -/
theorem Strip.mirror (h : Strip a b m n N f P Q) :
    Strip b a m n (fun k z ↦ N k (-z)) (fun k ↦ -(f k) - m - 1) Q P := by
  have hc : ∀ k, ((-(f k) - m - 1 : ℤ) : ℝ) = -(f k : ℝ) - m - 1 := by
    intro k
    rw [Int.cast_sub, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
  constructor
  · exact fun k hk ↦ fair_mirror (h.fair k hk)
  · intro k hk y h1 h2
    have h3 : -(f k) - (m : ℤ) - 1 < y := h1
    have h4 : y ≤ -(f k) - (m : ℤ) - 1 + m := h2
    exact h.quiet k hk (-y) (by omega) (by omega)
  · intro k hk
    have h1 := h.down k hk
    have h2 : -(f (k + 1)) - (m : ℤ) - 1 ≤ -(f k) - m - 1 + 1 := by omega
    exact h2
  · intro k hk
    have h1 := h.up k hk
    have h2 : -(f k) - (m : ℤ) - 1 ≤ -(f (k + 1)) - m - 1 + 1 := by omega
    exact h2
  · intro k hk
    have h1 : -(-(f k) - (m : ℤ) - 1) = f k + 1 + m := by omega
    have h2 := h.right k hk
    rw [← h1] at h2
    exact h2
  · intro k hk
    have h1 : -(-(f k) - (m : ℤ) - 1 + 1 + m) = f k := by omega
    have h2 := h.left k hk
    have h3 : N k (-(-(f k) - (m : ℤ) - 1 + 1 + m)) ≤ P k := by
      rw [h1]
      exact h2
    exact h3
  · intro j k hjk hk
    have h1 := h.fall j k hjk hk
    have h2 : Q j + b * (((-(f k) - m - 1 : ℤ) : ℝ) - ((-(f j) - m - 1 : ℤ) : ℝ)) ≤ Q k := by
      rw [hc, hc]
      have h3 : -(f k : ℝ) - m - 1 - (-(f j : ℝ) - m - 1) = (f j : ℝ) - f k := by ring
      rw [h3]
      exact h1
    exact h2
  · intro j k hjk hk
    have h1 := h.rise j k hjk hk
    have h2 : P j + a * (((-(f j) - m - 1 : ℤ) : ℝ) - ((-(f k) - m - 1 : ℤ) : ℝ)) ≤ P k := by
      rw [hc, hc]
      have h3 : -(f j : ℝ) - m - 1 - (-(f k : ℝ) - m - 1) = (f k : ℝ) - f j := by ring
      rw [h3]
      exact h1
    exact h2
  · exact h.near'
  · exact h.near

/-! ### Two ways to use the strip -/

/-- **Wait.**  As long as the strip is around `y`, the price at `y` stays the same. -/
theorem Strip.wait (h : Strip a b m n N f P Q) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) {y : ℤ}
    (hy : ∀ i, j ≤ i → i < k → f i < y ∧ y ≤ f i + m) : N k y = N j y := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hjk ih =>
    have h1 := hy k hjk (Nat.lt_succ_self k)
    rw [h.quiet k (by omega) y h1.1 h1.2]
    exact ih (by omega) fun i h2 h3 ↦ hy i h2 (by omega)

/-- **Give way to the left.**  Start in the strip at `y`, to the right of all places that the border
is going to reach.  If from no time on the border climbs by `m`, one can stay in the strip with
steps to the left only.  In the end one goes to the border. -/
theorem Strip.give_way (h : Strip a b m n N f P Q) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) {y : ℤ}
    (hy : y ≤ f j + m) (h1 : ∀ i, j ≤ i → i ≤ k → f i < y)
    (h2 : ∀ i i', j ≤ i → i ≤ i' → i' ≤ k → f i' < f i + m) :
    N k (f k) ≤ N j y + b * ((y : ℝ) - f k) := by
  have key : ∀ i, j ≤ i → i ≤ k → ∃ x : ℤ, x ≤ f i + m ∧
      (x = y ∨ ∃ i₀, j ≤ i₀ ∧ i₀ ≤ i ∧ x = f i₀ + m) ∧ N i x ≤ N j y + b * ((y : ℝ) - x) := by
    intro i hji
    induction i, hji using Nat.le_induction with
    | base => exact fun _ ↦ ⟨y, hy, Or.inl rfl, by rw [sub_self, mul_zero, add_zero]⟩
    | succ i hji ih =>
      intro hik
      obtain ⟨x, h3, h4, h5⟩ := ih (by omega)
      have h6 : f i < x := by
        rcases h4 with rfl | ⟨i₀, h7, h8, rfl⟩
        · exact h1 i hji (by omega)
        · exact h2 i₀ i h7 h8 (by omega)
      have h9 := h.quiet i (by omega) x h6 h3
      have h10 := h.down i (by omega)
      by_cases h11 : x ≤ f (i + 1) + m
      · refine ⟨x, h11, ?_, by rw [h9]; exact h5⟩
        rcases h4 with h4 | ⟨i₀, h7, h8, h12⟩
        · exact Or.inl h4
        · exact Or.inr ⟨i₀, h7, by omega, h12⟩
      · have h12 : x = f (i + 1) + m + 1 := by omega
        refine ⟨f (i + 1) + m, le_rfl, Or.inr ⟨i + 1, by omega, le_rfl, rfl⟩, ?_⟩
        have h13 := (h.fair (i + 1) (by omega)).left (f (i + 1) + m)
        rw [← h12, h9] at h13
        have h14 : (x : ℝ) = ((f (i + 1) + m : ℤ) : ℝ) + 1 := by
          rw [h12, Int.cast_add, Int.cast_one]
        rw [h14] at h5
        have h15 : b * ((y : ℝ) - ((f (i + 1) + m : ℤ) : ℝ)) =
            b * ((y : ℝ) - (((f (i + 1) + m : ℤ) : ℝ) + 1)) + b := by ring
        rw [h15]
        linarith
  obtain ⟨x, h3, h4, h5⟩ := key k hjk le_rfl
  have h6 : f k < x := by
    rcases h4 with rfl | ⟨i₀, h7, h8, rfl⟩
    · exact h1 k hjk le_rfl
    · exact h2 i₀ k h7 h8 le_rfl
  have h7 := (h.fair k hk).le_left h6.le
  have h8 : b * ((y : ℝ) - f k) = b * ((y : ℝ) - x) + b * ((x : ℝ) - f k) := by ring
  rw [h8]
  linarith

/-! ### The gain -/

/-- If something happens, there is a last time at which it happens. -/
theorem exists_last {p : ℕ → Prop} {n : ℕ} (h : ∃ j ≤ n, p j) :
    ∃ j ≤ n, p j ∧ ∀ i, j < i → i ≤ n → ¬ p i := by
  classical
  obtain ⟨j, hj, hp⟩ := h
  exact ⟨Nat.findGreatest p n, Nat.findGreatest_le n, Nat.findGreatest_spec hj hp,
    fun i h1 h2 ↦ Nat.findGreatest_is_greatest h1 h2⟩

/-- **If the border climbs by `m`, the strip saves `a * m`, up to a constant.** -/
theorem Strip.climb (h : Strip a b m n N f P Q) (hm : 1 ≤ m)
    (hc : ∃ j k, j ≤ k ∧ k ≤ n ∧ f j + m ≤ f k) :
    N n (f n) ≤ P n - (a * m - 3 * (a + b)) := by
  classical
  -- the last time `j` after which the border still climbs by `m`
  obtain ⟨j, hjn, ⟨k₀, hjk₀, hk₀, hf₀⟩, hlast⟩ :=
    exists_last (p := fun j ↦ ∃ k, j ≤ k ∧ k ≤ n ∧ f j + m ≤ f k) (n := n)
      (by
        obtain ⟨j, k, h1, h2, h3⟩ := hc
        exact ⟨j, h1.trans h2, k, h1, h2, h3⟩)
  have hcalm : ∀ i i', j < i → i ≤ i' → i' ≤ n → f i' < f i + m := fun i i' h1 h2 h3 ↦
    not_le.1 fun h4 ↦ hlast i h1 (h2.trans h3) ⟨i', h2, h3, h4⟩
  -- the first time `k` at which it has done so
  have hex : ∃ k, j ≤ k ∧ f j + m ≤ f k := ⟨k₀, hjk₀, hf₀⟩
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.find hex := ⟨_, rfl⟩
  have hk1 : j ≤ k ∧ f j + m ≤ f k := by
    rw [hk]
    exact Nat.find_spec hex
  have hk2 : ∀ i, j ≤ i → i < k → f i < f j + m := fun i h1 h2 ↦
    not_le.1 fun h3 ↦ Nat.find_min hex (by rw [← hk]; exact h2) ⟨h1, h3⟩
  have hkn : k ≤ n := by
    rw [hk]
    exact (Nat.find_min' hex ⟨hjk₀, hf₀⟩).trans hk₀
  have hjk : j < k := by
    rcases hk1.1.lt_or_eq with h1 | h1
    · exact h1
    · have h2 := hk1.2
      rw [← h1] at h2
      omega
  have hfk : f k = f j + m := by
    have h1 := hk2 (k - 1) (by omega) (by omega)
    have h2 := h.up (k - 1) (by omega)
    have h3 : k - 1 + 1 = k := by omega
    rw [h3] at h2
    have h4 := hk1.2
    omega
  -- until then wait at the place `f j + m`
  have w1 : N k (f k) = N j (f k) := by
    refine h.wait hjk.le hkn fun i h1 h2 ↦ ?_
    have h3 := hk2 i h1 h2
    rcases h1.lt_or_eq with h4 | rfl
    · have h5 := hcalm i k h4 h2.le hkn
      omega
    · omega
  have w2 := (h.fair k hkn).succ (f k)
  -- then give way
  have hmax : ∀ i, k ≤ i → i ≤ n → f i < f k + 1 := by
    intro i h1 h2
    have h3 := hcalm (j + 1) i (by omega) (by omega) h2
    have h4 := h.up j (by omega)
    omega
  have w3 := h.give_way hkn le_rfl (y := f k + 1) (by omega) hmax
    fun i i' h1 h2 h3 ↦ hcalm i i' (by omega) h2 h3
  have c3 : ((f k + 1 : ℤ) : ℝ) = (f k : ℝ) + 1 := by rw [Int.cast_add, Int.cast_one]
  rw [c3] at w3
  -- the beginning
  have w4 := (h.fair j hjn).left (f k)
  have w5 := h.right j hjn
  have e5 : f j + 1 + m = f k + 1 := by omega
  rw [e5] at w5
  -- the old prices
  have r1 := h.rise j k hjk.le hkn
  have c1 : a * ((f k : ℝ) - f j) = a * m := by
    rw [hfk]
    push_cast
    ring
  rw [c1] at r1
  have r2 := h.fall k n hkn le_rfl
  have r3 := h.near n le_rfl
  have r4 := h.near j hjn
  have r5 := h.near' k hkn
  have c2 : b * ((f k : ℝ) + 1 - f n) = b * ((f k : ℝ) - f n) + b := by ring
  rw [c2] at w3
  rw [w1] at w2
  linarith

/-- **If the border falls by `m`, the strip saves `b * m`, up to a constant.** -/
theorem Strip.drop (h : Strip a b m n N f P Q) (hm : 1 ≤ m)
    (hc : ∃ j k, j ≤ k ∧ k ≤ n ∧ f k + m ≤ f j) :
    N n (f n + 1 + m) ≤ Q n - (b * m - 3 * (a + b)) := by
  obtain ⟨j, k, h1, h2, h3⟩ := hc
  have h3' : -(f j) - (m : ℤ) - 1 + m ≤ -(f k) - m - 1 := by omega
  have h4 := h.mirror.climb hm ⟨j, k, h1, h2, h3'⟩
  have h5 : -(-(f n) - (m : ℤ) - 1) = f n + 1 + m := by omega
  have h6 : N n (-(-(f n) - (m : ℤ) - 1)) ≤ Q n - (b * m - 3 * (b + a)) := h4
  rw [h5, add_comm b a] at h6
  exact h6

/-- **If the border never climbs by `m`, one can walk along it in the strip** and pays for steps to
the left only. -/
theorem Strip.calm (h : Strip a b m n N f P Q)
    (hc : ∀ j k, j ≤ k → k ≤ n → f k < f j + m) :
    N n (f n) ≤ P 0 + (a + b) * m + b * ((f 0 : ℝ) - f n) := by
  have h1 := h.give_way (Nat.zero_le n) le_rfl (y := f 0 + m) le_rfl
    (fun i _ h2 ↦ hc 0 i (Nat.zero_le i) h2) fun i i' _ h2 h3 ↦ hc i i' h2 h3
  have h2 := (h.fair 0 (Nat.zero_le n)).add_nat (f 0) m
  have h3 := h.left 0 (Nat.zero_le n)
  have h4 : b * (((f 0 + m : ℤ) : ℝ) - f n) = b * m + b * ((f 0 : ℝ) - f n) := by
    push_cast
    ring
  rw [h4] at h1
  linarith

/-- The mirror image: the border never falls by `m`. -/
theorem Strip.calm' (h : Strip a b m n N f P Q)
    (hc : ∀ j k, j ≤ k → k ≤ n → f j < f k + m) :
    N n (f n + 1 + m) ≤ Q 0 + (a + b) * m + a * ((f n : ℝ) - f 0) := by
  have h4 := h.mirror.calm fun j k h1 h2 ↦ (by
    have h3 := hc j k h1 h2
    have h5 : -(f k) - (m : ℤ) - 1 < -(f j) - m - 1 + m := by omega
    exact h5)
  have h5 : -(-(f n) - (m : ℤ) - 1) = f n + 1 + m := by omega
  have h6 : N n (-(-(f n) - (m : ℤ) - 1)) ≤ Q 0 + (b + a) * m +
      a * (((-(f 0) - m - 1 : ℤ) : ℝ) - ((-(f n) - m - 1 : ℤ) : ℝ)) := h4
  have h7 : ((-(f 0) - m - 1 : ℤ) : ℝ) - ((-(f n) - m - 1 : ℤ) : ℝ) = (f n : ℝ) - f 0 := by
    push_cast
    ring
  rw [h5, h7, add_comm b a] at h6
  exact h6

end KExclusionFlux.KExclusion.Noisy
