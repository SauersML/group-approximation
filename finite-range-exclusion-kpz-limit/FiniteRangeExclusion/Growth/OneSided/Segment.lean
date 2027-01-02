/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Exact.Arcs

/-!
# The product of the two influences under the weights of a corner

`Exact/Arcs` compares the influence of a site backwards and forwards in time on closed paths with
the uniform measure.  Here the paths are segments `-M, ..., M` with free ends, and the path `h` has
the weight `exp (b * h M - a * h (-M))`, with `b ≤ 0 ≤ a`: slope up on the left, down on the
right.  The weight is modular for minimum and maximum and decreasing.  So two uses of the
inequality of Harris give `product_le`: the mean of the product of the two influences under the
corner is at most the mean of the first under the corner times the mean of the second under the
fair paths.  This is steps 2 and 4 of `NOASEP.md`.
-/

@[expose] public section

set_option autoImplicit false

open Finset Function
open scoped FinsetFamily

namespace FiniteRangeExclusion.Growth.OneSided

open FiniteRangeExclusion.Growth.Exact

/-! ### Harris with a modular weight -/

/-- On a finite set closed under minimum and maximum, with a weight that is modular, an increasing
and a decreasing function are negatively correlated. -/
theorem harris_weight {α : Type*} [DistribLattice α] [DecidableEq α] {P : Finset α}
    (hi : ∀ a ∈ P, ∀ b ∈ P, a ⊓ b ∈ P) (hs : ∀ a ∈ P, ∀ b ∈ P, a ⊔ b ∈ P) {w f g : α → ℝ}
    (hw : ∀ a, 0 ≤ w a) (hmod : ∀ a ∈ P, ∀ b ∈ P, w a * w b = w (a ⊓ b) * w (a ⊔ b))
    (hf : ∀ a ∈ P, ∀ b ∈ P, a ≤ b → f b ≤ f a) (hg : ∀ a ∈ P, ∀ b ∈ P, a ≤ b → g a ≤ g b) :
    (∑ a ∈ P, w a) * ∑ a ∈ P, w a * (f a * g a) ≤
      (∑ a ∈ P, w a * f a) * ∑ a ∈ P, w a * g a := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ a ∈ P, f a ≤ M := ⟨∑ a ∈ P, |f a|, fun a ha ↦ (le_abs_self _).trans
    (single_le_sum (f := fun a ↦ |f a|) (fun _ _ ↦ abs_nonneg _) ha)⟩
  obtain ⟨m, hm⟩ : ∃ m, ∀ a ∈ P, m ≤ g a := ⟨-∑ a ∈ P, |g a|, fun a ha ↦
    (neg_le_neg (single_le_sum (f := fun a ↦ |g a|) (fun _ _ ↦ abs_nonneg _) ha)).trans
      (neg_abs_le _)⟩
  obtain ⟨F, hF⟩ : ∃ F : α → ℝ, F = fun a ↦ if a ∈ P then w a * (M - f a) else 0 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : α → ℝ, G = fun a ↦ if a ∈ P then w a * (g a - m) else 0 := ⟨_, rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : α → ℝ, χ = fun a ↦ if a ∈ P then w a else 0 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : α → ℝ,
      H = fun a ↦ if a ∈ P then w a * ((M - f a) * (g a - m)) else 0 := ⟨_, rfl⟩
  have F1 : ∀ a ∈ P, F a = w a * (M - f a) := fun a ha ↦ by
    rw [hF]
    exact if_pos ha
  have G1 : ∀ a ∈ P, G a = w a * (g a - m) := fun a ha ↦ by
    rw [hG]
    exact if_pos ha
  have χ1 : ∀ a ∈ P, χ a = w a := fun a ha ↦ by
    rw [hχ]
    exact if_pos ha
  have H1 : ∀ a ∈ P, H a = w a * ((M - f a) * (g a - m)) := fun a ha ↦ by
    rw [hH]
    exact if_pos ha
  have F0 : ∀ a, a ∉ P → F a = 0 := fun a ha ↦ by
    rw [hF]
    exact if_neg ha
  have G0 : ∀ a, a ∉ P → G a = 0 := fun a ha ↦ by
    rw [hG]
    exact if_neg ha
  have Fn : ∀ a, 0 ≤ F a := fun a ↦ by
    by_cases ha : a ∈ P
    · rw [F1 a ha]
      exact mul_nonneg (hw a) (sub_nonneg.2 (hM a ha))
    · exact (F0 a ha).ge
  have Gn : ∀ a, 0 ≤ G a := fun a ↦ by
    by_cases ha : a ∈ P
    · rw [G1 a ha]
      exact mul_nonneg (hw a) (sub_nonneg.2 (hm a ha))
    · exact (G0 a ha).ge
  have χn : ∀ a, 0 ≤ χ a := fun a ↦ by
    rw [hχ]
    dsimp only
    split_ifs
    · exact hw a
    · exact le_rfl
  have Hn : ∀ a, 0 ≤ H a := fun a ↦ by
    rw [hH]
    dsimp only
    split_ifs with ha
    · exact mul_nonneg (hw a) (mul_nonneg (sub_nonneg.2 (hM a ha)) (sub_nonneg.2 (hm a ha)))
    · exact le_rfl
  have h : ∀ a b, F a * G b ≤ χ (a ⊓ b) * H (a ⊔ b) := by
    intro a b
    by_cases ha : a ∈ P
    · by_cases hb : b ∈ P
      · have hab := hs a ha b hb
        rw [F1 a ha, G1 b hb, χ1 _ (hi a ha b hb), H1 _ hab]
        have e : w a * (M - f a) * (w b * (g b - m)) =
            (w a * w b) * ((M - f a) * (g b - m)) := by ring
        have e' : w (a ⊓ b) * (w (a ⊔ b) * ((M - f (a ⊔ b)) * (g (a ⊔ b) - m))) =
            (w (a ⊓ b) * w (a ⊔ b)) * ((M - f (a ⊔ b)) * (g (a ⊔ b) - m)) := by ring
        rw [e, e', hmod a ha b hb]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw _) (hw _))
        exact mul_le_mul (sub_le_sub_left (hf a ha _ hab le_sup_left) M)
          (sub_le_sub_right (hg b hb _ hab le_sup_right) m) (sub_nonneg.2 (hm b hb))
          (sub_nonneg.2 (hM _ hab))
      · rw [G0 b hb, mul_zero]
        exact mul_nonneg (χn _) (Hn _)
    · rw [F0 a ha, zero_mul]
      exact mul_nonneg (χn _) (Hn _)
  have k := four_functions_theorem F G χ H Fn Gn χn Hn h P P
  have k1 : ∑ a ∈ P ⊼ P, χ a ≤ ∑ a ∈ P, w a :=
    (sum_le_sum_of_subset_of_nonneg (infs_subset_iff.2 hi) fun a _ _ ↦ χn a).trans
      (le_of_eq (sum_congr rfl χ1))
  have k2 : ∑ a ∈ P ⊻ P, H a ≤ ∑ a ∈ P, H a :=
    sum_le_sum_of_subset_of_nonneg (sups_subset_iff.2 hs) fun a _ _ ↦ Hn a
  have k3 := k.trans (mul_le_mul k1 k2 (sum_nonneg fun a _ ↦ Hn a)
    (sum_nonneg fun a _ ↦ hw a))
  have e1 : ∑ a ∈ P, F a = M * ∑ a ∈ P, w a - ∑ a ∈ P, w a * f a := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun a ha ↦ by
      rw [F1 a ha]
      ring
  have e2 : ∑ a ∈ P, G a = ∑ a ∈ P, w a * g a - m * ∑ a ∈ P, w a := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun a ha ↦ by
      rw [G1 a ha]
      ring
  have e3 : ∑ a ∈ P, H a =
      M * ∑ a ∈ P, w a * g a - M * m * ∑ a ∈ P, w a - ∑ a ∈ P, w a * (f a * g a) +
        m * ∑ a ∈ P, w a * f a := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun a ha ↦ by
      rw [H1 a ha]
      ring
  rw [e1, e2, e3] at k3
  linear_combination k3

/-! ### Segments -/

/-- A path on the segment `-M, ..., M` with a maximum of height `1` at `y`, so with the height `0`
at the two neighbours of `y`.  Outside the segment the function is `0`. -/
structure IsSeg (M y : ℤ) (h : ℤ → ℤ) : Prop where
  out : ∀ x, x < -M ∨ M < x → h x = 0
  step : ∀ x, -M ≤ x → x < M → h (x + 1) = h x + 1 ∨ h (x + 1) = h x - 1
  top : h y = 1
  left : h (y - 1) = 0
  right : h (y + 1) = 0

variable {M y z : ℤ} {a b : ℤ → ℤ}

theorem IsSeg.walk (ha : IsSeg M y a) (x : ℤ) (n : ℕ) (h0 : -M ≤ x) (h1 : x + n ≤ M) :
    a (x + n) ≤ a x + n ∧ a x - n ≤ a (x + n) ∧ (a (x + n) - a x - n) % 2 = 0 := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, add_zero]
    omega
  | succ n ih =>
    have k := ih (by omega)
    have h := ha.step (x + n) (by omega) (by omega)
    have e : x + ((n + 1 : ℕ) : ℤ) = x + n + 1 := by push_cast; ring
    rw [e]
    omega

/-- Heights of a segment path, compared with the height at `y`. -/
theorem IsSeg.near (ha : IsSeg M y a) (hy : -M < y) (hy' : y < M) (x : ℤ) (h0 : -M ≤ x)
    (h1 : x ≤ M) : a x ≤ 1 + 2 * M ∧ -(2 * M) ≤ a x - 1 ∧ (a x - 1 - (x - y)) % 2 = 0 := by
  have t := ha.top
  rcases le_total y x with h | h
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, x = y + n := ⟨(x - y).toNat, by omega⟩
    have k := ha.walk y n (by omega) (by omega)
    rw [← hn] at k
    omega
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, y = x + n := ⟨(y - x).toNat, by omega⟩
    have k := ha.walk x n h0 (by omega)
    rw [← hn] at k
    omega

theorem finite_segs (hy : -M < y) (hy' : y < M) : {h : ℤ → ℤ | IsSeg M y h}.Finite := by
  have key : ∀ h : ℤ → ℤ, IsSeg M y h → ∀ x, -(2 * M + 1) ≤ h x ∧ h x ≤ 2 * M + 1 := by
    intro h hh x
    by_cases hx : x < -M ∨ M < x
    · rw [hh.out x hx]
      omega
    · have k := hh.near hy hy' x (by omega) (by omega)
      omega
  refine Set.Finite.of_finite_image
    (f := fun h : ℤ → ℤ ↦ fun x : Finset.Icc (-M) M ↦ h x.1) ?_ ?_
  · refine (Set.finite_Icc (fun _ : Finset.Icc (-M) M ↦ -(2 * M + 1)) fun _ ↦ 2 * M + 1).subset ?_
    rintro _ ⟨h, hh, rfl⟩
    exact Set.mem_Icc.2 ⟨fun x ↦ (key h hh x.1).1, fun x ↦ (key h hh x.1).2⟩
  · intro h hh g hg e
    funext x
    by_cases hx : x < -M ∨ M < x
    · rw [IsSeg.out hh x hx, IsSeg.out hg x hx]
    · exact congrFun e ⟨x, Finset.mem_Icc.2 (by omega)⟩

/-- All segment paths with a maximum at `y`. -/
noncomputable def segs (M y : ℤ) (hy : -M < y) (hy' : y < M) : Finset (ℤ → ℤ) :=
  (finite_segs hy hy').toFinset

theorem mem_segs (hy : -M < y) (hy' : y < M) : a ∈ segs M y hy hy' ↔ IsSeg M y a :=
  Set.Finite.mem_toFinset _

theorem IsSeg.inf (ha : IsSeg M y a) (hb : IsSeg M y b) (hy : -M < y) (hy' : y < M) :
    IsSeg M y (a ⊓ b) where
  out x hx := by
    change min (a x) (b x) = 0
    rw [ha.out x hx, hb.out x hx, min_self]
  step x h0 h1 := by
    have k1 := ha.step x h0 h1
    have k2 := hb.step x h0 h1
    have k3 := ha.near hy hy' x h0 (by omega)
    have k4 := hb.near hy hy' x h0 (by omega)
    change min (a (x + 1)) (b (x + 1)) = min (a x) (b x) + 1 ∨
      min (a (x + 1)) (b (x + 1)) = min (a x) (b x) - 1
    omega
  top := by
    change min (a y) (b y) = 1
    rw [ha.top, hb.top, min_self]
  left := by
    change min (a (y - 1)) (b (y - 1)) = 0
    rw [ha.left, hb.left, min_self]
  right := by
    change min (a (y + 1)) (b (y + 1)) = 0
    rw [ha.right, hb.right, min_self]

theorem IsSeg.sup (ha : IsSeg M y a) (hb : IsSeg M y b) (hy : -M < y) (hy' : y < M) :
    IsSeg M y (a ⊔ b) where
  out x hx := by
    change max (a x) (b x) = 0
    rw [ha.out x hx, hb.out x hx, max_self]
  step x h0 h1 := by
    have k1 := ha.step x h0 h1
    have k2 := hb.step x h0 h1
    have k3 := ha.near hy hy' x h0 (by omega)
    have k4 := hb.near hy hy' x h0 (by omega)
    change max (a (x + 1)) (b (x + 1)) = max (a x) (b x) + 1 ∨
      max (a (x + 1)) (b (x + 1)) = max (a x) (b x) - 1
    omega
  top := by
    change max (a y) (b y) = 1
    rw [ha.top, hb.top, max_self]
  left := by
    change max (a (y - 1)) (b (y - 1)) = 0
    rw [ha.left, hb.left, max_self]
  right := by
    change max (a (y + 1)) (b (y + 1)) = 0
    rw [ha.right, hb.right, max_self]

/-! ### One raised site at a time -/

/-- `z` is a site at which the path can be raised: in the segment, not `y` and not next to `y`, and
below its neighbours in the segment. -/
structure CanRise (M y z : ℤ) (a : ℤ → ℤ) : Prop where
  low : -M ≤ z
  high : z ≤ M
  ne : z ≠ y
  ne_left : z ≠ y - 1
  ne_right : z ≠ y + 1
  left : -M < z → a (z - 1) = a z + 1
  right : z < M → a (z + 1) = a z + 1

theorem IsSeg.raise (ha : IsSeg M y a) (hz : CanRise M y z a) :
    IsSeg M y (update a z (a z + 2)) where
  out x hx := by
    have h1 := hz.low
    have h2 := hz.high
    rw [update_of_ne (by omega), ha.out x hx]
  step x h0 h1 := by
    have h := ha.step x h0 h1
    by_cases e1 : x = z
    · have k := hz.right (by omega)
      rw [e1, update_of_ne (by omega : z + 1 ≠ z), update_self, k]
      omega
    · rw [update_of_ne e1]
      by_cases e2 : x + 1 = z
      · have k := hz.left (by omega)
        rw [← e2, add_sub_cancel_right] at k
        rw [← e2, update_self]
        omega
      · rw [update_of_ne e2]
        exact h
  top := by rw [update_of_ne hz.ne.symm, ha.top]
  left := by rw [update_of_ne hz.ne_left.symm, ha.left]
  right := by rw [update_of_ne hz.ne_right.symm, ha.right]

/-- Below a higher path there is a site that can be raised. -/
theorem IsSeg.exists_canRise (ha : IsSeg M y a) (hb : IsSeg M y b) (hy : -M < y) (hy' : y < M)
    (hab : a ≤ b) (hne : a ≠ b) : ∃ z, CanRise M y z a ∧ a z + 2 ≤ b z := by
  have inside : ∀ x, a x < b x → -M ≤ x ∧ x ≤ M := fun x hx ↦ by
    by_contra h
    rw [ha.out x (by omega), hb.out x (by omega)] at hx
    omega
  have h0 : ((Finset.Icc (-M) M).filter fun z ↦ a z < b z).Nonempty := by
    obtain ⟨z, hz⟩ := Function.ne_iff.1 hne
    have k := lt_of_le_of_ne (hab z) hz
    exact ⟨z, mem_filter.2 ⟨Finset.mem_Icc.2 (inside z k), k⟩⟩
  obtain ⟨z, hz, hmin⟩ := exists_min_image _ a h0
  obtain ⟨hzm, h1⟩ := mem_filter.1 hz
  rw [Finset.mem_Icc] at hzm
  have h3 : ∀ w, -M ≤ w → w ≤ M → a w < a z → a w = b w := fun w w0 w1 hw ↦ by
    by_contra h4
    have h5 := hmin w (mem_filter.2 ⟨Finset.mem_Icc.2 ⟨w0, w1⟩, lt_of_le_of_ne (hab w) h4⟩)
    omega
  have h4 : ∀ w, a w = b w → z ≠ w := fun w hw e ↦ by
    rw [← e] at hw
    omega
  have p1 := ha.near hy hy' z hzm.1 hzm.2
  have p2 := hb.near hy hy' z hzm.1 hzm.2
  refine ⟨z, ⟨hzm.1, hzm.2, h4 y (ha.top.trans hb.top.symm),
    h4 (y - 1) (ha.left.trans hb.left.symm), h4 (y + 1) (ha.right.trans hb.right.symm),
    fun hl ↦ ?_, fun hr ↦ ?_⟩, by omega⟩
  · have r1 := ha.step (z - 1) (by omega) (by omega)
    have r2 := hb.step (z - 1) (by omega) (by omega)
    rw [sub_add_cancel] at r1 r2
    have r3 := h3 (z - 1) (by omega) (by omega)
    omega
  · have r1 := ha.step z hzm.1 hr
    have r2 := hb.step z hzm.1 hr
    have r3 := h3 (z + 1) (by omega) (by omega)
    omega

/-- A function that grows whenever one site is raised is increasing. -/
theorem mono_of_raise (hy : -M < y) (hy' : y < M) {g : (ℤ → ℤ) → ℝ}
    (hg : ∀ a z, IsSeg M y a → CanRise M y z a → g a ≤ g (update a z (a z + 2)))
    (hb : IsSeg M y b) : ∀ a, IsSeg M y a → a ≤ b → g a ≤ g b := by
  have key : ∀ (n : ℕ) (a : ℤ → ℤ), IsSeg M y a → a ≤ b →
      ∑ x ∈ Finset.Icc (-M) M, (b x - a x) ≤ n → g a ≤ g b := by
    have pos : ∀ (a : ℤ → ℤ), IsSeg M y a → a ≤ b → a ≠ b →
        ∃ z, CanRise M y z a ∧ a z + 2 ≤ b z ∧ z ∈ Finset.Icc (-M) M := by
      intro a ha hab e
      obtain ⟨z, hz, h2⟩ := ha.exists_canRise hb hy hy' hab e
      exact ⟨z, hz, h2, Finset.mem_Icc.2 ⟨hz.low, hz.high⟩⟩
    intro n
    induction n with
    | zero =>
      intro a ha hab hn
      by_cases e : a = b
      · rw [e]
      · obtain ⟨z, -, hz, m⟩ := pos a ha hab e
        have h1 : 0 < ∑ x ∈ Finset.Icc (-M) M, (b x - a x) :=
          sum_pos' (fun x _ ↦ sub_nonneg.2 (hab x)) ⟨z, m, by omega⟩
        rw [Nat.cast_zero] at hn
        omega
    | succ n ih =>
      intro a ha hab hn
      by_cases e : a = b
      · rw [e]
      · obtain ⟨z, hz, h2, m⟩ := pos a ha hab e
        have h3 : update a z (a z + 2) ≤ b := fun x ↦ by
          by_cases hx : x = z
          · rw [hx, update_self]
            exact h2
          · rw [update_of_ne hx]
            exact hab x
        have h4 : ∑ x ∈ Finset.Icc (-M) M, (b x - update a z (a z + 2) x) <
            ∑ x ∈ Finset.Icc (-M) M, (b x - a x) := by
          refine sum_lt_sum (fun x _ ↦ ?_) ⟨z, m, ?_⟩
          · by_cases hx : x = z
            · rw [hx, update_self]
              omega
            · rw [update_of_ne hx]
          · rw [update_self]
            omega
        exact (hg a z ha hz).trans (ih _ (ha.raise hz) h3 (by omega))
  intro a ha hab
  refine key (∑ x ∈ Finset.Icc (-M) M, (b x - a x)).toNat a ha hab ?_
  rw [Int.toNat_of_nonneg (sum_nonneg fun x _ ↦ sub_nonneg.2 (hab x))]

/-! ### The two influences -/

/-- The change of `u` if `y` becomes a maximum instead of a minimum. -/
def infl (y : ℤ) (u : (ℤ → ℤ) → ℝ) (a : ℤ → ℤ) : ℝ :=
  u (update a y 1) - u (update a y (-1))

/-- `u` reads the heights of the segment only. -/
def Reads (M : ℤ) (u : (ℤ → ℤ) → ℝ) : Prop :=
  ∀ h g : ℤ → ℤ, (∀ x, -M ≤ x → x ≤ M → h x = g x) → u h = u g

variable {c : ℝ} {u : (ℤ → ℤ) → ℝ}

/-- Two states of another site `z` of the segment that differ by two.  A neighbour of `z` outside
the segment may be chosen at will. -/
theorem infl_step (hu : Valley c u) (hr : Reads M u) (hy : -M < y) (hy' : y < M) (hz0 : -M ≤ z)
    (hz1 : z ≤ M) (h0 : z ≠ y) (h1 : z ≠ y - 1) (h2 : z ≠ y + 1) {h : ℤ} (e1 : a (y - 1) = 0)
    (e2 : a (y + 1) = 0) (e3 : -M < z → a (z - 1) = h) (e4 : z < M → a (z + 1) = h) :
    infl y u (update a z (h - 1)) ≤ infl y u (update a z (h + 1)) := by
  obtain ⟨d, hd⟩ : ∃ d : ℤ → ℤ, d = fun x ↦
      if x = z - 1 ∧ ¬ -M < z then h else if x = z + 1 ∧ ¬ z < M then h else a x := ⟨_, rfl⟩
  have same : ∀ x, -M ≤ x → x ≤ M → d x = a x := fun x x0 x1 ↦ by
    rw [hd]
    dsimp only
    rw [if_neg (by omega), if_neg (by omega)]
  have d1 : d (z - 1) = h := by
    by_cases k : -M < z
    · rw [same _ (by omega) (by omega), e3 k]
    · rw [hd]
      exact if_pos ⟨rfl, k⟩
  have d2 : d (z + 1) = h := by
    by_cases k : z < M
    · rw [same _ (by omega) (by omega), e4 k]
    · rw [hd]
      dsimp only
      rw [if_neg (by omega), if_pos ⟨rfl, k⟩]
  have k := hu.mixed_nonneg (h := d) (y := y) (z := z) (a := 0) (b := h) h0 h2
    (fun e ↦ h1 (by omega)) ((same _ (by omega) (by omega)).trans e1)
    ((same _ (by omega) (by omega)).trans e2) d1 d2
  have reads : ∀ v w : ℤ, u (update (update d y v) z w) = u (update (update a z w) y v) := by
    intro v w
    rw [update_comm h0.symm]
    refine hr _ _ fun x x0 x1 ↦ ?_
    by_cases q : x = y
    · rw [q, update_self, update_self]
    · rw [update_of_ne q, update_of_ne q]
      by_cases q' : x = z
      · rw [q', update_self, update_self]
      · rw [update_of_ne q', update_of_ne q', same x x0 x1]
  unfold mixed at k
  rw [reads, reads, reads, reads, zero_add, zero_sub] at k
  unfold infl
  linarith

/-- The influence forwards in time grows with the path. -/
theorem infl_mono (hu : Valley c u) (hr : Reads M u) (hy : -M < y) (hy' : y < M)
    (ha : IsSeg M y a) (hb : IsSeg M y b) (hab : a ≤ b) : infl y u a ≤ infl y u b := by
  refine mono_of_raise hy hy' (fun a z ha hz ↦ ?_) hb a ha hab
  have k := infl_step (a := a) (h := a z + 1) hu hr hy hy' hz.low hz.high hz.ne hz.ne_left
    hz.ne_right ha.left ha.right hz.left hz.right
  rwa [show a z + 1 - 1 = a z by ring, update_eq_self,
    show a z + 1 + 1 = a z + 2 by ring] at k

/-- The influence for the path upside down falls. -/
theorem infl_anti (hu : Valley c u) (hr : Reads M u) (hy : -M < y) (hy' : y < M)
    (ha : IsSeg M y a) (hb : IsSeg M y b) (hab : a ≤ b) :
    infl y u (fun x ↦ -b x) ≤ infl y u fun x ↦ -a x := by
  have key : ∀ (a : ℤ → ℤ) (z : ℤ), IsSeg M y a → CanRise M y z a →
      -infl y u (fun x ↦ -a x) ≤ -infl y u fun x ↦ -update a z (a z + 2) x := by
    intro a z ha hz
    have k := infl_step (a := fun x ↦ -a x) (h := -(a z + 1)) hu hr hy hy' hz.low hz.high hz.ne
      hz.ne_left hz.ne_right (show -a (y - 1) = 0 by rw [ha.left, neg_zero])
      (show -a (y + 1) = 0 by rw [ha.right, neg_zero])
      (fun q ↦ show -a (z - 1) = -(a z + 1) by rw [hz.left q])
      (fun q ↦ show -a (z + 1) = -(a z + 1) by rw [hz.right q])
    have e1 : update (fun x ↦ -a x) z (-(a z + 1) + 1) = fun x ↦ -a x := by
      rw [show -(a z + 1) + 1 = -a z by ring]
      exact update_eq_self z fun x ↦ -a x
    have e2 : update (fun x ↦ -a x) z (-(a z + 1) - 1) = fun x ↦ -update a z (a z + 2) x := by
      funext x
      by_cases hx : x = z
      · rw [hx, update_self, update_self]
        ring
      · rw [update_of_ne hx, update_of_ne hx]
    rw [e1, e2] at k
    exact neg_le_neg k
  exact neg_le_neg_iff.1
    (mono_of_raise hy hy' (g := fun a ↦ -infl y u fun x ↦ -a x) key hb a ha hab)

/-! ### The product -/

/-- The weight of a corner with slope up on the left and down on the right. -/
noncomputable def weight (M : ℤ) (p q : ℝ) (h : ℤ → ℤ) : ℝ :=
  Real.exp (q * h M - p * h (-M))

theorem weight_mod (p q : ℝ) (a b : ℤ → ℤ) :
    weight M p q a * weight M p q b = weight M p q (a ⊓ b) * weight M p q (a ⊔ b) := by
  have key : ∀ x, ((a ⊓ b) x : ℝ) + ((a ⊔ b) x : ℝ) = (a x : ℝ) + b x := fun x ↦ by
    exact_mod_cast min_add_max (a x) (b x)
  unfold weight
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  linear_combination -q * key M + p * key (-M)

theorem weight_anti {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 0) {a b : ℤ → ℤ} (hab : a ≤ b) :
    weight M p q b ≤ weight M p q a := by
  have h1 : (a M : ℝ) ≤ b M := by exact_mod_cast hab M
  have h2 : (a (-M) : ℝ) ≤ b (-M) := by exact_mod_cast hab (-M)
  refine Real.exp_le_exp.2 (sub_le_sub (mul_le_mul_of_nonpos_left h1 hq)
    (mul_le_mul_of_nonneg_left h2 hp))

/-- **The product of the two influences.**  Under the corner the sum of the product is at most the
sum of the backward influence under the corner times the mean of the forward influence over the
fair paths. -/
theorem product_le {c' p q : ℝ} {v : (ℤ → ℤ) → ℝ} (hu : Valley c u) (hr : Reads M u)
    (hv : Valley c' v) (hr' : Reads M v) (hy : -M < y) (hy' : y < M) (hp : 0 ≤ p) (hq : q ≤ 0)
    (pos : ∀ a ∈ segs M y hy hy', 0 ≤ infl y u fun x ↦ -a x) :
    (#(segs M y hy hy') : ℝ) *
        ∑ a ∈ segs M y hy hy', weight M p q a * (infl y u (fun x ↦ -a x) * infl y v a) ≤
      (∑ a ∈ segs M y hy hy', weight M p q a * infl y u fun x ↦ -a x) *
        ∑ a ∈ segs M y hy hy', infl y v a := by
  classical
  obtain ⟨P, hP⟩ : ∃ P, P = segs M y hy hy' := ⟨_, rfl⟩
  rw [← hP] at pos ⊢
  have mem : ∀ a, a ∈ P ↔ IsSeg M y a := fun a ↦ by
    rw [hP]
    exact mem_segs hy hy'
  have hi : ∀ a ∈ P, ∀ b ∈ P, a ⊓ b ∈ P := fun a ha b hb ↦
    (mem _).2 (((mem a).1 ha).inf ((mem b).1 hb) hy hy')
  have hs : ∀ a ∈ P, ∀ b ∈ P, a ⊔ b ∈ P := fun a ha b hb ↦
    (mem _).2 (((mem a).1 ha).sup ((mem b).1 hb) hy hy')
  have mono : ∀ a ∈ P, ∀ b ∈ P, a ≤ b → infl y v a ≤ infl y v b := fun a ha b hb hab ↦
    infl_mono hv hr' hy hy' ((mem a).1 ha) ((mem b).1 hb) hab
  have wpos : ∀ a : ℤ → ℤ, 0 ≤ weight M p q a := fun a ↦ (Real.exp_pos _).le
  have first := harris_weight hi hs (w := weight M p q) (f := fun a ↦ infl y u fun x ↦ -a x)
    (g := infl y v) wpos (fun a _ b _ ↦ weight_mod p q a b)
    (fun a ha b hb hab ↦ infl_anti hu hr hy hy' ((mem a).1 ha) ((mem b).1 hb) hab) mono
  have second := harris_weight hi hs (w := fun _ ↦ (1 : ℝ)) (f := weight M p q) (g := infl y v)
    (fun _ ↦ zero_le_one) (fun _ _ _ _ ↦ rfl)
    (fun a _ b _ hab ↦ weight_anti hp hq hab) mono
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at second
  rcases P.eq_empty_or_nonempty with e | ne
  · simp [e]
  have W : 0 < ∑ a ∈ P, weight M p q a := sum_pos (fun a _ ↦ Real.exp_pos _) ne
  have A : 0 ≤ ∑ a ∈ P, weight M p q a * infl y u fun x ↦ -a x :=
    sum_nonneg fun a ha ↦ mul_nonneg (wpos a) (pos a ha)
  refine le_of_mul_le_mul_left ?_ W
  have k1 := mul_le_mul_of_nonneg_left first (Nat.cast_nonneg (α := ℝ) #P)
  have k2 := mul_le_mul_of_nonneg_left second A
  linear_combination k1 + k2

end FiniteRangeExclusion.Growth.OneSided
