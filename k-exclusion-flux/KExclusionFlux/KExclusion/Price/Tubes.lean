/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Dip

/-!
# Ways inside a tube

A *tube* consists of the clocks at a distance of at most `2 * ρ` from a line of a given direction
(`tube`).  Its *depth* is the largest amount by which the excess of a way through the tube is below
zero; it may be negative (`depth`).

* `depth_congr`, `identDistrib_depth`: the depth depends on the clocks of the tube only, and its law
  does not depend on where the tube begins.
* `exists_excess_le`: some way that begins and ends in the tube has an excess of at most minus the
  depth.
* `neg_depth_le_sum`: a way of many short pieces that stays near the line, and none of whose pieces
  is expensive, has an excess of at least minus the depth.  A piece that leaves the tube in between
  would be expensive.

A long way that has to keep to its row is an idea from the work on first passage percolation:
OpenAI, *Strict convexity and differentiability of the planar exponential first-passage limit shape*
(24 September 2026), and S. Armstrong and A. Bou-Rabee, *Geodesics and the limit shape in planar
first-passage percolation* (28 November 2026), Part V.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open Finset (range)

namespace KExclusionFlux.KExclusion.Price

/-! ### Prices in a region, once more -/

section Region

variable {a b : ℝ} {A B : Set (ℤ × ℕ)}

/-- A region that is larger during the time in question has smaller prices. -/
theorem cost_le_cost_time {ω : Blocks} (m n : ℕ) (x : ℤ) :
    (∀ i k, (i, k) ∈ A → m ≤ k → k < m + n → (i, k) ∈ B) →
      ∀ y, cost a b B ω m n x y ≤ cost a b A ω m n x y := by
  induction n with
  | zero => exact fun _ y ↦ le_rfl
  | succ n ih =>
    intro h y
    rw [cost_succ, cost_succ]
    exact iInf_mono fun z ↦ add_le_add
      (ih (fun i k hi h₁ h₂ ↦ h i k hi h₁ (by omega)) z)
      (unitCost_le_unitCost (fun i hi ↦ h i (m + n) hi (by omega) (by omega)) _ z y)

theorem price_le_price_time {ω : Blocks} {m n : ℕ} (hA : ∀ k, ∃ i, (i, k) ∈ A)
    (h : ∀ i k, (i, k) ∈ A → m ≤ k → k < m + n → (i, k) ∈ B) (x y : ℤ) :
    price a b B ω m n x y ≤ price a b A ω m n x y :=
  ENNReal.toReal_mono (cost_ne_top hA ω m n x y) (cost_le_cost_time m n x h y)

/-- The price of a way in a region is at most the sum over its pieces. -/
theorem price_sum_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : ∀ k, ∃ i, (i, k) ∈ A) (ω : Blocks)
    (m f : ℕ) (z : ℕ → ℤ) (M : ℕ) :
    price a b A ω m (M * f) (z 0) (z M) ≤
      ∑ i ∈ range M, price a b A ω (m + i * f) f (z i) (z (i + 1)) := by
  induction M with
  | zero => rw [Nat.zero_mul, price_zero ha hb, toll_self, Finset.sum_range_zero]
  | succ M ih =>
    rw [Finset.sum_range_succ, Nat.succ_mul]
    exact (price_add_le ha hb hA ω m (M * f) f _ (z M) _).trans (add_le_add ih le_rfl)

end Region

theorem hasMoments_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {F : ι → Blocks → ℝ}
    (h : ∀ i, HasMoments (F i)) : HasMoments fun ω ↦ s.sup' hs fun i ↦ F i ω := by
  have hm : Measurable fun ω ↦ s.sup' hs fun i ↦ F i ω := by
    have h₁ := Finset.measurable_sup' hs (f := F) fun i _ ↦ (h i).1
    have e : s.sup' hs F = fun ω ↦ s.sup' hs fun i ↦ F i ω :=
      funext fun ω ↦ Finset.sup'_apply hs F ω
    rwa [e] at h₁
  refine (HasMoments.sum s (F := fun i ω ↦ |F i ω|) fun i _ ↦ (h i).abs).mono hm fun ω ↦ ?_
  obtain ⟨i, h₁, h₂⟩ := Finset.exists_mem_eq_sup' hs fun i ↦ F i ω
  rw [h₂]
  exact (Finset.single_le_sum (f := fun i ↦ |F i ω|) (fun i _ ↦ abs_nonneg _) h₁).trans
    (le_abs_self _)

/-! ### Tubes -/

/-- The clocks at a distance of at most `2 * ρ` from the line of the direction `e` through the place
`x₀` at the time `m`. -/
def tube (e : ℝ) (ρ : ℕ) (x₀ : ℤ) (m : ℕ) : Set (ℤ × ℕ) :=
  {p | |(p.1 : ℝ) - x₀ - e * ((p.2 : ℝ) - m)| ≤ 2 * ρ}

theorem exists_mem_tube (e : ℝ) {ρ : ℕ} (hρ : 1 ≤ ρ) (x₀ : ℤ) (m k : ℕ) :
    ∃ i, (i, k) ∈ tube e ρ x₀ m := by
  refine ⟨x₀ + ⌊e * ((k : ℝ) - m)⌋, ?_⟩
  have h₁ := Int.floor_le (e * ((k : ℝ) - m))
  have h₂ := Int.lt_floor_add_one (e * ((k : ℝ) - m))
  have h₃ : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  change |((x₀ + ⌊e * ((k : ℝ) - m)⌋ : ℤ) : ℝ) - x₀ - e * ((k : ℝ) - m)| ≤ 2 * ρ
  rw [Int.cast_add]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The places where a way through the tube for the time `n` may begin and end. -/
noncomputable def tubeEnds (e : ℝ) (ρ : ℕ) (x₀ : ℤ) (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (x₀ - 2 * ρ) (x₀ + 2 * ρ) ×ˢ
    Finset.Icc (x₀ + ⌊e * n⌋ - 2 * ρ) (x₀ + ⌊e * n⌋ + 2 * ρ)

theorem mem_tubeEnds {e : ℝ} {ρ : ℕ} {x₀ : ℤ} {n : ℕ} {q : ℤ × ℤ} :
    q ∈ tubeEnds e ρ x₀ n ↔ |q.1 - x₀| ≤ 2 * ρ ∧ |q.2 - (x₀ + ⌊e * n⌋)| ≤ 2 * ρ := by
  unfold tubeEnds
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, abs_le, abs_le]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩

theorem tubeEnds_nonempty (e : ℝ) (ρ : ℕ) (x₀ : ℤ) (n : ℕ) : (tubeEnds e ρ x₀ n).Nonempty :=
  ⟨(x₀, x₀ + ⌊e * n⌋), mem_tubeEnds.2 ⟨by simp, by simp⟩⟩

/-- The largest amount by which the excess of a way through the tube is below zero. -/
noncomputable def depth (a b w e : ℝ) (ρ : ℕ) (x₀ : ℤ) (m n : ℕ) (ω : Blocks) : ℝ :=
  (tubeEnds e ρ x₀ n).sup' (tubeEnds_nonempty e ρ x₀ n) fun q ↦
    w * n - price a b (tube e ρ x₀ m) ω m n q.1 q.2

variable {a b w e : ℝ} {ρ : ℕ} {x₀ : ℤ} {m n : ℕ}

theorem le_depth (ω : Blocks) {x y : ℤ} (hx : |x - x₀| ≤ 2 * ρ)
    (hy : |y - (x₀ + ⌊e * n⌋)| ≤ 2 * ρ) :
    w * n - price a b (tube e ρ x₀ m) ω m n x y ≤ depth a b w e ρ x₀ m n ω :=
  Finset.le_sup' (fun q : ℤ × ℤ ↦ w * n - price a b (tube e ρ x₀ m) ω m n q.1 q.2)
    (b := (x, y)) (mem_tubeEnds.2 ⟨hx, hy⟩)

theorem exists_eq_depth (a b w e : ℝ) (ρ : ℕ) (x₀ : ℤ) (m n : ℕ) (ω : Blocks) :
    ∃ x y : ℤ, |x - x₀| ≤ 2 * ρ ∧ |y - (x₀ + ⌊e * n⌋)| ≤ 2 * ρ ∧
      depth a b w e ρ x₀ m n ω = w * n - price a b (tube e ρ x₀ m) ω m n x y := by
  obtain ⟨q, h₁, h₂⟩ := Finset.exists_mem_eq_sup' (tubeEnds_nonempty e ρ x₀ n) fun q ↦
    w * n - price a b (tube e ρ x₀ m) ω m n q.1 q.2
  obtain ⟨h₃, h₄⟩ := mem_tubeEnds.1 h₁
  exact ⟨q.1, q.2, h₃, h₄, h₂⟩

theorem hasMoments_depth (ha : 0 ≤ a) (hb : 0 ≤ b) (w e : ℝ) (hρ : 1 ≤ ρ) (x₀ : ℤ) (m n : ℕ) :
    HasMoments (depth a b w e ρ x₀ m n) :=
  hasMoments_sup' _ _ fun q ↦ (HasMoments.const (w * n)).sub
    (hasMoments_price ha hb (exists_mem_tube e hρ x₀ m) m n q.1 q.2)

/-- **The depth depends on the clocks of the tube only.** -/
theorem depth_congr {ω ω' : Blocks}
    (h : ∀ p ∈ tube e ρ x₀ m, m ≤ p.2 → p.2 < m + n → ω p = ω' p) :
    depth a b w e ρ x₀ m n ω = depth a b w e ρ x₀ m n ω' := by
  unfold depth
  refine congrArg (fun f ↦ (tubeEnds e ρ x₀ n).sup' (tubeEnds_nonempty e ρ x₀ n) f)
    (funext fun q ↦ ?_)
  rw [price_congr_time (fun i k hi h₁ h₂ ↦ h (i, k) hi h₁ h₂) q.1 q.2]

theorem depth_shift (a b w e : ℝ) (ρ : ℕ) (x₀ u : ℤ) (m n k : ℕ) (ω : Blocks) :
    depth a b w e ρ x₀ m n (shift u k ω) = depth a b w e ρ (x₀ + u) (m + k) n ω := by
  have h : ∀ x y : ℤ, price a b (tube e ρ x₀ m) (shift u k ω) m n x y =
      price a b (tube e ρ (x₀ + u) (m + k)) ω (m + k) n (x + u) (y + u) := by
    intro x y
    have h₁ := price_shift a b (tube e ρ (x₀ + u) (m + k)) ω u k m n x y
    have h₂ : {p : ℤ × ℕ | (p.1 + u, p.2 + k) ∈ tube e ρ (x₀ + u) (m + k)} = tube e ρ x₀ m := by
      ext p
      have h₃ : ((p.1 + u : ℤ) : ℝ) - ((x₀ + u : ℤ) : ℝ) -
          e * (((p.2 + k : ℕ) : ℝ) - ((m + k : ℕ) : ℝ)) = (p.1 : ℝ) - x₀ - e * ((p.2 : ℝ) - m) := by
        push_cast
        ring
      change |((p.1 + u : ℤ) : ℝ) - ((x₀ + u : ℤ) : ℝ) -
        e * (((p.2 + k : ℕ) : ℝ) - ((m + k : ℕ) : ℝ))| ≤ 2 * ρ ↔
          |(p.1 : ℝ) - x₀ - e * ((p.2 : ℝ) - m)| ≤ 2 * ρ
      rw [h₃]
    rwa [h₂] at h₁
  refine le_antisymm ?_ ?_
  · obtain ⟨x, y, h₁, h₂, h₃⟩ := exists_eq_depth a b w e ρ x₀ m n (shift u k ω)
    rw [h₃, h]
    refine le_depth ω ?_ ?_
    · rwa [add_sub_add_right_eq_sub]
    · have h₄ : y + u - (x₀ + u + ⌊e * n⌋) = y - (x₀ + ⌊e * n⌋) := by ring
      rwa [h₄]
  · obtain ⟨x, y, h₁, h₂, h₃⟩ := exists_eq_depth a b w e ρ (x₀ + u) (m + k) n ω
    have h₄ := h (x - u) (y - u)
    rw [sub_add_cancel, sub_add_cancel] at h₄
    rw [h₃, ← h₄]
    refine le_depth (shift u k ω) ?_ ?_
    · have h₅ : x - u - x₀ = x - (x₀ + u) := by ring
      rwa [h₅]
    · have h₅ : y - u - (x₀ + ⌊e * n⌋) = y - (x₀ + u + ⌊e * n⌋) := by ring
      rwa [h₅]

/-- **All tubes of one direction, width and length are alike.** -/
theorem identDistrib_depth (ha : 0 ≤ a) (hb : 0 ≤ b) (w e : ℝ) (hρ : 1 ≤ ρ) (x₀ : ℤ) (m n : ℕ) :
    IdentDistrib (depth a b w e ρ x₀ m n) (depth a b w e ρ 0 0 n) blockLaw blockLaw := by
  have h := identDistrib_shift (hasMoments_depth ha hb w e hρ 0 0 n).1 x₀ m
  have e₁ : (fun ω ↦ depth a b w e ρ 0 0 n (shift x₀ m ω)) = depth a b w e ρ x₀ m n :=
    funext fun ω ↦ by rw [depth_shift, zero_add, Nat.zero_add]
  rwa [e₁] at h

/-- **Some way between the ends of the tube is as good as that.** -/
theorem exists_excess_le (w e : ℝ) (hρ : 1 ≤ ρ) (x₀ : ℤ) (m n : ℕ) (ω : Blocks) :
    ∃ x y : ℤ, |x - x₀| ≤ 2 * ρ ∧ |y - (x₀ + ⌊e * n⌋)| ≤ 2 * ρ ∧
      excess a b w ω m n x y ≤ -depth a b w e ρ x₀ m n ω := by
  obtain ⟨x, y, h₁, h₂, h₃⟩ := exists_eq_depth a b w e ρ x₀ m n ω
  refine ⟨x, y, h₁, h₂, ?_⟩
  have h₄ := price_le_price (a := a) (b := b) (exists_mem_tube e hρ x₀ m)
    (Set.subset_univ _) ω m n x y
  rw [h₃]
  unfold excess
  linarith

/-- The depth is at most the dip. -/
theorem Cone.depth_le_dip {lo hi : ℝ} {g : ℝ → ℝ} (h : Cone a b w lo hi g) (e : ℝ) (hρ : 1 ≤ ρ)
    (hn : 1 ≤ n) (hρn : 2 * ρ ≤ n) (x₀ : ℤ) (m : ℕ) (ω : Blocks) :
    depth a b w e ρ x₀ m n ω ≤ dip a b w m n x₀ ω := by
  obtain ⟨x, y, h₁, -, h₂⟩ := exists_excess_le (a := a) (b := b) w e hρ x₀ m n ω
  have h₃ := h.neg_dip_le_excess ω m hn (c := x₀) (u := x) (h₁.trans (by exact_mod_cast hρn)) y
  linarith

/-! ### A calm slice -/

/-- **A way near the line without expensive pieces is a way through the tube.** -/
theorem neg_depth_le_sum (ha : 0 ≤ a) (hb : 0 ≤ b) (he : |e| ≤ 1) (hρ : 2 ≤ ρ) {M f : ℕ}
    (hf : 2 * f ≤ ρ) {y : ℕ → ℤ} {ω : Blocks} (h₀ : |(y 0 : ℝ) - x₀| ≤ ρ)
    (h₁ : ∀ i, i ≤ M → |(y i : ℝ) - y 0 - e * (i * f : ℕ)| ≤ ρ / 4)
    (h₂ : ∀ i, i < M → excess a b w ω (m + i * f) f (y i) (y (i + 1)) + w * f <
      min a b * (ρ / 4)) :
    -depth a b w e ρ x₀ m (M * f) ω ≤
      ∑ i ∈ range M, excess a b w ω (m + i * f) f (y i) (y (i + 1)) := by
  have hρ₁ : 1 ≤ ρ := by omega
  have r₁ : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have r₂ : 2 * (f : ℝ) ≤ ρ := by exact_mod_cast hf
  have hA := exists_mem_tube e hρ₁ x₀ m
  have hab : 0 ≤ min a b := le_min ha hb
  -- each piece stays in the tube
  have piece : ∀ i, i < M → price a b (tube e ρ x₀ m) ω (m + i * f) f (y i) (y (i + 1)) ≤
      price a b Set.univ ω (m + i * f) f (y i) (y (i + 1)) := by
    intro i hi
    obtain ⟨A, hA'⟩ : ∃ A : Set (ℤ × ℕ), A = {p | m + i * f ≤ p.2 → p.2 < m + i * f + f →
      |(p.1 : ℝ) - y i| ≤ ρ / 4} := ⟨_, rfl⟩
    have mA : ∀ p, p ∈ A ↔ (m + i * f ≤ p.2 → p.2 < m + i * f + f →
        |(p.1 : ℝ) - y i| ≤ ρ / 4) := fun p ↦ by
      rw [hA']
      exact Iff.rfl
    have s₁ : ∀ p ∉ A, min a b * (ρ / 4) ≤ toll a b (y i) p.1 := by
      intro p hp
      rw [mA] at hp
      have s₂ : (ρ : ℝ) / 4 < |(p.1 : ℝ) - y i| := by
        by_contra s₃
        exact hp fun _ _ ↦ not_lt.1 s₃
      exact (mul_le_mul_of_nonneg_left s₂.le hab).trans (min_mul_le_toll a b (y i) p.1)
    have s₄ := min_price_le ha hb s₁ ω (m + i * f) f (y (i + 1))
    have s₅ : price a b Set.univ ω (m + i * f) f (y i) (y (i + 1)) < min a b * (ρ / 4) := by
      have s₆ := h₂ i hi
      unfold excess at s₆
      linarith
    have s₇ : price a b A ω (m + i * f) f (y i) (y (i + 1)) ≤
        price a b Set.univ ω (m + i * f) f (y i) (y (i + 1)) := by
      rcases min_le_iff.1 s₄ with s₈ | s₈
      · exact s₈
      · exact absurd s₈ (not_le.2 s₅)
    refine le_trans (price_le_price_time (fun k ↦ ⟨y i, (mA _).2 fun _ _ ↦ ?_⟩)
      (fun p k hp k₁ k₂ ↦ ?_) _ _) s₇
    · rw [sub_self, abs_zero]
      linarith
    · have t₁ : |(p : ℝ) - y i| ≤ ρ / 4 := (mA _).1 hp k₁ k₂
      have t₂ := h₁ i hi.le
      have k₃ : ((m + i * f : ℕ) : ℝ) ≤ k := by exact_mod_cast k₁
      have k₄ : (k : ℝ) ≤ ((m + i * f : ℕ) : ℝ) + f := by exact_mod_cast k₂.le
      rw [Nat.cast_add] at k₃ k₄
      have t₃ : |e * ((k : ℝ) - m - (i * f : ℕ))| ≤ f := by
        rw [abs_mul]
        have t₄ : |(k : ℝ) - m - (i * f : ℕ)| ≤ f := abs_le.2 ⟨by linarith, by linarith⟩
        exact (mul_le_mul he t₄ (abs_nonneg _) zero_le_one).trans (one_mul _).le
      change |(p : ℝ) - x₀ - e * ((k : ℝ) - m)| ≤ 2 * ρ
      have t₅ : (p : ℝ) - x₀ - e * ((k : ℝ) - m) = (p - y i) + (y i - y 0 - e * (i * f : ℕ)) +
          (y 0 - x₀) - e * ((k : ℝ) - m - (i * f : ℕ)) := by ring
      rw [t₅]
      obtain ⟨a₁, a₂⟩ := abs_le.1 t₁
      obtain ⟨b₁, b₂⟩ := abs_le.1 t₂
      obtain ⟨c₁, c₂⟩ := abs_le.1 h₀
      obtain ⟨d₁, d₂⟩ := abs_le.1 t₃
      exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the whole way
  have hx : |y 0 - x₀| ≤ 2 * ρ := by
    have h₃ : |((y 0 - x₀ : ℤ) : ℝ)| ≤ ((2 * ρ : ℕ) : ℝ) := by
      rw [Int.cast_sub, Nat.cast_mul]
      push_cast
      linarith
    exact_mod_cast h₃
  have hy : |y M - (x₀ + ⌊e * (M * f : ℕ)⌋)| ≤ 2 * ρ := by
    have h₃ : |((y M - (x₀ + ⌊e * (M * f : ℕ)⌋) : ℤ) : ℝ)| ≤ ((2 * ρ : ℕ) : ℝ) := by
      have h₄ := Int.floor_le (e * ((M * f : ℕ) : ℝ))
      have h₅ := Int.lt_floor_add_one (e * ((M * f : ℕ) : ℝ))
      obtain ⟨b₁, b₂⟩ := abs_le.1 (h₁ M le_rfl)
      obtain ⟨c₁, c₂⟩ := abs_le.1 h₀
      rw [Int.cast_sub, Int.cast_add, Nat.cast_mul 2 ρ, Nat.cast_ofNat]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    exact_mod_cast h₃
  have h₃ := le_depth (a := a) (b := b) (w := w) (m := m) ω hx hy
  have h₄ := price_sum_le ha hb hA ω m f y M
  have h₅ := Finset.sum_le_sum fun i hi ↦ piece i (Finset.mem_range.1 hi)
  have h₆ : ∑ i ∈ range M, excess a b w ω (m + i * f) f (y i) (y (i + 1)) =
      ∑ i ∈ range M, price a b Set.univ ω (m + i * f) f (y i) (y (i + 1)) - w * (M * f : ℕ) := by
    unfold excess
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
    ring
  rw [h₆]
  linarith

/-! ### Cutting off -/

/-- The number `v`, cut off at `-s` and `s`. -/
noncomputable def clip (s v : ℝ) : ℝ :=
  max (-s) (min v s)

theorem abs_clip_le {s : ℝ} (hs : 0 ≤ s) (v : ℝ) : |clip s v| ≤ s :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem measurable_clip (s : ℝ) : Measurable (clip s) :=
  measurable_const.max (measurable_id.min measurable_const)

theorem clip_mono (s : ℝ) {v v' : ℝ} (h : v ≤ v') : clip s v ≤ clip s v' :=
  max_le_max le_rfl (min_le_min h le_rfl)

theorem clip_le_of_calm {s v u d : ℝ} (h₁ : u ≤ v) (h₂ : -d ≤ v) :
    clip s u ≤ v + max (d - s) 0 := by
  have h₃ := le_max_left (d - s) 0
  have h₄ := le_max_right (d - s) 0
  exact max_le (by linarith) ((min_le_left _ _).trans (by linarith))

theorem clip_le_of_not_calm {s v d : ℝ} (hs : 0 ≤ s) (u : ℝ) (h₂ : -d ≤ v) :
    clip s u ≤ v + max (d - s) 0 + 2 * s := by
  have h₃ := le_max_left (d - s) 0
  exact (le_abs_self _).trans ((abs_clip_le hs u).trans (by linarith))

end KExclusionFlux.KExclusion.Price
