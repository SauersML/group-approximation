/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Places
public import KExclusionFlux.KExclusion.Price.Starts

/-!
# A way that comes fast and then turns back is dear

A best way comes to the place `z` during `Q` units of time.  Then it goes on, and after about `Q`
more units it is at the place `w`.  Let `z` be a good place (`GoodPlace`), so that prices near `z`
are nearly the usual ones.

`exists_slow`: if `w` isn't to the right of `z`, then the first part of the way costs more than its
steps to the right, by any given constant, if `Q` is large.  If `w` isn't to the left of `z`, it
costs more than its steps to the left.  So of two best ways that come to `z` from the left and from
the right and then go on together, one has to wait somewhere before `z`.

*Proof.*  Suppose that the way pays hardly more than its steps to the right.  Then it is fast, and
it turns at `z`.  A straight way between the same two places would save a constant times `Q`.  This
is a fact on concave functions (`Shape.turn`).  The usual price for each unit of time in the
direction `v` is the supremum of `φ s - s * v + a * v` over `s`, where `φ s` is the speed at the
density `K - s`.  Halve `s`: since `φ` is strictly concave, `φ s` is less than `2 * φ (s / 2)`.
-/

@[expose] public section

set_option autoImplicit false

open Set

namespace KExclusionFlux.KExclusion.Price

/-! ### Concave functions -/

section Concave

variable {φ g : ℝ → ℝ} {K α β : ℝ}

/-- The shape of the flux doesn't change if the interval is reflected. -/
theorem Shape.reflect (h : Shape φ K) : Shape (fun s ↦ φ (K - s)) K := by
  have hm : ∀ s ∈ Icc (0 : ℝ) K, K - s ∈ Icc (0 : ℝ) K := fun s hs ↦
    ⟨sub_nonneg.2 hs.2, sub_le_self K hs.1⟩
  refine ⟨⟨convex_Icc 0 K, fun x hx y hy hxy c d hc hd hcd ↦ ?_⟩, fun s hs ↦ h.nonneg _ (hm s hs),
    fun s hs ↦ ?_, fun s hs ↦ h.le_left _ (hm s hs)⟩
  · have h1 := h.concave.2 (hm x hx) (hm y hy) (fun h2 ↦ hxy (sub_right_inj.1 h2)) hc hd hcd
    have h2 : c • (K - x) + d • (K - y) = K - (c • x + d • y) := by
      simp only [smul_eq_mul]
      linear_combination K * hcd
    rw [h2] at h1
    exact h1
  · have h1 := h.le_right _ (hm s hs)
    rwa [sub_sub_cancel] at h1

/-- What strict concavity gives between `s / 2` and `s` is larger for larger `s`. -/
theorem half_gain_mono (h : Shape φ K) {s₀ s : ℝ} (h0 : 0 < s₀) (hs : s₀ ≤ s) (hsK : s ≤ K) :
    φ (1 / 2 * s₀) - 1 / 2 * φ s₀ ≤ φ (1 / 2 * s) - 1 / 2 * φ s := by
  have hm : 1 / 2 * s₀ ∈ Icc (0 : ℝ) K := ⟨by linarith, by linarith⟩
  have hm' : s ∈ Icc (0 : ℝ) K := ⟨by linarith, hsK⟩
  have h1 := three_points h.concave.concaveOn hm hm' (p := 1 / 2 * s) (by linarith) (by linarith)
  have h2 := three_points h.concave.concaveOn hm hm' (p := s₀) (by linarith) hs
  have h3 : 0 < s - 1 / 2 * s₀ := by linarith
  have h4 : (s - 1 / 2 * s₀) * (φ (1 / 2 * s₀) + 1 / 2 * φ s) ≤
      (s - 1 / 2 * s₀) * (φ (1 / 2 * s) + 1 / 2 * φ s₀) := by linarith
  linarith [le_of_mul_le_mul_left h4 h3]

theorem half_gain_pos (h : Shape φ K) {s : ℝ} (h0 : 0 < s) (hsK : s ≤ K) :
    0 < φ (1 / 2 * s) - 1 / 2 * φ s := by
  have hm : (0 : ℝ) ∈ Icc (0 : ℝ) K := ⟨le_rfl, h0.le.trans hsK⟩
  have h1 := h.concave.2 hm ⟨h0.le, hsK⟩ h0.ne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add] at h1
  linarith [h.nonneg 0 hm]

/-- **A turn is dear.**  If `φ s ≤ s * x` holds nearly for all `s`, and `y ≤ 0`, then the supremum
of `2 * φ s - s * (x + y)` is smaller than that of `φ s - s * y`, by a constant. -/
theorem Shape.turn (h : Shape φ K) (hK : 0 < K) : ∃ κ : ℝ, 0 < κ ∧ ∀ x y : ℝ, y ≤ 0 →
    (∀ s ∈ Icc (0 : ℝ) K, φ s ≤ s * x + κ) → ∀ s ∈ Icc (0 : ℝ) K, ∃ s' ∈ Icc (0 : ℝ) K,
      2 * φ s - s * (x + y) + κ ≤ φ s' - s' * y := by
  have hKm : K ∈ Icc (0 : ℝ) K := ⟨hK.le, le_rfl⟩
  have hHm : 1 / 2 * K ∈ Icc (0 : ℝ) K := ⟨by linarith, by linarith⟩
  -- the value in the middle
  obtain ⟨H, hH⟩ : ∃ H, H = φ (1 / 2 * K) := ⟨_, rfl⟩
  have hH0 : 0 < H := by
    have h1 := half_gain_pos h hK le_rfl
    have h2 := h.nonneg K hKm
    rw [hH]
    linarith
  have hHK : H ≤ 1 / 2 * K := hH.le.trans (h.le_left _ hHm)
  -- what is gained by strict concavity
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = φ (1 / 2 * (1 / 2 * H)) - 1 / 2 * φ (1 / 2 * H) := ⟨_, rfl⟩
  have hμ0 : 0 < μ :=
    (half_gain_pos h (s := 1 / 2 * H) (by linarith) (by linarith)).trans_eq hμ.symm
  refine ⟨min (1 / 2 * μ) (1 / 4 * H), lt_min (by linarith) (by linarith), ?_⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min (1 / 2 * μ) (1 / 4 * H) := ⟨_, rfl⟩
  have hκ1 : κ ≤ 1 / 2 * μ := hκ.le.trans (min_le_left _ _)
  have hκ2 : κ ≤ 1 / 4 * H := hκ.le.trans (min_le_right _ _)
  rw [← hκ]
  intro x y hy hx s hs
  rcases lt_or_ge s (1 / 2 * H) with h1 | h1
  · refine ⟨1 / 2 * K, hHm, ?_⟩
    have h2 := hx s hs
    have h3 := h.le_left s hs
    have h4 : 0 ≤ (1 / 2 * K - s) * -y := mul_nonneg (by linarith) (by linarith)
    rw [← hH]
    linarith
  · refine ⟨s, hs, ?_⟩
    have h2 := hx (1 / 2 * s) ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩
    have h3 := half_gain_mono h (by linarith) h1 hs.2
    rw [← hμ] at h3
    linarith

/-- The price `g v` for each unit of time in the direction `v`, if each step costs `α`. -/
structure Dual (φ : ℝ → ℝ) (K α : ℝ) (g : ℝ → ℝ) : Prop where
  le : ∀ v, ∀ s ∈ Icc (0 : ℝ) K, φ s - s * v + α * v ≤ g v
  of_le : ∀ v c, (∀ s ∈ Icc (0 : ℝ) K, φ s - s * v + α * v ≤ c) → g v ≤ c

theorem Dual.le_mul (hg : Dual φ K α g) {n : ℝ} (hn : 0 < n) (D : ℝ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) K) : n * φ s - s * D + α * D ≤ n * g (D / n) := by
  have h1 := mul_le_mul_of_nonneg_left (hg.le (D / n) s hs) hn.le
  have h2 : n * (φ s - s * (D / n) + α * (D / n)) = n * φ s - s * D + α * D := by
    have h3 : n * (D / n) = D := mul_div_cancel₀ D hn.ne'
    linear_combination (α - s) * h3
  rwa [h2] at h1

theorem Dual.mul_le (hg : Dual φ K α g) {n : ℝ} (hn : 0 < n) (D : ℝ) {c : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) K, n * φ s - s * D + α * D ≤ c) : n * g (D / n) ≤ c := by
  have h1 : g (D / n) ≤ c / n := hg.of_le _ _ fun s hs ↦ by
    rw [le_div_iff₀ hn]
    refine le_trans (le_of_eq ?_) (h s hs)
    have h3 : D / n * n = D := div_mul_cancel₀ D hn.ne'
    linear_combination (α - s) * h3
  rwa [le_div_iff₀ hn, mul_comm] at h1

/-- **The first part of a way that turns is slow.**  The way begins `X` places before the turn and
ends `Y` places after it, where `Y ≤ 0`: so it goes back.  A step forward costs `α`, a step back
costs `β`.

* `P X` is the price of the way to the turn, `S Y` the price after it, and `R X Y` the price between
  the ends, all of them for best ways.
* `v` is what is paid before the turn. -/
theorem exists_turning (h : Shape φ K) (hK : 0 < K) (hg : Dual φ K α g) (hαβ : α + β = K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C : ℝ, ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → ∀ (P S : ℤ → ℝ) (R : ℤ → ℤ → ℝ),
      (∀ X X' Y : ℤ, X' ≤ X → R X Y ≤ α * ((X : ℝ) - X') + R X' Y) →
      (∀ X Y Y' : ℤ, Y ≤ Y' → R X Y ≤ R X Y' + β * ((Y' : ℝ) - Y)) →
      (∀ Y : ℤ, -(β * (Y : ℝ)) ≤ S Y) →
      (∀ X : ℤ, |X| ≤ Q → (Q : ℝ) * g ((X : ℝ) / Q) - δ * Q ≤ P X) →
      (∀ Y : ℤ, |Y| ≤ Q → (Q : ℝ) * g ((Y : ℝ) / Q) - δ * Q ≤ S Y) →
      (∀ X Y : ℤ, |X| ≤ Q → |Y| ≤ Q → R X Y ≤
        (2 * (Q : ℝ) + 1) * g (((X : ℝ) + Y) / (2 * (Q : ℝ) + 1)) + δ * Q) →
      ∀ (v : ℝ) (X Y : ℤ), Y ≤ 0 → α * (X : ℝ) ≤ v → -(β * (X : ℝ)) ≤ v → P X ≤ v →
        v + S Y ≤ R X Y → α * (X : ℝ) + C ≤ v := by
  obtain ⟨κ, hκ, hturn⟩ := h.turn hK
  refine ⟨1 / 8 * κ, by linarith, fun C ↦ ?_⟩
  obtain ⟨Q₁, hQ₁⟩ := exists_nat_gt (|C| / (1 / 2 * κ))
  obtain ⟨Q₂, hQ₂⟩ := exists_nat_gt (K / (1 / 4 * κ))
  obtain ⟨Q₃, hQ₃⟩ := exists_nat_gt (|C| / K)
  refine ⟨Q₁ + Q₂ + Q₃ + 1, fun Q hQ P S R hR1 hR2 hS hPu hSu hRu v X Y hY hX hX' hP hT ↦ ?_⟩
  have hQR : (Q₁ : ℝ) + Q₂ + Q₃ + 1 ≤ Q := by exact_mod_cast hQ
  have p1 : (0 : ℝ) ≤ Q₁ := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ Q₂ := Nat.cast_nonneg _
  have p3 : (0 : ℝ) ≤ Q₃ := Nat.cast_nonneg _
  have hQ0 : (0 : ℝ) < Q := by linarith
  have k1 : 0 < 1 / 2 * κ := by linarith
  have k2 : 0 < 1 / 4 * κ := by linarith
  have k3 : 0 < κ * Q := mul_pos hκ hQ0
  rw [div_lt_iff₀ k1] at hQ₁
  rw [div_lt_iff₀ k2] at hQ₂
  rw [div_lt_iff₀ hK] at hQ₃
  have c1 : |C| ≤ 1 / 2 * κ * Q := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : (Q₁ : ℝ) ≤ Q) k1.le
    linarith
  have c2 : K ≤ 1 / 4 * κ * Q := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : (Q₂ : ℝ) ≤ Q) k2.le
    linarith
  have c3 : |C| < K * Q := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : (Q₃ : ℝ) ≤ Q) hK.le
    linarith
  have c4 := le_abs_self C
  by_contra hv
  have hv' : v < α * (X : ℝ) + C := not_le.1 hv
  -- a start that is not too far away
  obtain ⟨X₁, v₁, a1, a2, a3, a4⟩ : ∃ (X₁ : ℤ) (v₁ : ℝ), |X₁| ≤ Q ∧ α * (X₁ : ℝ) ≤ v₁ ∧
      v₁ + S Y ≤ R X₁ Y ∧ ∀ s ∈ Icc (0 : ℝ) K, (Q : ℝ) * φ s ≤ s * (X₁ : ℝ) + κ * Q := by
    rcases le_or_gt X (Q : ℤ) with h1 | h1
    · have h2 : -(X : ℝ) < Q := by
        have h3 : K * -(X : ℝ) < K * Q := by
          rw [← hαβ] at c3 ⊢
          linarith
        exact lt_of_mul_lt_mul_left h3 hK.le
      have h3 : |X| ≤ (Q : ℤ) := by
        have h4 : ((-X : ℤ) : ℝ) < ((Q : ℤ) : ℝ) := by
          rw [Int.cast_neg, Int.cast_natCast]
          exact h2
        have h5 := Int.cast_lt.1 h4
        exact abs_le.2 ⟨by omega, h1⟩
      refine ⟨X, v, h3, hX, hT, fun s hs ↦ ?_⟩
      have h4 := hPu X h3
      have h5 := hg.le_mul hQ0 (X : ℝ) hs
      linarith
    · have h2 : α * (((Q : ℤ) : ℝ)) ≤ v - α * ((X : ℝ) - ((Q : ℤ) : ℝ)) := by linarith
      refine ⟨(Q : ℤ), v - α * ((X : ℝ) - ((Q : ℤ) : ℝ)), le_of_eq (abs_of_nonneg (by omega)), h2,
        ?_, fun s hs ↦ ?_⟩
      · linarith [hR1 X (Q : ℤ) Y h1.le]
      · have h3 := mul_le_mul_of_nonneg_left (h.le_left s hs) hQ0.le
        rw [Int.cast_natCast]
        linarith
  -- an end that is not too far away
  obtain ⟨Y₁, b1, b2, b3⟩ : ∃ Y₁ : ℤ, |Y₁| ≤ Q ∧ Y₁ ≤ 0 ∧
      v₁ + (Q : ℝ) * g ((Y₁ : ℝ) / Q) - 1 / 8 * κ * Q ≤ R X₁ Y₁ := by
    rcases le_or_gt (-(Q : ℤ)) Y with h1 | h1
    · have h2 : |Y| ≤ (Q : ℤ) := abs_le.2 ⟨h1, by omega⟩
      exact ⟨Y, h2, hY, by linarith [hSu Y h2]⟩
    · refine ⟨-(Q : ℤ), le_of_eq (by rw [abs_neg]; exact abs_of_nonneg (by omega)), by omega, ?_⟩
      have h2 := hR2 X₁ Y (-(Q : ℤ)) h1.le
      have h3 := hS Y
      have h4 : (Q : ℝ) * g (((-(Q : ℤ) : ℤ) : ℝ) / Q) ≤ β * Q := by
        refine hg.mul_le hQ0 _ fun s hs ↦ ?_
        have h5 := mul_le_mul_of_nonneg_left (h.le_right s hs) hQ0.le
        rw [Int.cast_neg, Int.cast_natCast]
        have h6 : β * (Q : ℝ) = (Q : ℝ) * K - α * Q := by
          rw [← hαβ]
          ring
        rw [h6]
        linarith
      rw [Int.cast_neg, Int.cast_natCast] at h2
      linarith
  -- the straight way
  have hn : (0 : ℝ) < 2 * (Q : ℝ) + 1 := by linarith
  have h1 := hRu X₁ Y₁ a1 b1
  have h2 : (2 * (Q : ℝ) + 1) * g (((X₁ : ℝ) + Y₁) / (2 * (Q : ℝ) + 1)) ≤
      α * (X₁ : ℝ) + (Q : ℝ) * g ((Y₁ : ℝ) / Q) - κ * Q + K := by
    refine hg.mul_le hn _ fun s hs ↦ ?_
    have h3 : ∀ s ∈ Icc (0 : ℝ) K, φ s ≤ s * ((X₁ : ℝ) / Q) + κ := by
      intro s hs
      have h4 : (Q : ℝ) * φ s ≤ Q * (s * ((X₁ : ℝ) / Q) + κ) := by
        have h5 : (Q : ℝ) * ((X₁ : ℝ) / Q) = X₁ := mul_div_cancel₀ _ hQ0.ne'
        have h6 : (Q : ℝ) * (s * ((X₁ : ℝ) / Q) + κ) = s * (X₁ : ℝ) + κ * Q := by
          linear_combination s * h5
        rw [h6]
        exact a4 s hs
      exact le_of_mul_le_mul_left h4 hQ0
    have hY₁ : (Y₁ : ℝ) / Q ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.2 b2) hQ0.le
    obtain ⟨s', hs', h4⟩ := hturn _ _ hY₁ h3 s hs
    have h5 := mul_le_mul_of_nonneg_left h4 hQ0.le
    have h6 := hg.le_mul hQ0 (Y₁ : ℝ) hs'
    have h7 := (h.le_left s hs).trans hs.2
    have h8 : (Q : ℝ) * ((X₁ : ℝ) / Q) = X₁ := mul_div_cancel₀ _ hQ0.ne'
    have h9 : (Q : ℝ) * ((Y₁ : ℝ) / Q) = Y₁ := mul_div_cancel₀ _ hQ0.ne'
    have h10 : (Q : ℝ) * (2 * φ s - s * ((X₁ : ℝ) / Q + (Y₁ : ℝ) / Q) + κ) =
        2 * Q * φ s - s * ((X₁ : ℝ) + Y₁) + κ * Q := by
      linear_combination -s * h8 - s * h9
    have h11 : (Q : ℝ) * (φ s' - s' * ((Y₁ : ℝ) / Q)) = Q * φ s' - s' * (Y₁ : ℝ) := by
      linear_combination -s' * h9
    rw [h10, h11] at h5
    linarith
  linarith

end Concave

/-! ### Prices -/

section Prices

variable {p : ℝ}

theorem dual_right (K : ℕ) (hp : 0 ≤ p) (hpK : p ≤ K) :
    Dual (fun s ↦ speed K (K - s)) K (K - p) fun v ↦ speed K p + gap (speed K) K p v := by
  have hS := shape_speed K
  constructor
  · intro v s hs
    have h1 := le_gap hS (u := (K : ℝ) - s) ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩ p v
    linarith
  · intro v c h
    have h1 : gap (speed K) K p v ≤ c - speed K p := by
      refine gap_le ⟨hp, hpK⟩ fun u hu ↦ ?_
      have h2 := h ((K : ℝ) - u) ⟨sub_nonneg.2 hu.2, sub_le_self _ hu.1⟩
      simp only [sub_sub_cancel] at h2
      linarith
    linarith

theorem dual_left (K : ℕ) (hp : 0 ≤ p) (hpK : p ≤ K) :
    Dual (speed K) K p fun v ↦ speed K p + gap (speed K) K p (-v) := by
  have hS := shape_speed K
  constructor
  · intro v s hs
    have h1 := le_gap hS hs p (-v)
    linarith
  · intro v c h
    have h1 : gap (speed K) K p (-v) ≤ c - speed K p := by
      refine gap_le ⟨hp, hpK⟩ fun u hu ↦ ?_
      have h2 := h u hu
      linarith
    linarith

theorem GoodPlace.mono {K δ δ' : ℝ} {ω : Blocks} {Q k : ℕ} {z : ℤ} (h : GoodPlace K p δ ω Q k z)
    (hδ : δ ≤ δ') : GoodPlace K p δ' ω Q k z := by
  intro x y hx hy
  obtain ⟨h1, h2, h3⟩ := h x y hx hy
  have h4 := mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α := ℝ) Q)
  exact ⟨h1.trans h4, h2.trans h4, h3.trans h4⟩

/-- **A best way that turns at a good place comes slowly.**  A best way comes from the place `q` at
the time `k - Q` to the place `z` in the unit of time number `k`, for the price `v`, and at the time
`k + 1 + Q` it is at the place `w`.

* If `w ≤ z`, then `v` is larger than the price of the steps to the right, by the constant `C`.
* If `z ≤ w`, then `v` is larger than the price of the steps to the left. -/
theorem exists_slow (K : ℕ) (hp : 0 < p) (hpK : p < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C : ℝ, ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → ∀ (ω : Blocks) (k : ℕ) (z q w : ℤ)
      (v : ℝ), GoodPlace K p δ ω Q k z → price (K - p) p Set.univ ω (k - Q) Q q z ≤ v →
        v + price (K - p) p Set.univ ω (k + 1) Q z w ≤
          price (K - p) p Set.univ ω (k - Q) (2 * Q + 1) q w →
        (w ≤ z → (K - p) * ((z : ℝ) - q) + C ≤ v) ∧ (z ≤ w → p * ((q : ℝ) - z) + C ≤ v) := by
  have ha : 0 ≤ (K : ℝ) - p := (sub_pos.2 hpK).le
  have hK : (0 : ℝ) < K := hp.trans hpK
  have hA : ∀ k : ℕ, ∃ i : ℤ, (i, k) ∈ (Set.univ : Set (ℤ × ℕ)) := fun _ ↦ ⟨0, Set.mem_univ _⟩
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_turning (shape_speed K).reflect hK (dual_right K hp.le hpK.le)
    (sub_add_cancel (K : ℝ) p)
  obtain ⟨δ₂, hδ₂, h2⟩ := exists_turning (shape_speed K) hK (dual_left K hp.le hpK.le)
    (add_sub_cancel p (K : ℝ))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun C ↦ ?_⟩
  obtain ⟨Q₁, h3⟩ := h1 C
  obtain ⟨Q₂, h4⟩ := h2 C
  refine ⟨max Q₁ Q₂, fun Q hQ ω k z q w v hz hv hT ↦ ?_⟩
  have hz1 := hz.mono (min_le_left δ₁ δ₂)
  have hz2 := hz.mono (min_le_right δ₁ δ₂)
  have hcast : ((2 * Q + 1 : ℕ) : ℝ) = 2 * (Q : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have htoll := (toll_le_price ha hp.le hA ω (k - Q) Q q z).trans hv
  constructor
  · intro hw
    have g := h3 Q ((le_max_left _ _).trans hQ)
      (fun X ↦ price (K - p) p Set.univ ω (k - Q) Q (z - X) z)
      (fun Y ↦ price (K - p) p Set.univ ω (k + 1) Q z (z + Y))
      (fun X Y ↦ price (K - p) p Set.univ ω (k - Q) (2 * Q + 1) (z - X) (z + Y))
      (fun X X' Y hX ↦ by
        have e1 := price_le_toll_add ha hp.le hA ω (k - Q) (2 * Q + 1) (z - X) (z - X') (z + Y)
        rw [toll_of_le ha hp.le (by omega : z - X ≤ z - X')] at e1
        push_cast at e1
        linarith)
      (fun X Y Y' hY ↦ by
        have e1 := price_le_add_toll ha hp.le hA ω (k - Q) (2 * Q + 1) (z - X) (z + Y') (z + Y)
        rw [toll_of_ge ha hp.le (by omega : z + Y ≤ z + Y')] at e1
        push_cast at e1
        linarith)
      (fun Y ↦ by
        have e1 := (le_max_right _ _).trans (toll_le_price ha hp.le hA ω (k + 1) Q z (z + Y))
        push_cast at e1
        linarith)
      (fun X hX ↦ by
        have e1 := (hz1 (z - X) z (by rwa [sub_sub_cancel_left, abs_neg])
          (by rw [sub_self, abs_zero]; omega)).1
        have e2 := (abs_le.1 e1).1
        unfold usual at e2
        have e3 : (z : ℝ) - ((z - X : ℤ) : ℝ) = X := by
          push_cast
          ring
        rw [e3] at e2
        linarith)
      (fun Y hY ↦ by
        have e1 := (hz1 z (z + Y) (by rw [sub_self, abs_zero]; omega)
          (by rwa [add_sub_cancel_left])).2.2
        have e2 := (abs_le.1 e1).1
        unfold usual at e2
        have e3 : ((z + Y : ℤ) : ℝ) - z = Y := by
          push_cast
          ring
        rw [e3] at e2
        linarith)
      (fun X Y hX hY ↦ by
        have e1 := (hz1 (z - X) (z + Y) (by rwa [sub_sub_cancel_left, abs_neg])
          (by rwa [add_sub_cancel_left])).2.1
        have e2 := (abs_le.1 e1).2
        unfold usual at e2
        have e3 : ((z + Y : ℤ) : ℝ) - ((z - X : ℤ) : ℝ) = (X : ℝ) + Y := by
          push_cast
          ring
        rw [e3, hcast] at e2
        linarith)
      v (z - q) (w - z) (by omega)
      (by
        have e1 := (le_max_left _ _).trans htoll
        push_cast
        exact e1)
      (by
        have e1 := (le_max_right _ _).trans htoll
        push_cast
        linarith)
      (by
        have e1 : price (K - p) p Set.univ ω (k - Q) Q (z - (z - q)) z ≤ v := by
          rw [sub_sub_cancel]
          exact hv
        exact e1)
      (by
        have e1 : v + price (K - p) p Set.univ ω (k + 1) Q z (z + (w - z)) ≤
            price (K - p) p Set.univ ω (k - Q) (2 * Q + 1) (z - (z - q)) (z + (w - z)) := by
          rw [sub_sub_cancel, add_sub_cancel]
          exact hT
        exact e1)
    push_cast at g
    exact g
  · intro hw
    have g := h4 Q ((le_max_right _ _).trans hQ)
      (fun X ↦ price (K - p) p Set.univ ω (k - Q) Q (z + X) z)
      (fun Y ↦ price (K - p) p Set.univ ω (k + 1) Q z (z - Y))
      (fun X Y ↦ price (K - p) p Set.univ ω (k - Q) (2 * Q + 1) (z + X) (z - Y))
      (fun X X' Y hX ↦ by
        have e1 := price_le_toll_add ha hp.le hA ω (k - Q) (2 * Q + 1) (z + X) (z + X') (z - Y)
        rw [toll_of_ge ha hp.le (by omega : z + X' ≤ z + X)] at e1
        push_cast at e1
        linarith)
      (fun X Y Y' hY ↦ by
        have e1 := price_le_add_toll ha hp.le hA ω (k - Q) (2 * Q + 1) (z + X) (z - Y') (z - Y)
        rw [toll_of_le ha hp.le (by omega : z - Y' ≤ z - Y)] at e1
        push_cast at e1
        linarith)
      (fun Y ↦ by
        have e1 := (le_max_left _ _).trans (toll_le_price ha hp.le hA ω (k + 1) Q z (z - Y))
        push_cast at e1
        linarith)
      (fun X hX ↦ by
        have e1 := (hz2 (z + X) z (by rwa [add_sub_cancel_left])
          (by rw [sub_self, abs_zero]; omega)).1
        have e2 := (abs_le.1 e1).1
        unfold usual at e2
        have e3 : (z : ℝ) - ((z + X : ℤ) : ℝ) = -X := by
          push_cast
          ring
        rw [e3, neg_div] at e2
        linarith)
      (fun Y hY ↦ by
        have e1 := (hz2 z (z - Y) (by rw [sub_self, abs_zero]; omega)
          (by rwa [sub_sub_cancel_left, abs_neg])).2.2
        have e2 := (abs_le.1 e1).1
        unfold usual at e2
        have e3 : ((z - Y : ℤ) : ℝ) - z = -Y := by
          push_cast
          ring
        rw [e3, neg_div] at e2
        linarith)
      (fun X Y hX hY ↦ by
        have e1 := (hz2 (z + X) (z - Y) (by rwa [add_sub_cancel_left])
          (by rwa [sub_sub_cancel_left, abs_neg])).2.1
        have e2 := (abs_le.1 e1).2
        unfold usual at e2
        have e3 : ((z - Y : ℤ) : ℝ) - ((z + X : ℤ) : ℝ) = -((X : ℝ) + Y) := by
          push_cast
          ring
        rw [e3, hcast, neg_div] at e2
        linarith)
      v (q - z) (z - w) (by omega)
      (by
        have e1 := (le_max_right _ _).trans htoll
        push_cast
        exact e1)
      (by
        have e1 := (le_max_left _ _).trans htoll
        push_cast
        linarith)
      (by
        have e1 : price (K - p) p Set.univ ω (k - Q) Q (z + (q - z)) z ≤ v := by
          rw [add_sub_cancel]
          exact hv
        exact e1)
      (by
        have e1 : v + price (K - p) p Set.univ ω (k + 1) Q z (z - (z - w)) ≤
            price (K - p) p Set.univ ω (k - Q) (2 * Q + 1) (z + (q - z)) (z - (z - w)) := by
          rw [add_sub_cancel, sub_sub_cancel]
          exact hT
        exact e1)
    push_cast at g
    exact g

end Prices

end KExclusionFlux.KExclusion.Price
