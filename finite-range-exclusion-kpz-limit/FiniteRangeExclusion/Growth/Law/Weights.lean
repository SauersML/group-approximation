/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Law.ApartStatement
public import FiniteRangeExclusion.Growth.Law.Expand
public import FiniteRangeExclusion.Growth.Law.Ramp

/-!
# Weights in the start: proof

The start has a weight `f`, a Lipschitz function with compact support.  It is at most a multiple of
the square of a function `χ` that is cut off on the side where the weight of the starts grows
(`exists_weight`).  With `χ` as the first function of the list, `SeveralTimes` bounds the integral
of `(χ * difference of the means) ^ 2` by the distance of two exclusion processes, which is small on
the scale `ρ` (`ApartVanishes`), and the integral of `χ` is at most a multiple of `ρ`.  So the
integral of `|f| * |difference|` is small on the scale `ρ`.

This is the case in which all functions are cut off.  The general case follows from the expansion in
`Expand`.
-/

@[expose] public section


set_option autoImplicit false

open Metric Set
open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Growth.Law

/-! ### Functions of the start with a small integral -/

/-- The integral of `|g|` over all starts is less than any multiple of `ρ`, for large `ρ` and then
for large boxes. -/
def Tiny (g : ℝ → ℕ → Front → ℝ) : Prop :=
  ∀ ε > 0, ∃ ρ₀ : ℝ, ∀ ρ ≥ ρ₀, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ (u : Front → ℝ) (A : ℝ),
    HasSum u A ∧ A ≤ ε * ρ ∧ ∀ h, |g ρ N h| ≤ u h

lemma Tiny.small {g : ℝ → ℕ → Front → ℝ} (hg : Tiny g) : Small fun ρ N ↦ ∑' h, g ρ N h := by
  intro ε hε
  obtain ⟨ρ₀, h1⟩ := hg ε hε
  refine ⟨ρ₀, fun ρ hρ ↦ ?_⟩
  obtain ⟨N₀, h2⟩ := h1 ρ hρ
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨u, A, hu, hA, h3⟩ := h2 N hN
  have h4 : ∀ h, ‖g ρ N h‖ ≤ u h := h3
  have h5 : ‖∑' h, g ρ N h‖ ≤ A := tsum_of_norm_bounded hu h4
  exact h5.trans hA

lemma Tiny.add {g g' : ℝ → ℕ → Front → ℝ} (hg : Tiny g) (hg' : Tiny g') :
    Tiny fun ρ N h ↦ g ρ N h + g' ρ N h := by
  intro ε hε
  obtain ⟨ρ₁, h1⟩ := hg (ε / 2) (half_pos hε)
  obtain ⟨ρ₂, h2⟩ := hg' (ε / 2) (half_pos hε)
  refine ⟨max ρ₁ ρ₂, fun ρ hρ ↦ ?_⟩
  obtain ⟨N₁, h3⟩ := h1 ρ ((le_max_left _ _).trans hρ)
  obtain ⟨N₂, h4⟩ := h2 ρ ((le_max_right _ _).trans hρ)
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  obtain ⟨u, A, hu, hA, h5⟩ := h3 N ((le_max_left _ _).trans hN)
  obtain ⟨u', A', hu', hA', h6⟩ := h4 N ((le_max_right _ _).trans hN)
  exact ⟨fun h ↦ u h + u' h, A + A', hu.add hu', by linarith, fun h ↦
    (abs_add_le _ _).trans (add_le_add (h5 h) (h6 h))⟩

lemma Tiny.const_mul {g : ℝ → ℕ → Front → ℝ} (hg : Tiny g) (r : ℝ) :
    Tiny fun ρ N h ↦ r * g ρ N h := by
  intro ε hε
  have hr : 0 < |r| + 1 := by positivity
  obtain ⟨ρ₀, h1⟩ := hg (ε / (|r| + 1)) (div_pos hε hr)
  refine ⟨max ρ₀ 0, fun ρ hρ ↦ ?_⟩
  have hρ0 : 0 ≤ ρ := (le_max_right _ _).trans hρ
  obtain ⟨N₀, h2⟩ := h1 ρ ((le_max_left _ _).trans hρ)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨u, A, hu, hA, h3⟩ := h2 N hN
  refine ⟨fun h ↦ |r| * u h, |r| * A, hu.mul_left _, ?_, fun h ↦ ?_⟩
  · have h4 : 0 ≤ ε / (|r| + 1) * ρ := by positivity
    have h5 : ε / (|r| + 1) * (|r| + 1) = ε := div_mul_cancel₀ _ hr.ne'
    calc |r| * A ≤ |r| * (ε / (|r| + 1) * ρ) := mul_le_mul_of_nonneg_left hA (abs_nonneg r)
      _ ≤ (|r| + 1) * (ε / (|r| + 1) * ρ) := mul_le_mul_of_nonneg_right (by linarith) h4
      _ = ε / (|r| + 1) * (|r| + 1) * ρ := by ring
      _ = ε * ρ := by rw [h5]
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h3 h) (abs_nonneg r)

lemma Tiny.sum {Q : Type} {J : List Q} {g : Q → ℝ → ℕ → Front → ℝ} (h : ∀ q ∈ J, Tiny (g q)) :
    Tiny fun ρ N x ↦ (J.map fun q ↦ g q ρ N x).sum := by
  induction J with
  | nil =>
    intro ε hε
    exact ⟨0, fun ρ hρ ↦ ⟨0, fun N _ ↦ ⟨fun _ ↦ 0, 0, hasSum_zero, mul_nonneg hε.le hρ,
      fun x ↦ le_of_eq abs_zero⟩⟩⟩
  | cons q J ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
    exact h1.add (ih h2)

/-! ### A function that is cut off instead of the weight -/

section Weight

variable {S : Type} [Fintype S]

lemma exists_weight [Nonempty S] (a b : ℝ) {f : (S → ℝ) → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f)
    (hf : HasCompactSupport f) : ∃ (χ : (S → ℝ) → ℝ) (B : ℝ), IsTest χ ∧ 0 < B ∧
      ∀ z, |f z| ≤ B * cutAt a b χ z ^ 2 := by
  obtain ⟨R₀, hR₀⟩ := (HasCompactSupport.isCompact hf).isBounded.subset_closedBall 0
  obtain ⟨C, hC⟩ := hf.exists_bound_of_continuous hL.continuous
  obtain ⟨R, hR⟩ : ∃ R, R = max R₀ 0 + 1 := ⟨_, rfl⟩
  have r0 : R₀ ≤ R - 1 := by
    rw [hR]
    linarith [le_max_left R₀ 0]
  have r1 : 1 ≤ R := by
    rw [hR]
    linarith [le_max_right R₀ 0]
  have hRp : 0 < R := by linarith
  have h2R : 2 * R ≠ 0 := by positivity
  have hn : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hD : 0 < 2 * R * Fintype.card S := by positivity
  have hd : 0 ≤ (2 * R)⁻¹ := by positivity
  have e1 : (2 * R)⁻¹ * (2 * R * Fintype.card S) = Fintype.card S := inv_mul_cancel_left₀ h2R _
  refine ⟨ramp R fun _ ↦ 0, (|C| + 1) * (2 * R) ^ 2,
    isTest_ramp hRp (LipschitzWith.const' 0) fun _ _ ↦ rfl, by positivity, fun z ↦ ?_⟩
  by_cases hz : f z = 0
  · rw [hz, abs_zero]
    positivity
  have h1 : ∀ s, |z s| ≤ R - 1 := fun s ↦ by
    have h2 : dist (z s) ((0 : S → ℝ) s) ≤ R₀ :=
      (dist_le_pi_dist z 0 s).trans (mem_closedBall.1 (hR₀ (subset_tsupport f hz)))
    rw [Pi.zero_apply, Real.dist_eq, sub_zero] at h2
    linarith
  have h3 : ∀ s, clip R (z s) = z s := fun s ↦ clip_of_abs_le (by linarith [h1 s])
  have lo : (Fintype.card S : ℝ) ≤ ∑ s, (clip R (z s) + R) :=
    calc (Fintype.card S : ℝ) = ∑ _s : S, (1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      _ ≤ ∑ s, (clip R (z s) + R) := Finset.sum_le_sum fun s _ ↦ by
          rw [h3 s]
          linarith [(abs_le.1 (h1 s)).1]
  have hi : ∑ s, (clip R (z s) + R) ≤ Fintype.card S * (2 * R - 1) :=
    calc ∑ s, (clip R (z s) + R) ≤ ∑ _s : S, (2 * R - 1) := Finset.sum_le_sum fun s _ ↦ by
          rw [h3 s]
          linarith [(abs_le.1 (h1 s)).2]
      _ = Fintype.card S * (2 * R - 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have g1 : (2 * R)⁻¹ ≤ ramp R (fun _ ↦ 0) z := by
    rw [ramp, add_zero, le_div_iff₀ hD, e1]
    exact lo
  have g2 : ramp R (fun _ ↦ 0) z ≤ 1 - (2 * R)⁻¹ := by
    rw [ramp, add_zero, div_le_iff₀ hD, sub_mul, e1]
    linarith
  have g3 : (2 * R)⁻¹ ≤ cutAt a b (ramp R fun _ ↦ 0) z := by
    rw [cutAt]
    split_ifs
    · exact g1
    · linarith
  have g4 : (2 * R) ^ 2 * (2 * R)⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ h2R, one_pow]
  have g5 := pow_le_pow_left₀ hd g3 2
  have g6 : 0 ≤ (|C| + 1) * (2 * R) ^ 2 := by positivity
  have h4 : |f z| ≤ C := hC z
  calc |f z| ≤ |C| + 1 := by linarith [le_abs_self C]
    _ = (|C| + 1) * (2 * R) ^ 2 * (2 * R)⁻¹ ^ 2 := by rw [mul_assoc, g4, mul_one]
    _ ≤ (|C| + 1) * (2 * R) ^ 2 * cutAt a b (ramp R fun _ ↦ 0) z ^ 2 :=
        mul_le_mul_of_nonneg_left g5 g6

/-- The inequality between the arithmetic and the geometric mean, start by start. -/
lemma weigh {w f B X D κ i : ℝ} (hw : 0 ≤ w) (hB : 0 ≤ B) (hX : 0 ≤ X ∧ X ≤ 1) (hκ : 0 ≤ κ)
    (hi : 0 ≤ i) (hκi : κ * i = 1) (hf : |f| ≤ B * X ^ 2) :
    |w * (f * D)| ≤ B * (κ * (w * X) + i * (w * (X * D) ^ 2)) := by
  have h1 : |D| ≤ κ + i * D ^ 2 := by
    have h2 : 0 ≤ i * (|D| - κ) ^ 2 := by positivity
    have h3 : i * (|D| - κ) ^ 2 = i * D ^ 2 - 2 * |D| + κ := by
      rw [← sq_abs D]
      linear_combination (κ - 2 * |D|) * hκi
    linarith [abs_nonneg D]
  have h4 := mul_le_mul_of_nonneg_left h1 (sq_nonneg X)
  have h5 := mul_le_mul_of_nonneg_left (pow_le_of_le_one hX.1 hX.2 two_ne_zero) hκ
  have h6 : X ^ 2 * |D| ≤ κ * X + i * (X ^ 2 * D ^ 2) := by
    have h7 : X ^ 2 * (κ + i * D ^ 2) = κ * X ^ 2 + i * (X ^ 2 * D ^ 2) := by ring
    linarith
  calc |w * (f * D)| = w * (|f| * |D|) := by rw [abs_mul, abs_of_nonneg hw, abs_mul]
    _ ≤ w * (B * X ^ 2 * |D|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf (abs_nonneg D)) hw
    _ = w * B * (X ^ 2 * |D|) := by ring
    _ ≤ w * B * (κ * X + i * (X ^ 2 * D ^ 2)) := mul_le_mul_of_nonneg_left h6 (mul_nonneg hw hB)
    _ = B * (κ * (w * X) + i * (w * (X * D) ^ 2)) := by ring

end Weight

/-! ### Lists on fronts -/

section Lists

variable {S : Type}

lemma sum_onFronts (site : S → ℤ) (ρ : ℝ) (l : List (((S → ℝ) → ℝ) × ℝ)) (s : ℝ) :
    ((onFronts site ρ s l).map Prod.snd).sum = (l.map Prod.snd).sum * ρ ^ 3 := by
  induction l generalizing s with
  | nil => exact (zero_mul _).symm
  | cons p l ih =>
    have h1 := ih (s + p.2)
    change p.2 * ρ ^ 3 + ((onFronts site ρ (s + p.2) l).map Prod.snd).sum =
      (p.2 + (l.map Prod.snd).sum) * ρ ^ 3
    rw [h1, add_mul]

lemma atEnd_eq (site : S → ℤ) (ρ : ℝ) (l : List (((S → ℝ) → ℝ) × ℝ)) (Ψ : (S → ℝ) → ℝ) (s : ℝ) :
    atEnd site ρ s l Ψ = onFront site ρ (s + (l.map Prod.snd).sum) Ψ := by
  induction l generalizing s with
  | nil =>
    change onFront site ρ s Ψ = onFront site ρ (s + 0) Ψ
    rw [add_zero]
  | cons p l ih =>
    have h1 := ih (s + p.2)
    change atEnd site ρ (s + p.2) l Ψ = onFront site ρ (s + (p.2 + (l.map Prod.snd).sum)) Ψ
    rw [h1, add_assoc]

lemma times_onFronts (site : S → ℤ) {ρ σ T : ℝ} (hρ : 0 ≤ ρ) (h1 : 1 ≤ σ * ρ ^ 3)
    {l : List (((S → ℝ) → ℝ) × ℝ)} (hl : ∀ p ∈ l, σ ≤ p.2 ∧ p.2 ≤ T) (s : ℝ) :
    ∀ p ∈ onFronts site ρ s l, 1 ≤ p.2 ∧ p.2 ≤ T * ρ ^ 3 := by
  induction l generalizing s with
  | nil => exact fun p hp ↦ absurd hp List.not_mem_nil
  | cons q l ih =>
    obtain ⟨h2, h3⟩ := List.forall_mem_cons.1 hl
    have h4 : 0 ≤ ρ ^ 3 := pow_nonneg hρ 3
    change ∀ p ∈ (onFront site ρ s q.1, q.2 * ρ ^ 3) :: onFronts site ρ (s + q.2) l,
      1 ≤ p.2 ∧ p.2 ≤ T * ρ ^ 3
    exact List.forall_mem_cons.2 ⟨⟨h1.trans (mul_le_mul_of_nonneg_right h2.1 h4),
      mul_le_mul_of_nonneg_right h2.2 h4⟩, ih h3 (s + q.2)⟩

lemma exists_times {l : List (((S → ℝ) → ℝ) × ℝ)} (hl : ∀ p ∈ l, 0 < p.2) :
    ∃ σ T : ℝ, 0 < σ ∧ ∀ p ∈ l, σ ≤ p.2 ∧ p.2 ≤ T := by
  induction l with
  | nil => exact ⟨1, 0, one_pos, fun p hp ↦ absurd hp List.not_mem_nil⟩
  | cons q l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 hl
    obtain ⟨σ, T, hσ, h3⟩ := ih h2
    exact ⟨min q.2 σ, max q.2 T, lt_min h1 hσ, List.forall_mem_cons.2
      ⟨⟨min_le_left _ _, le_max_left _ _⟩, fun p hp ↦
        ⟨(min_le_right _ _).trans (h3 p hp).1, (h3 p hp).2.trans (le_max_right _ _)⟩⟩⟩

variable [Fintype S] [Nonempty S]

lemma exists_cut (hT : TestRises) {a b : ℝ} (hab : a ≠ b) (site : S → ℤ) {ρ : ℝ} (hρ : 0 < ρ)
    {l : List (((S → ℝ) → ℝ) × ℝ)} (hl : ∀ p ∈ l, IsTest p.1 ∧ 0 < p.2) {Ψ : (S → ℝ) → ℝ}
    (hΨ : IsTest Ψ) (s : ℝ) : ∃ D : ℝ,
      (∀ p ∈ onFronts site ρ s (cutList a b l), Cut D (a / ρ) (b / ρ) p.1) ∧
        Cut D (a / ρ) (b / ρ) (atEnd site ρ s (cutList a b l) (cutAt a b Ψ)) := by
  induction l generalizing s with
  | nil =>
    obtain ⟨D, h1⟩ := cut_onFront hT hab hΨ site hρ s
    exact ⟨D, fun p hp ↦ absurd hp List.not_mem_nil, h1⟩
  | cons q l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 hl
    obtain ⟨D₁, h3⟩ := cut_onFront hT hab h1.1 site hρ s
    obtain ⟨D₂, h4, h5⟩ := ih h2 (s + q.2)
    refine ⟨max D₁ D₂, ?_, h5.weaken (le_max_right _ _)⟩
    change ∀ p ∈ (onFront site ρ s (cutAt a b q.1), q.2 * ρ ^ 3) ::
      onFronts site ρ (s + q.2) (cutList a b l), Cut (max D₁ D₂) (a / ρ) (b / ρ) p.1
    exact List.forall_mem_cons.2 ⟨h3.weaken (le_max_left _ _),
      fun p hp ↦ (h4 p hp).weaken (le_max_right _ _)⟩

end Lists

/-! ### Functions that are cut off -/

section Main

variable {S : Type} [Fintype S] [Nonempty S]

/-- The case in which all functions are cut off. -/
lemma cut_tiny (hS : SeveralTimes) (hT : TestRises) (hA : ApartVanishes) {m : ℕ} {a b c k : ℝ}
    (hab : a ≠ b) (hc : 0 ≤ c) (hk : 0 ≤ k) (y : S → ℝ) {f : (S → ℝ) → ℝ} {L : ℝ≥0}
    (hL : LipschitzWith L f) (hf : HasCompactSupport f) {τ : ℝ} (hτ : 0 < τ)
    {l : List (((S → ℝ) → ℝ) × ℝ)} (hl : ∀ p ∈ l, IsTest p.1 ∧ 0 < p.2) {Ψ : (S → ℝ) → ℝ}
    (hΨ : IsTest Ψ) :
    Tiny fun ρ N h ↦ boxWeight N (a / ρ) (b / ρ) h * (onFront (place y ρ) ρ 0 f h *
      (after N m (a / ρ) (b / ρ) c k y ρ 0 τ (cutList a b l) (cutAt a b Ψ) h -
        after N m (a / ρ) (b / ρ) c 0 y ρ 0 τ (cutList a b l) (cutAt a b Ψ) h)) := by
  intro ε hε
  obtain ⟨χ, B, hχ, hB, hfχ⟩ := exists_weight a b hL hf
  have hl' : ∀ p ∈ (χ, τ) :: l, IsTest p.1 ∧ 0 < p.2 := List.forall_mem_cons.2 ⟨⟨hχ, hτ⟩, hl⟩
  have hl2 := soft_cutList a b hl'
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ((cutList a b ((χ, τ) :: l)).map Prod.snd).sum := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by
    rw [hσ]
    refine List.sum_nonneg fun x hx ↦ ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact (hl2 p hp).2.le
  obtain ⟨C₁, Q₁, hC₁, -, m1⟩ := mass_cut hab y hχ le_rfl
  obtain ⟨C₂, Q₂, hC₂, -, m2⟩ := mass_cut hab y hΨ hσ0
  -- the constants
  obtain ⟨κ, hκe⟩ : ∃ κ, κ = ε / (2 * B * (C₁ + 1)) := ⟨_, rfl⟩
  have hκ : 0 < κ := by
    rw [hκe]
    positivity
  obtain ⟨δ, hδe⟩ : ∃ δ, δ = ε * κ / (6 * B) := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδe]
    positivity
  obtain ⟨n, hn⟩ : ∃ n, n = ((χ, τ) :: l).length := ⟨_, rfl⟩
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  obtain ⟨c', hcc, hs⟩ := hS m n c k (δ / (C₂ + 1)) hc hk (by positivity)
  obtain ⟨ρ₁, ha⟩ := hA m a b c c' y ((χ, τ) :: l) Ψ hab hc (hc.trans hcc) hl' hΨ (δ / 4 ^ n)
    (by positivity)
  obtain ⟨σ₀, T, hσ₀, htimes⟩ := exists_times fun p hp ↦ (hl2 p hp).2
  refine ⟨max (max ρ₁ σ₀⁻¹) (max 1 (max (4 * |a|) (4 * |b|))), fun ρ hρ ↦ ?_⟩
  have hρ1 : ρ₁ ≤ ρ := (le_max_left _ _).trans ((le_max_left _ _).trans hρ)
  have hρσ : σ₀⁻¹ ≤ ρ := (le_max_right _ _).trans ((le_max_left _ _).trans hρ)
  have hρ2 : max 1 (max (4 * |a|) (4 * |b|)) ≤ ρ := (le_max_right _ _).trans hρ
  have one : 1 ≤ ρ := (le_max_left _ _).trans hρ2
  have hρa : 4 * |a| ≤ ρ := (le_max_left _ _).trans ((le_max_right _ _).trans hρ2)
  have hρb : 4 * |b| ≤ ρ := (le_max_right _ _).trans ((le_max_right _ _).trans hρ2)
  have pos : 0 < ρ := one_pos.trans_le one
  have slope : ∀ x : ℝ, 4 * |x| ≤ ρ → |x / ρ| ≤ 1 / 4 := fun x hx ↦ by
    rw [abs_div, abs_of_pos pos, div_le_iff₀ pos]
    linarith
  have hσρ : 1 ≤ σ₀ * ρ ^ 3 := by
    have i1 : σ₀ * σ₀⁻¹ ≤ σ₀ * ρ := mul_le_mul_of_nonneg_left hρσ hσ₀.le
    rw [mul_inv_cancel₀ hσ₀.ne'] at i1
    have i2 : σ₀ * ρ ≤ σ₀ * ρ ^ 3 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ one three_ne_zero) hσ₀.le
    exact i1.trans i2
  obtain ⟨D, hD1, hD2⟩ := exists_cut hT hab (place y ρ) pos hl' hΨ 0
  obtain ⟨N₁, hN₁⟩ := ha ρ hρ1
  obtain ⟨N₂, hN₂⟩ := hs (T * ρ ^ 3) D (δ * ρ) (mul_pos hδ pos)
  refine ⟨max (max N₁ N₂) (max ⌈Q₁ * ρ ^ 2⌉₊ ⌈Q₂ * ρ ^ 2⌉₊), fun N hN ↦ ?_⟩
  have n1 : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have n2 : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have n3 : Q₁ * ρ ^ 2 ≤ N :=
    Nat.ceil_le.1 ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have n4 : Q₂ * ρ ^ 2 ≤ N :=
    Nat.ceil_le.1 ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  obtain ⟨s1, b1⟩ := m1 ρ N one n3
  obtain ⟨s2, b2⟩ := m2 ρ N one n4
  rw [zero_mul, mul_zero, Real.exp_zero, one_mul] at b1
  obtain ⟨r, hr⟩ : ∃ r, r = cornerRate (a / ρ) (b / ρ) := ⟨_, rfl⟩
  rw [← hr] at b2
  have hw : ∀ h, 0 ≤ boxWeight N (a / ρ) (b / ρ) h := Corner.boxWeight_nonneg N _ _
  -- the function at the end
  have eG : atEnd (place y ρ) ρ 0 (cutList a b ((χ, τ) :: l)) (cutAt a b Ψ) =
      onFront (place y ρ) ρ σ (cutAt a b Ψ) := by
    rw [atEnd_eq, ← hσ, zero_add]
  have hM : 0 ≤ Real.exp (-(r * (σ * ρ ^ 3))) * (C₂ * ρ) := by positivity
  have mass : ∑' h, ENNReal.ofReal (boxWeight N (a / ρ) (b / ρ) h *
      atEnd (place y ρ) ρ 0 (cutList a b ((χ, τ) :: l)) (cutAt a b Ψ) h) ≤
        ENNReal.ofReal (Real.exp (-(r * (σ * ρ ^ 3))) * (C₂ * ρ)) := by
    have i0 : ∑' h, ENNReal.ofReal (boxWeight N (a / ρ) (b / ρ) h *
        onFront (place y ρ) ρ σ (cutAt a b Ψ) h) = ENNReal.ofReal (∑' h,
          boxWeight N (a / ρ) (b / ρ) h * onFront (place y ρ) ρ σ (cutAt a b Ψ) h) :=
      (ENNReal.ofReal_tsum_of_nonneg
        (fun h ↦ mul_nonneg (hw h) ((isSoft_cutAt a b hΨ).nonneg _)) s2).symm
    rw [eG, i0]
    refine ENNReal.ofReal_le_ofReal ?_
    have i1 := mul_le_mul_of_nonneg_left b2 (Real.exp_pos (-(r * (σ * ρ ^ 3)))).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at i1
  have len : (onFronts (place y ρ) ρ 0 (cutList a b ((χ, τ) :: l))).length ≤ n := by
    rw [length_onFronts, cutList, List.length_map, hn]
  have key := hN₂ N n2 (a / ρ) (b / ρ) _ (onFronts (place y ρ) ρ 0 (cutList a b ((χ, τ) :: l)))
    (atEnd (place y ρ) ρ 0 (cutList a b ((χ, τ) :: l)) (cutAt a b Ψ)) (slope a hρa) (slope b hρb)
    hM len (fun p hp ↦ ⟨(times_onFronts (place y ρ) pos.le hσρ htimes 0 p hp).1,
      (times_onFronts (place y ρ) pos.le hσρ htimes 0 p hp).2, hD1 p hp⟩) hD2 mass
  have e1 : Real.exp (r * (σ * ρ ^ 3)) * (Real.exp (-(r * (σ * ρ ^ 3))) * (C₂ * ρ)) = C₂ * ρ := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [sum_onFronts, ← hσ, ← hr, e1] at key
  have j1 : 4 ^ n * apart N (a / ρ) (b / ρ) (grow N m (a / ρ) (b / ρ) c 0)
      (grow N m (a / ρ) (b / ρ) c' 0)
      (atEnd (place y ρ) ρ 0 (cutList a b ((χ, τ) :: l)) (cutAt a b Ψ)) 0
      (onFronts (place y ρ) ρ 0 (cutList a b ((χ, τ) :: l))) ≤ δ * ρ := by
    have i1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hN₁ N n1)) h4.le
    refine i1.trans (le_of_eq ?_)
    rw [← mul_assoc, mul_div_cancel₀ _ h4.ne']
  have j2 : δ / (C₂ + 1) * (C₂ * ρ) ≤ δ * ρ := by
    have i1 : 0 ≤ δ / (C₂ + 1) * ρ := by positivity
    have i2 : δ / (C₂ + 1) * (C₂ + 1) = δ := div_mul_cancel₀ _ (by positivity)
    have i3 : δ / (C₂ + 1) * (C₂ * ρ) = δ / (C₂ + 1) * (C₂ + 1) * ρ - δ / (C₂ + 1) * ρ := by ring
    rw [i3, i2]
    linarith
  -- the difference
  obtain ⟨X, hX⟩ : ∃ X : Front → ℝ, X = onFront (place y ρ) ρ 0 (cutAt a b χ) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ → Front → ℝ, Y = fun k ↦
    after N m (a / ρ) (b / ρ) c k y ρ 0 τ (cutList a b l) (cutAt a b Ψ) := ⟨_, rfl⟩
  have uX : Corner.InUnit X := by
    rw [hX]
    exact inUnit_onFront (isSoft_cutAt a b hχ) _ _ _
  have uY : ∀ k, 0 ≤ k → Corner.InUnit (Y k) := fun k hk ↦ by
    rw [hY]
    exact after_unit hc hk y pos.le (isSoft_cutAt a b hΨ) (soft_cutList a b hl) 0 hτ.le
  have e2 : (fun h ↦ boxWeight N (a / ρ) (b / ρ) h *
      (chain (grow N m (a / ρ) (b / ρ) c 0) (onFronts (place y ρ) ρ 0 (cutList a b ((χ, τ) :: l)))
          (atEnd (place y ρ) ρ 0 (cutList a b ((χ, τ) :: l)) (cutAt a b Ψ)) h -
        chain (grow N m (a / ρ) (b / ρ) c k) (onFronts (place y ρ) ρ 0 (cutList a b ((χ, τ) :: l)))
          (atEnd (place y ρ) ρ 0 (cutList a b ((χ, τ) :: l)) (cutAt a b Ψ)) h) ^ 2) =
      fun h ↦ boxWeight N (a / ρ) (b / ρ) h * (X h * (Y k h - Y 0 h)) ^ 2 := by
    funext h
    rw [hX, hY]
    change boxWeight N (a / ρ) (b / ρ) h * (onFront (place y ρ) ρ 0 (cutAt a b χ) h *
        after N m (a / ρ) (b / ρ) c 0 y ρ 0 τ (cutList a b l) (cutAt a b Ψ) h -
      onFront (place y ρ) ρ 0 (cutAt a b χ) h *
        after N m (a / ρ) (b / ρ) c k y ρ 0 τ (cutList a b l) (cutAt a b Ψ) h) ^ 2 = _
    ring
  rw [e2] at key
  rw [← hX] at s1 b1
  have s3 : Summable fun h ↦ boxWeight N (a / ρ) (b / ρ) h * (X h * (Y k h - Y 0 h)) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun h ↦ mul_nonneg (hw h) (sq_nonneg _)) (fun h ↦ ?_) s1
    refine mul_le_mul_of_nonneg_left ?_ (hw h)
    have i1 : (Y k h - Y 0 h) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (abs_sub_le_one (uY k hk) (uY 0 le_rfl) h)
    have i2 : X h ^ 2 ≤ X h := pow_le_of_le_one (uX h).1 (uX h).2 two_ne_zero
    rw [mul_pow]
    exact (mul_le_of_le_one_right (sq_nonneg _) i1).trans i2
  refine ⟨_, _, ((s1.hasSum.mul_left κ).add (s3.hasSum.mul_left κ⁻¹)).mul_left B, ?_, fun h ↦ ?_⟩
  · have hκi : 0 ≤ κ⁻¹ := inv_nonneg.2 hκ.le
    have k1 := mul_le_mul_of_nonneg_left b1 hκ.le
    have k2 := mul_le_mul_of_nonneg_left (key.trans (add_le_add (add_le_add j1 j2) le_rfl)) hκi
    have k3 := mul_le_mul_of_nonneg_left (add_le_add k1 k2) hB.le
    refine k3.trans ?_
    have k4 : B * (κ * (C₁ + 1)) = ε / 2 := by
      rw [hκe]
      field_simp
    have k5 : B * (κ⁻¹ * δ) = ε / 6 := by
      rw [hδe]
      field_simp
    have k6 : 0 ≤ B * κ * ρ := by positivity
    have k7 : B * (κ * (C₁ * ρ) + κ⁻¹ * (δ * ρ + δ * ρ + δ * ρ)) =
        B * (κ * (C₁ + 1)) * ρ - B * κ * ρ + 3 * (B * (κ⁻¹ * δ)) * ρ := by ring
    rw [k7, k4, k5]
    linarith
  · have hκi : 0 ≤ κ⁻¹ := inv_nonneg.2 hκ.le
    have k1 : |onFront (place y ρ) ρ 0 f h| ≤ B * X h ^ 2 := by
      rw [hX]
      exact hfχ _
    have k2 := weigh (D := Y k h - Y 0 h) (hw h) hB.le (uX h) hκ.le hκi (mul_inv_cancel₀ hκ.ne') k1
    rw [hY] at k2 ⊢
    exact k2

lemma sum_differences {Q : Type} (J : List Q) (r u v : Q → ℝ) (c₀ w F : ℝ) :
    w * (F * (c₀ + (J.map fun q ↦ r q * u q).sum - (c₀ + (J.map fun q ↦ r q * v q).sum))) =
      (J.map fun q ↦ r q * (w * (F * (u q - v q)))).sum := by
  induction J with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    ring
  | cons q J ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons,
      ← ih]
    ring

/-- See `WeightsAgree`. -/
theorem weightsAgree_of_severalTimes (hS : SeveralTimes) (hT : TestRises)
    (hA : ApartVanishes) : WeightsAgree := by
  rintro m a b c k τ S _ _ y f l Ψ hab hc hk ⟨L, hL⟩ hf hτ hl hΨ ε hε
  obtain ⟨c₀, J, hJ, e⟩ := expand_after a b hΨ hl
  have h0 : ∀ q ∈ J, Tiny fun ρ N h ↦ q.coeff * (boxWeight N (a / ρ) (b / ρ) h *
      (onFront (place y ρ) ρ 0 f h *
        (after N m (a / ρ) (b / ρ) c k y ρ 0 (τ + q.wait) (cutList a b q.list)
            (cutAt a b q.last) h -
          after N m (a / ρ) (b / ρ) c 0 y ρ 0 (τ + q.wait) (cutList a b q.list)
            (cutAt a b q.last) h))) := fun q hq ↦
    (cut_tiny hS hT hA hab hc hk y hL hf (add_pos_of_pos_of_nonneg hτ (hJ q hq).wait)
      (hJ q hq).list (hJ q hq).last).const_mul q.coeff
  have h1 := (Tiny.sum h0).small
  obtain ⟨ρ₀, h2⟩ := h1 ε hε
  refine ⟨max ρ₀ 0, fun ρ hρ ↦ ?_⟩
  have hρ0 : 0 ≤ ρ := (le_max_right _ _).trans hρ
  obtain ⟨N₀, h3⟩ := h2 ρ ((le_max_left _ _).trans hρ)
  refine ⟨N₀, fun N hN ↦ (congrArg (fun x : ℝ ↦ |x|) (tsum_congr fun h ↦ ?_)).trans_le (h3 N hN)⟩
  have e0 : ∀ k, (grow N m (a / ρ) (b / ρ) c k).semi (τ * ρ ^ 3)
      (chain (grow N m (a / ρ) (b / ρ) c k) (onFronts (place y ρ) ρ τ l)
        (atEnd (place y ρ) ρ τ l Ψ)) h = after N m (a / ρ) (b / ρ) c k y ρ 0 τ l Ψ h := fun k ↦ by
    rw [after, zero_add]
  rw [e0 k, e0 0, e N m (a / ρ) (b / ρ) c k y ρ τ hc hk hρ0 h,
    e N m (a / ρ) (b / ρ) c 0 y ρ τ hc le_rfl hρ0 h]
  exact sum_differences J Term.coeff _ _ c₀ _ _

end Main

end FiniteRangeExclusion.Growth.Law
