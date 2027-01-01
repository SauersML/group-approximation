/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Line.Continuation
public import FiniteRangeExclusion.Growth.Rings.Order
public import FiniteRangeExclusion.Growth.Sign.Rule
public import FiniteRangeExclusion.Growth.Window.WindowNear

/-!
# Growth with window moves up to a fixed time, on large rings and in large boxes

Let `F` be a function of the heights at finitely many sites with values in `[-1, 1]`.  The mean of `F` at
time `t` for growth with window moves is nearly the same on a large ring and in a large box, if the
two starts agree (`exists_ring_box_close`), and nearly the same in any two large boxes
(`exists_box_box_close`).  How large depends on the sites, on the rate of the window moves and on a bound
for the time, but not on the start and not on `F`.

Both follow from `exists_close`.  A rule `Follows` the one on the line up to the order `n` if the first `n`
powers of its generator are those on the line.  The powers have a bound on the line
(`Line.lineGen_pow_le`), so two such rules have nearly the same means (`Line.small_of_small_at_zero`).
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix
open scoped Nat

namespace FiniteRangeExclusion.Growth.Window

open Line (Sees IsShort)
open Sign (flow)

variable {N m : ℕ}

/-! ### The rule on the ring, with clocks -/

theorem Balanced.smul {V : Matrix (Steps m) (Steps m) ℝ} (h : Balanced V) (k : ℝ) :
    Balanced (k • V) where
  sameEnds s t h1 := h.sameEnds s t fun e ↦ h1 (by rw [Matrix.smul_apply, e, smul_zero])
  row_sum s := by
    have e : ∑ t, (k • V) s t = k * ∑ t, V s t := (Finset.mul_sum _ _ _).symm
    rw [e, h.row_sum, mul_zero]
  col_sum t := by
    have e : ∑ s, (k • V) s t = k * ∑ s, V s t := (Finset.mul_sum _ _ _).symm
    rw [e, h.col_sum, mul_zero]

theorem total_smul [NeZero N] (k : ℝ) (V : Matrix (Steps m) (Steps m) ℝ) :
    total N (k • V) = k • total N V := by
  rw [total, total, Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ act_smul k V x

/-- Growth on a ring, and at rate `k` a uniform path with the same ends in every window. -/
noncomputable def meanRings (N m : ℕ) (k : ℝ) : Rings (RingHeight N)
    ((ZMod N × (Finsupp.single (1 : ℤ) (1 : ℝ)).support) ⊕ (ZMod N × Steps m × Steps m)) :=
  (exclusionRings N (Finsupp.single 1 1)).both (windowRings N (k • (meanMat m - 1)))

theorem meanRings_nonneg {k : ℝ} (hk : 0 ≤ k) : (meanRings N m k).Nonneg := by
  rintro (e | ⟨x, s, t⟩)
  · exact single_nonneg e.2.1
  · change 0 ≤ if s = t then 0 else (k • (meanMat m - 1)) s t
    split_ifs with h
    · exact le_rfl
    · rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne h, sub_zero]
      exact mul_nonneg hk ((orderMove_mean m).nonneg s t)

theorem gen_meanRings [NeZero N] (hN : m + 1 < N) (hN' : 2 < N) (k : ℝ) :
    (meanRings N m k).gen = grow N + k • total N (meanMat m - 1) := by
  rw [meanRings, Rings.both_gen, gen_exclusion_single hN',
    gen_window hN (((orderMove_one m).balanced_sub (orderMove_mean m)).smul k), total_smul]

/-! ### Two rules that follow the one on the line -/

/-- On `F`, read through `π`, the first `n` powers of the generator of `R` are those of growth with window
moves on the line. -/
def Follows {Ω I : Type} [Fintype I] (m : ℕ) (k : ℝ) (n : ℕ) (R : Rings Ω I) (π : Ω → Front)
    (F : Front → ℝ) : Prop :=
  ∀ j ≤ n, ∀ x, (R.gen ^ j) (fun y ↦ F (π y)) x = (lineGen m 1 0 k)^[j] F (π x)

/-- **Two rules that follow the one on the line up to a high order have nearly the same means.** -/
theorem exists_close (m : ℕ) {k : ℝ} (hk : 0 ≤ k) (S : Finset ℤ) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ {Ω I Ω' I' : Type} [Fintype I] [Fintype I'] {R : Rings Ω I} {R' : Rings Ω' I'}
      {π : Ω → Front} {π' : Ω' → Front} {F : Front → ℝ}, R.Nonneg → R'.Nonneg → Sees S F →
      (∀ f, |F f| ≤ 1) → Follows m k n R π F → Follows m k n R' π' F →
      ∀ (x : Ω) (x' : Ω'), π x = π' x' → ∀ t, 0 ≤ t → t ≤ T →
        |R.semi t (fun y ↦ F (π y)) x - R'.semi t (fun y ↦ F (π' y)) x'| ≤ ε := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Line.clocksAt m * (2 * (1 + 0 + k)) * (#S + (m + 3 : ℕ)) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    positivity
  obtain ⟨n, η, hη, small⟩ := Line.small_of_small_at_zero (C := 2) (a := A) zero_le_two hA0 T hε
  refine ⟨n, fun {Ω I Ω' I'} _ _ {R R' π π' F} hR hR' hF hF1 h1 h2 x x' hx t ht htT ↦ ?_⟩
  have line : ∀ (j : ℕ) (f : Front), |(lineGen m 1 0 k)^[j] F f| ≤ A ^ j * (j ! : ℝ) := by
    intro j f
    have h3 := Line.lineGen_pow_le m zero_le_one le_rfl hk hF hF1 j f
    rw [← hA, one_mul] at h3
    exact h3
  have tame : R.Tame fun y ↦ F (π y) := Rings.tame_of_bounded fun y ↦ hF1 (π y)
  have tame' : R'.Tame fun y ↦ F (π' y) := Rings.tame_of_bounded fun y ↦ hF1 (π' y)
  have h : |R.semi t ((R.gen ^ 0) fun y ↦ F (π y)) x -
      R'.semi t ((R'.gen ^ 0) fun y ↦ F (π' y)) x'| ≤ ε := by
    refine small (fun j s ↦ R.semi s ((R.gen ^ j) fun y ↦ F (π y)) x -
      R'.semi s ((R'.gen ^ j) fun y ↦ F (π' y)) x') (fun j _ s _ ↦ ?_) (fun j hj s hs ↦ ?_)
      (fun j hj ↦ ?_) t ht htT
    · have d1 := Rings.hasDerivAt_semi (tame.gen_pow j) s x
      have d2 := Rings.hasDerivAt_semi (tame'.gen_pow j) s x'
      rw [← Module.End.mul_apply, ← pow_succ'] at d1 d2
      exact (d1.sub d2).hasDerivWithinAt
    · have b1 : |R.semi s ((R.gen ^ j) fun y ↦ F (π y)) x| ≤ A ^ j * (j ! : ℝ) :=
        Rings.abs_semi_le hR hs (fun y ↦ by
          rw [h1 j hj y]
          exact line j (π y)) x
      have b2 : |R'.semi s ((R'.gen ^ j) fun y ↦ F (π' y)) x'| ≤ A ^ j * (j ! : ℝ) :=
        Rings.abs_semi_le hR' hs (fun y ↦ by
          rw [h2 j hj y]
          exact line j (π' y)) x'
      refine (Rings.abs_sub_le_add _ _).trans ?_
      linarith
    · have e : R.semi 0 ((R.gen ^ j) fun y ↦ F (π y)) x -
          R'.semi 0 ((R'.gen ^ j) fun y ↦ F (π' y)) x' = 0 := by
        rw [Rings.semi_zero (tame.gen_pow j), Rings.semi_zero (tame'.gen_pow j), h1 j hj.le,
          h2 j hj.le, hx, sub_self]
      change |R.semi 0 ((R.gen ^ j) fun y ↦ F (π y)) x -
        R'.semi 0 ((R'.gen ^ j) fun y ↦ F (π' y)) x'| ≤ η
      rw [e, abs_zero]
      exact hη.le
  rw [pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply] at h
  exact h

/-- **Large rings follow the line.** -/
theorem exists_ring_follows (m : ℕ) {k : ℝ} (hk : 0 ≤ k) (S : Finset ℤ) (n : ℕ) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ F : Front → ℝ, Sees S F →
      Follows m k n (meanRings N m k) unroll F := by
  choose N₁ hN₁ using fun j ↦ exists_pow_unroll m hk S j
  refine ⟨max (m + 3) ((range (n + 1)).sup N₁), fun N _ hN F hF j hj h ↦ ?_⟩
  have h1 : m + 3 ≤ N := (le_max_left _ _).trans hN
  have h2 : N₁ j ≤ N :=
    (le_sup (mem_range.2 (Nat.lt_succ_of_le hj))).trans ((le_max_right _ _).trans hN)
  rw [gen_meanRings (by omega) (by omega)]
  exact hN₁ j N h2 F hF h

/-- **Large boxes follow the line**, for all slopes at the ends. -/
theorem exists_box_follows (m : ℕ) {k : ℝ} (hk : 0 ≤ k) (S : Finset ℤ) (n : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (a b : ℝ) (F : Front → ℝ), Sees S F →
      Follows m k n (boxRule N m a b 1 0 k) (fun f ↦ f) F := by
  choose S' N₁ hN₁ using fun j ↦ Line.exists_agree m zero_le_one le_rfl hk S j
  refine ⟨(range (n + 1)).sup N₁, fun N hN a b F hF j hj f ↦ ?_⟩
  exact congrFun ((hN₁ j F hF).2 N ((le_sup (mem_range.2 (Nat.lt_succ_of_le hj))).trans hN) a b) f

/-! ### Rings and boxes -/

/-- **On a large ring and in a large box the means at a fixed time are nearly the same.** -/
theorem exists_ring_box_close (m : ℕ) {k : ℝ} (hk : 0 ≤ k) (S : Finset ℤ) (T : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ N' ≥ N₀, ∀ F : Front → ℝ, Sees S F →
      (∀ f, |F f| ≤ 1) → ∀ (h : RingHeight N) (t : ℝ), 0 ≤ t → t ≤ T →
        |flow (grow N + k • total N (meanMat m - 1)) t (fun h ↦ F (unroll h)) h -
          (boxRule N' m 0 0 1 0 k).semi t F (unroll h)| ≤ ε := by
  obtain ⟨n, hn⟩ := exists_close m hk S T hε
  obtain ⟨N₁, h1⟩ := exists_ring_follows m hk S n
  obtain ⟨N₂, h2⟩ := exists_box_follows m hk S n
  refine ⟨max (m + 3) (max N₁ N₂), fun N _ hN N' hN' F hF hF1 h t ht htT ↦ ?_⟩
  have h3 : m + 3 ≤ N := (le_max_left _ _).trans hN
  have h4 : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have h5 : N₂ ≤ N' := (le_max_right _ _).trans ((le_max_right _ _).trans hN')
  have tame : (meanRings N m k).Tame fun h ↦ F (unroll h) :=
    Rings.tame_of_bounded fun h ↦ hF1 (unroll h)
  rw [← gen_meanRings (by omega) (by omega), Sign.flow_gen tame]
  exact hn (meanRings_nonneg hk) (boxRule_nonneg zero_le_one le_rfl hk) hF hF1 (h1 N h4 F hF)
    (h2 N' h5 0 0 F hF) h (unroll h) rfl t ht htT

/-- **In two large boxes the means at a fixed time are nearly the same.** -/
theorem exists_box_box_close (m : ℕ) {k : ℝ} (hk : 0 ≤ k) (S : Finset ℤ) (T : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ N' ≥ N₀, ∀ F : Front → ℝ, Sees S F → (∀ f, |F f| ≤ 1) →
      ∀ (f : Front) (t : ℝ), 0 ≤ t → t ≤ T →
        |(boxRule N m 0 0 1 0 k).semi t F f - (boxRule N' m 0 0 1 0 k).semi t F f| ≤ ε := by
  obtain ⟨n, hn⟩ := exists_close m hk S T hε
  obtain ⟨N₀, h1⟩ := exists_box_follows m hk S n
  refine ⟨N₀, fun N hN N' hN' F hF hF1 f t ht htT ↦ ?_⟩
  exact hn (boxRule_nonneg zero_le_one le_rfl hk) (boxRule_nonneg zero_le_one le_rfl hk) hF hF1
    (h1 N hN 0 0 F hF) (h1 N' hN' 0 0 F hF) f f rfl t ht htT

/-- For slow and local clocks the mean at time `t` of a function of finitely many heights depends on finitely
many heights of the start. -/
theorem exists_sees_semi {I : Type*} [Fintype I] {R : Rings Front I} {b c : ℕ} {M : ℝ}
    (hR : IsShort R b c M) (S : Finset ℤ) : ∃ S' : Finset ℤ, ∀ F : Front → ℝ, Sees S F → ∀ t,
      Sees S' (R.semi t F) := by
  obtain ⟨look, -, hl⟩ := hR.look
  refine ⟨S ∪ univ.biUnion look, fun F hF t f g e ↦ ?_⟩
  have key : ∀ (l : List I) (f g : Front), (∀ y ∈ S ∪ univ.biUnion look, f y = g y) →
      ∀ y ∈ S ∪ univ.biUnion look, R.run f l y = R.run g l y := by
    intro l
    induction l with
    | nil => exact fun f g e ↦ e
    | cons i l ih =>
      intro f g e
      exact ih (R.move i f) (R.move i g) fun y hy ↦ hl i f g y (e y hy) fun z hz ↦
        e z (mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ i, hz⟩))
  exact tsum_congr fun l ↦ congrArg (R.weight t l * ·)
    (hF _ _ fun y hy ↦ key l f g e y (mem_union_left _ hy))

end FiniteRangeExclusion.Growth.Window
