/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Stages

/-!
# The cold Ising model with plus boundary, started from all plus, relaxes in polynomial time

Let `d ≥ 2`, and let the inverse temperature `b` be large, depending on `d` alone.  In the box
`{1, …, L}^d` with plus outside, the Glauber dynamics started from all plus is within `1/4` of its
equilibrium at all times `t ≥ L ^ (c * b)`, where `c` depends on `d` alone.

* `tv_plus_start_le`: a bound for every finite set of sites from which lines lead away, and for all
  times.
* `plusStart`: the theorem, `Frame.PlusStart d` for every `d ≥ 2`.  No hypothesis is left.

## The proof

*From below.*  The equilibrium is stationary and all plus is the largest start, so the dynamics lies
above its equilibrium at all times.

*From above.*  Freeze plus everywhere and free the sites of the box one by one.  A site is freed
only when all other sites of the box that are at most as large in every coordinate are free already.
The process that runs for a time `t / L ^ d` after each step lies above the dynamics in the whole
box.  At each step the old equilibrium has a density of at most `1 + exp (2 * d * b)` with respect
to the new one (`Stages.warm_insert`).  Outside the free sites there are only pluses, so there is no
interface, and the equilibrium is a gas of contours; by `Bubbles.variance_le_of_no_interface` it
satisfies a weak Poincaré inequality with the constant `L ^ (2 * d) * exp (3 * b * n)` and an error
that is exponentially small in `n`, for every `n`.  With `n` a multiple of `log L` the process ends
close to the equilibrium of the whole box.

## What is known

For `d = 2` this is known, and in a stronger form.  S. Ganguly and R. Gheissari, *Polynomial mixing
for 2D Ising with plus boundary conditions*, arXiv:2611.31180, Lemma 3.9, prove it at every
temperature below the critical one, for every finite domain, with the error `|Λ| ^ (-5)`.  The proof
above has the structure of theirs: the sites are added one by one, each step has a bounded density,
and each stage has a weak Poincaré inequality.  Their proof of that inequality (Lemma 3.2) treats
squares with sides of order `log L` by their cut-width, which is no longer of order `log L` for
`d ≥ 3`.  Here the inequality comes from the contours instead, and this needs large `b`.

For `d = 2`, low temperature and the start from all plus, F. Martinelli and F. L. Toninelli,
arXiv:0905.3040, Corollary 1.9, have convergence already after the time `exp (c * (log L) ^ ε)`, for
every `ε > 0`.

R. Gheissari and A. Sinclair, *Low-temperature Ising dynamics with random initializations*, Ann.
Appl. Probab. 33 (2023), arXiv:2106.11296v4, study this start on the torus with `N` sites, for the
dynamics restricted to the plus phase, at all temperatures below the critical one.  They prove the
bound `N ^ (1 + o(1))` for `d = 2` and `N ^ O((log N) ^ (d - 1))` for `d ≥ 3`; at low temperature
they have `exp (C * (log N) ^ (d - 2) * log log N)` for `d ≥ 3` (Remark 3.6).  The first version of
their paper (Theorem 1.5) stated a stronger bound than the one here for the box with plus outside,
started from all plus, for `d ≥ 3` at low temperature; it is not in the later versions.

Other algorithms are known that sample this model in polynomial time at low temperature, for
instance the one of T. Helmuth, W. Perkins and G. Regts, *Algorithmic Pirogov-Sinai theory*,
arXiv:1806.11548v4, Theorem 1.2.

The theorem here is only about the dynamics that updates one spin at a time, about the box with plus
boundary, and about large `b`.  It says nothing about other starts.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov
open Contours (Site Bond Escapes)
open Bubbles (Lower coldFrom)
open ColdIsing.Frame (gibbs glauber cube)

namespace ColdIsing.PlusStart

open Stages

noncomputable section

variable {d : ℕ}

/-! ## 1. Plus frozen outside a set of sites -/

/-- The stage with the free sites `A` and with plus at all other sites. -/
def frozen (A : Finset (Site d)) : Stage d :=
  ⟨A, fun _ ↦ true⟩

/-- If lines lead away from a set, they lead away from its lower parts. -/
theorem escapes_of_lower {α : Type*} (hd : 1 ≤ d) (c : α) {Λ A : Finset (Site d)}
    (hΛ : Escapes (fun _ : Site d ↦ c) Λ) (hA : Lower A Λ) :
    Escapes (fun _ : Site d ↦ c) A := by
  intro x hx
  by_cases hxΛ : x ∈ Λ
  · have hle : ∀ n : ℕ, x ≤ x + (Pi.single ⟨0, hd⟩ (n : ℤ) : Site d) := by
      intro n
      refine le_add_of_nonneg_right fun j ↦ ?_
      rw [Pi.single_apply]
      split_ifs
      · exact Int.natCast_nonneg n
      · exact le_rfl
    exact ⟨⟨0, hd⟩, Or.inl fun n ↦ ⟨fun h ↦ hx (hA.2 x hxΛ _ h (hle n)), rfl⟩⟩
  · obtain ⟨i, h | h⟩ := hΛ x hxΛ
    · exact ⟨i, Or.inl fun n ↦ ⟨fun h' ↦ (h n).1 (hA.1 h'), rfl⟩⟩
    · exact ⟨i, Or.inr fun n ↦ ⟨fun h' ↦ (h n).1 (hA.1 h'), rfl⟩⟩

/-- Larger numbers in a weak Poincaré inequality. -/
theorem weakPoincare_mono {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {Q : Matrix Ω Ω ℝ} {α δ α' δ' : ℝ}
    (hμ : IsProbability μ) (hQ : IsGenerator Q) (hα : α ≤ α') (hδ : δ ≤ δ')
    (h : WeakPoincare μ Q α δ) : WeakPoincare μ Q α' δ' := by
  intro f x y hf
  exact (h f x y hf).trans (add_le_add (mul_le_mul_of_nonneg_right hα (energy_nonneg hμ hQ f))
    (mul_le_mul_of_nonneg_right hδ (sq_nonneg _)))

/-- **A gas of contours relaxes.**  With plus outside of `A`, the equilibrium satisfies the weak
Poincaré inequality. -/
theorem relaxes_frozen (hd : 2 ≤ d) {b : ℝ} (hb : coldFrom d ≤ b) {A : Finset (Site d)}
    (hA : Escapes (fun _ : Site d ↦ (0 : ZMod 2)) A) (n : ℕ) :
    Relaxes b ((A.card : ℝ) ^ 2 * Real.exp (3 * b * n))
      (A.card * Real.exp (-(b - coldFrom d) * n)) (frozen A) := by
  have hη : ∀ e : Bond d, Contours.bd (fun _ : Site d ↦ (0 : ZMod 2)) e = 0 :=
    fun _ ↦ add_zero (0 : ZMod 2)
  have h : Frame.Relaxes b (fun _ : Site d ↦ (0 : ZMod 2)) A
      ((A.card : ℝ) ^ 2 * Real.exp (3 * b * n)) (A.card * Real.exp (-(b - coldFrom d) * n)) := by
    intro f x y hf
    have h1 := Bubbles.variance_le_of_no_interface hd hb hA hη (fun W _ ↦ hf W) n
    have h2 : ∀ g : Finset (Site d) → ℝ,
        Frame.avg A.powerset (Bubbles.prob b (fun _ : Site d ↦ (0 : ZMod 2)) A) g =
          ∑ W ∈ A.powerset, Bubbles.prob b (fun _ : Site d ↦ (0 : ZMod 2)) A W * g W := by
      intro g
      unfold Frame.avg
      rw [Bubbles.sum_prob, div_one]
    have h3 : Frame.vari A.powerset (Bubbles.prob b (fun _ : Site d ↦ (0 : ZMod 2)) A) f =
        Frame.avg A.powerset (Bubbles.prob b (fun _ : Site d ↦ (0 : ZMod 2)) A) (fun W ↦
          (f W - Frame.avg A.powerset (Bubbles.prob b (fun _ : Site d ↦ (0 : ZMod 2)) A) f) ^ 2) :=
      rfl
    rw [h3, h2 f, h2]
    exact h1
  have e : (fun _ : Site d ↦ (0 : ZMod 2)) = fun x : Site d ↦
      if (fun _ : Site d ↦ true) x then 0 else 1 := funext fun _ ↦ by simp
  rw [e] at h
  have h4 := Spins.spinsAgree d b (fun _ ↦ true) A _ _ h
  rw [Spins.gibbs_eq, Spins.glauber_eq] at h4
  exact h4

/-- **The sites of `Λ` can be freed one by one.** -/
theorem run_of_lower {b α δ B : ℝ} (hb : 0 ≤ b) (hB : 1 + Real.exp (2 * d * b) ≤ B)
    {Λ : Finset (Site d)} (hr : ∀ A, Lower A Λ → Relaxes b α δ (frozen A)) :
    ∀ (n : ℕ) (A : Finset (Site d)), A.card = n → Lower A Λ →
      Run b α δ B (High (frozen Λ)) (frozen ∅) n (frozen A) := by
  intro n
  induction n with
  | zero =>
    intro A hn _
    rw [Finset.card_eq_zero.1 hn]
    exact Run.refl
  | succ n ih =>
    intro A hn hA
    have hne : A.Nonempty := by
      rw [← Finset.card_pos, hn]
      exact Nat.succ_pos n
    obtain ⟨a, ha⟩ := Finset.exists_maximal hne
    have haA : a ∈ A := ha.1
    have hl : Lower (A.erase a) Λ := by
      refine ⟨(erase_subset a A).trans hA.1, fun u hu u' hu' huu' ↦ ?_⟩
      have h1 := mem_erase.1 hu'
      refine mem_erase.2 ⟨fun e ↦ h1.1 ?_, hA.2 u hu u' h1.2 huu'⟩
      rw [e] at huu'
      exact le_antisymm (ha.2 h1.2 huu') huu'
    have hc : (A.erase a).card = n := by
      rw [card_erase_of_mem haA, hn, Nat.add_sub_cancel]
    have hw : Warm b B (frozen (A.erase a)) (frozen A) :=
      warm_insert hb hB (w := a) (notMem_erase a A) (insert_erase haA).symm rfl
    exact Run.step (ih _ hc hl) hw (hr A hA) ⟨hA.1, fun _ ↦ rfl⟩

/-- **The start from all plus**, for every finite set of sites from which lines lead away, for all
times, and with contours of up to `n` plaquettes treated one by one. -/
theorem tv_plus_start_le (hd : 2 ≤ d) {b : ℝ} (hb : coldFrom d ≤ b) {Λ : Finset (Site d)}
    (hne : Λ.Nonempty) (hΛ : Escapes (fun _ : Site d ↦ (0 : ZMod 2)) Λ) (n : ℕ) {T : ℝ}
    (hT : 0 ≤ T) :
    tv (fun τ ↦ semigroup (glauber b (fun _ ↦ true) Λ) T (fun _ ↦ true) τ)
        (gibbs b (fun _ ↦ true) Λ) ≤
      4 * Λ.card * (Λ.card * ((1 + Real.exp (2 * d * b)) *
        (Real.exp (-(T / Λ.card / ((Λ.card : ℝ) ^ 2 * Real.exp (3 * b * n)))) +
          √(Λ.card * Real.exp (-(b - coldFrom d) * n))))) := by
  have hd1 : 1 ≤ d := one_le_two.trans hd
  have hb0 : 0 ≤ b := (Bubbles.coldFrom_nonneg hd1).trans hb
  have hcard : 0 < Λ.card := Finset.card_pos.2 hne
  have hcard' : (0 : ℝ) < Λ.card := Nat.cast_pos.2 hcard
  have hr : ∀ A, Lower A Λ → Relaxes b ((Λ.card : ℝ) ^ 2 * Real.exp (3 * b * n))
      (Λ.card * Real.exp (-(b - coldFrom d) * n)) (frozen A) := by
    intro A hA
    have hc : (A.card : ℝ) ≤ Λ.card := Nat.cast_le.2 (card_le_card hA.1)
    exact weakPoincare_mono (isProbability_law b (frozen A)) (isGenerator_dyn b (frozen A))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)
      (relaxes_frozen hd hb (escapes_of_lower hd1 0 hΛ hA) n)
  have hrun := run_of_lower hb0 le_rfl hr Λ.card Λ rfl ⟨fun _ h ↦ h, fun _ hu _ _ _ ↦ hu⟩
  have h := tv_plus_le hb0 (mul_pos (pow_pos hcard' 2) (Real.exp_pos _))
    (mul_nonneg hcard'.le (Real.exp_pos _).le) hT (c := frozen Λ) (r := frozen ∅) rfl
    ⟨empty_subset _, fun _ ↦ rfl⟩ hrun hcard
  rw [Spins.gibbs_eq, Spins.glauber_eq]
  exact h

/-! ## 2. The constants -/

/-- The choice of the constants.  Here `exp x` is the side of the box, `M` is the number of its
sites, and `D` is the dimension. -/
theorem final_bound {b c₀ x D B M T : ℝ} {n : ℕ} (hb : 1 ≤ b) (hc : 2 * c₀ ≤ b) (hx : 0 ≤ x)
    (hD : 0 ≤ D) (hB : 0 < B) (hM : M = Real.exp (D * x))
    (hL : 32 * B * Real.exp (3 * b) ≤ Real.exp x) (hn : 4 * (3 * D + 1) * x ≤ n)
    (hn' : (n : ℝ) ≤ 4 * (3 * D + 1) * x + 1)
    (hT : Real.exp (x * ((1 + 5 * D + 3 * (4 * (3 * D + 1))) * b)) ≤ T) :
    4 * M * (M * (B * (Real.exp (-(T / M / (M ^ 2 * Real.exp (3 * b * n)))) +
      √(M * Real.exp (-(b - c₀) * n))))) ≤ 1 / 4 := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hM0 : 0 < M := by
    rw [hM]
    exact Real.exp_pos _
  have hM1 : 1 ≤ M := by
    rw [hM]
    exact Real.one_le_exp (mul_nonneg hD hx)
  have hT0 : 0 < T := (Real.exp_pos _).trans_le hT
  have h32 : 32 * B ≤ Real.exp x :=
    (le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by linarith))).trans hL
  -- the long contours
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Real.exp (-(3 * D + 1) * x) := ⟨_, rfl⟩
  have hq0 : 0 < q := by
    rw [hq]
    exact Real.exp_pos _
  have hq1 : M * M * M * Real.exp x * q = 1 := by
    have e : D * x + D * x + D * x + x + -(3 * D + 1) * x = 0 := by ring
    rw [hM, hq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, e, Real.exp_zero]
  have hr : √(M * Real.exp (-(b - c₀) * n)) ≤ M * q := by
    refine Real.sqrt_le_iff.2 ⟨(mul_pos hM0 hq0).le, ?_⟩
    have h1 : Real.exp (-(b - c₀) * n) ≤ q * q := by
      rw [hq, ← Real.exp_add, Real.exp_le_exp]
      have h2 : 1 / 2 * (n : ℝ) ≤ (b - c₀) * n := mul_le_mul_of_nonneg_right (by linarith) hn0
      linarith
    have h3 : M ≤ M * M := le_mul_of_one_le_right hM0.le hM1
    calc M * Real.exp (-(b - c₀) * n) ≤ M * M * (q * q) :=
          mul_le_mul h3 h1 (Real.exp_pos _).le (mul_pos hM0 hM0).le
      _ = (M * q) ^ 2 := by ring
  have hlong : 4 * B * (M * M * M * q) ≤ 1 / 8 := by
    have h1 : 0 ≤ M * M * M * q := (mul_pos (mul_pos (mul_pos hM0 hM0) hM0) hq0).le
    have h2 := mul_le_mul_of_nonneg_right h32 h1
    linarith
  -- the time
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = M ^ 2 * Real.exp (3 * b * n) := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    rw [hA]
    exact mul_pos (pow_pos hM0 2) (Real.exp_pos _)
  have hy : Real.exp (-(T / M / A)) ≤ M * A / T := by
    have hy0 : 0 < T / M / A := div_pos (div_pos hT0 hM0) hA0
    have h1 : T / M / A ≤ Real.exp (T / M / A) := by
      have h2 := Real.add_one_le_exp (T / M / A)
      linarith
    rw [Real.exp_neg]
    refine (inv_anti₀ hy0 h1).trans (le_of_eq ?_)
    rw [div_div, inv_div]
  have hkey : 32 * B * (M * M * M * A) ≤ T := by
    have h1 : Real.exp (3 * b * n) ≤
        Real.exp (3 * b) * Real.exp (3 * b * (4 * (3 * D + 1) * x)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h2 := mul_le_mul_of_nonneg_left hn' (show 0 ≤ 3 * b by linarith)
      linarith
    have hM5 : 0 < M * M * M * (M * M) :=
      mul_pos (mul_pos (mul_pos hM0 hM0) hM0) (mul_pos hM0 hM0)
    have h3 : Real.exp x * (M * M * M * (M * M) * Real.exp (3 * b * (4 * (3 * D + 1) * x))) ≤
        T := by
      refine le_trans ?_ hT
      rw [hM]
      simp only [← Real.exp_add]
      rw [Real.exp_le_exp]
      have h4 : 0 ≤ (1 + 5 * D) * x * (b - 1) :=
        mul_nonneg (mul_nonneg (by linarith) hx) (by linarith)
      linarith
    calc 32 * B * (M * M * M * A) = 32 * B * (M * M * M * (M * M)) * Real.exp (3 * b * n) := by
          rw [hA]
          ring
      _ ≤ 32 * B * (M * M * M * (M * M)) *
            (Real.exp (3 * b) * Real.exp (3 * b * (4 * (3 * D + 1) * x))) :=
          mul_le_mul_of_nonneg_left h1 (mul_pos (by linarith) hM5).le
      _ = 32 * B * Real.exp (3 * b) *
            (M * M * M * (M * M) * Real.exp (3 * b * (4 * (3 * D + 1) * x))) := by ring
      _ ≤ Real.exp x * (M * M * M * (M * M) * Real.exp (3 * b * (4 * (3 * D + 1) * x))) :=
          mul_le_mul_of_nonneg_right hL (mul_pos hM5 (Real.exp_pos _)).le
      _ ≤ T := h3
  have htime : 4 * B * (M * M * M * A) / T ≤ 1 / 8 := by
    rw [div_le_iff₀ hT0]
    linarith
  -- both together
  have hS : 0 ≤ 4 * M * M * B := (mul_pos (mul_pos (mul_pos zero_lt_four hM0) hM0) hB).le
  rw [← hA]
  calc 4 * M * (M * (B * (Real.exp (-(T / M / A)) + √(M * Real.exp (-(b - c₀) * n)))))
      = 4 * M * M * B * (Real.exp (-(T / M / A)) + √(M * Real.exp (-(b - c₀) * n))) := by ring
    _ ≤ 4 * M * M * B * (M * A / T + M * q) :=
        mul_le_mul_of_nonneg_left (add_le_add hy hr) hS
    _ = 4 * B * (M * M * M * A) / T + 4 * B * (M * M * M * q) := by ring
    _ ≤ 1 / 4 := by linarith

/-! ## 3. The theorem -/

theorem card_cube (d L : ℕ) : (cube d L).card = L ^ d := by
  have h : ((L : ℤ) + 1 - 1).toNat = L := by omega
  unfold cube
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc, h]

/-- **The start from all plus.**  In every dimension `d ≥ 2` and at every low temperature, the
dynamics in the box of side `L` with plus outside, started from all plus, is within `1/4` of its
equilibrium after a time that is a power of `L`. -/
theorem plusStart (hd : 2 ≤ d) : Frame.PlusStart d := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨max 1 (2 * coldFrom d), 1 + 5 * d + 3 * (4 * (3 * d + 1)), fun b hb ↦ ?_⟩
  have hb1 : 1 ≤ b := (le_max_left _ _).trans hb
  have hb2 : 2 * coldFrom d ≤ b := (le_max_right _ _).trans hb
  have hb3 : coldFrom d ≤ b := by
    have h := Bubbles.coldFrom_nonneg (one_le_two.trans hd)
    linarith
  have hB : 0 < 1 + Real.exp (2 * d * b) := add_pos one_pos (Real.exp_pos _)
  refine ⟨⌈32 * (1 + Real.exp (2 * d * b)) * Real.exp (3 * b)⌉₊, fun L hL t ht ↦ ?_⟩
  have hL1 : 32 * (1 + Real.exp (2 * d * b)) * Real.exp (3 * b) ≤ L :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 hL)
  have hL2 : (1 : ℝ) ≤ L := by
    have h1 : 32 * (1 + Real.exp (2 * d * b)) ≤
        32 * (1 + Real.exp (2 * d * b)) * Real.exp (3 * b) :=
      le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by linarith))
    have h2 := Real.exp_pos (2 * d * b)
    linarith
  have hL3 : (0 : ℝ) < L := one_pos.trans_le hL2
  have hx : 0 ≤ Real.log L := Real.log_nonneg hL2
  have he : Real.exp (Real.log L) = L := Real.exp_log hL3
  have hM : ((cube d L).card : ℝ) = Real.exp (d * Real.log L) := by
    rw [card_cube, Nat.cast_pow, Real.exp_natCast_mul, he]
  have hne : (cube d L).Nonempty := by
    rw [← Finset.card_pos, card_cube]
    exact pow_pos (Nat.cast_pos.1 hL3) d
  have hK : 0 ≤ 4 * (3 * (d : ℝ) + 1) * Real.log L := mul_nonneg (by linarith) hx
  rw [Real.rpow_def_of_pos hL3] at ht
  have h := tv_plus_start_le hd hb3 hne (Contours.escapes_box (0 : ZMod 2) 1 (L : ℤ))
    ⌈4 * (3 * (d : ℝ) + 1) * Real.log L⌉₊ ((Real.exp_pos _).le.trans ht)
  refine h.trans (final_bound hb1 hb2 hx hd0 hB hM ?_ (Nat.le_ceil _)
    (Nat.ceil_lt_add_one hK).le ht)
  rw [he]
  exact hL1

/-- The first of the two theorems, for all dimensions. -/
theorem t1 : Frame.T1 :=
  fun _ hd ↦ plusStart hd

end

end ColdIsing.PlusStart
