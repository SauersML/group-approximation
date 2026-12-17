/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LocallyIndicableNonsofic.Hotel.Fill
public import LocallyIndicableNonsofic.Perfect.Both
public import Mathlib

/-!
# The view from the rooms, in both directions

`Rooms` states what one good model of the group delivers, for one matrix size; no group is mentioned.  There are two directions:
`side u e` is `σ` for `true` and `σ⁻¹` for `false`.  For a full symmetric list `X`:

* `quiet`: `X_i = (Λ_i X)⁺`, that is `X`, made quiet for the room `i`;
* `around`: `H(Y_i)`, what is in all rooms but the room `i`; it contains each switch and its inverse;
* `view e`: `V(X)`, the average of the views `σ⁻ᵉ p_i⁻¹ H(Y_i)`.

The estimates:

* `esq_view_le`: the energy of `V(X)` is much smaller than that of `X`, up to a small error;
* `sc_room`: the score in one room;
* `painting_end`: suppose that `X` is quiet and scores at most `1/2` against `σᵉ V(X)`.  Then the mixture of the rooms scores at
  most a little more than `1/2` against its list `H(Y)`, and the checks hardly move it.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace LocallyIndicableNonsofic.Perfect

open Hotel

set_option linter.unusedSectionVars false

noncomputable section

/-- The way from the room with the swap `r` to the place from which we look, in the direction `e`: `σ⁻ᵉ r⁻¹`. -/
def look {d : ℕ} (u r : UMat d) (e : Bool) : UMat d := (r * side u e)⁻¹

theorem side_mul_look {d : ℕ} (u r : UMat d) (e : Bool) : side u e * look u r e = r⁻¹ := by
  rw [look]
  group

/-- Data at one term of a model: `n` rooms for the copies, `N` rooms for the hidden switches. -/
structure Rooms (S : Type) [Fintype S] (d n N : ℕ) (K C ε : ℝ) (ω : ℂ) where
  /-- the programs -/
  g : S → UMat d
  /-- the swap `σ` -/
  u : UMat d
  /-- the swaps `p i` -/
  r : Fin n → UMat d
  /-- the copies of the programs in the room `i` -/
  c : Fin n → S → UMat d
  /-- the hidden switches -/
  x : Fin N → UMat d
  /-- the checks of their rooms -/
  w : Fin N → UMat d
  /-- the averages `Λ_i` -/
  L : Fin n → Mat d →ₗ[ℂ] Mat d
  L_star : ∀ i m, (L i m)ᴴ = L i mᴴ
  L_bdd : ∀ i (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → Bdd fun j => L i (Z j)
  /-- `Λ_i` hardly moves a quiet list -/
  near : ∀ i (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → lnorm ((fun j => L i (Z j)) - Z) ≤ C * energy g Z + ε
  /-- copies are free -/
  free : ∀ (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → ∑ i, esq (c i) (fun j => L i (Z j)) ≤ K * esq g Z + ε
  /-- a program, seen from the room `i`, does to what hangs in the room `j` what its copy in the room `i` does -/
  hang : ∀ e i j, j ≠ i → ∀ (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z →
    energy (fun t => (look u (r i) e)⁻¹ * g t * look u (r i) e) (lconj (r j) Z) ≤ energy (c i) Z + ε
  /-- a program, seen from the room `i`, does not feel the switches -/
  blind : ∀ e i t k, mnorm (((((look u (r i) e)⁻¹ * g t * look u (r i) e) * x k
    * ((look u (r i) e)⁻¹ * g t * look u (r i) e)⁻¹ : UMat d) : Mat d) - (x k : Mat d)) ≤ ε
  /-- the checks hardly move what hangs in the rooms, if it is quiet -/
  check : ∀ k i (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z →
    lnorm (lconj (w k) (lconj (r i) Z) - lconj (r i) Z) ≤ C * energy g Z + ε
  /-- a check sees the switch of its room -/
  self : ∀ k, mnorm (((w k * x k * (w k)⁻¹ : UMat d) : Mat d) - ω • (x k : Mat d)) ≤ ε
  /-- and no other switch -/
  other : ∀ k l, l ≠ k → mnorm (((w k * x l * (w k)⁻¹ : UMat d) : Mat d) - (x l : Mat d)) ≤ ε

namespace Rooms

variable {S : Type} [Fintype S] {d n N : ℕ} {K C ε : ℝ} {ω : ℂ} (R : Rooms S d n N K C ε ω)

/-! ### The view -/

section view

variable {J : Type} [Fintype J] (η : ℝ) (X : J → Mat d) (e : Bool)

/-- `X_i`: this is `X`, made quiet for the room `i`, and filled up. -/
def quiet (i : Fin n) : J ⊕ Unit → Mat d := fill η fun j => R.L i (X j)

/-- `H(Y_i)`: what is in all rooms but the room `i`. -/
def around (i : Fin n) :
    (Fin N × Bool) × ((((Fin n × (J ⊕ Unit)) × (Fin n × (J ⊕ Unit))) × (Fin n × (J ⊕ Unit)))
      × (((Fin n × (J ⊕ Unit)) × (Fin n × (J ⊕ Unit))) × (Fin n × (J ⊕ Unit)))) → Mat d :=
  Hotel.hidden (both R.x) (wcat (dropAmp i) fun j => lconj (R.r j) (R.quiet η X i))

/-- `V(X)`: the average view in the direction `e`. -/
def view : Fin n × ((Fin N × Bool) × ((((Fin n × (J ⊕ Unit)) × (Fin n × (J ⊕ Unit))) × (Fin n × (J ⊕ Unit)))
      × (((Fin n × (J ⊕ Unit)) × (Fin n × (J ⊕ Unit))) × (Fin n × (J ⊕ Unit))))) → Mat d :=
  lavg fun i => lconj (look R.u (R.r i) e) (R.around η X i)

variable {η} {X}

/-- `σᵉ` carries the view from the room `i` back to the outside. -/
theorem lconj_view : lconj (side R.u e) (R.view η X e) = lavg fun i => lconj (R.r i)⁻¹ (R.around η X i) := by
  rw [view, lconj_lavg]
  congr 1
  funext i
  rw [← lconj_mul, side_mul_look]

theorem lsym_L (hs : LSym X) (i : Fin n) : LSym fun j => R.L i (X j) := by
  have e : ladj (fun j => R.L i (X j)) = fun j => R.L i (ladj X j) := funext fun j => R.L_star i (X j)
  rw [LSym, e]
  exact cov_map_congr (R.L i) hs

variable (h0 : 0 < η) (h1 : η ≤ 1) (hn : 2 ≤ n) (hN : 0 < N) (hf : Full X) (hs : LSym X)

include h0 h1 hf hs

theorem full_quiet (i : Fin n) : Full (R.quiet η X i) := full_fill h0 h1 (R.L_bdd i J X hf.bdd) (R.lsym_L hs i)

theorem lsym_quiet (i : Fin n) : LSym (R.quiet η X i) := lsym_fill h0 h1 (R.L_bdd i J X hf.bdd) (R.lsym_L hs i)

theorem lsym_around (i : Fin n) : LSym (R.around η X i) :=
  lsym_hidden_both R.x (lsym_wcat fun j => (R.lsym_quiet h0 h1 hf hs i).lconj (R.r j))

theorem lsym_view : LSym (R.view η X e) := LSym.lavg fun i => (R.lsym_around h0 h1 hf hs i).lconj _

include hn

theorem full_drop_quiet (i : Fin n) : Full (wcat (dropAmp i) fun j => lconj (R.r j) (R.quiet η X i)) := by
  have hcard : 1 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  exact full_drop (fun j => (R.full_quiet h0 h1 hf hs i).lconj (R.r j)) i hcard

/-- What the programs do to the view from the room `i`, their copies in the room `i` do to `X_i`, at most six times. -/
theorem esq_view_room_le (hε : 0 ≤ ε) (i : Fin n) : esq R.g (lconj (look R.u (R.r i) e) (R.around η X i))
    ≤ 50 * (η⁻¹ * esq (R.c i) fun j => R.L i (X j)) + (450 + 5 * Fintype.card S) * ε ^ 2 := by
  have h2 := energy_drop_le (fun t => (look R.u (R.r i) e)⁻¹ * R.g t * look R.u (R.r i) e)
    (fun j => lconj (R.r j) (R.quiet η X i)) i (add_nonneg (energy_nonneg (R.c i) (R.quiet η X i)) hε)
    fun j hj => R.hang e i j hj _ _ (R.full_quiet h0 h1 hf hs i).bdd
  have h3 := pow_le_pow_left₀ (energy_nonneg _ _) h2 2
  rw [energy_sq] at h3
  have h4 := esq_hidden_le (fun t => (look R.u (R.r i) e)⁻¹ * R.g t * look R.u (R.r i) e) (both R.x)
    (R.full_drop_quiet h0 h1 hn hf hs i) hε fun t k => both_close (R.blind e i t k.1) k.2
  have h5 : esq (R.c i) (R.quiet η X i) ≤ η⁻¹ * esq (R.c i) fun j => R.L i (X j) :=
    esq_fill_le h0 h1 (R.L_bdd i J X hf.bdd) (R.lsym_L hs i) (R.c i)
  rw [← energy_sq] at h5
  rw [← energy_sq R.g, energy_carry, energy_sq]
  have h6 : esq (fun t => (look R.u (R.r i) e)⁻¹ * R.g t * look R.u (R.r i) e) (R.around η X i)
      ≤ 50 * energy (R.c i) (R.quiet η X i) ^ 2 + (450 + 5 * Fintype.card S) * ε ^ 2 := by
    refine h4.trans ?_
    nlinarith [sq_nonneg (energy (R.c i) (R.quiet η X i) - 9 * ε)]
  linarith

/-- **All rooms together feel hardly more noise than `X`, so the average room feels much less.** -/
theorem esq_view_le (hε : 0 ≤ ε) : esq R.g (R.view η X e)
    ≤ 50 * (K * esq R.g X + ε) / (n * η) + (450 + 5 * Fintype.card S) * ε ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [view, lavg, esq_rsmul, inv_sqrt_card_sq, esq_lcat, Fintype.card_fin]
  have h5 := Finset.sum_le_sum fun (i : Fin n) (_ : i ∈ Finset.univ) =>
    R.esq_view_room_le e h0 h1 hn hf hs hε i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h5
  have h6 : 50 * (η⁻¹ * ∑ i, esq (R.c i) fun j => R.L i (X j)) ≤ 50 * (η⁻¹ * (K * esq R.g X + ε)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (R.free J X hf.bdd) (inv_nonneg.2 h0.le)) (by norm_num)
  calc (n : ℝ)⁻¹ * ∑ i, esq R.g (lconj (look R.u (R.r i) e) (R.around η X i))
      ≤ (n : ℝ)⁻¹ * (50 * (η⁻¹ * (K * esq R.g X + ε)) + n * ((450 + 5 * Fintype.card S) * ε ^ 2)) :=
        mul_le_mul_of_nonneg_left (h5.trans (add_le_add h6 le_rfl)) (inv_nonneg.2 hn0.le)
    _ = 50 * (K * esq R.g X + ε) / (n * η) + (450 + 5 * Fintype.card S) * ε ^ 2 := by field_simp

include hN

theorem full_around (i : Fin n) : Full (R.around η X i) := by
  haveI : Nonempty (Fin N × Bool) := ⟨(⟨0, hN⟩, true)⟩
  exact full_hidden (both R.x) (R.full_drop_quiet h0 h1 hn hf hs i)

theorem full_view : Full (R.view η X e) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact Full.lavg fun i => (R.full_around h0 h1 hn hN hf hs i).lconj _

end view

/-! ### The end of the argument -/

section score

variable {η : ℝ} (h0 : 0 < η) (hη : η ≤ 1 / 4) (hn : 2 ≤ n) (hN : 0 < N) (hd : d ≠ 0)
  {ι : Type} [Fintype ι] {x : ι → Mat d} {a : ι → ℝ} (hx : IsOrth x a) (hq : C * energy R.g x + ε ≤ η)

include h0 hη hn hN hd hx hq

/-- **One room.**  The list `H(Y)` made from all rooms scores hardly more against the copy in the room `i` than
what is around the room `i`. -/
theorem sc_room (i : Fin n) :
    sc (lconj (R.r i) x) a (cov (Hotel.hidden (both R.x) (lavg fun j => lconj (R.r j) (pad x))))
      ≤ sc x a (cov (lconj (R.r i)⁻¹ (R.around η x i))) + d * (12 * (√(2 / n) + 2 * √η)) := by
  have hcard : 1 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  haveI : Nonempty (Fin n) := ⟨i⟩
  haveI : Nonempty (Fin N × Bool) := ⟨(⟨0, hN⟩, true)⟩
  have h1 : η ≤ 1 := by linarith
  have hY : Full (lavg fun j => lconj (R.r j) (pad x)) :=
    Full.lavg fun j => (full_of_cov (cov_pad x) hx.full).lconj _
  -- go back to the coordinates of the room
  obtain ⟨τ, _, w, c, hw, hwY⟩ := exists_orth (R.lsym_around h0 h1 hx.full hx.symm i)
    (R.full_around h0 h1 hn hN hx.full hx.symm i)
  have e : sc x a (cov (lconj (R.r i)⁻¹ (R.around η x i))) = sc (lconj (R.r i) x) a (cov (R.around η x i)) := by
    have h5 := sc_lconj hx (hw.lconj (R.r i)⁻¹) (R.r i)
    rw [← lconj_mul, mul_inv_cancel, lconj_one, cov_lconj_congr _ hwY, hwY] at h5
    exact h5.symm
  -- the two lists that hang in the rooms are close
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 2 * √η := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by rw [hθ]; exact mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  have h : lnorm (R.quiet η x i - pad x) ≤ θ := by
    rw [hθ]
    exact lnorm_fill_sub_le h0 hη hd hx.full (R.L_bdd i ι x hx.full.bdd)
      ((R.near i ι x hx.full.bdd).trans hq)
  rw [← hθ, e]
  have h2 : lnorm ((lavg fun j => lconj (R.r j) (pad x)) - lavg fun j => lconj (R.r j) (R.quiet η x i)) ≤ θ :=
    lnorm_lavg_sub_le hθ0 fun j => by rw [← lconj_sub, lnorm_lconj, lnorm_sub_rev]; exact h
  have h3 := lnorm_drop_le (fun j => (R.full_quiet h0 h1 hx.full hx.symm i).lconj (R.r j)) i hcard
  rw [Fintype.card_fin] at h3
  have h4 := lnorm_sub_le (lavg fun j => lconj (R.r j) (pad x)) (lavg fun j => lconj (R.r j) (R.quiet η x i))
    (wcat (dropAmp i) fun j => lconj (R.r j) (R.quiet η x i))
  have h5 := lnorm_hidden_sub_le (both R.x) hY (R.full_drop_quiet h0 h1 hn hx.full hx.symm i)
  have h6 : lnorm (Hotel.hidden (both R.x) (lavg fun j => lconj (R.r j) (pad x)) - R.around η x i)
      ≤ 6 * (√(2 / n) + θ) := h5.trans (by linarith)
  have h7 := sc_lip (hx.lconj (R.r i)) (full_hidden (both R.x) hY) (R.full_around h0 h1 hn hN hx.full hx.symm i)
  have h8 := mul_le_mul_of_nonneg_left h6 (mul_nonneg zero_le_two (Nat.cast_nonneg (α := ℝ) d))
  linarith

/-- **The end of the argument.**  If a quiet list `x` scores at most `1/2` against `σᵉ V(x)`, then the mixture `v`
of the rooms scores at most a little more against `H(v)`.  And the checks hardly move `v`. -/
theorem painting_end (e : Bool) (hle : sc x a (cov (lconj (side R.u e) (R.view η x e))) ≤ d / 2) :
    ∃ (ν : Type) (_ : Fintype ν) (v : ν → Mat d) (b : ν → ℝ), IsOrth v b ∧
      (∀ k, lnorm (lconj (R.w k) v - v) ≤ η) ∧
      sc v b (cov (Hotel.hidden (both R.x) v)) ≤ d / 2 + d * (12 * (√(2 / n) + 2 * √η)) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  haveI : Nonempty (Fin N × Bool) := ⟨(⟨0, hN⟩, true)⟩
  have hn0 : ((Fintype.card (Fin n) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  -- one rule must serve all rooms
  rw [lconj_view] at hle
  have h2 := avg_le_sc_lavg hx fun i => lconj (R.r i)⁻¹ (R.around η x i)
  have h3 := fun i => R.sc_room h0 hη hn hN hd hx hq i
  -- the mixture of the rooms
  obtain ⟨Y, hY⟩ : ∃ Y, Y = lavg fun j => lconj (R.r j) x := ⟨_, rfl⟩
  obtain ⟨Y', hY'⟩ : ∃ Y', Y' = lavg fun j => lconj (R.r j) (pad x) := ⟨_, rfl⟩
  rw [← hY'] at h3
  have hYY : cov Y' = cov Y := by
    rw [hY, hY']; exact cov_lavg_congr fun j => cov_lconj_congr _ (cov_pad x)
  have hYf : Full Y := by rw [hY]; exact Full.lavg fun j => hx.full.lconj _
  have hYs : LSym Y := by rw [hY]; exact LSym.lavg fun j => hx.symm.lconj _
  obtain ⟨ν, _, v, b, hv, hvY⟩ := exists_orth hYs hYf
  obtain ⟨τ, _, w, c, hw, hwH⟩ := exists_orth (lsym_hidden_both R.x (hYs.congr hYY.symm))
    (full_hidden (both R.x) (full_of_cov hYY hYf))
  have h5 := sc_lavg_le_avg (fun k => hx.lconj (R.r k)) hv (hvY.trans (by rw [hY])) hw
  rw [hwH] at h5
  refine ⟨ν, inferInstance, v, b, hv, fun k => ?_, ?_⟩
  · -- the checks hardly move the mixture
    rw [lnorm_move_congr (R.w k) hvY, hY, lconj_lavg]
    exact lnorm_lavg_sub_le h0.le fun j => (R.check k j ι x hx.full.bdd).trans hq
  · rw [cov_hidden_congr (both R.x) (hvY.trans hYY.symm)]
    have h7 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun (k : Fin n) (_ : k ∈ Finset.univ) => h3 k)
      (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin n))))
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
      inv_mul_cancel_left₀ hn0] at h7
    linarith

end score

end Rooms

end

end LocallyIndicableNonsofic.Perfect
