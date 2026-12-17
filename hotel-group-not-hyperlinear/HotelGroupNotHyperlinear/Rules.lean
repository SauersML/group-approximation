/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import HotelGroupNotHyperlinear.Matrices
public import HotelGroupNotHyperlinear.Games
public import HotelGroupNotHyperlinear.Hotel

/-!
# Definitions

This file has only definitions.

* `ManyRooms S G n`: what the proof uses about the group, with the rooms `1, …, n`;
* `Family g α h l Z`: a full list of matrices whose members have generations.  The members come in pairs `u`, `u*` of the same
  generation, late generations are thin, and the programs move the list by at most `α`;
* `SilentRooms S d n η C ε`: what one good model of the group delivers, if it sends `c` near `-1`.  For each room `i` there is
  one average that makes the room silent for all bounded lists.

Two lists play the game `Labels.duel`: the members `v` of `X` and `u` of `Z` are drawn with probability `|(σ u) v|²`, the later
generation wins, and `duel` is how much more often `Z` wins than `X`.

Here a generation is a number from `0` to a highest number `M`.  A child of parents of the generation `M` stays in the
generation `M`.  As late generations are thin, this costs as little as we like if `M` is large enough for the size `d`.
-/

@[expose] public section

-- Some terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

set_option autoImplicit false

open scoped Matrix

namespace HotelGroupNotHyperlinear.Proof.Silent

open Labels

/-! ### The group -/

/-- **The rules.**  Room `i + 1` of the hotel belongs to the number `i : Fin n`.  The swap `p i` exchanges the store with this
room, and `σ` exchanges the store with the whole hotel.  So `Unseen.copyBy σ (p i) (s t)` runs the program `s t` in room `i + 1`
alone. -/
structure ManyRooms (S G : Type) [Group G] (n : ℕ) where
  /-- the programs -/
  s : S → G
  /-- `corr k t` runs `s t` in the rooms `k, k + 1, k + 2, …` -/
  corr : ℕ → S → G
  /-- the step to the next room -/
  τ : G
  /-- the swap of the store with the whole hotel -/
  σ : G
  /-- the swap of the store with room `i + 1` -/
  p : Fin n → G
  /-- the check of room `0` -/
  z : G
  /-- the switch of a lamp in room `0` -/
  x : G
  /-- the move that turns the coin -/
  c : G
  corr_mem : ∀ k t, corr k t ∈ Subgroup.closure (Set.range s)
  τ_mem : τ ∈ Subgroup.closure (Set.range s)
  z_mem : z ∈ Subgroup.closure (Set.range s)
  corr_sq : ∀ k t, corr k t * corr k t = 1
  σ_sq : σ * σ = 1
  p_sq : ∀ i, p i * p i = 1
  z_sq : z * z = 1
  x_sq : x * x = 1
  c_sq : c * c = 1
  /-- one room further on -/
  corr_succ : ∀ k t, corr (k + 1) t = τ * corr k t * τ⁻¹
  /-- all rooms from `i + 1` on are room `i + 1` and the rooms from `i + 2` on -/
  corr_mul : ∀ (i : Fin n) t, corr ((i : ℕ) + 1) t * corr ((i : ℕ) + 2) t = Unseen.copyBy σ (p i) (s t)
  /-- different rooms know nothing of each other -/
  room_comm : ∀ (i : Fin n) t t', Commute (Unseen.copyBy σ (p i) (s t)) (corr ((i : ℕ) + 2) t')
  room_comm_p : ∀ i j, i ≠ j → ∀ t, Commute (Unseen.copyBy σ (p i) (s t)) (p j)
  room_comm_z : ∀ i t, Commute (Unseen.copyBy σ (p i) (s t)) z
  room_comm_x : ∀ i t, Commute (Unseen.copyBy σ (p i) (s t)) x
  z_comm_p : ∀ i, Commute z (p i)
  /-- the lamp is noticed -/
  notice : z * x = c * (x * z)
  c_comm : ∀ g, Commute c g

/-! ### Families -/

section Families

variable {d M : ℕ} {S ι : Type*} [Fintype S] [Fintype ι]

/-- The weight of a member of the generation `a` in the condition "thin" for the generations from `m` on. -/
noncomputable def thinWeight (h : ℝ) (m : ℕ) (a : Fin (M + 1)) : ℝ := if m ≤ (a : ℕ) then ((1 - h) ^ m)⁻¹ else 0

/-- **Late generations are thin:** `∑ |⟨u, r⟩|² ≤ (1 - h) ^ m |r|²` for all `m ≥ 1` and all matrices `r`, where `u` runs through
the members of the generations from `m` on. -/
def Thin (h : ℝ) (l : ι → Fin (M + 1)) (Z : ι → Mat d) : Prop :=
  ∀ m : ℕ, 1 ≤ m → Honest Z fun i => thinWeight h m (l i)

/-- **A quiet family.**  `g` are the matrices of the programs, and `l i` is the generation of the member `Z i`. -/
structure Family (g : S → UMat d) (α h : ℝ) (l : ι → Fin (M + 1)) (Z : ι → Mat d) : Prop where
  full : Full Z
  /-- the members come in pairs `u`, `u*` of the same generation -/
  pairs : ∃ e : ι ≃ ι, ∀ i, Z (e i) = (Z i)ᴴ ∧ l (e i) = l i
  thin : Thin h l Z
  /-- the programs hardly move the list -/
  still : energy g Z ≤ α

end Families

/-! ### Good models -/

/-- **What one good model delivers.**  Room `i + 1` of the hotel belongs to the number `i : Fin n`. -/
structure SilentRooms (S : Type) [Fintype S] (d n : ℕ) (η C ε : ℝ) where
  /-- the programs -/
  g : S → UMat d
  /-- the swap `σ` -/
  u : UMat d
  /-- the swaps `p i` -/
  r : Fin n → UMat d
  /-- the programs in one room alone -/
  c : Fin n → S → UMat d
  /-- the check of room `0` -/
  w : UMat d
  /-- the switch of a lamp in room `0` -/
  x : UMat d
  /-- the averages -/
  L : Fin n → Mat d →ₗ[ℂ] Mat d
  u_sq : u * u = 1
  r_sq : ∀ i, r i * r i = 1
  w_sq : w * w = 1
  x_sq : x * x = 1
  L_star : ∀ i m, (L i m)ᴴ = L i mᴴ
  L_bdd : ∀ i (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → Bdd fun j => L i (Z j)
  L_honest : ∀ i (ι : Type) [Fintype ι] (Z : ι → Mat d) (v : ι → ℝ), (∀ k, 0 ≤ v k) → Honest Z v →
    Honest (fun k => L i (Z k)) v
  /-- the averages hardly change a quiet list -/
  near : ∀ i (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z → lnorm ((fun j => L i (Z j)) - Z) ≤ C * energy g Z + ε
  /-- **the room is silent** -/
  silent : ∀ i (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z →
    energy (c i) (fun j => L i (Z j)) ≤ η * energy g Z + ε
  /-- a program, seen through `σ p i`, does to what hangs in another room what its copy in room `i` does -/
  hang : ∀ i j, j ≠ i → ∀ (t : S) (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z →
    lnorm (lconj ((u * r i)⁻¹ * g t * (u * r i)) (lconj (r j) Z) - lconj (r j) Z) ≤ lnorm (lconj (c i t) Z - Z) + ε
  /-- a program, seen through `σ p i`, does not notice the check -/
  blind_w : ∀ i t, mnorm (((((u * r i)⁻¹ * g t * (u * r i)) * w * ((u * r i)⁻¹ * g t * (u * r i))⁻¹ : UMat d)
    : Mat d) - (w : Mat d)) ≤ ε
  /-- nor the lamp -/
  blind_x : ∀ i t, mnorm (((((u * r i)⁻¹ * g t * (u * r i)) * x * ((u * r i)⁻¹ * g t * (u * r i))⁻¹ : UMat d)
    : Mat d) - (x : Mat d)) ≤ ε
  /-- the check hardly moves what hangs in the rooms, if it is quiet -/
  check : ∀ i (ι : Type) [Fintype ι] (Z : ι → Mat d), Bdd Z →
    lnorm (lconj w (lconj (r i) Z) - lconj (r i) Z) ≤ C * energy g Z + ε
  /-- the check notices the lamp -/
  notice : mnorm (((w * x * w⁻¹ : UMat d) : Mat d) + (x : Mat d)) ≤ ε

end HotelGroupNotHyperlinear.Proof.Silent
