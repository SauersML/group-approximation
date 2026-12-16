/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ContractingGroup.Places
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One of many copies is calmer

Let a group `G` act on a real inner product space by affine isometries `x ↦ π g x + b g`. Let `G` contain commuting copies
of finitely many elements of finite order, one copy of each for every place `u` of a finite set `U`. Suppose that the
element that runs one of them at all places at once moves the point `0` by at most `R E`, and that every product of its
copies moves `0` by at most `L E`.

`calm_copy`: if there are at least `16 |I| R ^ 2` places, where `|I|` is the number of the elements, then there are a place
`u` and a point `y` such that the copies of all elements at the place `u` move `y` by at most `E / 2`. The distance from `0`
to `y` is at most `m L E`, for any `m` with `16 |I| L ^ 2 ≤ 2 m + 1`.

*The proof.* For one of the elements let `proj u` be the average over everything that its copies can do at the places other
than `u`, and let `T` be the average of these projections over all elements. Take the same average of the affine
isometries, and apply it `m` times to the point `0`; this gives `y` (`walk`). The copy `σ` of an element at the place `u`
commutes with everything at the other places. So it moves `y` by `T ^ m (b σ)`, where `b σ` is what it did to `0`
(`move_walk`). The part of `b σ` that `proj u` kills nearly disappears (`family_gap'`). The part that it keeps is the
share of the place `u` in what running the element everywhere does (`proj_const`). These shares are orthogonal for
different places, so at one of many places they are short (`sum_proj_le`).
-/

@[expose] public section

set_option autoImplicit false

open scoped InnerProductSpace

namespace ContractingGroup

section Calm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {G : Type*} [Group G]
  {π : G →* (H ≃ₗᵢ[ℝ] H)} {b : G → H} (hb : IsCocycle π b)

/-- Start at `0` and take averages `n` times. -/
noncomputable def walk {J : Type*} [Fintype J] (π : G →* (H ≃ₗᵢ[ℝ] H)) (b : G → H) (g : J → G) : ℕ → H
  | 0 => 0
  | n + 1 => av π g (walk π b g n) + (Fintype.card J : ℝ)⁻¹ • ∑ j, b (g j)

theorem norm_walk_le {J : Type*} [Fintype J] [Nonempty J] {g : J → G} {r : ℝ} (h : ∀ j, ‖b (g j)‖ ≤ r) (n : ℕ) :
    ‖walk π b g n‖ ≤ n * r := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    have h1 : ‖walk π b g (n + 1)‖ ≤ ‖av π g (walk π b g n)‖ + ‖(Fintype.card J : ℝ)⁻¹ • ∑ j, b (g j)‖ := by
      simp only [walk]
      exact norm_add_le _ _
    have h2 := norm_av_le π g (walk π b g n)
    have h3 := norm_avg_le h
    push_cast
    linarith

include hb

/-- If `σ` commutes with all `g j`, then it moves the point `walk n` by `T ^ n (b σ)`, where `T` is the average
of the `g j`. -/
theorem move_walk {J : Type*} [Fintype J] [Nonempty J] {g : J → G} {σ : G} (h : ∀ j, σ * g j = g j * σ) (n : ℕ) :
    b σ + π σ (walk π b g n) - walk π b g n = (av π g)^[n] (b σ) := by
  have h1 : av π g (b σ)
      = b σ + π σ ((Fintype.card J : ℝ)⁻¹ • ∑ j, b (g j)) - (Fintype.card J : ℝ)⁻¹ • ∑ j, b (g j) := by
    have h2 : ∑ j, π (g j) (b σ) = ∑ _j : J, b σ + π σ (∑ j, b (g j)) - ∑ j, b (g j) := by
      rw [map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [act_cocycle hb (g j) σ, ← h j, hb σ (g j)]
    rw [av_apply, h2, smul_sub, smul_add, avg_const, (π σ).map_smul]
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, map_sub, map_add, h1, ← av_comm π h]
    simp only [walk, map_add]
    abel

variable {U : Type*} [DecidableEq U] [Fintype U] [Nonempty U] {F : Type*} [CommGroup F] [Fintype F]
  {I : Type*} [Fintype I] [Nonempty I]

/-- **One of many copies is calmer.** `θ i` runs copies of the `i`-th element at the places in `U`; the element
itself is `t` in all cases. What `θ i` does at one place commutes with what `θ i'` does at other places. If
`θ i` moves `0` by at most `R E` when it runs `t` at all places, and by at most `L E` whatever it runs, and if there
are at least `16 |I| R ^ 2` places, then there is a place `u` such that all `θ i (spot u t)` move a common point `y`
by at most `E / 2`. The distance from `0` to `y` is at most `m L E`, for any `m` with `16 |I| L ^ 2 ≤ 2 m + 1`. -/
theorem calm_copy (θ : I → (U → F) →* G) (t : F)
    (hc : ∀ i i' u a k, θ i (spot u a) * θ i' (cut u k) = θ i' (cut u k) * θ i (spot u a))
    {m : ℕ} {L R E : ℝ} (hE : 0 ≤ E) (hm : 16 * Fintype.card I * L ^ 2 ≤ 2 * (m : ℝ) + 1)
    (hU : 16 * Fintype.card I * R ^ 2 ≤ Fintype.card U) (hD : ∀ i, ‖b (θ i fun _ => t)‖ ≤ R * E)
    (hL : ∀ i k, ‖b (θ i k)‖ ≤ L * E) :
    ∃ u : U, ∃ y : H, ‖y‖ ≤ m * (L * E) ∧
      ∀ i, ‖b (θ i (spot u t)) + π (θ i (spot u t)) y - y‖ ≤ E / 2 := by
  have hI : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  -- the place `u`
  obtain ⟨u, -, hu⟩ : ∃ u ∈ (Finset.univ : Finset U),
      ∑ i, ‖proj π (θ i) u (b (θ i fun _ => t))‖ ^ 2 ≤ (E / 4) ^ 2 := by
    refine Finset.exists_le_of_sum_le Finset.univ_nonempty ?_
    calc ∑ u, ∑ i, ‖proj π (θ i) u (b (θ i fun _ => t))‖ ^ 2
        = ∑ i, ∑ u, ‖proj π (θ i) u (b (θ i fun _ => t))‖ ^ 2 := Finset.sum_comm
      _ ≤ ∑ _i : I, (R * E) ^ 2 := Finset.sum_le_sum fun i _ =>
          (sum_proj_le (θ i) hb t).trans (pow_le_pow_left₀ (norm_nonneg _) (hD i) 2)
      _ = 16 * Fintype.card I * R ^ 2 * (E / 4) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ ≤ Fintype.card U * (E / 4) ^ 2 := mul_le_mul_of_nonneg_right hU (sq_nonneg _)
      _ = ∑ _u : U, (E / 4) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- the average over all `i` and over the other places
  let g : I × (U → F) → G := fun j => θ j.1 (cut u j.2)
  have hT : ∀ x, (Fintype.card I : ℝ) • av π g x = ∑ i, proj π (θ i) u x := by
    intro x
    rw [av_apply, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, smul_smul, mul_inv,
      mul_inv_cancel_left₀ hI, Finset.smul_sum]
    rfl
  have hsym : ∀ x y, ⟪av π g x, y⟫_ℝ = ⟪x, av π g y⟫_ℝ := by
    intro x y
    refine av_symm π ((Equiv.refl I).prodCongr (Equiv.inv (U → F))) (fun j : I × (U → F) => ?_) x y
    show (θ j.1 (cut u j.2))⁻¹ = θ j.1 (cut u j.2⁻¹)
    rw [← map_inv, cut_inv]
  refine ⟨u, walk π b g m, norm_walk_le (g := g) (fun j => hL j.1 (cut u j.2)) m, fun i => ?_⟩
  rw [move_walk hb (g := g) (fun j => hc i j.1 u t j.2) m]
  -- the part that the projection kills
  have h1 : ‖(av π g)^[m] (b (θ i (spot u t)) - proj π (θ i) u (b (θ i (spot u t))))‖ ≤ E / 4 := by
    refine le_of_sq_le (by positivity) (le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 1))
    calc (2 * (m : ℝ) + 1) * ‖(av π g)^[m] (b (θ i (spot u t)) - proj π (θ i) u (b (θ i (spot u t))))‖ ^ 2
        ≤ Fintype.card I * ‖b (θ i (spot u t))‖ ^ 2 :=
          family_gap' (p := fun i => proj π (θ i) u) (fun i => proj_symm π (θ i) u)
            (fun i => proj_idem π (θ i) u) hT hsym m i _
      _ ≤ Fintype.card I * (L * E) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hL i _) 2) (Nat.cast_nonneg _)
      _ = 16 * Fintype.card I * L ^ 2 * (E / 4) ^ 2 := by ring
      _ ≤ (2 * (m : ℝ) + 1) * (E / 4) ^ 2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
  -- the part that the projection keeps
  have h2 : ‖(av π g)^[m] (proj π (θ i) u (b (θ i (spot u t))))‖ ≤ E / 4 := by
    refine (norm_iter_le (norm_av_le π g) m _).trans (le_of_sq_le (by positivity) ?_)
    rw [← proj_const (θ i) hb u t]
    exact (Finset.single_le_sum (f := fun i => ‖proj π (θ i) u (b (θ i fun _ => t))‖ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans hu
  have h3 := norm_add_le ((av π g)^[m] (b (θ i (spot u t)) - proj π (θ i) u (b (θ i (spot u t)))))
    ((av π g)^[m] (proj π (θ i) u (b (θ i (spot u t)))))
  rw [iter_sub, sub_add_cancel, ← iter_sub] at h3
  linarith

end Calm

end ContractingGroup
