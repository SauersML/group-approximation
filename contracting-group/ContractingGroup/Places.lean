/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ContractingGroup.Average
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Tactic.Common

/-!
# The places see orthogonal parts of a displacement

Let `F` be a finite commutative group and `U` a finite set of places, and let the functions from `U` to `F` act through a
homomorphism `θ` into a group `G`. For a place `u` let `proj π θ u` be the average over everything that `θ` can do at the
places other than `u`. It is a projection.

* `proj_const`: after this average, running `t` at all places looks like running `t` at the place `u` only.
* `sum_proj_le`: for different places the averages of the displacement `b (θ fun _ => t)` are orthogonal, so their squares
  add up to at most the square of the displacement.
-/

@[expose] public section

set_option autoImplicit false

open scoped InnerProductSpace

namespace ContractingGroup

/-! ### Places -/

section Places

variable {U : Type*} [DecidableEq U]

/-- `a` at the place `u`, and `1` at all other places. -/
def spot {M : Type*} [One M] (u : U) (a : M) : U → M := fun w => if w = u then a else 1

/-- Forget what `k` does at the place `u`. -/
def cut {M : Type*} [One M] (u : U) (k : U → M) : U → M := fun w => if w = u then 1 else k w

variable {F : Type*} [Group F]

theorem spot_mul (u : U) (a b : F) : spot u (a * b) = spot u a * spot u b := by
  funext w
  by_cases h : w = u <;> simp [spot, h]

theorem cut_mul (u : U) (k k' : U → F) : cut u k * cut u k' = cut u (k * k') := by
  funext w
  by_cases h : w = u <;> simp [cut, h]

theorem cut_inv (u : U) (k : U → F) : (cut u k)⁻¹ = cut u k⁻¹ := by
  funext w
  by_cases h : w = u <;> simp [cut, h]

theorem cut_mul_spot (u : U) (k : U → F) : cut u k * spot u (k u) = k := by
  funext w
  by_cases h : w = u <;> simp [cut, spot, h]

theorem cut_mul_const (u : U) (k : U → F) (t : F) :
    cut u k * (fun _ => t) = cut u (k * fun _ => t) * spot u t := by
  funext w
  by_cases h : w = u <;> simp [cut, spot, h]

theorem cut_spot {u u' : U} (h : u ≠ u') (a : F) : cut u' (spot u a) = spot u a := by
  funext w
  by_cases hw : w = u'
  · simp [cut, spot, hw, h.symm]
  · simp [cut, hw]

end Places

/-! ### The projection that forgets the other places -/

section Proj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {G : Type*} [Group G]
  (π : G →* (H ≃ₗᵢ[ℝ] H)) {U : Type*} [DecidableEq U] [Fintype U] {F : Type*} [CommGroup F] [Fintype F]
  (θ : (U → F) →* G)

/-- The average over everything that `θ` can do at the places other than `u`. -/
noncomputable def proj (u : U) : H →ₗ[ℝ] H := av π fun k : U → F => θ (cut u k)

theorem proj_cut (u : U) (c : U → F) (x : H) : π (θ (cut u c)) (proj π θ u x) = proj π θ u x := by
  refine av_absorb π (Equiv.mulLeft c) (fun k => ?_) x
  show θ (cut u c) * θ (cut u k) = θ (cut u (c * k))
  rw [← map_mul, cut_mul]

theorem proj_comm (u : U) (a : U → F) (x : H) : π (θ a) (proj π θ u x) = proj π θ u (π (θ a) x) := by
  refine av_comm π (fun k => ?_) x
  show θ a * θ (cut u k) = θ (cut u k) * θ a
  exact (map_mul θ a (cut u k)).symm.trans
    ((congrArg θ (mul_comm a (cut u k))).trans (map_mul θ (cut u k) a))

theorem proj_symm (u : U) (x y : H) : ⟪proj π θ u x, y⟫_ℝ = ⟪x, proj π θ u y⟫_ℝ := by
  refine av_symm π (Equiv.inv (U → F)) (fun k => ?_) x y
  show (θ (cut u k))⁻¹ = θ (cut u k⁻¹)
  rw [← map_inv, cut_inv]

theorem proj_idem (u : U) (x : H) : proj π θ u (proj π θ u x) = proj π θ u x :=
  av_fixed π fun k => proj_cut π θ u k x

/-- If `x` has no part that is fixed by everything `θ` can do, then the projections for two different places
send `x` to orthogonal vectors. -/
theorem proj_orth {x : H} (hx : ∑ a, π (θ a) x = 0) {u u' : U} (h : u ≠ u') :
    ⟪proj π θ u x, proj π θ u' x⟫_ℝ = 0 := by
  have key : ∀ a, π (θ a) (proj π θ u (proj π θ u' x)) = proj π θ u (proj π θ u' x) := by
    intro a
    have h1 : π (θ (spot u (a u))) (proj π θ u (proj π θ u' x)) = proj π θ u (proj π θ u' x) := by
      rw [proj_comm]
      have h2 := proj_cut π θ u' (spot u (a u)) x
      rw [cut_spot h] at h2
      rw [h2]
    calc π (θ a) (proj π θ u (proj π θ u' x))
        = π (θ (cut u a * spot u (a u))) (proj π θ u (proj π θ u' x)) := by rw [cut_mul_spot]
      _ = π (θ (cut u a)) (π (θ (spot u (a u))) (proj π θ u (proj π θ u' x))) := by rw [map_mul θ, act_mul]
      _ = proj π θ u (proj π θ u' x) := by rw [h1, proj_cut]
  have hs : ∑ a, π (θ a) (proj π θ u (proj π θ u' x)) = 0 := by
    calc ∑ a, π (θ a) (proj π θ u (proj π θ u' x)) = ∑ a, proj π θ u (proj π θ u' (π (θ a) x)) :=
          Finset.sum_congr rfl fun a _ => by rw [proj_comm, proj_comm]
      _ = proj π θ u (proj π θ u' (∑ a, π (θ a) x)) := by rw [map_sum, map_sum]
      _ = 0 := by rw [hx, map_zero, map_zero]
  have hz : proj π θ u (proj π θ u' x) = 0 := by
    rw [← avg_const (J := U → F) (proj π θ u (proj π θ u' x)),
      ← Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => key a, hs, smul_zero]
  rw [proj_symm, hz, inner_zero_right]

variable {π} {b : G → H} (hb : IsCocycle π b)

include hb

theorem act_cocycle (g h : G) : π g (b h) = b (g * h) - b g := by
  rw [hb g h, add_sub_cancel_left]

/-- Running `t` at all places leaves no part that is fixed by everything `θ` can do. -/
theorem sum_const (t : F) : ∑ a, π (θ a) (b (θ fun _ => t)) = 0 := by
  have h1 : ∀ a, π (θ a) (b (θ fun _ => t)) = b (θ (a * fun _ => t)) - b (θ a) := by
    intro a
    rw [act_cocycle hb, map_mul]
  have h2 : ∑ a, b (θ (a * fun _ => t)) = ∑ a, b (θ a) :=
    Equiv.sum_comp (Equiv.mulRight fun _ : U => t) fun a => b (θ a)
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_sub_distrib, h2, sub_self]

/-- After forgetting the other places, running `t` everywhere looks like running `t` at the place `u`. -/
theorem proj_const (u : U) (t : F) : proj π θ u (b (θ fun _ => t)) = proj π θ u (b (θ (spot u t))) := by
  have h1 : ∑ k, b (θ (cut u k * fun _ => t)) = ∑ k, b (θ (cut u k * spot u t)) := by
    rw [← Equiv.sum_comp (Equiv.mulRight fun _ : U => t) fun k => b (θ (cut u k * spot u t))]
    refine Finset.sum_congr rfl fun k _ => ?_
    show b (θ (cut u k * fun _ => t)) = b (θ (cut u (k * fun _ => t) * spot u t))
    rw [cut_mul_const]
  have h2 : ∀ a : U → F, ∑ k, π (θ (cut u k)) (b (θ a)) = ∑ k, b (θ (cut u k * a)) - ∑ k, b (θ (cut u k)) := by
    intro a
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [act_cocycle hb, map_mul]
  show (Fintype.card (U → F) : ℝ)⁻¹ • ∑ k, π (θ (cut u k)) (b (θ fun _ => t))
    = (Fintype.card (U → F) : ℝ)⁻¹ • ∑ k, π (θ (cut u k)) (b (θ (spot u t)))
  rw [h2, h2, h1]

/-- The squares of the parts at the single places add up to at most the square of the whole. -/
theorem sum_proj_le (t : F) :
    ∑ u, ‖proj π θ u (b (θ fun _ => t))‖ ^ 2 ≤ ‖b (θ fun _ => t)‖ ^ 2 := by
  refine bessel _ _ (fun u => ?_) fun u u' h => proj_orth π θ (sum_const θ hb t) h
  rw [← real_inner_self_eq_norm_sq, proj_symm π θ u _ (proj π θ u _), proj_idem, ← proj_symm]

end Proj

end ContractingGroup
