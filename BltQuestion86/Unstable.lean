/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BltQuestion86.Grp
public import BltQuestion86.Dist

/-!
# `G` is not permutation stable

Forgetting the second coordinate of the lamps, and all but the `k`-th coordinate of the centre, gives
maps `ff k` from `G` to finite groups that are multiplicative on any given finite set for large `k`.
They kill `e` and not `gg 0`. A true action of `G` on `n` points in which `e` moves few points cannot
do this: some `gg k` acts trivially, and `gg 0 - gg k` is a commutator with `e`, so `gg 0` moves at
most twice as many points as `e`.
-/

@[expose] public section

set_option autoImplicit false

namespace BltQuestion86

open Finsupp Filter

/-- The form of the finite group of level `k`. -/
noncomputable def psi (k : ℕ) (c : ZMod (aa (k + 1))) : ZMod 2 →+ ZMod 2 →+ ZMod 2 :=
  AddMonoidHom.mk' (fun u => AddMonoidHom.mk' (fun v => u * v * bb k ((c.val : ℕ) : ℤ))
      fun v v' => by ring)
    fun u u' => AddMonoidHom.ext fun v => by
      change (u + u') * v * bb k ((c.val : ℕ) : ℤ) =
        u * v * bb k ((c.val : ℕ) : ℤ) + u' * v * bb k ((c.val : ℕ) : ℤ)
      ring

theorem psi_intCast (k : ℕ) (n : ℤ) (u v : ZMod 2) :
    psi k (n : ZMod (aa (k + 1))) u v = u * v * bb k n := by
  have h : bb k (((n : ZMod (aa (k + 1))).val : ℕ) : ℤ) = bb k n :=
    bb_congr ⟨-(n / (aa (k + 1) : ℤ)), by rw [ZMod.val_intCast, Int.emod_def]; ring⟩
  change u * v * bb k (((n : ZMod (aa (k + 1))).val : ℕ) : ℤ) = u * v * bb k n
  rw [h]

/-- The lamps of the finite group of level `k`. -/
noncomputable def pr (k : ℕ) : (ℤ →₀ VV) →+ (ZMod (aa (k + 1)) →₀ ZMod 2) :=
  push (Int.castAddHom (ZMod (aa (k + 1)))) (AddMonoidHom.fst (ZMod 2) (ZMod 2))

/-- The maps from `G` to finite groups. -/
noncomputable def ff (k : ℕ) (p : G) : E (psi k) :=
  ⟨pr k p.x, co k p.z, ((p.i : ℤ) : ZMod (aa (k + 1)))⟩

theorem beta_ff (x y : ℤ →₀ VV) :
    ∀ᶠ k in atTop, co k (beta ph x y) = beta (psi k) (pr k x) (pr k y) := by
  induction x using Finsupp.induction_linear with
  | zero => exact Eventually.of_forall fun k => by simp only [map_zero, AddMonoidHom.zero_apply]
  | add x x' h h' =>
    filter_upwards [h, h'] with k h1 h2
    simp only [map_add, AddMonoidHom.add_apply, h1, h2]
  | single a v =>
    induction y using Finsupp.induction_linear with
    | zero => exact Eventually.of_forall fun k => by simp only [map_zero]
    | add y y' h h' =>
      filter_upwards [h, h'] with k h1 h2
      simp only [map_add, h1, h2]
    | single b w =>
      filter_upwards [eventually_ge_atTop (-(b - a)).natAbs] with k hk
      have e : (Int.castAddHom (ZMod (aa (k + 1))) b) - (Int.castAddHom (ZMod (aa (k + 1))) a) =
          ((b - a : ℤ) : ZMod (aa (k + 1))) := (Int.cast_sub b a).symm
      rw [beta_single, co_ph, th_eventually _ hk, mul_zero, add_zero, pr, push_single, push_single,
        beta_single, e, psi_intCast]
      rfl

theorem ff_mul (p q : G) : ∀ᶠ k in atTop, ff k (p * q) = ff k p * ff k q := by
  filter_upwards [beta_ff p.x (sh p.i q.x)] with k hk
  have hsh : pr k (sh p.i q.x) = sh ((p.i : ℤ) : ZMod (aa (k + 1))) (pr k q.x) := push_sh _ _ _ _
  apply E.ext
  · change pr k (p.x + sh p.i q.x) = pr k p.x + sh ((p.i : ℤ) : ZMod (aa (k + 1))) (pr k q.x)
    rw [map_add, hsh]
  · change co k (p.z + q.z + beta ph p.x (sh p.i q.x)) =
      co k p.z + co k q.z +
        beta (psi k) (pr k p.x) (sh ((p.i : ℤ) : ZMod (aa (k + 1))) (pr k q.x))
    rw [map_add, map_add, hk, hsh]
  · exact Int.cast_add _ _

theorem ff_one (k : ℕ) : ff k 1 = 1 := E.ext (map_zero _) (map_zero _) Int.cast_zero

theorem ff_ee (k : ℕ) : ff k ee = 1 := by
  refine E.ext ?_ (map_zero _) Int.cast_zero
  change push (Int.castAddHom (ZMod (aa (k + 1)))) (AddMonoidHom.fst (ZMod 2) (ZMod 2))
    (single 0 (0, 1)) = 0
  rw [push_single]
  exact Finsupp.single_zero _

theorem ff_gg_ne (k : ℕ) : ff k (E.cz (gg 0)) ≠ 1 := fun h => by
  have h1 : co k (gg 0) = 0 := congrArg E.z h
  rw [co_gg, ite_eq_left (Nat.zero_le k)] at h1
  exact one_ne_zero h1

/-- On a given word, for large `k`, the maps `ff k` behave like a homomorphism. -/
theorem ff_lift {m : ℕ} (π : FreeGroup (Fin m) →* G) (w : FreeGroup (Fin m)) :
    ∀ᶠ k in atTop, FreeGroup.lift (fun i => ff k (π (FreeGroup.of i))) w = ff k (π w) := by
  induction w using FreeGroup.induction_on with
  | one => exact Eventually.of_forall fun k => by rw [map_one, map_one, ff_one]
  | of i => exact Eventually.of_forall fun k => by rw [FreeGroup.lift_apply_of]
  | inv_of i h =>
    filter_upwards [h, ff_mul (π (FreeGroup.of i))⁻¹ (π (FreeGroup.of i))] with k h1 h2
    rw [inv_mul_cancel, ff_one] at h2
    rw [map_inv, map_inv, h1]
    exact (eq_inv_of_mul_eq_one_left h2.symm).symm
  | mul x y hx hy =>
    filter_upwards [hx, hy, ff_mul (π x) (π y)] with k h1 h2 h3
    rw [map_mul, h1, h2, map_mul, h3]

/-- In an action of `G` on `n` points the element `gg 0` moves at most twice as many points as
`e`. -/
theorem action_bound {n : ℕ} (ψ : G →* Equiv.Perm (Fin n)) :
    permDist (ψ (E.cz (gg 0))) 1 ≤ 2 * permDist (ψ ee) 1 := by
  obtain ⟨k, hk0, hk⟩ : ∃ k : ℕ, 0 < k ∧ ∀ σ : Equiv.Perm (Fin n), σ ^ k = 1 :=
    ⟨Nat.card (Equiv.Perm (Fin n)), Nat.card_pos, fun _ => pow_card_eq_one'⟩
  -- some `gg k` acts trivially
  have h1 : ψ (E.tp 1 ^ (aa k : ℤ)) = 1 := by
    obtain ⟨c, hc⟩ := dvd_aa hk0 le_rfl
    rw [map_zpow, zpow_natCast, hc, pow_mul, hk, one_pow]
  have hu : (E.tp 1 ^ (aa k : ℤ) : G).i = aa k := by
    rw [E.tp_zpow, E.tp_i, smul_eq_mul, mul_one]
  have h2 : ψ (E.cz (gg k)) = 1 := by
    rw [← gg_comm k hu]
    simp only [map_mul, map_inv, h1, one_mul, inv_one, mul_one, mul_inv_cancel_right,
      mul_inv_cancel]
  -- `gg 0 - gg k` is a commutator with `e`
  let y : G := ⟨∑ l ∈ Finset.range k, single (rr l : ℤ) (1, 0), 0, 0⟩
  have h3 : y * ee * y⁻¹ * ee⁻¹ = E.cz (gg 0 - gg k) := by
    rw [E.comm_eq (p := y) (q := ee) rfl rfl]
    exact congrArg E.cz (comm_ee k)
  have h4 : (E.cz (gg 0) : G) = y * ee * y⁻¹ * ee⁻¹ * E.cz (gg k) := by
    rw [h3, ← E.cz_add, sub_add_cancel]
  have h5 : ψ (E.cz (gg 0)) = ψ y * ψ ee * (ψ y)⁻¹ * (ψ ee)⁻¹ := by
    rw [h4, map_mul, h2, mul_one]
    simp only [map_mul, map_inv]
  have h6 := permDist_mul_le (ψ y * ψ ee * (ψ y)⁻¹) 1 (ψ ee)⁻¹ 1⁻¹
  rw [permDist_conj_one, permDist_inv, inv_one, mul_one] at h6
  rw [h5]
  linarith

/-- `G` is not permutation stable. -/
theorem not_isPermutationStable_G : ¬ IsPermutationStable G := by
  classical
  rintro ⟨m, π, hπ, hstab⟩
  obtain ⟨we, hwe⟩ := hπ ee
  obtain ⟨wg, hwg⟩ := hπ (E.cz (gg 0))
  obtain ⟨Ce, hCe, hLe⟩ := exists_lipschitz we
  obtain ⟨Cg, hCg, hLg⟩ := exists_lipschitz wg
  have hpos : 0 < Cg + 2 * Ce + 1 := by linarith
  obtain ⟨δ, hδ, E₀, hE₀, h⟩ := hstab (1 / (Cg + 2 * Ce + 1)) (one_div_pos.2 hpos)
  obtain ⟨k, hk⟩ := ((Filter.eventually_all_finset (insert we (insert wg E₀))).2
    fun w _ => ff_lift π w).exists
  haveI : Finite (E (psi k)) := E.finite_E
  obtain ⟨n, ρ, hρ⟩ := exists_regular (E (psi k))
  let σ : Fin m → Equiv.Perm (Fin n) := fun i => ρ (ff k (π (FreeGroup.of i)))
  have hσ : ∀ w ∈ insert we (insert wg E₀), FreeGroup.lift σ w = ρ (ff k (π w)) := by
    intro w hw
    rw [← hk w hw]
    have e : FreeGroup.lift σ =
        ρ.comp (FreeGroup.lift fun i => ff k (π (FreeGroup.of i))) :=
      FreeGroup.ext_hom _ _ fun i => by
        rw [FreeGroup.lift_apply_of, MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    rw [e, MonoidHom.comp_apply]
  obtain ⟨τ, hτ, hd⟩ := h n σ (by
    rw [Finset.sum_eq_zero fun w hw => ?_]
    · exact hδ.le
    · rw [hσ w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw)), hE₀ w hw, ff_one, map_one,
        permDist_self])
  obtain ⟨ψ, hψ⟩ := exists_hom π hπ τ hτ
  have h1 : permDist (ψ ee) 1 ≤ Ce * (1 / (Cg + 2 * Ce + 1)) := by
    have h2 := (hLe n σ τ).trans (mul_le_mul_of_nonneg_left hd hCe)
    rwa [hσ we (Finset.mem_insert_self _ _), hwe, ff_ee, map_one, ← hψ, hwe, permDist_comm] at h2
  have h3 : permDist (ρ (ff k (E.cz (gg 0)))) (ψ (E.cz (gg 0))) ≤
      Cg * (1 / (Cg + 2 * Ce + 1)) := by
    have h2 := (hLg n σ τ).trans (mul_le_mul_of_nonneg_left hd hCg)
    rwa [hσ wg (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hwg, ← hψ, hwg] at h2
  have h4 := permDist_triangle (ρ (ff k (E.cz (gg 0)))) (ψ (E.cz (gg 0))) 1
  rw [hρ _ (ff_gg_ne k)] at h4
  have h5 := action_bound ψ
  have h6 : (Cg + 2 * Ce + 1) * (1 / (Cg + 2 * Ce + 1)) = 1 := mul_one_div_cancel hpos.ne'
  have h7 : 0 < 1 / (Cg + 2 * Ce + 1) := one_div_pos.2 hpos
  nlinarith

end BltQuestion86
