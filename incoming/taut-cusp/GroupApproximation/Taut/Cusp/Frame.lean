import GroupApproximation.Taut.Cusp.Small
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Order.Compact

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Groups of rank one, as far as the cusps of their lattices need them

`Horo G` and `CuspFrame G` collect what is used of the isometry group `G` of a hyperbolic space
over the real or complex numbers, the quaternions or the octonions, to describe the cusps of its
lattices:

* the stabiliser `P` of a point at infinity, a one-parameter group `a` of translations in it, and a
  compact set `K` with `G = P K`;
* the level `lev : P → ℝ`, a homomorphism with `lev (a s) = s`. Its kernel `flat` is the group of
  the elements that keep the horospheres;
* a function `gauge` on `flat`, subadditive and proper, that is multiplied by `exp (-s)` under
  conjugation by `a s`. Up to constants it is the length of Carnot and Carathéodory: every element
  of `flat` is a product of at most `C (1 + gauge)` elements of gauge at most 1;
* the distance `size` to `1` in a linear representation, see the file `Small`. On the way out it
  does not decrease, for the elements of `P`, up to the constant `grow`;
* facts on `Wild` elements, those whose powers leave every compact set. They fix a point at
  infinity; what commutes with a wild element of `P` is in `P`; a wild element of `flat` fixes only
  one point.

This file has the rules that follow at once, and the estimate `gauge_pow_le` for the powers of an
element with positive level.
-/

open Filter Set Topology

namespace GroupApproximation.Taut.Cusp

/-- The powers of `α` leave every compact set. -/
def Wild {G : Type*} [Group G] [TopologicalSpace G] (α : G) : Prop :=
  ∀ C : Set G, IsCompact C → ∃ k : ℤ, α ^ k ∉ C

/-- The stabiliser of a point at infinity in a group of rank one, with its horospheres. -/
structure Horo (G : Type*) [Group G] [TopologicalSpace G] where
  /-- the stabiliser of a point at infinity -/
  P : Subgroup G
  /-- a compact set that moves this point to every other -/
  K : Set G
  /-- the translations -/
  a : ℝ → G
  /-- the level -/
  lev : G → ℝ
  /-- the length on the horosphere -/
  gauge : G → ℝ
  isClosed_P : IsClosed (P : Set G)
  isCompact_K : IsCompact K
  exists_mul : ∀ g, ∃ p ∈ P, ∃ k ∈ K, g = p * k
  continuous_a : Continuous a
  a_add : ∀ s t, a (s + t) = a s * a t
  a_mem : ∀ s, a s ∈ P
  lev_a : ∀ s, lev (a s) = s
  lev_mul : ∀ p ∈ P, ∀ q ∈ P, lev (p * q) = lev p + lev q
  continuousOn_lev : ContinuousOn lev P
  gauge_nonneg : ∀ u, 0 ≤ gauge u
  gauge_mul : ∀ u ∈ P, lev u = 0 → ∀ v ∈ P, lev v = 0 → gauge (u * v) ≤ gauge u + gauge v
  gauge_inv : ∀ u ∈ P, lev u = 0 → gauge u⁻¹ = gauge u
  gauge_conj : ∀ u ∈ P, lev u = 0 → ∀ s, gauge (a s * u * a (-s)) = Real.exp (-s) * gauge u
  isCompact_gauge : ∀ R, IsCompact {u | (u ∈ P ∧ lev u = 0) ∧ gauge u ≤ R}
  exists_gauge_le : ∀ C, IsCompact C → ∃ R, ∀ u ∈ C, u ∈ P → lev u = 0 → gauge u ≤ R
  exists_list : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ P, lev u = 0 → ∃ l : List G,
    (l.length : ℝ) ≤ C * (1 + gauge u) ∧ (∀ v ∈ l, (v ∈ P ∧ lev v = 0) ∧ gauge v ≤ 1) ∧ l.prod = u

/-- The data of a group of rank one that are used for the cusps of its lattices. -/
structure CuspFrame (G : Type*) [Group G] [TopologicalSpace G] extends Horo G where
  /-- the distance to `1` in a linear representation -/
  size : G → ℝ
  /-- the bound for the size of short elements -/
  ε : ℝ
  /-- the constant in the growth of the size along the translations -/
  grow : ℝ
  isSize : IsSize size ε
  size_one : size 1 = 0
  continuous_size : Continuous size
  isCompact_size : ∀ R, IsCompact {g | size g ≤ R}
  one_le_grow : 1 ≤ grow
  size_le : ∀ p ∈ P, ∀ s, 0 ≤ s → size p ≤ grow * size (a (-s) * p * a s)
  exists_fix : ∀ α, Wild α → ∃ g, g⁻¹ * α * g ∈ P
  centre : ∀ α ∈ P, Wild α → ∀ β, β * α = α * β → β ∈ P
  unique : ∀ α ∈ P, lev α = 0 → Wild α → ∀ g, g⁻¹ * α * g ∈ P → g ∈ P
  exists_escape : ∃ L : Set G, IsCompact L ∧ (∀ l ∈ L, l ∈ P) ∧ ∀ F : Set G, F.Countable →
    (∀ γ ∈ F, γ ∈ P ∧ Wild γ) →
      ∃ l ∈ L, ∀ γ ∈ F, Tendsto (fun s => size (a (-s) * (l⁻¹ * γ * l) * a s)) atTop atTop

variable {G : Type*} [Group G] [TopologicalSpace G]

theorem conj_zpow' (g α : G) (k : ℤ) : (g⁻¹ * α * g) ^ k = g⁻¹ * α ^ k * g := by
  have h := conj_zpow (i := k) (a := g⁻¹) (b := α)
  rwa [inv_inv] at h

theorem Wild.conj [IsTopologicalGroup G] {α : G} (h : Wild α) (g : G) : Wild (g⁻¹ * α * g) := by
  intro C hC
  obtain ⟨k, hk⟩ := h ((fun x => g * x * g⁻¹) '' C)
    (hC.image ((continuous_const.mul continuous_id).mul continuous_const))
  refine ⟨k, fun h1 => hk ⟨_, h1, ?_⟩⟩
  change g * (g⁻¹ * α * g) ^ k * g⁻¹ = α ^ k
  rw [conj_zpow']
  group

theorem Wild.inv {α : G} (h : Wild α) : Wild α⁻¹ := fun C hC => by
  obtain ⟨k, hk⟩ := h C hC
  exact ⟨-k, by rwa [inv_zpow', neg_neg]⟩

namespace Horo

variable (F : Horo G)

theorem a_zero : F.a 0 = 1 := by
  have h := F.a_add 0 0
  rw [add_zero] at h
  exact left_eq_mul.1 h

theorem a_neg_mul (s : ℝ) : F.a (-s) * F.a s = 1 := by
  rw [← F.a_add, neg_add_cancel, F.a_zero]

theorem a_mul_neg (s : ℝ) : F.a s * F.a (-s) = 1 := by
  rw [← F.a_add, add_neg_cancel, F.a_zero]

theorem a_neg (s : ℝ) : F.a (-s) = (F.a s)⁻¹ := eq_inv_of_mul_eq_one_left (F.a_neg_mul s)

theorem lev_one : F.lev 1 = 0 := by
  rw [← F.a_zero, F.lev_a]

theorem lev_inv {p : G} (hp : p ∈ F.P) : F.lev p⁻¹ = -F.lev p := by
  have h := F.lev_mul p⁻¹ (F.P.inv_mem hp) p hp
  rw [inv_mul_cancel, F.lev_one] at h
  linarith

/-- The elements that keep the horospheres. -/
def flat : Subgroup G where
  carrier := {u | u ∈ F.P ∧ F.lev u = 0}
  one_mem' := ⟨F.P.one_mem, F.lev_one⟩
  mul_mem' {u v} hu hv := ⟨F.P.mul_mem hu.1 hv.1, by
    rw [F.lev_mul u hu.1 v hv.1, hu.2, hv.2, add_zero]⟩
  inv_mem' {u} hu := ⟨F.P.inv_mem hu.1, by rw [F.lev_inv hu.1, hu.2, neg_zero]⟩

theorem mem_flat {u : G} : u ∈ F.flat ↔ u ∈ F.P ∧ F.lev u = 0 := Iff.rfl

theorem mul_a_mem_flat {p : G} (hp : p ∈ F.P) : p * F.a (-F.lev p) ∈ F.flat :=
  ⟨F.P.mul_mem hp (F.a_mem _), by rw [F.lev_mul p hp _ (F.a_mem _), F.lev_a, add_neg_cancel]⟩

theorem conj_a_mem_flat {u : G} (hu : u ∈ F.flat) (s : ℝ) : F.a s * u * F.a (-s) ∈ F.flat :=
  ⟨F.P.mul_mem (F.P.mul_mem (F.a_mem _) hu.1) (F.a_mem _), by
    rw [F.lev_mul _ (F.P.mul_mem (F.a_mem _) hu.1) _ (F.a_mem _), F.lev_mul _ (F.a_mem _) _ hu.1,
      F.lev_a, F.lev_a, hu.2]
    ring⟩

theorem gauge_mul_le {u v : G} (hu : u ∈ F.flat) (hv : v ∈ F.flat) :
    F.gauge (u * v) ≤ F.gauge u + F.gauge v := F.gauge_mul u hu.1 hu.2 v hv.1 hv.2

theorem isCompact_ball (R : ℝ) : IsCompact {u | u ∈ F.flat ∧ F.gauge u ≤ R} := F.isCompact_gauge R

theorem conj_mem_P (g : G) {p : G} (hp : p ∈ F.P) :
    p⁻¹ * g * p ∈ F.P ↔ g ∈ F.P := by
  rw [F.P.mul_mem_cancel_right hp, F.P.mul_mem_cancel_left (F.P.inv_mem hp)]

theorem lev_conj {p q : G} (hp : p ∈ F.P) (hq : q ∈ F.P) : F.lev (p⁻¹ * q * p) = F.lev q := by
  rw [F.lev_mul _ (F.P.mul_mem (F.P.inv_mem hp) hq) _ hp, F.lev_mul _ (F.P.inv_mem hp) _ hq,
    F.lev_inv hp]
  ring

theorem gauge_one : F.gauge 1 = 0 := by
  have h2 := F.gauge_conj 1 F.P.one_mem F.lev_one 1
  rw [mul_one, F.a_mul_neg] at h2
  have h3 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have h5 : (1 - Real.exp (-1)) * F.gauge 1 = 0 := by linarith
  exact (mul_eq_zero.1 h5).resolve_left (sub_pos.2 h3).ne'

/-- **The powers of an element with positive level** stay near the translations. -/
theorem gauge_pow_le {q : G} (hq : q ∈ F.P) (ht : 0 < F.lev q) (j : ℕ) :
    q ^ j * F.a (-(j * F.lev q)) ∈ F.flat ∧ F.gauge (q ^ j * F.a (-(j * F.lev q))) ≤
      F.gauge (q * F.a (-F.lev q)) / (1 - Real.exp (-F.lev q)) := by
  obtain ⟨t, htq⟩ : ∃ t, t = F.lev q := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = F.gauge (q * F.a (-t)) / (1 - Real.exp (-t)) := ⟨_, rfl⟩
  rw [← htq] at ht ⊢
  have hu : q * F.a (-t) ∈ F.flat := by
    rw [htq]
    exact F.mul_a_mem_flat hq
  have h1 : 0 < 1 - Real.exp (-t) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    exact neg_lt_zero.2 ht
  have hB0 : 0 ≤ B := hB ▸ div_nonneg (F.gauge_nonneg _) h1.le
  have hg : F.gauge (q * F.a (-t)) = B * (1 - Real.exp (-t)) := by
    rw [hB, div_mul_cancel₀ _ h1.ne']
  have key : ∀ j : ℕ, q ^ j * F.a (-(j * t)) ∈ F.flat ∧
      F.gauge (q ^ j * F.a (-(j * t))) ≤ B * (1 - Real.exp (-(j * t))) := by
    intro j
    induction j with
    | zero =>
      have e : q ^ 0 * F.a (-((0 : ℕ) * t)) = 1 := by
        rw [pow_zero, one_mul, Nat.cast_zero, zero_mul, neg_zero, F.a_zero]
      rw [e, F.gauge_one, Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, sub_self, mul_zero]
      exact ⟨F.flat.one_mem, le_rfl⟩
    | succ j ih =>
      have e : q ^ (j + 1) * F.a (-((j + 1 : ℕ) * t)) = q ^ j * F.a (-(j * t)) *
          (F.a (j * t) * (q * F.a (-t)) * F.a (-(j * t))) := by
        have e1 : -(((j + 1 : ℕ) : ℝ) * t) = -t + -(j * t) := by
          push_cast
          ring
        rw [e1, F.a_add, pow_succ, F.a_neg (j * t)]
        group
      have h2 := F.conj_a_mem_flat hu (j * t)
      rw [e]
      refine ⟨F.flat.mul_mem ih.1 h2, (F.gauge_mul_le ih.1 h2).trans ?_⟩
      rw [F.gauge_conj _ hu.1 hu.2, hg]
      have e2 : Real.exp (-(((j + 1 : ℕ) : ℝ) * t)) = Real.exp (-(j * t)) * Real.exp (-t) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [e2]
      linarith [ih.2]
  refine ⟨(key j).1, (key j).2.trans ?_⟩
  rw [← hB]
  exact mul_le_of_le_one_right hB0 (sub_le_self _ (Real.exp_pos _).le)

/-- The elements of `flat` with gauge 0. They form a compact group. -/
def core : Subgroup G where
  carrier := {u | u ∈ F.flat ∧ F.gauge u = 0}
  one_mem' := ⟨F.flat.one_mem, F.gauge_one⟩
  mul_mem' {u v} hu hv := ⟨F.flat.mul_mem hu.1 hv.1, le_antisymm
    ((F.gauge_mul_le hu.1 hv.1).trans_eq (by rw [hu.2, hv.2, add_zero])) (F.gauge_nonneg _)⟩
  inv_mem' {u} hu := ⟨F.flat.inv_mem hu.1, (F.gauge_inv u hu.1.1 hu.1.2).trans hu.2⟩

theorem gauge_pos {w : G} (hw : w ∈ F.flat) (hwild : Wild w) : 0 < F.gauge w := by
  refine (F.gauge_nonneg w).lt_of_ne fun h => ?_
  have h1 : w ∈ F.core := ⟨hw, h.symm⟩
  obtain ⟨k, hk⟩ := hwild _ (F.isCompact_ball 0)
  have h2 := F.core.zpow_mem h1 k
  exact hk ⟨h2.1, h2.2.le⟩

theorem exists_lev_le {C : Set G} (hC : IsCompact C) : ∃ M, ∀ p ∈ C, p ∈ F.P → |F.lev p| ≤ M := by
  obtain ⟨M, hM⟩ := (hC.inter_right F.isClosed_P).exists_bound_of_continuousOn
    (F.continuousOn_lev.mono inter_subset_right)
  exact ⟨M, fun p hp hpP => hM p ⟨hp, hpP⟩⟩

theorem isClosed_flat : IsClosed (F.flat : Set G) :=
  F.continuousOn_lev.preimage_isClosed_of_isClosed F.isClosed_P isClosed_singleton

end Horo

namespace CuspFrame

variable (F : CuspFrame G)

theorem size_nonneg (g : G) : 0 ≤ F.size g := by
  rcases eq_or_ne g 1 with h | h
  · rw [h, F.size_one]
  · exact (F.isSize.size_pos g h).le

end CuspFrame

end GroupApproximation.Taut.Cusp
