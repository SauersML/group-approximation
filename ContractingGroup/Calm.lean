/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/Contracting/Calm.lean` in the repository
SauersML/group-approximation (commit 223242b42).
-/
module

public import ContractingGroup.Places
public import ContractingGroup.Tree
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contracting self-similar groups: calm copies

Let the permutations of the words act on a real inner product space by linear isometries. A vector `v` is *calm* with
the bound `ε` if every generator `rt q` and `mark q` moves it by at most `ε`.

A calm vector is moved by at most `12 ε` by the elements that do the work of a generator at all places at once
(`every_rt_le`, `every_mark_le`), no matter how many places there are. The places see perpendicular parts of this move.
So with many places there is one place `t` where the copies of the generators move a vector near `v` by at most `ε / 2`:
the vector is calmer in the copy of the group at `t` than in the group itself (`exists_calm_copy`).

This is repeated in the copy, and in the copy of the copy (`exists_deep`). So there are elements that fix all words of
length less than `k`, for `k` as large as we like, and still move `v` by at most a constant times `ε`
(`exists_deep_move`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv
open scoped InnerProductSpace

namespace ContractingGroup

/-! ### How far products move a vector -/

section Moves

variable {P : Type*} [Group P] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (π : P →* (H ≃ₗᵢ[ℝ] H))

theorem norm_mul_sub_le (g h : P) (v : H) : ‖π (g * h) v - v‖ ≤ ‖π g v - v‖ + ‖π h v - v‖ := by
  have h1 : π (g * h) v - v = π g (π h v - v) + (π g v - v) := by
    rw [act_mul, map_sub]
    abel
  rw [h1]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [LinearIsometryEquiv.norm_map, add_comm]

theorem norm_inv_sub (g : P) (v : H) : ‖π g⁻¹ v - v‖ = ‖π g v - v‖ := by
  have h1 : π g (π g⁻¹ v - v) = v - π g v := by rw [map_sub, ← act_mul, mul_inv_cancel, act_one]
  rw [← LinearIsometryEquiv.norm_map (π g) (π g⁻¹ v - v), h1, norm_sub_rev]

variable {π} {g h : P} {v : H} {a b : ℝ}

theorem norm_comm_sub_le (hg : ‖π g v - v‖ ≤ a) (hh : ‖π h v - v‖ ≤ b) : ‖π (comm g h) v - v‖ ≤ 2 * (a + b) := by
  have h1 := norm_mul_sub_le π (g * h * g⁻¹) h⁻¹ v
  have h2 := norm_mul_sub_le π (g * h) g⁻¹ v
  have h3 := norm_mul_sub_le π g h v
  rw [norm_inv_sub] at h1 h2
  show ‖π (g * h * g⁻¹ * h⁻¹) v - v‖ ≤ _
  linarith

theorem norm_conj_sub_le (hg : ‖π g v - v‖ ≤ a) (hh : ‖π h v - v‖ ≤ b) : ‖π (g * h * g⁻¹) v - v‖ ≤ 2 * a + b := by
  have h2 := norm_mul_sub_le π (g * h) g⁻¹ v
  have h3 := norm_mul_sub_le π g h v
  rw [norm_inv_sub] at h2
  linarith

end Moves

/-! ### Calm vectors -/

section CalmVectors

variable {A : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every generator moves `v` by at most `ε`. -/
def Calm (π : Perm (List (Fin 5 × A)) →* (H ≃ₗᵢ[ℝ] H)) (v : H) (ε : ℝ) : Prop :=
  ∀ q : A → Alt5, ‖π (rt q) v - v‖ ≤ ε ∧ ‖π (mark q) v - v‖ ≤ ε

variable {π : Perm (List (Fin 5 × A)) →* (H ≃ₗᵢ[ℝ] H)} {v : H} {ε : ℝ}

theorem calm_nonneg (h : Calm π v ε) : 0 ≤ ε := (norm_nonneg _).trans (h 1).1

theorem every_rt_le (h : Calm π v ε) (q : A → Alt5) : ‖π (every (rt q)) v - v‖ ≤ 12 * ε := by
  obtain ⟨a, b, rfl⟩ := exists_comm q
  rw [every_rt]
  refine (norm_comm_sub_le (norm_conj_sub_le (h _).1 (h a).2) (norm_conj_sub_le (h _).1 (h b).2)).trans (le_of_eq ?_)
  ring

theorem every_mark_le (h : Calm π v ε) (q : A → Alt5) : ‖π (every (mark q)) v - v‖ ≤ 12 * ε := by
  obtain ⟨a, b, rfl⟩ := exists_comm q
  rw [every_mark]
  refine (norm_comm_sub_le (h a).2 (norm_conj_sub_le (h _).1 (h b).2)).trans ?_
  linarith [calm_nonneg h]

variable [DecidableEq A]

theorem copy_rt_le (h : Calm π v ε) (t : A) (q : A → Alt5) : ‖π (copy t (rt q)) v - v‖ ≤ 52 * ε := by
  obtain ⟨a, b, rfl⟩ := exists_comm q
  rw [map_comm rt, copy_comm]
  refine (norm_comm_sub_le (every_rt_le h a) (norm_conj_sub_le (h _).1 (every_rt_le h b))).trans (le_of_eq ?_)
  ring

theorem copy_mark_le (h : Calm π v ε) (t : A) (q : A → Alt5) : ‖π (copy t (mark q)) v - v‖ ≤ 52 * ε := by
  obtain ⟨a, b, rfl⟩ := exists_comm q
  rw [map_comm mark, copy_comm]
  refine (norm_comm_sub_le (every_mark_le h a) (norm_conj_sub_le (h _).1 (every_mark_le h b))).trans (le_of_eq ?_)
  ring

theorem copies_single' (σ : (A → Alt5) →* Perm (List (Fin 5 × A))) (t : A) (q : A → Alt5) :
    (π.comp (copies σ)) (single t q) = π (copy t (σ q)) := congrArg (⇑π) (copies_single σ t q)

/-- Independent copies at all places move `v` by at most the number of places times the bound for one place. -/
theorem copies_le [Fintype A] {σ : (A → Alt5) →* Perm (List (Fin 5 × A))} {δ : ℝ}
    (h : ∀ t q, ‖π (copy t (σ q)) v - v‖ ≤ δ) (k : A → A → Alt5) : ‖π (copies σ k) v - v‖ ≤ Fintype.card A * δ := by
  have key : ∀ s : Finset A, ‖π (copies σ fun t => if t ∈ s then k t else 1) v - v‖ ≤ s.card * δ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 : (fun t => if t ∈ (∅ : Finset A) then k t else 1) = 1 :=
        funext fun t => ite_eq_right (Finset.notMem_empty t)
      rw [h1, map_one, act_one]
      simp
    | insert t₀ s ht ih =>
      have h1 : (fun t => if t ∈ insert t₀ s then k t else 1) =
          single t₀ (k t₀) * fun t => if t ∈ s then k t else 1 := by
        funext t
        rw [Pi.mul_apply]
        by_cases h2 : t = t₀
        · subst h2
          rw [ite_eq_left (Finset.mem_insert_self _ _), ite_eq_right ht, single_self, mul_one]
        · rw [single_ne h2, one_mul]
          exact if_congr (Finset.mem_insert.trans (or_iff_right h2)) rfl rfl
      have h3 : π (copies σ (single t₀ (k t₀))) = π (copy t₀ (σ (k t₀))) := copies_single' σ t₀ (k t₀)
      rw [h1, map_mul]
      refine (norm_mul_sub_le π _ _ v).trans ?_
      rw [h3, Finset.card_insert_of_notMem ht]
      push_cast
      linarith [h t₀ (k t₀)]
  have h1 := key Finset.univ
  have h2 : (fun t => if t ∈ (Finset.univ : Finset A) then k t else 1) = k :=
    funext fun t => ite_eq_left (Finset.mem_univ t)
  rwa [h2, Finset.card_univ] at h1

/-- A copy at the place `u` commutes with the averages over the other places. -/
theorem copy_part [Fintype A] (σ : (A → Alt5) →* Perm (List (Fin 5 × A))) (u : A) (g : Perm (List (Fin 5 × A)))
    (x : H) : π (copy u g) (part (π.comp (copies σ)) u x) = part (π.comp (copies σ)) u (π (copy u g) x) :=
  map_avg ((π.comp (copies σ)).comp (off u)) (π (copy u g)) (fun k y => by
    show π (copy u g) (π (copies σ (off u k)) y) = π (copies σ (off u k)) (π (copy u g) y)
    rw [← act_mul, ← act_mul, copy_commute σ u g (off u k) (off_self u k)]) x

end CalmVectors

/-! ### A calmer copy -/

section Deep

variable {A : Type} [Fintype A] [DecidableEq A]

/-- **Calm copies.** There is a constant `C` such that every calm vector has a vector near it that is twice as calm in
one of the copies of the group. The constant does not depend on the vector or on the action. -/
theorem exists_calm_copy (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hA : (18432 : ℝ) ≤ Fintype.card A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (π : Perm (List (Fin 5 × A)) →* (H ≃ₗᵢ[ℝ] H)) (v : H) (ε : ℝ), Calm π v ε →
      ∃ t v', ‖v' - v‖ ≤ C * ε ∧ Calm (π.comp (copy t)) v' (ε / 2) := by
  obtain ⟨p, hp⟩ := exists_nat_ge (2 * 208 ^ 4 : ℝ)
  refine ⟨p * (Fintype.card A * 52), by positivity, fun π v ε h => ?_⟩
  have h1 : ‖v - level (π.comp (copies rt)) v‖ ≤ 12 * ε := by
    rw [norm_sub_rev]
    exact norm_avg_sub_le _ fun q => every_rt_le h q
  have h2 : ‖v - level (π.comp (copies mark)) v‖ ≤ 12 * ε := by
    rw [norm_sub_rev]
    exact norm_avg_sub_le _ fun q => every_mark_le h q
  obtain ⟨u, hu1, hu2⟩ := exists_place (π.comp (copies rt)) (π.comp (copies mark)) hA h1 h2
  have hP := isProj_part (π.comp (copies rt)) u
  have hR := isProj_part (π.comp (copies mark)) u
  have hcomm : ∀ g x, π (copy u g) (half (part (π.comp (copies rt)) u) (part (π.comp (copies mark)) u) x) =
      half (part (π.comp (copies rt)) u) (part (π.comp (copies mark)) u) (π (copy u g) x) := fun g x => by
    rw [half_apply, half_apply, map_smul, map_add, copy_part, copy_part]
  refine ⟨u, (half (part (π.comp (copies rt)) u) (part (π.comp (copies mark)) u))^[p] v, ?_, fun q => ⟨?_, ?_⟩⟩
  · have h3 : ‖part (π.comp (copies rt)) u v - v‖ ≤ Fintype.card A * (52 * ε) :=
      norm_avg_sub_le _ fun k => copies_le (copy_rt_le h) (off u k)
    have h4 : ‖part (π.comp (copies mark)) u v - v‖ ≤ Fintype.card A * (52 * ε) :=
      norm_avg_sub_le _ fun k => copies_le (copy_mark_le h) (off u k)
    refine (norm_iterate_sub_le (norm_half_le hP hR) (norm_half_sub_le h3 h4) p).trans (le_of_eq ?_)
    ring
  · have h3 := move_le (π.comp (copies rt)) u q (half_inner hP hR) (norm_half_le hP hR) (half_gap hP hR)
      (fun x => by rw [copies_single']; exact hcomm _ x) hu1 (by rw [copies_single']; exact copy_rt_le h u q) hp
    rw [copies_single'] at h3
    exact h3
  · have h3 := move_le (π.comp (copies mark)) u q (half_inner hP hR) (norm_half_le hP hR)
      (fun x => by rw [half_symm]; exact half_gap hR hP x)
      (fun x => by rw [copies_single']; exact hcomm _ x) hu2 (by rw [copies_single']; exact copy_mark_le h u q) hp
    rw [copies_single'] at h3
    exact h3

/-! ### Copies of copies -/

omit [Fintype A] [DecidableEq A] in
/-- An injective homomorphism whose values fix all words of length less than `k`. -/
def Deep (k : ℕ) (ψ : Perm (List (Fin 5 × A)) →* Perm (List (Fin 5 × A))) : Prop :=
  Function.Injective ψ ∧ ∀ (g : Perm (List (Fin 5 × A))) (w : List (Fin 5 × A)), w.length < k → ψ g w = w

omit [Fintype A] in
theorem copy_at (t : A) (g : Perm (List (Fin 5 × A))) (w : List (Fin 5 × A)) :
    copy t g ((0, t) :: w) = (0, t) :: g w := by
  rw [copy_apply, spread_cons, Pi.mulSingle_eq_same]

omit [Fintype A] in
theorem copy_off {t : A} {x : Fin 5 × A} (hx : x ≠ (0, t)) (g : Perm (List (Fin 5 × A))) (w : List (Fin 5 × A)) :
    copy t g (x :: w) = x :: w := by
  rw [copy_apply, spread_cons, Pi.mulSingle_eq_of_ne hx, Perm.one_apply]

omit [Fintype A] in
theorem copy_injective (t : A) : Function.Injective (copy t) := by
  refine (injective_iff_map_eq_one _).2 fun g hg => Equiv.ext fun w => ?_
  have h := copy_at t g w
  rw [hg, Perm.one_apply] at h
  exact (List.cons.inj h).2.symm

omit [Fintype A] in
theorem deep_succ {k : ℕ} {ψ : Perm (List (Fin 5 × A)) →* Perm (List (Fin 5 × A))} (h : Deep k ψ) (t : A) :
    Deep (k + 1) ((copy t).comp ψ) := by
  refine ⟨(copy_injective t).comp h.1, fun g w hw => ?_⟩
  cases w with
  | nil => rfl
  | cons x w =>
    show copy t (ψ g) (x :: w) = x :: w
    by_cases hx : x = (0, t)
    · rw [hx, copy_at, h.2 g w (Nat.lt_of_succ_lt_succ hw)]
    · exact copy_off hx _ _

omit [Fintype A] in
/-- Repeat the choice of a calmer copy. -/
theorem exists_deep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {C : ℝ}
    (hC : ∀ (π : Perm (List (Fin 5 × A)) →* (H ≃ₗᵢ[ℝ] H)) (v : H) (ε : ℝ), Calm π v ε →
      ∃ t v', ‖v' - v‖ ≤ C * ε ∧ Calm (π.comp (copy t)) v' (ε / 2)) (k : ℕ) :
    ∀ (π : Perm (List (Fin 5 × A)) →* (H ≃ₗᵢ[ℝ] H)) (v : H) (ε : ℝ), Calm π v ε →
      ∃ ψ : Perm (List (Fin 5 × A)) →* Perm (List (Fin 5 × A)), Deep k ψ ∧
        ∃ v', ‖v' - v‖ ≤ 2 * C * ε - 2 * C * (ε / 2 ^ k) ∧ Calm (π.comp ψ) v' (ε / 2 ^ k) := by
  induction k with
  | zero =>
    intro π v ε h
    refine ⟨MonoidHom.id _, ⟨Function.injective_id, fun _ _ hw => absurd hw (Nat.not_lt_zero _)⟩, v, ?_, ?_⟩
    · simp
    · rw [pow_zero, div_one]
      exact h
  | succ k ih =>
    intro π v ε h
    obtain ⟨t, v₁, h1, h2⟩ := hC π v ε h
    obtain ⟨ψ, h3, v', h4, h5⟩ := ih (π.comp (copy t)) v₁ (ε / 2) h2
    have h6 : ε / 2 / 2 ^ k = ε / 2 ^ (k + 1) := by rw [div_div, pow_succ']
    rw [h6] at h4 h5
    refine ⟨(copy t).comp ψ, deep_succ h3 t, v', ?_, h5⟩
    have h7 : v' - v = (v' - v₁) + (v₁ - v) := by abel
    rw [h7]
    refine (norm_add_le _ _).trans ?_
    linarith

omit [Fintype A] in
/-- As deep in the tree as we like there are copies of the group whose generators move `v` by at most a constant times
`ε`. -/
theorem exists_deep_move {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (π : Perm (List (Fin 5 × A)) →* (H ≃ₗᵢ[ℝ] H)) (v : H) (ε : ℝ), Calm π v ε →
      ∃ t v', ‖v' - v‖ ≤ C * ε ∧ Calm (π.comp (copy t)) v' (ε / 2))
    {π : Perm (List (Fin 5 × A)) →* (H ≃ₗᵢ[ℝ] H)} {v : H} {ε : ℝ} (h : Calm π v ε) (k : ℕ) :
    ∃ ψ : Perm (List (Fin 5 × A)) →* Perm (List (Fin 5 × A)), Deep k ψ ∧
      ∀ q : A → Alt5, ‖π (ψ (rt q)) v - v‖ ≤ (1 + 4 * C) * ε := by
  obtain ⟨ψ, h1, v', h2, h3⟩ := exists_deep hC k π v ε h
  refine ⟨ψ, h1, fun q => ?_⟩
  have hε := calm_nonneg h
  have h4 : ε / 2 ^ k ≤ ε := div_le_self hε (one_le_pow₀ one_le_two)
  have h5 : 0 ≤ 2 * C * (ε / 2 ^ k) := by positivity
  have h6 : ‖π (ψ (rt q)) v' - v'‖ ≤ ε / 2 ^ k := (h3 q).1
  have h7 : π (ψ (rt q)) v - v = -(π (ψ (rt q)) (v' - v)) + (π (ψ (rt q)) v' - v') + (v' - v) := by
    rw [map_sub]
    abel
  have h8 := norm_add_le (-(π (ψ (rt q)) (v' - v)) + (π (ψ (rt q)) v' - v')) (v' - v)
  have h9 := norm_add_le (-(π (ψ (rt q)) (v' - v))) (π (ψ (rt q)) v' - v')
  rw [norm_neg, LinearIsometryEquiv.norm_map] at h9
  rw [h7]
  linarith

end Deep

end ContractingGroup
