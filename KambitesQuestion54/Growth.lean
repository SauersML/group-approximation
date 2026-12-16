/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KambitesQuestion54.Mostly
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fibres grow

Let `A` be a map on a finite set `V`, and let `fib A v` be the number of points with the same value as `v`.
Let `σ` be a permutation such that, at most points, `A (σ v)` depends only on `A v`. So `σ` maps the fibre
through `v` almost into the fibre through `σ v`. Suppose that for most `v` there are many points `τ c v`, one for
every `c` in a finite set `ι`, in different fibres of `A`, while all the points `σ (τ c v)` lie in the fibre
through `σ v`. If two of these fibres were not smaller than that one, they would not fit into it. So
`fib A w < fib A (σ w)` for all but at most one of the points `w = τ c v`, and by averaging for all but about one
in `|ι|` of all points (`mostly_fib_lt`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace KambitesQuestion54

variable {V ι : Type*} [Fintype V] [Fintype ι]

/-- **Averaging.** If at most points `v` the property `p` fails at no more than one of the points `τ c v`,
then `p` fails at a proportion of about `1 / |ι|` of all points at most. -/
theorem mostly_of_average [Nonempty ι] {κ : ℝ} (τ : ι → Perm V) {p q : V → Prop} (hq : Mostly κ q)
    (h : ∀ v, q v → ∀ c c', ¬ p (τ c v) → ¬ p (τ c' v) → c = c') :
    Mostly (1 / (Fintype.card ι : ℝ) + κ) p := by
  classical
  have hI : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨E, hE⟩ := exists_finset fun v => ¬ p v
  obtain ⟨W, hW⟩ := exists_finset fun v => ¬ q v
  have huniv : ∀ U : Finset V, (Finset.univ.filter fun v => v ∈ U) = U := fun U =>
    Finset.ext fun v => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ v))
  have h1 : ∀ c : ι, (∑ v : V, (if τ c v ∈ E then 1 else 0) : ℕ) = E.card := by
    intro c
    have h2 : (∑ v : V, (if τ c v ∈ E then 1 else 0) : ℕ) = ∑ v : V, (if v ∈ E then 1 else 0) :=
      Equiv.sum_comp (τ c) fun v => (if v ∈ E then 1 else 0 : ℕ)
    have h3 : (Finset.univ.filter fun v => v ∈ E).card = (∑ v : V, (if v ∈ E then 1 else 0) : ℕ) :=
      Finset.card_filter _ _
    rw [h2, ← h3, huniv]
  have h4 : ∀ v : V, (∑ c : ι, (if τ c v ∈ E then 1 else 0) : ℕ) ≤
      1 + (if v ∈ W then Fintype.card ι else 0) := by
    intro v
    have h5 : (Finset.univ.filter fun c => τ c v ∈ E).card =
        (∑ c : ι, (if τ c v ∈ E then 1 else 0) : ℕ) := Finset.card_filter _ _
    rw [← h5]
    by_cases hv : v ∈ W
    · rw [ite_eq_left hv]
      exact (Finset.card_le_univ _).trans (Nat.le_add_left _ _)
    · refine le_trans (Finset.card_le_one.mpr fun c hc c' hc' => ?_) (Nat.le_add_right _ _)
      have hqv : q v := not_not.mp fun hn => hv ((hW v).mpr hn)
      exact h v hqv c c' ((hE _).mp (Finset.mem_filter.mp hc).2)
        ((hE _).mp (Finset.mem_filter.mp hc').2)
  have h6 : (∑ v : V, (if v ∈ W then Fintype.card ι else 0) : ℕ) = W.card * Fintype.card ι := by
    have h7 : (∑ v ∈ Finset.univ.filter (fun v => v ∈ W), Fintype.card ι : ℕ) =
        ∑ v : V, (if v ∈ W then Fintype.card ι else 0) := Finset.sum_filter _ _
    rw [← h7, huniv, Finset.sum_const, smul_eq_mul]
  have h8 : Fintype.card ι * E.card ≤ Fintype.card V + W.card * Fintype.card ι := by
    calc Fintype.card ι * E.card = ∑ c : ι, ∑ v : V, (if τ c v ∈ E then 1 else 0) := by
          rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = ∑ v : V, ∑ c : ι, (if τ c v ∈ E then 1 else 0) := Finset.sum_comm
      _ ≤ ∑ v : V, (1 + (if v ∈ W then Fintype.card ι else 0)) := Finset.sum_le_sum fun v _ => h4 v
      _ = Fintype.card V + W.card * Fintype.card ι := by
          rw [Finset.sum_add_distrib, h6, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  have h9 : (Fintype.card ι : ℝ) * E.card ≤ Fintype.card V + W.card * Fintype.card ι := by
    exact_mod_cast h8
  have hq' : (W.card : ℝ) ≤ κ * Fintype.card V := (Mostly.iff_card hW).mp hq
  rw [Mostly.iff_card hE]
  refine le_of_mul_le_mul_left ?_ hI
  have h10 : (Fintype.card ι : ℝ) * ((1 / (Fintype.card ι : ℝ) + κ) * Fintype.card V) =
      Fintype.card V + κ * Fintype.card V * Fintype.card ι := by
    have h11 : (Fintype.card ι : ℝ) * (1 / (Fintype.card ι : ℝ)) = 1 := mul_one_div_cancel hI.ne'
    calc (Fintype.card ι : ℝ) * ((1 / (Fintype.card ι : ℝ) + κ) * Fintype.card V)
        = (Fintype.card ι : ℝ) * (1 / (Fintype.card ι : ℝ)) * Fintype.card V +
            κ * Fintype.card V * Fintype.card ι := by ring
      _ = _ := by rw [h11, one_mul]
  rw [h10]
  exact h9.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hq' hI.le))

open scoped Classical in
/-- The number of points at which `A` has the same value as at `v`. -/
noncomputable def fib (A : V → V) (v : V) : ℕ :=
  (Finset.univ.filter fun w => A w = A v).card

theorem fib_eq_card {A : V → V} {v : V} {F : Finset V} (hF : ∀ w, w ∈ F ↔ A w = A v) :
    fib A v = F.card := by
  classical
  unfold fib
  refine congrArg Finset.card (Finset.ext fun w => ?_)
  rw [hF w, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ w)

theorem fib_congr {A : V → V} {v w : V} (h : A v = A w) : fib A v = fib A w := by
  obtain ⟨F, hF⟩ := exists_finset fun u => A u = A w
  rw [fib_eq_card hF]
  exact fib_eq_card fun u => by rw [hF u, h]

/-- **Fibres grow.** See the text at the top of this file. -/
theorem mostly_fib_lt [Nonempty ι] {β γ : ℝ} (A T : V → V) (σ : Perm V) (τ : ι → Perm V) (hβ : 0 ≤ β)
    (hB : Mostly β fun v => A (σ v) = T (A v))
    (hG : Mostly γ fun v =>
      (∀ c c', c ≠ c' → A (τ c v) ≠ A (τ c' v)) ∧ ∀ c, A (σ (τ c v)) = A (σ v)) :
    Mostly (1 / (Fintype.card ι : ℝ) + (γ + Fintype.card ι * (3 * β)))
      fun v => fib A v < fib A (σ v) := by
  classical
  -- the exceptions `B`, and the fibres `D` of which at least half are exceptions
  obtain ⟨B, hBmem⟩ := exists_finset fun v => ¬ A (σ v) = T (A v)
  obtain ⟨D, hD⟩ := exists_finset fun v => fib A v ≤ 2 * (B.filter fun w => A w = A v).card
  have hDcard : D.card ≤ 2 * B.card := by
    have h1 : D.card = ∑ a : V, (D.filter fun w => A w = a).card :=
      Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
    have h2 : B.card = ∑ a : V, (B.filter fun w => A w = a).card :=
      Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rcases (D.filter fun w => A w = a).eq_empty_or_nonempty with h | ⟨v, hv⟩
    · rw [h, Finset.card_empty]
      exact Nat.zero_le _
    · obtain ⟨hvD, hva⟩ := Finset.mem_filter.mp hv
      subst hva
      refine le_trans ?_ ((hD v).mp hvD)
      obtain ⟨F, hF⟩ := exists_finset fun w => A w = A v
      rw [fib_eq_card hF]
      exact Finset.card_le_card fun w hw => (hF w).mpr (Finset.mem_filter.mp hw).2
  have hD' : Mostly (2 * β) fun v => v ∉ D := by
    rw [Mostly.iff_card (E := D) fun v => not_not.symm]
    have h1 := (Mostly.iff_card hBmem).mp hB
    have h2 : (D.card : ℝ) ≤ 2 * B.card := by exact_mod_cast hDcard
    linarith
  have hB' : Mostly β fun v => v ∉ B := hB.mono fun v hv hvB => (hBmem v).mp hvB hv
  have hDB : Mostly (3 * β) fun v => v ∉ D ∧ v ∉ B := (hD'.and hB').weaken (le_of_eq (by ring))
  have hall : Mostly ((Finset.univ : Finset ι).card * (3 * β))
      fun v => ∀ c ∈ (Finset.univ : Finset ι), τ c v ∉ D ∧ τ c v ∉ B :=
    Mostly.forall_finset _ (by linarith) fun c _ => hDB.comp_perm (τ c)
  rw [Finset.card_univ] at hall
  -- the part of a fibre outside of the exceptions
  obtain ⟨U, hU⟩ : ∃ U : V → Finset V, ∀ w u, u ∈ U w ↔ A u = A w ∧ u ∉ B :=
    ⟨fun w => Finset.univ.filter fun u => A u = A w ∧ u ∉ B, fun w u =>
      Finset.mem_filter.trans (and_iff_right (Finset.mem_univ u))⟩
  have hbig : ∀ w, w ∉ D → fib A w < 2 * (U w).card := by
    intro w hw
    have h1 : ¬ fib A w ≤ 2 * (B.filter fun u => A u = A w).card := fun h => hw ((hD w).mpr h)
    have h2 : fib A w = ((B.filter fun u => A u = A w) ∪ U w).card := fib_eq_card fun u => by
      rw [Finset.mem_union, Finset.mem_filter, hU w u]
      exact ⟨fun h => h.elim And.right And.left, fun h =>
        (Classical.em (u ∈ B)).imp (fun hb => ⟨hb, h⟩) fun hb => ⟨h, hb⟩⟩
    have h3 := Finset.card_union_le (B.filter fun u => A u = A w) (U w)
    omega
  refine mostly_of_average τ (hG.and hall) ?_
  rintro v ⟨⟨hne, hsame⟩, hout⟩ c c' hc hc'
  by_contra hcc
  obtain ⟨hwD, hwB⟩ := hout c (Finset.mem_univ c)
  obtain ⟨hwD', hwB'⟩ := hout c' (Finset.mem_univ c')
  have hA : A (τ c v) ≠ A (τ c' v) := hne c c' hcc
  have ht : ∀ w, w ∉ B → A (σ w) = T (A w) := fun w hw => not_not.mp fun h => hw ((hBmem w).mpr h)
  have t1 : T (A (τ c v)) = A (σ v) := (ht _ hwB).symm.trans (hsame c)
  have t2 : T (A (τ c' v)) = A (σ v) := (ht _ hwB').symm.trans (hsame c')
  have hdis : Disjoint (U (τ c v)) (U (τ c' v)) := Finset.disjoint_left.mpr fun u h1 h2 =>
    hA (((hU _ u).mp h1).1.symm.trans ((hU _ u).mp h2).1)
  have himg : (U (τ c v) ∪ U (τ c' v)).card ≤ fib A (σ v) := by
    obtain ⟨F, hF⟩ := exists_finset fun u => A u = A (σ v)
    rw [fib_eq_card hF]
    refine Finset.card_le_card_of_injOn σ (fun u hu => ?_) σ.injective.injOn
    refine Finset.mem_coe.mpr ((hF (σ u)).mpr ?_)
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with h | h
    · obtain ⟨h1, h2⟩ := (hU _ u).mp h
      rw [ht u h2, h1, t1]
    · obtain ⟨h1, h2⟩ := (hU _ u).mp h
      rw [ht u h2, h1, t2]
  rw [Finset.card_union_of_disjoint hdis] at himg
  have e1 : fib A (σ (τ c v)) = fib A (σ v) := fib_congr (hsame c)
  have e2 : fib A (σ (τ c' v)) = fib A (σ v) := fib_congr (hsame c')
  have b1 := hbig _ hwD
  have b2 := hbig _ hwD'
  have hc1 : ¬ fib A (τ c v) < fib A (σ (τ c v)) := hc
  have hc2 : ¬ fib A (τ c' v) < fib A (σ (τ c' v)) := hc'
  rw [e1] at hc1
  rw [e2] at hc2
  omega

end KambitesQuestion54
