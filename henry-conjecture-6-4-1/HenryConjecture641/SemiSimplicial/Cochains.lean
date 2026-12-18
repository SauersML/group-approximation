/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.SemiSimplicial.Horns
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

/-!
# Cochains on a Kan complex, cut in two

A cut `j` divides the vertices of a simplex into the first `j` and the others. For cochains `r j`
that depend on a cut, `cutδ r` is the coboundary that lets the cut move along. In a Kan complex a
cocycle of this kind that is zero for the cut `0` is a coboundary (`Kan.exists_cutδ_eq`). The proof
goes from one cut to the next; each step inserts a vertex behind the cut, which takes one horn per
simplex. It is the comparison of the two augmentations of the double complex `X_{a+1+b}`, written
out by hand; no degenerate simplices and no prisms are needed.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory Opposite

namespace HenryConjecture641.Lib

namespace SSSet

variable {A : Type*} [AddCommGroup A]

/-- An alternating double sum in which the terms cancel in pairs. -/
theorem alternating_sum_eq_zero {n : ℕ} (g : Fin (n + 2) → Fin (n + 1) → A)
    (h : ∀ i j : Fin (n + 1), i ≤ j → g j.succ i = g i.castSucc j) :
    ∑ j : Fin (n + 2), ∑ i : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) • (-1 : ℤ) ^ (i : ℕ) • g j i = 0 := by
  have cancel : ∀ i j : Fin (n + 1), i ≤ j →
      (-1 : ℤ) ^ (j.succ : ℕ) • (-1 : ℤ) ^ (i : ℕ) • g j.succ i +
        (-1 : ℤ) ^ (i.castSucc : ℕ) • (-1 : ℤ) ^ (j : ℕ) • g i.castSucc j = 0 := by
    intro i j hij
    rw [h i j hij, smul_smul, smul_smul, ← add_smul, Fin.val_succ, Fin.val_castSucc]
    have e : (-1 : ℤ) ^ (j.val + 1) * (-1) ^ i.val + (-1) ^ i.val * (-1) ^ j.val = 0 := by ring
    rw [e, zero_smul]
  refine (Fintype.sum_prod_type' (fun (j : Fin (n + 2)) (i : Fin (n + 1)) =>
    (-1 : ℤ) ^ (j : ℕ) • (-1 : ℤ) ^ (i : ℕ) • g j i)).symm.trans ?_
  let σ : Fin (n + 2) × Fin (n + 1) → Fin (n + 2) × Fin (n + 1) := fun a =>
    if h : a.2.val < a.1.val then (a.2.castSucc, ⟨a.1.val - 1, by omega⟩)
    else (a.2.succ, ⟨a.1.val, by omega⟩)
  have σ1 : ∀ i j : Fin (n + 1), i ≤ j → σ (j.succ, i) = (i.castSucc, j) := by
    intro i j hij
    have hij' : i.val ≤ j.val := hij
    have h' : i.val < j.succ.val := by simp only [Fin.val_succ]; omega
    exact dite_eq_left h'
  have σ2 : ∀ i j : Fin (n + 1), i ≤ j → σ (i.castSucc, j) = (j.succ, i) := by
    intro i j hij
    have hij' : i.val ≤ j.val := hij
    have h' : ¬ j.val < i.castSucc.val := by simp only [Fin.val_castSucc]; omega
    exact dite_eq_right h'
  have pairs : ∀ a : Fin (n + 2) × Fin (n + 1), ∃ i j : Fin (n + 1), i ≤ j ∧
      (a = (j.succ, i) ∨ a = (i.castSucc, j)) := by
    rintro ⟨j, i⟩
    by_cases h' : i.val < j.val
    · refine ⟨i, ⟨j.val - 1, by omega⟩, Fin.le_def.2 (by simp only; omega), Or.inl ?_⟩
      exact Prod.ext (Fin.ext (by simp only [Fin.val_succ]; omega)) rfl
    · exact ⟨⟨j.val, by omega⟩, i, Fin.le_def.2 (by simp only; omega), Or.inr rfl⟩
  refine Finset.sum_involution (fun a _ => σ a) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · intro a _
    obtain ⟨i, j, hij, rfl | rfl⟩ := pairs a
    · simp only [σ1 i j hij]
      exact cancel i j hij
    · simp only [σ2 i j hij]
      exact (add_comm _ _).trans (cancel i j hij)
  · intro a _ _
    obtain ⟨i, j, hij, rfl | rfl⟩ := pairs a
    · simp only [σ1 i j hij]
      intro e
      have e' := congrArg (fun q => q.1.val) e
      have hij' : i.val ≤ j.val := hij
      simp only [Fin.val_succ, Fin.val_castSucc] at e'
      omega
    · simp only [σ2 i j hij]
      intro e
      have e' := congrArg (fun q => q.1.val) e
      have hij' : i.val ≤ j.val := hij
      simp only [Fin.val_succ, Fin.val_castSucc] at e'
      omega
  · intro a _
    obtain ⟨i, j, hij, rfl | rfl⟩ := pairs a
    · simp only [σ1 i j hij, σ2 i j hij]
    · simp only [σ1 i j hij, σ2 i j hij]

/-- Modulo 2 there are no signs. -/
theorem δ_zmod_two {X : SSSet} (n : ℕ) (c : X.obj (op ⟨n⟩) → ZMod 2) (x : X.obj (op ⟨n + 1⟩)) :
    δ n c x = ∑ i : Fin (n + 2), c (X.face i x) := by
  rw [δ_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases neg_one_pow_eq_or ℤ (i : ℕ) with h | h
  · rw [h, one_smul]
  · rw [h, neg_smul, one_smul, ZMod.neg_eq_self_mod_two]

theorem δ_app {X Y : SSSet} (f : X ⟶ Y) (n : ℕ) (c : Y.obj (op ⟨n⟩) → A)
    (x : X.obj (op ⟨n + 1⟩)) :
    δ n (fun x => c (f.app (op ⟨n⟩) x)) x = δ n c (f.app (op ⟨n + 1⟩) x) := by
  rw [δ_apply, δ_apply]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun y => (-1 : ℤ) ^ (i : ℕ) • c y) (app_face f i x)

/-! ## Cochains that depend on a cut -/

/-- The cut `j` after the vertex at the place `i` has been left out. -/
def cut (i j : ℕ) : ℕ := if i < j then j - 1 else j

theorem cut_cut {l i : ℕ} (h : l ≤ i) (j : ℕ) : cut l (cut (i + 1) j) = cut i (cut l j) := by
  unfold cut
  split_ifs <;> omega

/-- The coboundary for cochains that depend on a cut. -/
def cutδ {X : SSSet} {n : ℕ} (r : ℕ → X.obj (op ⟨n⟩) → A) (j : ℕ) (u : X.obj (op ⟨n + 1⟩)) : A :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • r (cut i j) (X.face i u)

theorem cutδ_cutδ {X : SSSet} {n : ℕ} (r : ℕ → X.obj (op ⟨n⟩) → A) (j : ℕ)
    (u : X.obj (op ⟨n + 2⟩)) : cutδ (cutδ r) j u = 0 := by
  simp only [cutδ, Finset.smul_sum]
  refine alternating_sum_eq_zero
    (fun (i : Fin (n + 3)) (l : Fin (n + 2)) => r (cut l (cut i j)) (X.face l (X.face i u))) ?_
  intro l i hli
  have hli' : l.val ≤ i.val := hli
  simp only [Fin.val_succ, Fin.val_castSucc]
  rw [cut_cut hli', face_face X hli]

/-- **One step.** In a Kan complex a cochain whose coboundary over the places from `J ≥ 1` on is
zero is itself such a coboundary. -/
theorem Kan.exact_ge {X : SSSet} (hX : Kan X) {j N : ℕ} (hj : j ≤ N + 1)
    (φ : X.obj (op ⟨N + 1⟩) → A)
    (hφ : ∀ u : X.obj (op ⟨N + 2⟩), ∑ i : Fin (N + 3),
      (if j + 1 ≤ i.val then (-1 : ℤ) ^ (i : ℕ) • φ (X.face i u) else 0) = 0) :
    ∃ ψ : X.obj (op ⟨N⟩) → A, ∀ u, φ u = ∑ i : Fin (N + 2),
      (if j + 1 ≤ i.val then (-1 : ℤ) ^ (i : ℕ) • ψ (X.face i u) else 0) := by
  rcases Nat.lt_or_ge N j with hN | hN
  · -- the cut is behind all vertices but the last one of the larger simplex
    obtain rfl : j = N + 1 := by omega
    obtain ⟨C, hC⟩ := hX.cone_base (N + 1)
    refine ⟨0, fun u => ?_⟩
    have e := hφ (C u)
    rw [Finset.sum_eq_single (Fin.last (N + 2))] at e
    · rw [ite_eq_left (by simp), hC.face_eq u (Fin.last (N + 2)) (by simp)] at e
      have e2 := congrArg (fun a => (-1 : ℤ) ^ ((Fin.last (N + 2) : Fin (N + 3)) : ℕ) • a) e
      simp only [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, smul_zero] at e2
      rw [e2]
      simp
    · intro i _ hi
      refine ite_eq_right fun h => hi (Fin.ext ?_)
      have := i.isLt
      simp only [Fin.val_last]
      omega
    · intro h
      exact absurd (Finset.mem_univ _) h
  · obtain ⟨C, hC⟩ := hX.exists_cone j N hN
    obtain ⟨C', hC', hC2⟩ := hX.cone_step (Nat.le_add_left 1 j) (by omega) hC
    refine ⟨fun z => (-1 : ℤ) ^ (j + 1) • φ (C z), fun u => ?_⟩
    change φ u = ∑ i : Fin (N + 2), (if j + 1 ≤ i.val then
      (-1 : ℤ) ^ (i : ℕ) • (-1 : ℤ) ^ (j + 1) • φ (C (X.face i u)) else 0)
    have e := hφ (C' u)
    have hj3 : j + 1 < N + 3 := by omega
    rw [Fin.sum_univ_succAbove _ (⟨j + 1, hj3⟩ : Fin (N + 3))] at e
    rw [ite_eq_left (show j + 1 ≤ ((⟨j + 1, hj3⟩ : Fin (N + 3)) : ℕ) from le_rfl),
      hC'.face_eq u ⟨j + 1, hj3⟩ rfl] at e
    have e1 : ∀ i : Fin (N + 2),
        (if j + 1 ≤ ((⟨j + 1, hj3⟩ : Fin (N + 3)).succAbove i).val then
          (-1 : ℤ) ^ (((⟨j + 1, hj3⟩ : Fin (N + 3)).succAbove i : Fin (N + 3)) : ℕ) •
            φ (X.face ((⟨j + 1, hj3⟩ : Fin (N + 3)).succAbove i) (C' u)) else 0) =
        -(if j + 1 ≤ i.val then (-1 : ℤ) ^ (i : ℕ) • φ (C (X.face i u)) else 0) := by
      intro i
      by_cases h : j + 1 ≤ i.val
      · rw [Fin.succAbove_of_le_castSucc ⟨j + 1, hj3⟩ i (Fin.le_def.2 h), ite_eq_left h, hC2 u i h,
          ite_eq_left (by simp only [Fin.val_succ]; omega), Fin.val_succ, pow_succ, mul_neg_one,
          neg_smul]
      · rw [Fin.succAbove_of_castSucc_lt ⟨j + 1, hj3⟩ i (Fin.lt_def.2 (by simpa using h)),
          ite_eq_right h,
          ite_eq_right (by simpa using h), neg_zero]
    rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_neg_distrib] at e
    have e0 : (-1 : ℤ) ^ (j + 1) • φ u = ∑ i : Fin (N + 2),
        (if j + 1 ≤ i.val then (-1 : ℤ) ^ (i : ℕ) • φ (C (X.face i u)) else 0) :=
      add_neg_eq_zero.1 e
    have e2 := congrArg (fun a => (-1 : ℤ) ^ (j + 1) • a) e0
    simp only [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at e2
    rw [e2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : j + 1 ≤ i.val
    · rw [ite_eq_left h, ite_eq_left h]
      exact smul_comm _ _ _
    · rw [ite_eq_right h, ite_eq_right h, smul_zero]

/-- **From cut to cut.** -/
theorem Kan.exists_cutδ_eq {X : SSSet} (hX : Kan X) {N : ℕ} (s : ℕ → X.obj (op ⟨N + 1⟩) → A)
    (hs : ∀ j u, cutδ s j u = 0) (h0 : ∀ u, s 0 u = 0) (j : ℕ) (hj : j ≤ N + 2) :
    ∃ r : ℕ → X.obj (op ⟨N⟩) → A, ∀ j' ≤ j, ∀ u, cutδ r j' u = s j' u := by
  induction j with
  | zero =>
    refine ⟨fun _ _ => 0, fun j' hj' u => ?_⟩
    obtain rfl : j' = 0 := by omega
    rw [h0]
    simp [cutδ]
  | succ j ih =>
    obtain ⟨r, hr⟩ := ih (by omega)
    obtain ⟨ψ, hψ⟩ := hX.exact_ge (j := j) (N := N) (by omega)
      (fun u => s (j + 1) u - cutδ r (j + 1) u) (by
        intro u
        have e : cutδ s (j + 1) u - cutδ (cutδ r) (j + 1) u = 0 := by
          rw [hs, cutδ_cutδ, sub_zero]
        refine Eq.trans ?_ e
        change _ = (∑ i : Fin (N + 3), (-1 : ℤ) ^ (i : ℕ) • s (cut i (j + 1)) (X.face i u)) -
          ∑ i : Fin (N + 3), (-1 : ℤ) ^ (i : ℕ) • cutδ r (cut i (j + 1)) (X.face i u)
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← smul_sub]
        by_cases h : j + 1 ≤ i.val
        · have c : cut i.val (j + 1) = j + 1 := ite_eq_right (by omega)
          rw [ite_eq_left h, c]
        · have c : cut i.val (j + 1) = j := ite_eq_left (by omega)
          rw [ite_eq_right h, c, hr j le_rfl, sub_self, smul_zero])
    refine ⟨fun j' z => if j' = j + 1 then r j' z + ψ z else r j' z, fun j' hj' u => ?_⟩
    rcases Nat.lt_or_ge j j' with h | h
    · obtain rfl : j' = j + 1 := by omega
      have e : s (j + 1) u = cutδ r (j + 1) u + ∑ i : Fin (N + 2),
          (if j + 1 ≤ i.val then (-1 : ℤ) ^ (i : ℕ) • ψ (X.face i u) else 0) := by
        rw [← hψ u, add_sub_cancel]
      rw [e]
      simp only [cutδ]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : j + 1 ≤ i.val
      · have c : cut i.val (j + 1) = j + 1 := ite_eq_right (by omega)
        rw [ite_eq_left h, c, ite_eq_left rfl, smul_add]
      · have c : cut i.val (j + 1) = j := ite_eq_left (by omega)
        rw [ite_eq_right h, c, ite_eq_right (by omega), add_zero]
    · rw [← hr j' h u]
      simp only [cutδ]
      refine Finset.sum_congr rfl fun i _ => ?_
      have c : cut i.val j' ≤ j' := by
        unfold cut
        split_ifs <;> omega
      rw [ite_eq_right (by omega)]

end SSSet

end HenryConjecture641.Lib
