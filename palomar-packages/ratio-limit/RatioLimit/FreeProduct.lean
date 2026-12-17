/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RatioLimit.TwoDoors
public import RatioLimit.Walk
public import Mathlib.GroupTheory.CoprodI
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A random walk on a free product of two groups

`Good i` is the set of all elements of the free product whose reduced word does not end with a letter
of the factor `i`. The walk (which multiplies from the left) can leave this set only by a step of the
factor `i` from `1`. This gives the recursions of `TwoDoors`.
-/

@[expose] public section

set_option autoImplicit false


open Finset Monoid Monoid.CoprodI

namespace RatioLimit

namespace FreeProduct

variable {M : Bool → Type*} [∀ i, Group (M i)]

section words

open Classical in
/-- The reduced word of an element of the free product. -/
noncomputable def wd (x : CoprodI M) : Word M := x • (Word.empty : Word M)

/-- The last letter of the word is not from the factor `i`. -/
def LastNe (i : Bool) (w : Word M) : Prop := ∀ l ∈ w.toList.getLast?, l.1 ≠ i

/-- The reduced word of `x` does not end with a letter of the factor `i`. -/
def Good (i : Bool) (x : CoprodI M) : Prop := LastNe i (wd x)

open Classical in
theorem prod_wd (x : CoprodI M) : (wd x).prod = x := by
  rw [wd, Word.prod_smul, Word.prod_empty, mul_one]

theorem lastNe_rcons_of_ne {i j : Bool} (p : Word.Pair M j) (hp : p.tail.toList ≠ []) :
    open Classical in LastNe i (Word.rcons p) ↔ LastNe i p.tail := by
  classical
  unfold Word.rcons
  split_ifs with h
  · exact Iff.rfl
  · unfold LastNe
    have h2 : (Word.cons p.head p.tail p.fstIdx_ne h).toList = ⟨j, p.head⟩ :: p.tail.toList := rfl
    rw [h2]
    cases hl : p.tail.toList with
    | nil => exact absurd hl hp
    | cons a l => rw [List.getLast?_cons_cons]

theorem lastNe_rcons_of_eq {i j : Bool} (p : Word.Pair M j) (hp : p.tail.toList = []) :
    open Classical in LastNe i (Word.rcons p) ↔ p.head = 1 ∨ j ≠ i := by
  classical
  unfold Word.rcons
  split_ifs with h
  · simp [LastNe, hp, h]
  · unfold LastNe
    have h2 : (Word.cons p.head p.tail p.fstIdx_ne h).toList = ⟨j, p.head⟩ :: p.tail.toList := rfl
    rw [h2, hp]
    simp [h]

open Classical in
theorem rcons_equivPair (j : Bool) (w : Word M) : Word.rcons (Word.equivPair j w) = w := by
  rw [← Word.equivPair_symm, Equiv.symm_apply_apply]

open Classical in
theorem wd_of_mul (j : Bool) (m : M j) (x : CoprodI M) :
    wd (of m * x) = Word.rcons
      { Word.equivPair j (wd x) with head := m * (Word.equivPair j (wd x)).head } := by
  rw [wd, mul_smul, Word.of_smul_def]
  rfl

theorem eq_one_of_toList_nil {x : CoprodI M} (h : (wd x).toList = []) : x = 1 := by
  classical
  have h2 : wd x = Word.empty := Word.ext h
  rw [← prod_wd x, h2, Word.prod_empty]

theorem good_one (i : Bool) : Good i (1 : CoprodI M) := by
  classical
  have h : wd (1 : CoprodI M) = Word.empty := one_smul _ _
  unfold Good
  rw [h]
  intro l hl
  simp [Word.empty] at hl

theorem good_of_mul_other {i j : Bool} (hij : j ≠ i) {x : CoprodI M} (hx : Good i x) (m : M j) :
    Good i (of m * x) := by
  classical
  unfold Good at *
  rw [wd_of_mul]
  let q : Word.Pair M j :=
    { Word.equivPair j (wd x) with head := m * (Word.equivPair j (wd x)).head }
  by_cases ht : (Word.equivPair j (wd x)).tail.toList = []
  · exact (lastNe_rcons_of_eq q ht).2 (Or.inr hij)
  · refine (lastNe_rcons_of_ne q ht).2 ?_
    rw [← rcons_equivPair j (wd x)] at hx
    exact (lastNe_rcons_of_ne _ ht).1 hx

theorem good_of_mul_same {i : Bool} {x : CoprodI M} (hx : Good i x) (h1 : x ≠ 1) (m : M i) :
    Good i (of m * x) := by
  classical
  unfold Good at *
  rw [wd_of_mul]
  let q : Word.Pair M i :=
    { Word.equivPair i (wd x) with head := m * (Word.equivPair i (wd x)).head }
  by_cases ht : (Word.equivPair i (wd x)).tail.toList = []
  · exfalso
    apply h1
    rw [← rcons_equivPair i (wd x)] at hx
    have h2 : (Word.equivPair i (wd x)).head = 1 :=
      ((lastNe_rcons_of_eq _ ht).1 hx).resolve_right fun h => h rfl
    have h3 : Word.rcons (Word.equivPair i (wd x)) = (Word.equivPair i (wd x)).tail := by
      unfold Word.rcons; exact dite_eq_left h2
    refine eq_one_of_toList_nil ?_
    rw [← rcons_equivPair i (wd x), h3, ht]
  · refine (lastNe_rcons_of_ne q ht).2 ?_
    rw [← rcons_equivPair i (wd x)] at hx
    exact (lastNe_rcons_of_ne _ ht).1 hx

theorem eq_one_of_good_of {i : Bool} {m : M i} (h : Good i (of m : CoprodI M)) : m = 1 := by
  classical
  have h0 : wd (1 : CoprodI M) = Word.empty := one_smul _ _
  have h1 : Word.fstIdx (Word.empty : Word M) ≠ some i := by simp [Word.fstIdx, Word.empty]
  have h2 := wd_of_mul i m 1
  rw [h0, Word.equivPair_eq_of_fstIdx_ne h1, mul_one] at h2
  unfold Good at h
  rw [h2] at h
  have h3 := (lastNe_rcons_of_eq _ rfl).1 h
  simpa using h3

end words

variable (L : ∀ i, Law (M i)) (α : Bool → ℝ) (hα : ∀ i, 0 < α i) (hs : α false + α true = 1)

/-- One step of the walk on the free product: choose the factor `i` with probability `α i`, then make a
step of the walk on this factor. -/
noncomputable def mix : Law (CoprodI M) where
  ι := Σ i, (L i).ι
  w p := α p.1 * (L p.1).w p.2
  g p := of ((L p.1).g p.2)
  w_pos p := mul_pos (hα _) ((L _).w_pos _)
  w_sum := by
    rw [Fintype.sum_sigma]
    simp only [← mul_sum, (L _).w_sum, Fintype.sum_bool]
    linarith

/-- The step law of the factor `i`, on the free product. -/
def side (i : Bool) : Law (CoprodI M) := (L i).map (of : M i →* CoprodI M)

theorem mix_T (i : Bool) (f : CoprodI M → ℝ) :
    (mix L α hα hs).T f = α i • (side L i).T f + α (!i) • (side L (!i)).T f := by
  funext x
  have h : (mix L α hα hs).T f x = α true * (side L true).T f x + α false * (side L false).T f x := by
    simp only [Law.T, mul_sum]
    refine (Fintype.sum_sigma _).trans ?_
    rw [Fintype.sum_bool]
    congr 1 <;> exact sum_congr rfl fun s _ => mul_assoc _ _ _
  rw [h]
  cases i
  · simp [add_comm]
  · simp

theorem mix_R (f : CoprodI M → ℝ) (x : CoprodI M) :
    (mix L α hα hs).R f x = α false * (side L false).R f x + α true * (side L true).R f x := by
  simp only [Law.R, mul_sum]
  refine (Fintype.sum_sigma _).trans ?_
  rw [Fintype.sum_bool, add_comm]
  congr 1 <;> exact sum_congr rfl fun s _ => mul_assoc _ _ _

/-- The walk that never makes a step of the factor `i` from `1`. -/
noncomputable def V (i : Bool) : ℕ → CoprodI M → ℝ
  | 0 => dirac
  | n + 1 => α i • (side L i).T (V i n - V i n 1 • dirac) + α (!i) • (side L (!i)).T (V i n)

include hα in
theorem V_nonneg (i : Bool) (n : ℕ) (x : CoprodI M) : 0 ≤ V L α i n x := by
  induction n generalizing x with
  | zero => exact dirac_nonneg x
  | succ n ih =>
    refine add_nonneg (mul_nonneg (hα _).le (Law.T_nonneg _ (fun y => ?_) x))
      (mul_nonneg (hα _).le (Law.T_nonneg _ ih x))
    by_cases hy : y = 1
    · subst hy; simp
    · simpa [dirac_of_ne hy] using ih y

theorem V_eq_zero (i : Bool) (n : ℕ) (x : CoprodI M) (hx : ¬ Good i x) : V L α i n x = 0 := by
  induction n generalizing x with
  | zero =>
    refine dirac_of_ne ?_
    rintro rfl; exact hx (good_one i)
  | succ n ih =>
    have h1 : (side L i).T (V L α i n - V L α i n 1 • dirac) x = 0 := by
      refine sum_eq_zero fun s _ => ?_
      have hy : (V L α i n - V L α i n 1 • dirac : CoprodI M → ℝ) ((of ((L i).g s))⁻¹ * x) = 0 := by
        by_cases hy : (of ((L i).g s))⁻¹ * x = 1
        · rw [hy]; simp
        · have h2 : ¬ Good i ((of ((L i).g s))⁻¹ * x) := by
            intro h; apply hx
            have h3 := good_of_mul_same h hy ((L i).g s)
            rwa [mul_inv_cancel_left] at h3
          simp [ih _ h2, dirac_of_ne hy]
      exact mul_eq_zero_of_right _ hy
    have h2 : (side L (!i)).T (V L α i n) x = 0 := by
      refine sum_eq_zero fun s _ => mul_eq_zero_of_right _ (ih _ ?_)
      intro h; apply hx
      have h3 := good_of_mul_other (i := i) (j := !i) (by cases i <;> simp) h ((L (!i)).g s)
      have h4 : (of ((L (!i)).g s) : CoprodI M) * ((side L (!i)).g s)⁻¹ = 1 := mul_inv_cancel _
      rwa [← mul_assoc, h4, one_mul] at h3
    simp [V, h1, h2]

/-- On the factor `i` this walk is found only at `1`. -/
theorem V_comp_of (i : Bool) (n : ℕ) :
    V L α i n ∘ (of : M i →* CoprodI M) = V L α i n 1 • dirac := by
  funext m
  by_cases hm : m = 1
  · subst hm; simp
  · have h : ¬ Good i (of m : CoprodI M) := fun h => hm (eq_one_of_good_of h)
    simp [V_eq_zero L α i n _ h, dirac_of_ne hm]

theorem mix_T_V (i : Bool) (n : ℕ) : (mix L α hα hs).T (V L α i n) =
    V L α i (n + 1) + (α i * V L α i n 1) • (side L i).R dirac := by
  have h : V L α i (n + 1) = α i • (side L i).T (V L α i n - V L α i n 1 • dirac) +
      α (!i) • (side L (!i)).T (V L α i n) := rfl
  rw [h, mix_T L α hα hs i, Law.T_sub, Law.T_smul, ← Law.T_dirac]
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- Cut the walk at its last step of the factor `i` from `1`. -/
theorem prob_succ_eq (i : Bool) (n : ℕ) : (mix L α hα hs).prob (n + 1) =
    V L α i (n + 1) + α i • ∑ x ∈ antidiagonal n,
      V L α i x.1 1 • (side L i).R ((mix L α hα hs).prob x.2) := by
  induction n with
  | zero =>
    have h := mix_T_V L α hα hs i 0
    have h0 : V L α i 0 = dirac := rfl
    rw [h0, dirac_one, mul_one] at h
    rw [Law.prob_succ, Law.prob_zero, h]
    simp [h0, Law.prob_zero]
  | succ n ih =>
    rw [Law.prob_succ, ih, Law.T_add, mix_T_V, Law.T_smul, Law.T_sum, Nat.sum_antidiagonal_succ',
      smul_add, Law.prob_zero, add_assoc, smul_smul]
    congr 3
    refine sum_congr rfl fun x _ => ?_
    rw [Law.T_smul, Law.prob_succ]
    congr 1
    exact Law.T_R_comm _ _ _

/-- The chance to be at `1` after `n` steps of the walk on the free product and `k` steps of the walk
on the factor `i`. -/
noncomputable def H (i : Bool) (k n : ℕ) : ℝ := (side L i).R^[k] ((mix L α hα hs).prob n) 1

theorem H_one (i : Bool) (n : ℕ) : H L α hα hs i 1 n =
    ∑ s, (L i).w s * (mix L α hα hs).prob n (of ((L i).g s))⁻¹ := by
  have h : H L α hα hs i 1 n =
      ∑ s, (L i).w s * (mix L α hα hs).prob n (1 * (of ((L i).g s))⁻¹) := rfl
  rw [h]
  exact sum_congr rfl fun s _ => by rw [one_mul]

theorem R_iter_V (i : Bool) (k n : ℕ) :
    (side L i).R^[k] (V L α i n) 1 = (L i).prob k 1 * V L α i n 1 := by
  have h := congrFun ((L i).map_R_iter_comp (of : M i →* CoprodI M) k (V L α i n)) 1
  rw [V_comp_of, Law.R_iter_smul, ← Law.prob_eq_R] at h
  simp only [Function.comp_apply, _root_.map_one, Pi.smul_apply, smul_eq_mul] at h
  rw [side, h, mul_comm]

/-- The walk on the free product satisfies the recursions of `TwoDoors`. -/
theorem twoDoors : TwoDoors (fun n => (mix L α hα hs).prob n 1) α (fun i k => (L i).prob k 1)
    (fun i n => V L α i n 1) (H L α hα hs) where
  p_zero := by simp [Law.prob_zero]
  p_le_one n := Law.prob_le_one _ n 1
  α_pos := hα
  B_nonneg i k := Law.prob_nonneg _ k 1
  u_zero i := dirac_one
  u_nonneg i n := V_nonneg L α hα i n 1
  H_nonneg i k n := Law.R_iter_nonneg _ k (Law.prob_nonneg _ n) 1
  H_zero i n := rfl
  H_start i k := by
    have h := R_iter_V L α i k 0
    have h0 : V L α i 0 = dirac := rfl
    rw [h0, dirac_one, mul_one] at h
    exact h
  H_succ i k n := by
    unfold H
    rw [prob_succ_eq L α hα hs i n, Law.R_iter_add, Law.R_iter_smul, Law.R_iter_sum]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Law.R_iter_smul]
    rw [R_iter_V]
    rfl
  p_succ n := by
    show (mix L α hα hs).prob (n + 1) 1 = _
    rw [Law.prob_succ_R, mix_R]
    rfl

end FreeProduct

end RatioLimit
