/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.SchutzF
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Schütz's formula

Particles `x 0 > x 1 > … > x (N-1)` jump to the right at rate one if the site is empty. The
determinant `D y t x = det (F (l - k) t (x k - y l))` solves the forward equation, is `δ_{x y}` at
`t = 0`, vanishes if the last particle is left of its start, and is summable.
-/

@[expose] public section

set_option autoImplicit false

open Filter Finset
open scoped Topology Nat

namespace FiniteRangeExclusion.Tasep

variable {N : ℕ}

/-- The matrix of Schütz's formula. -/
noncomputable def schutzMatrix (y : Fin N → ℤ) (t : ℝ) (x : Fin N → ℤ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k l => F ((l : ℤ) - (k : ℤ)) t (x k - y l)

/-- Schütz's determinant. -/
noncomputable def D (y : Fin N → ℤ) (t : ℝ) (x : Fin N → ℤ) : ℝ := (schutzMatrix y t x).det

theorem det_eq_sum_rows (M : Matrix (Fin N) (Fin N) ℝ) :
    M.det = ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

/-- The derivative of a determinant, row by row. -/
theorem hasDerivAt_det {M M' : ℝ → Matrix (Fin N) (Fin N) ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (M' t i j) t) :
    HasDerivAt (fun s => (M s).det) (∑ k, ((M t).updateRow k (M' t k)).det) t := by
  have h1 : ∀ σ : Equiv.Perm (Fin N), HasDerivAt
      (fun s => (Equiv.Perm.sign σ : ℝ) * ∏ i, M s i (σ i))
      ((Equiv.Perm.sign σ : ℝ) *
        ∑ k, (∏ i ∈ univ.erase k, M t i (σ i)) * M' t k (σ k)) t := by
    intro σ
    have := HasDerivAt.fun_finsetProd (u := univ) (f := fun i s => M s i (σ i))
      (f' := fun i => M' t i (σ i)) (x := t) (fun i _ => h i (σ i))
    simpa only [smul_eq_mul] using this.const_mul _
  have h2 := HasDerivAt.fun_sum (u := univ) fun σ _ => h1 σ
  simp only [det_eq_sum_rows]
  refine h2.congr_deriv ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← prod_erase_mul univ _ (mem_univ k), Matrix.updateRow_self]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [Matrix.updateRow_ne (ne_of_mem_erase hi)]

theorem schutzMatrix_update (y : Fin N → ℤ) (t : ℝ) (x : Fin N → ℤ) (k : Fin N) (v : ℤ) :
    schutzMatrix y t (Function.update x k v)
      = (schutzMatrix y t x).updateRow k (fun l => F ((l : ℤ) - (k : ℤ)) t (v - y l)) := by
  ext i j
  by_cases h : i = k
  · subst h
    simp [schutzMatrix]
  · simp [schutzMatrix, h]

theorem hasDerivAt_D (y : Fin N → ℤ) (t : ℝ) (x : Fin N → ℤ) :
    HasDerivAt (fun s => D y s x)
      (∑ k, (D y t (Function.update x k (x k - 1)) - D y t x)) t := by
  have h := hasDerivAt_det (M := fun s => schutzMatrix y s x)
    (M' := fun s => Matrix.of fun k l => F ((l : ℤ) - (k : ℤ)) s (x k - y l - 1)
      - F ((l : ℤ) - (k : ℤ)) s (x k - y l)) (t := t)
    (fun i j => hasDerivAt_F _ _ _)
  refine h.congr_deriv (sum_congr rfl fun k _ => ?_)
  unfold D
  rw [schutzMatrix_update]
  set A := schutzMatrix y t x with hA
  have e : (Matrix.of (fun k l : Fin N => F ((l : ℤ) - (k : ℤ)) t (x k - y l - 1)
      - F ((l : ℤ) - (k : ℤ)) t (x k - y l))) k
      = (fun l : Fin N => F ((l : ℤ) - (k : ℤ)) t (x k - 1 - y l)) + (-1 : ℝ) • A k := by
    funext l
    simp only [Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hA, schutzMatrix]
    rw [sub_right_comm (x k) (y l) 1]
    ring
  rw [e, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  ring

/-- The boundary condition: two neighbouring particles. -/
theorem D_update_of_adjacent (y : Fin N → ℤ) (t : ℝ) (x : Fin N → ℤ) (k j : Fin N)
    (hj : (j : ℕ) = k + 1) (hx : x k = x j + 1) :
    D y t (Function.update x k (x k - 1)) = D y t x := by
  have hne : k ≠ j := by
    intro h
    rw [h] at hj
    omega
  unfold D
  rw [schutzMatrix_update]
  have e : (fun l : Fin N => F ((l : ℤ) - (k : ℤ)) t (x k - 1 - y l))
      = schutzMatrix y t x k + schutzMatrix y t x j := by
    funext l
    simp only [Pi.add_apply, schutzMatrix, Matrix.of_apply]
    have h1 : x k - 1 = x j := by omega
    have h2 : x k - y l = x j - y l + 1 := by omega
    have h3 : (l : ℤ) - (j : ℤ) = (l : ℤ) - (k : ℤ) - 1 := by
      rw [hj]
      push_cast
      ring
    rw [h1, h2, h3, ← F_sub_F]
    ring
  rw [e, Matrix.det_updateRow_add_self _ hne]

/-- The configurations: strictly decreasing positions. -/
theorem sub_le_sub_of_strictAnti {x : Fin N → ℤ} (hx : StrictAnti x) {k l : Fin N} (h : k ≤ l) :
    ((l : ℕ) : ℤ) - (k : ℕ) ≤ x k - x l := by
  have key : ∀ (d : ℕ) (k l : Fin N), (l : ℕ) = k + d → (d : ℤ) ≤ x k - x l := by
    intro d
    induction d with
    | zero =>
      intro k l h
      have : k = l := Fin.ext (by omega)
      simp [this]
    | succ d ih =>
      intro k l h
      have hm : (k : ℕ) + d < N := by have := l.isLt; omega
      have h1 := ih k ⟨k + d, hm⟩ rfl
      have h2 : x l < x ⟨k + d, hm⟩ := hx (Fin.lt_def.2 (by simp only []; omega))
      push_cast
      omega
  have hle : (k : ℕ) ≤ l := h
  have := key (l - k) k l (by omega)
  omega

theorem strictAnti_update_sub {x : Fin N → ℤ} (hx : StrictAnti x) (k : Fin N) :
    StrictAnti (Function.update x k (x k - 1))
      ↔ ¬ ∃ j : Fin N, (j : ℕ) = k + 1 ∧ x k = x j + 1 := by
  constructor
  · rintro h ⟨j, hj, hxj⟩
    have hkj : k < j := Fin.lt_def.2 (by omega)
    have := h hkj
    rw [Function.update_self, Function.update_of_ne hkj.ne'] at this
    omega
  · intro h a b hab
    have hxab := hx hab
    by_cases ha : a = k
    · subst ha
      rw [Function.update_self, Function.update_of_ne hab.ne']
      have hlt : (a : ℕ) + 1 < N := by
        have := b.isLt
        have : (a : ℕ) < b := hab
        omega
      have h1 : x a ≠ x ⟨a + 1, hlt⟩ + 1 := fun e => h ⟨⟨a + 1, hlt⟩, rfl, e⟩
      have h2 : x ⟨a + 1, hlt⟩ < x a := hx (Fin.lt_def.2 (Nat.lt_succ_self _))
      have h3 : x b ≤ x ⟨a + 1, hlt⟩ := hx.antitone (Fin.le_def.2 (Nat.succ_le_of_lt hab))
      omega
    · rw [Function.update_of_ne ha]
      by_cases hb : b = k
      · subst hb
        rw [Function.update_self]
        omega
      · rw [Function.update_of_ne hb]
        exact hxab

theorem strictAnti_update_add {x : Fin N → ℤ} (hx : StrictAnti x) (k : Fin N) :
    StrictAnti (Function.update x k (x k + 1))
      ↔ ¬ ∃ j : Fin N, (k : ℕ) = j + 1 ∧ x j = x k + 1 := by
  constructor
  · rintro h ⟨j, hj, hxj⟩
    have hjk : j < k := Fin.lt_def.2 (by omega)
    have := h hjk
    rw [Function.update_self, Function.update_of_ne hjk.ne] at this
    omega
  · intro h a b hab
    have hxab := hx hab
    by_cases hb : b = k
    · subst hb
      rw [Function.update_self, Function.update_of_ne hab.ne]
      have hab' : (a : ℕ) < b := hab
      have hlt : (b : ℕ) - 1 < N := by have := b.isLt; omega
      have h1 : x ⟨b - 1, hlt⟩ ≠ x b + 1 := fun e =>
        h ⟨⟨b - 1, hlt⟩, by simp only []; omega, e⟩
      have h2 : x b < x ⟨b - 1, hlt⟩ := hx (Fin.lt_def.2 (by simp only []; omega))
      have h3 : x ⟨b - 1, hlt⟩ ≤ x a := hx.antitone (Fin.le_def.2 (by simp only []; omega))
      omega
    · rw [Function.update_of_ne hb]
      by_cases ha : a = k
      · subst ha
        rw [Function.update_self]
        omega
      · rw [Function.update_of_ne ha]
        exact hxab

open scoped Classical in
/-- The right side of the forward equation of TASEP. -/
noncomputable def forward (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) : ℝ :=
  (∑ k, if StrictAnti (Function.update x k (x k - 1)) then u (Function.update x k (x k - 1))
      else 0)
    - ∑ k : Fin N, if StrictAnti (Function.update x k (x k + 1)) then u x else 0

/-- **Schütz's determinant solves the forward equation.** -/
theorem hasDerivAt_D_forward (y : Fin N → ℤ) (t : ℝ) {x : Fin N → ℤ} (hx : StrictAnti x) :
    HasDerivAt (fun s => D y s x) (forward (D y t) x) t := by
  classical
  refine (hasDerivAt_D y t x).congr_deriv ?_
  set P : Fin N → Prop := fun k => ∃ j : Fin N, (j : ℕ) = k + 1 ∧ x k = x j + 1 with hP
  set Q : Fin N → Prop := fun k => ∃ j : Fin N, (k : ℕ) = j + 1 ∧ x j = x k + 1 with hQ
  have h1 : ∀ k : Fin N, (if StrictAnti (Function.update x k (x k - 1)) then
      D y t (Function.update x k (x k - 1)) else 0)
      = D y t (Function.update x k (x k - 1)) - (if P k then D y t x else 0) := by
    intro k
    by_cases h : P k
    · have hn : ¬ StrictAnti (Function.update x k (x k - 1)) := by
        rw [strictAnti_update_sub hx, not_not]
        exact h
      obtain ⟨j, hj, hxj⟩ := h
      rw [if_neg hn, if_pos ⟨j, hj, hxj⟩, D_update_of_adjacent y t x k j hj hxj, sub_self]
    · have hs : StrictAnti (Function.update x k (x k - 1)) := (strictAnti_update_sub hx k).2 h
      rw [if_pos hs, if_neg h, sub_zero]
  have h2 : ∀ k : Fin N, (if StrictAnti (Function.update x k (x k + 1)) then D y t x else 0)
      = D y t x - (if Q k then D y t x else 0) := by
    intro k
    by_cases h : Q k
    · have hn : ¬ StrictAnti (Function.update x k (x k + 1)) := by
        rw [strictAnti_update_add hx, not_not]
        exact h
      rw [if_neg hn, if_pos h, sub_self]
    · have hs : StrictAnti (Function.update x k (x k + 1)) := (strictAnti_update_add hx k).2 h
      rw [if_pos hs, if_neg h, sub_zero]
  have hcard : (univ.filter P).card = (univ.filter Q).card := by
    refine card_bij (fun k hk => (mem_filter.1 hk).2.choose) ?_ ?_ ?_
    · intro k hk
      obtain ⟨hj, hxj⟩ := (mem_filter.1 hk).2.choose_spec
      exact mem_filter.2 ⟨mem_univ _, k, hj, hxj⟩
    · intro a ha b hb hab
      have e1 := (mem_filter.1 ha).2.choose_spec.1
      have e2 := (mem_filter.1 hb).2.choose_spec.1
      rw [hab] at e1
      exact Fin.ext (by omega)
    · intro b hb
      obtain ⟨j, hj, hxj⟩ := (mem_filter.1 hb).2
      have hPj : P j := ⟨b, hj, hxj⟩
      refine ⟨j, mem_filter.2 ⟨mem_univ _, hPj⟩, ?_⟩
      have e := hPj.choose_spec.1
      exact Fin.ext (by omega)
  have h3 : (∑ k, if P k then D y t x else 0) = ∑ k, if Q k then D y t x else 0 := by
    rw [← sum_filter, ← sum_filter, sum_const, sum_const, hcard]
  unfold forward
  simp only [h1, h2, sum_sub_distrib]
  rw [h3]
  ring

/-- The last particle cannot be left of its start. -/
theorem D_eq_zero_of_last_lt {m : ℕ} {y : Fin (m + 1) → ℤ} (hy : StrictAnti y) (t : ℝ)
    {x : Fin (m + 1) → ℤ} (h : x (Fin.last m) < y (Fin.last m)) : D y t x = 0 := by
  refine Matrix.det_eq_zero_of_row_eq_zero (Fin.last m) fun l => ?_
  have hl := sub_le_sub_of_strictAnti hy (Fin.le_last l)
  have hlm : (l : ℕ) ≤ m := Nat.lt_succ_iff.1 l.isLt
  simp only [Fin.val_last] at hl
  simp only [schutzMatrix, Matrix.of_apply, Fin.val_last]
  exact F_eq_zero_of_lt (by omega) t (by omega)

/-- **The initial condition.** -/
theorem D_zero : ∀ {N : ℕ} {y x : Fin N → ℤ}, StrictAnti y → StrictAnti x →
    D y 0 x = if x = y then 1 else 0 := by
  intro N
  induction N with
  | zero =>
    intro y x _ _
    have : x = y := funext fun k => k.elim0
    simp [D, this]
  | succ m ih =>
    intro y x hy hx
    have hcast : StrictMono (Fin.castSucc : Fin m → Fin (m + 1)) := fun _ _ h => h
    rcases lt_trichotomy (x (Fin.last m)) (y (Fin.last m)) with h | h | h
    · rw [D_eq_zero_of_last_lt hy 0 h, if_neg]
      intro e
      rw [e] at h
      exact lt_irrefl _ h
    · have hcol : ∀ k : Fin (m + 1), k ≠ Fin.last m →
          schutzMatrix y 0 x k (Fin.last m) = 0 := by
        intro k hk
        have hk' : k < Fin.last m := Fin.lt_last_iff_ne_last.2 hk
        have hk'' : (k : ℕ) < m := hk'
        have := sub_le_sub_of_strictAnti hx (Fin.le_last k)
        simp only [Fin.val_last] at this
        simp only [schutzMatrix, Matrix.of_apply, Fin.val_last]
        exact F_zero_of_pos _ (by omega)
      have hdiag : schutzMatrix y 0 x (Fin.last m) (Fin.last m) = 1 := by
        simp only [schutzMatrix, Matrix.of_apply, sub_self, h]
        exact F_zero_zero
      have hdet : D y 0 x = D (y ∘ Fin.castSucc) 0 (x ∘ Fin.castSucc) := by
        unfold D
        rw [Matrix.det_succ_column _ (Fin.last m), sum_eq_single (Fin.last m)]
        · rw [hdiag, Fin.val_last, Even.neg_one_pow ⟨m, rfl⟩, one_mul, one_mul]
          congr 1
          ext i j
          simp [schutzMatrix]
        · intro k _ hk
          rw [hcol k hk, mul_zero, zero_mul]
        · exact fun h => absurd (mem_univ _) h
      rw [hdet, ih (hy.comp_strictMono hcast) (hx.comp_strictMono hcast)]
      have : (x ∘ Fin.castSucc = y ∘ Fin.castSucc) ↔ x = y := by
        refine ⟨fun e => funext fun k => ?_, fun e => by rw [e]⟩
        induction k using Fin.lastCases with
        | last => exact h
        | cast i => exact congrFun e i
      simp only [this]
    · rw [if_neg (fun e => by rw [e] at h; exact lt_irrefl _ h)]
      refine Matrix.det_eq_zero_of_column_eq_zero (Fin.last m) fun k => ?_
      have := sub_le_sub_of_strictAnti hx (Fin.le_last k)
      have hkm : (k : ℕ) ≤ m := Nat.lt_succ_iff.1 k.isLt
      simp only [Fin.val_last] at this
      simp only [schutzMatrix, Matrix.of_apply, Fin.val_last]
      exact F_zero_of_pos _ (by omega)

end FiniteRangeExclusion.Tasep
