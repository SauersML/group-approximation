/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Pieces
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Fin.Basic

/-!
# A cycle of cells detects the cup product

`cellCriterion`: if the value of the cup product on a cycle of cells is 1, then the cup product is
no coboundary on the nerve of the poset.

Everything is a sum over chains `e₀, …, e_k` of cells, each in the boundary of the next one, where
the last cell is weighted by a cycle `ξ` (`CellCycle.wsum`). Leaving out a cell other than the first
gives zero (`wsum_face`). So if such a sum is paired with the equations by which a cochain `x`
represents a cocycle `z` on the shapes, only the values of `z` and of `x` remain
(`wsum_represents`). This is used three times:

* for `ζ` and the images of one point: the sums `B` of `y` over the chains that end in `ζ` form a
  cycle on the cells of degree 3;
* for `ζ` and `w`: the value is the sum of `z (m e) * B e`;
* for `B` and `m`: this is the sum of `x ∪ y` over the chains of seven cells, which is zero if
  `x ∪ y` is a coboundary.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641.Lib

/-! ## Tuples -/

namespace Tuple

variable {α : Type} {j k : ℕ}

/-- A tuple with a new first entry. -/
abbrev cons (a : α) (c : Fin k → α) : Fin (k + 1) → α := Fin.cons (α := fun _ => α) a c

/-- A tuple is its first entry together with the others. -/
def split : (Fin (k + 1) → α) ≃ α × (Fin k → α) where
  toFun c := (c 0, c ∘ Fin.succ)
  invFun p := cons p.1 p.2
  left_inv c := Fin.cons_self_tail (α := fun _ => α) c
  right_inv p := Prod.ext (Fin.cons_zero (α := fun _ => α) p.1 p.2)
    (funext fun i => Fin.cons_succ (α := fun _ => α) p.1 p.2 i)

/-- A tuple with one entry. -/
def single : (Fin 1 → α) ≃ α where
  toFun c := c 0
  invFun a _ := a
  left_inv c := funext fun i => congrArg c (Subsingleton.elim 0 i)
  right_inv _ := rfl

theorem comp_face (c : Fin (k + 2) → α) (i : Fin (k + 1)) :
    c ∘ i.succ.succAbove = cons (c 0) ((c ∘ Fin.succ) ∘ i.succAbove) := by
  funext l
  refine Fin.cases ?_ (fun l => ?_) l
  · exact (congrArg c (Fin.succ_succAbove_zero i)).trans
      (Fin.cons_zero (α := fun _ => α) (c 0) ((c ∘ Fin.succ) ∘ i.succAbove)).symm
  · exact (congrArg c (Fin.succ_succAbove_succ i l)).trans
      (Fin.cons_succ (α := fun _ => α) (c 0) ((c ∘ Fin.succ) ∘ i.succAbove) l).symm

theorem strictMono_of_tail [Preorder α] {t : Fin (k + 2) → α} (h : t 0 < (t ∘ Fin.succ) 0)
    (ht : StrictMono (t ∘ Fin.succ)) : StrictMono t := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · exact h
  · exact @ht i.castSucc i.succ (Fin.lt_def.2 (Nat.lt_succ_self i.val))

/-- The first `j + 1` entries. -/
def first (j k : ℕ) (c : Fin (k + j + 1) → α) : Fin (j + 1) → α :=
  fun i => c ⟨i.1, by have := i.2; omega⟩

/-- The last `k + 1` entries. -/
def last (j k : ℕ) (c : Fin (k + j + 1) → α) : Fin (k + 1) → α :=
  fun i => c ⟨j + i.1, by have := i.2; omega⟩

theorem first_zero (c : Fin (k + 0 + 1) → α) : first 0 k c = fun _ => c 0 :=
  funext fun i => congrArg c (Fin.ext (Nat.le_zero.1 (Nat.le_of_lt_succ i.2)))

theorem last_zero (c : Fin (k + 0 + 1) → α) : last 0 k c = c :=
  funext fun i => congrArg c (Fin.ext (Nat.zero_add i.1))

theorem first_succ (c : Fin (k + j + 1 + 1) → α) :
    first (j + 1) k c = cons (c 0) (first j k (c ∘ Fin.succ)) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (Fin.cons_zero (α := fun _ => α) (c 0) (first j k (c ∘ Fin.succ))).symm
  · exact (Fin.cons_succ (α := fun _ => α) (c 0) (first j k (c ∘ Fin.succ)) i).symm

theorem last_succ (c : Fin (k + j + 1 + 1) → α) :
    last (j + 1) k c = last j k (c ∘ Fin.succ) :=
  funext fun i => congrArg c (Fin.ext (Nat.add_right_comm j 1 i.1))

end Tuple

namespace Diagram

variable {E : NUCat.{0}} (D : Diagram E)

/-! ## The maps between the shapes modulo 2 -/

open Classical in
/-- How often `a` occurs in the image of `b`, modulo 2; zero if there is no map. -/
noncomputable def inc (p r : D.P) (b : (D.shape p).B) (a : (D.shape r).B) : ZMod 2 :=
  if h : p < r then ((D.incl h.le).c b a : ZMod 2) else 0

theorem inc_pos {p r : D.P} (h : p < r) (b : (D.shape p).B) (a : (D.shape r).B) :
    D.inc p r b a = ((D.incl h.le).c b a : ZMod 2) :=
  dite_eq_left h

theorem inc_neg {p r : D.P} (h : ¬ p < r) (b : (D.shape p).B) (a : (D.shape r).B) :
    D.inc p r b a = 0 :=
  dite_eq_right h

theorem inc_dim {p r : D.P} {b : (D.shape p).B} {a : (D.shape r).B} (h : D.inc p r b a ≠ 0) :
    (D.shape r).dim a = (D.shape p).dim b := by
  by_cases hp : p < r
  · refine (D.incl hp.le).dim_eq b a fun h₀ => h ?_
    rw [D.inc_pos hp, h₀, Nat.cast_zero]
  · exact absurd (D.inc_neg hp b a) h

theorem inc_trans {p q r : D.P} (h₁ : p < q) (h₂ : q < r) (b : (D.shape p).B)
    (a : (D.shape r).B) : ∑ e, D.inc p q b e * D.inc q r e a = D.inc p r b a := by
  have h : ((D.incl h₁.le).trans (D.incl h₂.le)).c b a = (D.incl (h₁.trans h₂).le).c b a :=
    congrArg (fun g : DirCx.ChMap (D.shape p) (D.shape r) => g.c b a) (D.incl_comp h₁.le h₂.le)
  rw [D.inc_pos (h₁.trans h₂), ← h]
  refine Eq.trans ?_ (Nat.cast_sum Finset.univ
    fun e => (D.incl h₁.le).c b e * (D.incl h₂.le).c e a).symm
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [D.inc_pos h₁, D.inc_pos h₂, Nat.cast_mul]

theorem inc_aug {p r : D.P} (h : p < r) {b : (D.shape p).B} (hb : (D.shape p).dim b = 0) :
    ∑ a, D.inc p r b a = 1 := by
  refine (Finset.sum_congr rfl fun a _ => D.inc_pos h b a).trans ?_
  refine (Nat.cast_sum Finset.univ fun a => (D.incl h.le).c b a).symm.trans ?_
  rw [(D.incl h.le).aug b hb, Nat.cast_one]

variable {D} in
/-- The second equation of `Represents`, with `inc`. -/
theorem Represents.succ_inc {n : ℕ} {z : ∀ p, (D.shape p).B → ZMod 2}
    {x : ∀ k, (Fin (k + 1) → D.P) → ZMod 2}
    {u : ∀ k, (Fin (k + 1) → D.P) → ∀ p, (D.shape p).B → ZMod 2} (h : D.Represents n z x u)
    {k : ℕ} {t : Fin (k + 2) → D.P} (ht : StrictMono t) (b : (D.shape (t 0)).B)
    (hb : k + 1 + (D.shape (t 0)).dim b = n) :
    (if (D.shape (t 0)).dim b = 0 then x (k + 1) t else 0) =
      ∑ a, ((D.shape (t 0)).d b a : ZMod 2) * u (k + 1) t (t 0) a +
      ∑ i : Fin (k + 1), u k (t ∘ i.succ.succAbove) (t 0) b +
      ∑ a, D.inc (t 0) ((t ∘ Fin.succ) 0) b a * u k (t ∘ Fin.succ) ((t ∘ Fin.succ) 0) a := by
  have h₁ : t 0 < (t ∘ Fin.succ) 0 := @ht 0 (Fin.succ 0) (Fin.succ_pos 0)
  simp only [D.inc_pos h₁]
  exact h.succ k t ht b hb

namespace CellCycle

variable {D} (C : D.CellCycle)

/-! ## Weighted sums over chains of cells -/

section Sums

variable (ξ : C.Q → ZMod 2)

/-- The weight of `c₀, …, c_k`: each cell in the boundary of the next one, the last one in `ξ`. -/
def weight : ∀ k : ℕ, (Fin (k + 1) → C.Q) → ZMod 2
  | 0, c => ξ (c 0)
  | k + 1, c => C.bd ((c ∘ Fin.succ) 0) (c 0) * weight k (c ∘ Fin.succ)

/-- The weighted sum over all chains of `k + 1` cells. -/
def wsum (k : ℕ) (G : (Fin (k + 1) → C.Q) → ZMod 2) : ZMod 2 :=
  ∑ c, C.weight ξ k c * G c

open Classical in
/-- The part of the sum that belongs to the chains beginning with `e`. -/
noncomputable def below (k : ℕ) (Y : (Fin (k + 1) → C.Q) → ZMod 2) (e : C.Q) : ZMod 2 :=
  C.wsum ξ k fun c => if c 0 = e then Y c else 0

variable {ξ} {k : ℕ}

theorem wsum_congr {G G' : (Fin (k + 1) → C.Q) → ZMod 2}
    (h : ∀ c, C.weight ξ k c ≠ 0 → G c = G' c) : C.wsum ξ k G = C.wsum ξ k G' := by
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : C.weight ξ k c = 0
  · rw [hc, zero_mul, zero_mul]
  · rw [h c hc]

theorem wsum_eq_zero {G : (Fin (k + 1) → C.Q) → ZMod 2}
    (h : ∀ c, C.weight ξ k c ≠ 0 → G c = 0) : C.wsum ξ k G = 0 :=
  (C.wsum_congr (G' := fun _ => 0) h).trans (Finset.sum_eq_zero fun _ _ => mul_zero _)

theorem wsum_add (G G' : (Fin (k + 1) → C.Q) → ZMod 2) :
    C.wsum ξ k (fun c => G c + G' c) = C.wsum ξ k G + C.wsum ξ k G' := by
  simp only [wsum, mul_add, Finset.sum_add_distrib]

theorem wsum_add₃ {G₁ G₂ G₃ : (Fin (k + 1) → C.Q) → ZMod 2} {v₁ v₂ v₃ : ZMod 2}
    (h₁ : C.wsum ξ k G₁ = v₁) (h₂ : C.wsum ξ k G₂ = v₂) (h₃ : C.wsum ξ k G₃ = v₃) :
    C.wsum ξ k (fun c => G₁ c + G₂ c + G₃ c) = v₁ + v₂ + v₃ := by
  rw [← h₁, ← h₂, ← h₃, ← C.wsum_add, ← C.wsum_add]

theorem wsum_sum {ι : Type} (s : Finset ι) (G : ι → (Fin (k + 1) → C.Q) → ZMod 2) :
    C.wsum ξ k (fun c => ∑ i ∈ s, G i c) = ∑ i ∈ s, C.wsum ξ k (G i) := by
  simp only [wsum, Finset.mul_sum]
  exact Finset.sum_comm

theorem wsum_zero_eq (G : (Fin (0 + 1) → C.Q) → ZMod 2) :
    C.wsum ξ 0 G = ∑ e, ξ e * G fun _ => e :=
  Fintype.sum_equiv Tuple.single _ _ fun c =>
    congrArg (fun c' => ξ (c 0) * G c') (Tuple.single.left_inv c).symm

/-- The sum over the first cell. -/
theorem wsum_head (k : ℕ) (G : C.Q → (Fin (k + 1) → C.Q) → ZMod 2) :
    C.wsum ξ (k + 1) (fun c => G (c 0) (c ∘ Fin.succ)) =
      ∑ a, C.wsum ξ k fun c => C.bd (c 0) a * G a c := by
  have h₁ : C.wsum ξ (k + 1) (fun c => G (c 0) (c ∘ Fin.succ)) =
      ∑ p : C.Q × (Fin (k + 1) → C.Q),
        C.weight ξ k p.2 * (C.bd (p.2 0) p.1 * G p.1 p.2) :=
    Fintype.sum_equiv Tuple.split _ _ fun c =>
      (mul_assoc (C.bd ((c ∘ Fin.succ) 0) (c 0)) (C.weight ξ k (c ∘ Fin.succ)) _).trans
        (mul_left_comm _ _ _)
  exact h₁.trans (Fintype.sum_prod_type _)

/-- The weights are supported on chains with increasing places and degrees. -/
theorem weight_chain {N : ℕ} (hN : ∀ e, ξ e ≠ 0 → C.deg e = N) (k : ℕ) :
    ∀ c : Fin (k + 1) → C.Q, C.weight ξ k c ≠ 0 →
      StrictMono (C.place ∘ c) ∧ C.deg (c 0) + k = N := by
  induction k with
  | zero =>
    refine fun c hc => ⟨fun i j hij => ?_, hN _ hc⟩
    have h₁ : i.val < j.val := Fin.lt_def.1 hij
    have h₂ : j.val < 0 + 1 := j.2
    omega
  | succ k ih =>
    intro c hc
    have hc' : C.bd ((c ∘ Fin.succ) 0) (c 0) * C.weight ξ k (c ∘ Fin.succ) ≠ 0 := hc
    obtain ⟨h₂, h₃⟩ := ih (c ∘ Fin.succ) (right_ne_zero_of_mul hc')
    obtain ⟨h₄, h₅⟩ := C.bd_lt _ _ (left_ne_zero_of_mul hc')
    exact ⟨Tuple.strictMono_of_tail h₄ h₂, by omega⟩

theorem wsum_face_aux (i : Fin (k + 1)) (F : C.Q → (Fin (k + 1) → C.Q) → ZMod 2) :
    C.wsum ξ (k + 1) (fun c => F (c 0) (c ∘ i.succ.succAbove)) =
      ∑ a, C.wsum ξ k fun c => C.bd (c 0) a * F a (Tuple.cons a (c ∘ i.succAbove)) :=
  (C.wsum_congr fun c _ => congrArg (F (c 0)) (Tuple.comp_face c i)).trans
    (C.wsum_head k fun a c => F a (Tuple.cons a (c ∘ i.succAbove)))

/-- **Leaving out a cell other than the first gives zero**, because `ξ` is a cycle. -/
theorem wsum_face (h : ∀ f, ∑ e, ξ e * C.bd e f = 0) :
    ∀ (i : Fin (k + 1)) (F : C.Q → (Fin (k + 1) → C.Q) → ZMod 2),
      C.wsum ξ (k + 1) (fun c => F (c 0) (c ∘ i.succ.succAbove)) = 0 := by
  induction k with
  | zero =>
    intro i F
    refine (C.wsum_face_aux i F).trans (Finset.sum_eq_zero fun a _ => ?_)
    refine (C.wsum_zero_eq _).trans ?_
    have h₁ (e : C.Q) : (fun _ : Fin (0 + 1) => e) ∘ i.succAbove = fun l : Fin 0 => l.elim0 :=
      funext fun l => l.elim0
    have h₂ (e : C.Q) :
        ξ e * (C.bd e a * F a (Tuple.cons a ((fun _ : Fin (0 + 1) => e) ∘ i.succAbove))) =
          ξ e * C.bd e a * F a (Tuple.cons a fun l : Fin 0 => l.elim0) := by
      rw [h₁ e, mul_assoc]
    refine (Finset.sum_congr rfl fun e _ => h₂ e).trans ?_
    rw [← Finset.sum_mul, h a, zero_mul]
  | succ k ih =>
    intro i F
    refine (C.wsum_face_aux i F).trans (Finset.sum_eq_zero fun a _ => ?_)
    refine Fin.cases ?_ (fun l => ?_) i
    · rw [Fin.succAbove_zero]
      refine (C.wsum_head k fun b c => C.bd b a * F a (Tuple.cons a c)).trans ?_
      refine (C.wsum_sum Finset.univ
        fun b c => C.bd (c 0) b * (C.bd b a * F a (Tuple.cons a c))).symm.trans ?_
      refine C.wsum_eq_zero fun c _ => ?_
      refine (Finset.sum_congr rfl fun b _ => (mul_assoc _ _ _).symm).trans ?_
      rw [← Finset.sum_mul, C.bd_bd, zero_mul]
    · exact ih l fun q c => C.bd q a * F a (Tuple.cons a c)

/-- Leaving out the first cell gives zero if the boundaries of the first cells have an even number
of elements. -/
theorem wsum_first (h : ∀ c, C.weight ξ k c ≠ 0 → ∑ a, C.bd (c 0) a = 0)
    (V : (Fin (k + 1) → D.P) → ZMod 2) :
    C.wsum ξ (k + 1) (fun c => V (C.place ∘ (c ∘ Fin.succ))) = 0 := by
  refine (C.wsum_head (ξ := ξ) k fun (_ : C.Q) (c : Fin (k + 1) → C.Q) =>
    V (C.place ∘ c)).trans ?_
  refine (C.wsum_sum (ξ := ξ) (k := k) Finset.univ fun (a : C.Q) (c : Fin (k + 1) → C.Q) =>
    C.bd (c 0) a * V (C.place ∘ c)).symm.trans ?_
  refine C.wsum_eq_zero fun c hc => ?_
  exact (Finset.sum_mul Finset.univ (C.bd (c 0)) (V (C.place ∘ c))).symm.trans
    (mul_eq_zero_of_left (h c hc) _)

/-- The faces other than the first, together. -/
theorem wsum_others (h : ∀ f, ∑ e, ξ e * C.bd e f = 0) (V : (Fin (k + 1) → D.P) → ZMod 2) :
    C.wsum ξ (k + 1)
      (fun c => ∑ i : Fin (k + 1), V (C.place ∘ (c ∘ i.succ.succAbove))) = 0 := by
  have h₁ (i : Fin (k + 1)) :
      C.wsum ξ (k + 1) (fun c => V (C.place ∘ (c ∘ i.succ.succAbove))) = 0 :=
    C.wsum_face h i fun (_ : C.Q) (c : Fin (k + 1) → C.Q) => V (C.place ∘ c)
  exact (C.wsum_sum (ξ := ξ) (k := k + 1) Finset.univ
    fun (i : Fin (k + 1)) (c : Fin (k + 1 + 1) → C.Q) =>
      V (C.place ∘ (c ∘ i.succ.succAbove))).trans (Finset.sum_eq_zero fun i _ => h₁ i)

/-- All faces together. -/
theorem wsum_facets (h : ∀ f, ∑ e, ξ e * C.bd e f = 0)
    (h' : ∀ c, C.weight ξ k c ≠ 0 → ∑ a, C.bd (c 0) a = 0)
    (V : (Fin (k + 1) → D.P) → ZMod 2) :
    C.wsum ξ (k + 1)
      (fun c => ∑ i : Fin (k + 1 + 1), V ((C.place ∘ c) ∘ i.succAbove)) = 0 := by
  have h₁ (c : Fin (k + 1 + 1) → C.Q) :
      ∑ i : Fin (k + 1 + 1), V ((C.place ∘ c) ∘ i.succAbove) = V (C.place ∘ (c ∘ Fin.succ)) +
        ∑ i : Fin (k + 1), V (C.place ∘ (c ∘ i.succ.succAbove)) := by
    have h₂ : (C.place ∘ c) ∘ (0 : Fin (k + 1 + 1)).succAbove = C.place ∘ (c ∘ Fin.succ) :=
      congrArg (fun s : Fin (k + 1) → Fin (k + 1 + 1) => C.place ∘ (c ∘ s)) Fin.succAbove_zero
    exact (Fin.sum_univ_succ fun i : Fin (k + 1 + 1) =>
      V ((C.place ∘ c) ∘ i.succAbove)).trans (congrArg (fun v => V v +
        ∑ i : Fin (k + 1), V (C.place ∘ (c ∘ i.succ.succAbove))) h₂)
  refine (C.wsum_congr (ξ := ξ) (k := k + 1) fun c _ => h₁ c).trans ?_
  refine (C.wsum_add (ξ := ξ) (k := k + 1) (fun c => V (C.place ∘ (c ∘ Fin.succ)))
    fun c => ∑ i : Fin (k + 1), V (C.place ∘ (c ∘ i.succ.succAbove))).trans ?_
  exact (congrArg₂ (· + ·) (C.wsum_first h' V) (C.wsum_others h V)).trans (add_zero 0)

/-! ## Cutting the chains at one cell -/

theorem wsum_by_head (h : C.Q → ZMod 2) (Y : (Fin (k + 1) → C.Q) → ZMod 2) :
    C.wsum ξ k (fun c => h (c 0) * Y c) = ∑ e, C.below ξ k Y e * h e := by
  simp only [below, wsum, Finset.sum_mul]
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Eq.symm ((Finset.sum_eq_single (c 0) (fun e _ he => ?_)
    fun hn => absurd (Finset.mem_univ _) hn).trans ?_)
  · rw [ite_eq_right (Ne.symm he), mul_zero, zero_mul]
  · rw [ite_eq_left rfl, mul_assoc, mul_comm (Y c)]

theorem below_deg {N : ℕ} (hN : ∀ e, ξ e ≠ 0 → C.deg e = N)
    {Y : (Fin (k + 1) → C.Q) → ZMod 2} {e : C.Q} (h : C.below ξ k Y e ≠ 0) :
    C.deg e + k = N := by
  by_contra hn
  refine h (C.wsum_eq_zero fun c hc => ite_eq_right fun he => hn ?_)
  rw [← he]
  exact (C.weight_chain hN k c hc).2

theorem wsum_split (Y : (Fin (k + 1) → C.Q) → ZMod 2) (j : ℕ) :
    ∀ X : (Fin (j + 1) → C.Q) → ZMod 2,
      C.wsum ξ (k + j) (fun c => X (Tuple.first j k c) * Y (Tuple.last j k c)) =
        C.wsum (C.below ξ k Y) j X := by
  induction j with
  | zero =>
    intro X
    refine Eq.trans ?_ (C.wsum_zero_eq X).symm
    refine Eq.trans ?_ (C.wsum_by_head (fun e => X fun _ => e) Y)
    exact C.wsum_congr fun c _ =>
      congrArg₂ (fun s t => X s * Y t) (Tuple.first_zero c) (Tuple.last_zero c)
  | succ j ih =>
    intro X
    have h₁ : C.wsum ξ (k + j + 1)
        (fun c => X (Tuple.first (j + 1) k c) * Y (Tuple.last (j + 1) k c)) =
        C.wsum ξ (k + j + 1) fun c => X (Tuple.cons (c 0) (Tuple.first j k (c ∘ Fin.succ))) *
          Y (Tuple.last j k (c ∘ Fin.succ)) :=
      C.wsum_congr fun c _ =>
        congrArg₂ (fun s t => X s * Y t) (Tuple.first_succ c) (Tuple.last_succ c)
    have h₂ : C.wsum (C.below ξ k Y) (j + 1) X =
        C.wsum (C.below ξ k Y) (j + 1) fun c => X (Tuple.cons (c 0) (c ∘ Fin.succ)) :=
      C.wsum_congr fun c _ => congrArg X (Tuple.split.left_inv c).symm
    refine h₁.trans ((C.wsum_head (k + j) fun a c =>
      X (Tuple.cons a (Tuple.first j k c)) * Y (Tuple.last j k c)).trans ?_)
    refine Eq.trans ?_ (h₂.trans (C.wsum_head j fun a d => X (Tuple.cons a d))).symm
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Eq.trans ?_ (ih fun d => C.bd (d 0) a * X (Tuple.cons a d))
    exact C.wsum_congr fun c _ => (mul_assoc _ _ _).symm

end Sums

/-! ## Boundaries in the shapes -/

theorem bdry_pair (g : C.Chain) (e : C.Q) (v : (D.shape (C.place e)).B → ZMod 2) :
    ∑ b, g e b * ∑ a, ((D.shape (C.place e)).d b a : ZMod 2) * v a =
      ∑ a, C.bdry g e a * v a := by
  simp only [bdry, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem push_eq (g : C.Chain) (e : C.Q) (a : (D.shape (C.place e)).B) :
    C.push g e a = ∑ f, C.bd e f * ∑ b, g f b * D.inc (C.place f) (C.place e) b a := by
  unfold CellCycle.push
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases h : C.place f < C.place e
  · rw [dite_eq_left h]
    exact congrArg (C.bd e f * ·)
      (Finset.sum_congr rfl fun b _ => congrArg (g f b * ·) (D.inc_pos h b a).symm)
  · rw [dite_eq_right h]
    refine (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ => ?_)).symm
    rw [D.inc_neg h, mul_zero]

theorem push_pair (g : C.Chain) (e : C.Q) (v : (D.shape (C.place e)).B → ZMod 2) :
    ∑ f, C.bd e f * ∑ b, g f b * ∑ a, D.inc (C.place f) (C.place e) b a * v a =
      ∑ a, C.push g e a * v a := by
  simp only [push_eq, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  refine Eq.trans ?_ Finset.sum_comm
  exact Finset.sum_congr rfl fun f _ => Finset.sum_comm

/-! ## The pairing with a representative -/

section Pairing

variable {n r N : ℕ} {ξ : C.Q → ZMod 2} {z : ∀ p, (D.shape p).B → ZMod 2}
  {x : ∀ k, (Fin (k + 1) → D.P) → ZMod 2}
  {u : ∀ k, (Fin (k + 1) → D.P) → ∀ p, (D.shape p).B → ZMod 2} {g : C.Chain}

/-- The sum of `u` over the boundaries of the chains `g`. -/
def bdryPart (ξ : C.Q → ZMod 2) (u : ∀ k, (Fin (k + 1) → D.P) → ∀ p, (D.shape p).B → ZMod 2)
    (g : C.Chain) (k : ℕ) : ZMod 2 :=
  C.wsum ξ k fun c => ∑ a, C.bdry g (c 0) a * u k (C.place ∘ c) (C.place (c 0)) a

theorem pair_zero (hN : N = n + 1 + r) (hdeg : ∀ e, ξ e ≠ 0 → C.deg e = N)
    (h : D.Represents (n + 1) z x u)
    (g_dim : ∀ e b, r ≤ C.deg e → C.deg e ≤ N → g e b ≠ 0 →
      (D.shape (C.place e)).dim b + r = C.deg e) :
    ∑ e, ξ e * ∑ b, g e b * z (C.place e) b = C.bdryPart ξ u g 0 := by
  refine (C.wsum_zero_eq fun c => ∑ b, g (c 0) b * z (C.place (c 0)) b).symm.trans ?_
  refine C.wsum_congr fun c hc => ?_
  have h₁ := (C.weight_chain hdeg 0 c hc).2
  refine Eq.trans ?_ (C.bdry_pair g (c 0) (u 0 (C.place ∘ c) (C.place (c 0))))
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : g (c 0) b = 0
  · rw [hb, zero_mul, zero_mul]
  · have h₂ := g_dim _ b (by omega) (by omega) hb
    have h₃ : (D.shape (C.place (c 0))).dim b = n + 1 := by omega
    have h₄ : ¬ (D.shape (C.place (c 0))).dim b = 0 := by omega
    have h₅ : z (C.place (c 0)) b +
        (if (D.shape (C.place (c 0))).dim b = 0 then x 0 (C.place ∘ c) else 0) =
        ∑ a, ((D.shape (C.place (c 0))).d b a : ZMod 2) *
          u 0 (C.place ∘ c) (C.place (c 0)) a := h.zero (C.place ∘ c) b h₃
    rw [ite_eq_right h₄, add_zero] at h₅
    rw [h₅]

theorem mul_add_sum {ι : Type} (s : Finset ι) (a A B : ZMod 2) (S : ι → ZMod 2) :
    a * (A + ∑ i ∈ s, S i + B) = a * A + ∑ i ∈ s, a * S i + a * B := by
  rw [mul_add, mul_add, Finset.mul_sum]

theorem pair_succ (hN : N = n + 1 + r) (hdeg : ∀ e, ξ e ≠ 0 → C.deg e = N)
    (hcl : ∀ f, ∑ e, ξ e * C.bd e f = 0) (h : D.Represents (n + 1) z x u)
    (g_dim : ∀ e b, r ≤ C.deg e → C.deg e ≤ N → g e b ≠ 0 →
      (D.shape (C.place e)).dim b + r = C.deg e)
    (g_bd : ∀ e a, r + 1 ≤ C.deg e → C.deg e ≤ N → C.bdry g e a = C.push g e a)
    {k : ℕ} (hk : k ≤ n) :
    C.wsum ξ (k + 1) (fun c => ∑ b, g (c 0) b *
      (if (D.shape (C.place (c 0))).dim b = 0 then x (k + 1) (C.place ∘ c) else 0)) =
      C.bdryPart ξ u g (k + 1) + C.bdryPart ξ u g k := by
  -- the faces other than the first
  have f₁ (i : Fin (k + 1)) : C.wsum ξ (k + 1) (fun c => ∑ b, g (c 0) b *
      u k (C.place ∘ (c ∘ i.succ.succAbove)) (C.place (c 0)) b) = 0 :=
    C.wsum_face hcl i fun (q : C.Q) (c : Fin (k + 1) → C.Q) =>
      ∑ b, g q b * u k (C.place ∘ c) (C.place q) b
  have p₁ : C.wsum ξ (k + 1) (fun c => ∑ i : Fin (k + 1), ∑ b, g (c 0) b *
      u k (C.place ∘ (c ∘ i.succ.succAbove)) (C.place (c 0)) b) = 0 :=
    (C.wsum_sum (ξ := ξ) (k := k + 1) Finset.univ
      fun (i : Fin (k + 1)) (c : Fin (k + 1 + 1) → C.Q) => ∑ b, g (c 0) b *
        u k (C.place ∘ (c ∘ i.succ.succAbove)) (C.place (c 0)) b).trans
      (Finset.sum_eq_zero fun i _ => f₁ i)
  -- the first face
  have p₂ : C.wsum ξ (k + 1) (fun c => ∑ b, g (c 0) b *
      ∑ a, D.inc (C.place (c 0)) (C.place ((c ∘ Fin.succ) 0)) b a *
        u k (C.place ∘ (c ∘ Fin.succ)) (C.place ((c ∘ Fin.succ) 0)) a) =
      C.bdryPart ξ u g k := by
    refine (C.wsum_head (ξ := ξ) k fun (q : C.Q) (c : Fin (k + 1) → C.Q) => ∑ b, g q b *
      ∑ a, D.inc (C.place q) (C.place (c 0)) b a *
        u k (C.place ∘ c) (C.place (c 0)) a).trans ?_
    refine (C.wsum_sum (ξ := ξ) (k := k) Finset.univ
      fun (q : C.Q) (c : Fin (k + 1) → C.Q) => C.bd (c 0) q * ∑ b, g q b *
        ∑ a, D.inc (C.place q) (C.place (c 0)) b a *
          u k (C.place ∘ c) (C.place (c 0)) a).symm.trans ?_
    refine C.wsum_congr fun c hc => ?_
    have hc₂ := (C.weight_chain hdeg k c hc).2
    refine (C.push_pair g (c 0) (u k (C.place ∘ c) (C.place (c 0)))).trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    have h₁ := g_bd (c 0) a (by omega) (by omega)
    rw [h₁]
  have p₀ : C.wsum ξ (k + 1) (fun c => ∑ a, C.bdry g (c 0) a *
      u (k + 1) (C.place ∘ c) (C.place (c 0)) a) = C.bdryPart ξ u g (k + 1) := rfl
  have p₃ := (C.wsum_add₃ p₀ p₁ p₂).trans
    (congrArg (· + C.bdryPart ξ u g k) (add_zero (C.bdryPart ξ u g (k + 1))))
  refine Eq.trans (C.wsum_congr fun c hc => ?_) p₃
  obtain ⟨hc₁, hc₂⟩ := C.weight_chain hdeg (k + 1) c hc
  have key (b : (D.shape (C.place (c 0))).B) : g (c 0) b *
      (if (D.shape (C.place (c 0))).dim b = 0 then x (k + 1) (C.place ∘ c) else 0) =
      g (c 0) b * ∑ a, ((D.shape (C.place (c 0))).d b a : ZMod 2) *
        u (k + 1) (C.place ∘ c) (C.place (c 0)) a +
      ∑ i : Fin (k + 1), g (c 0) b *
        u k (C.place ∘ (c ∘ i.succ.succAbove)) (C.place (c 0)) b +
      g (c 0) b * ∑ a, D.inc (C.place (c 0)) (C.place ((c ∘ Fin.succ) 0)) b a *
        u k (C.place ∘ (c ∘ Fin.succ)) (C.place ((c ∘ Fin.succ) 0)) a := by
    by_cases hb : g (c 0) b = 0
    · simp only [hb, zero_mul, Finset.sum_const_zero, add_zero]
    · have h₃ := g_dim _ b (by omega) (by omega) hb
      have h₄ : k + 1 + (D.shape (C.place (c 0))).dim b = n + 1 := by omega
      have h₅ : (if (D.shape (C.place (c 0))).dim b = 0 then x (k + 1) (C.place ∘ c) else 0) =
          ∑ a, ((D.shape (C.place (c 0))).d b a : ZMod 2) *
            u (k + 1) (C.place ∘ c) (C.place (c 0)) a +
          ∑ i : Fin (k + 1), u k (C.place ∘ (c ∘ i.succ.succAbove)) (C.place (c 0)) b +
          ∑ a, D.inc (C.place (c 0)) (C.place ((c ∘ Fin.succ) 0)) b a *
            u k (C.place ∘ (c ∘ Fin.succ)) (C.place ((c ∘ Fin.succ) 0)) a :=
        h.succ_inc hc₁ b h₄
      rw [h₅]
      exact mul_add_sum Finset.univ _ _ _ _
  refine (Finset.sum_congr rfl fun b _ => key b).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (C.bdry_pair g (c 0) (u (k + 1) (C.place ∘ c) (C.place (c 0)))) Finset.sum_comm) rfl

/-- **The pairing.** Let `ξ` be a cycle of cells of degree `N`, and let the chains `g e` have the
boundaries that belong to the cells. If `x` represents `z`, then the sum of `z` over the chains
`g e` with `e` in `ξ` is the sum of `x` over the chains of cells that end in `ξ`. -/
theorem wsum_represents (hN : N = n + 1 + r) (hdeg : ∀ e, ξ e ≠ 0 → C.deg e = N)
    (hcl : ∀ f, ∑ e, ξ e * C.bd e f = 0) (h : D.Represents (n + 1) z x u)
    (g_dim : ∀ e b, r ≤ C.deg e → C.deg e ≤ N → g e b ≠ 0 →
      (D.shape (C.place e)).dim b + r = C.deg e)
    (g_bd : ∀ e a, r + 1 ≤ C.deg e → C.deg e ≤ N → C.bdry g e a = C.push g e a) :
    ∑ e, ξ e * ∑ b, g e b * z (C.place e) b =
      C.wsum ξ (n + 1) fun c => (∑ b, g (c 0) b) * x (n + 1) (C.place ∘ c) := by
  have two : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  have last : C.bdryPart ξ u g (n + 1) = 0 := by
    refine C.wsum_eq_zero fun c hc => Finset.sum_eq_zero fun a _ => ?_
    have hc₂ := (C.weight_chain hdeg (n + 1) c hc).2
    have h₁ : C.bdry g (c 0) a = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : g (c 0) b = 0
      · rw [hb, zero_mul]
      · have h₃ := g_dim _ b (by omega) (by omega) hb
        have h₄ : (D.shape (C.place (c 0))).dim a + 1 ≠ (D.shape (C.place (c 0))).dim b := by
          omega
        rw [DirCx.d_eq_zero h₄, Int.cast_zero, mul_zero]
    rw [h₁, zero_mul]
  have const : ∀ k, k ≤ n → C.bdryPart ξ u g k = C.bdryPart ξ u g 0 := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      have h₁ := C.pair_succ hN hdeg hcl h g_dim g_bd (k := k) (by omega)
      refine (two _ _ (h₁.symm.trans ?_)).trans (ih (by omega))
      refine C.wsum_eq_zero fun c hc => Finset.sum_eq_zero fun b _ => ?_
      have hc₂ := (C.weight_chain hdeg (k + 1) c hc).2
      by_cases hb : g (c 0) b = 0
      · rw [hb, zero_mul]
      · have h₃ := g_dim _ b (by omega) (by omega) hb
        have h₄ : ¬ (D.shape (C.place (c 0))).dim b = 0 := by omega
        rw [ite_eq_right h₄, mul_zero]
  have h₁ := C.pair_succ hN hdeg hcl h g_dim g_bd (k := n) le_rfl
  rw [last, zero_add, const n le_rfl, ← C.pair_zero hN hdeg h g_dim] at h₁
  refine h₁.symm.trans (C.wsum_congr fun c hc => ?_)
  have hc₂ := (C.weight_chain hdeg (n + 1) c hc).2
  refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) (Finset.sum_mul _ _ _).symm
  by_cases hb : g (c 0) b = 0
  · rw [hb, zero_mul, zero_mul]
  · have h₃ := g_dim _ b (by omega) (by omega) hb
    have h₄ : (D.shape (C.place (c 0))).dim b = 0 := by omega
    rw [ite_eq_left h₄]

end Pairing

/-! ## The sums of `y` form a cycle -/

/-- The images of the point `b` of the shape of `f` in the shapes of the cells of degree 3 around
`f`. -/
noncomputable def pointChain (f : C.Q) (b : (D.shape (C.place f)).B) : C.Chain := fun e a =>
  if C.deg e = 3 then C.bd e f * D.inc (C.place f) (C.place e) b a else 0

theorem pointChain_of_eq {f : C.Q} {b : (D.shape (C.place f)).B} {e : C.Q} (h : C.deg e = 3)
    (a : (D.shape (C.place e)).B) :
    C.pointChain f b e a = C.bd e f * D.inc (C.place f) (C.place e) b a :=
  ite_eq_left h

theorem pointChain_of_ne {f : C.Q} {b : (D.shape (C.place f)).B} {e : C.Q} (h : C.deg e ≠ 3)
    (a : (D.shape (C.place e)).B) : C.pointChain f b e a = 0 :=
  ite_eq_right h

theorem push_pointChain {f : C.Q} {b : (D.shape (C.place f)).B} {e : C.Q}
    (a : (D.shape (C.place e)).B) : C.push (C.pointChain f b) e a = 0 := by
  have key (q : C.Q) : C.bd e q * ∑ b', C.pointChain f b q b' *
      D.inc (C.place q) (C.place e) b' a = C.bd e q * C.bd q f *
        (if C.deg e = 4 then D.inc (C.place f) (C.place e) b a else 0) := by
    by_cases h₁ : C.bd e q = 0
    · rw [h₁, zero_mul, zero_mul, zero_mul]
    · obtain ⟨hl, hd⟩ := C.bd_lt _ _ h₁
      rw [mul_assoc]
      refine congrArg (C.bd e q * ·) ?_
      by_cases h₂ : C.deg e = 4
      · have h₃ : C.deg q = 3 := by omega
        rw [ite_eq_left h₂]
        refine (Finset.sum_congr rfl fun b' _ =>
          (congrArg (· * D.inc (C.place q) (C.place e) b' a)
            (C.pointChain_of_eq h₃ b')).trans (mul_assoc _ _ _)).trans ?_
        rw [← Finset.mul_sum]
        by_cases h₄ : C.bd q f = 0
        · rw [h₄, zero_mul, zero_mul]
        · rw [D.inc_trans (C.bd_lt _ _ h₄).1 hl]
      · have h₃ : C.deg q ≠ 3 := by omega
        rw [ite_eq_right h₂, mul_zero]
        exact Finset.sum_eq_zero fun b' _ => by rw [C.pointChain_of_ne h₃, zero_mul]
  refine (C.push_eq _ e a).trans ((Finset.sum_congr rfl fun q _ => key q).trans ?_)
  rw [← Finset.sum_mul, C.bd_bd, zero_mul]

/-- **The sums of `y` over the chains that end in `ζ` form a cycle.** -/
theorem below_closed {z : ∀ p, (D.shape p).B → ZMod 2} {y : ∀ k, (Fin (k + 1) → D.P) → ZMod 2}
    {u : ∀ k, (Fin (k + 1) → D.P) → ∀ p, (D.shape p).B → ZMod 2} (hy : D.Represents 3 z y u)
    (f : C.Q) : ∑ e, C.below C.ζ 3 (fun c => y 3 (C.place ∘ c)) e * C.bd e f = 0 := by
  -- a point of the shape of `f`
  obtain ⟨b, hb⟩ : ∃ b, (D.shape (C.place f)).dim b = 0 := by
    obtain ⟨⟨b₀⟩, -⟩ := D.acyclic (C.place f)
    have key (l : ℕ) : ∀ b, (D.shape (C.place f)).dim b = l →
        ∃ a, (D.shape (C.place f)).dim a = 0 := by
      induction l with
      | zero => exact fun b hb => ⟨b, hb⟩
      | succ l ih =>
        intro b hb
        obtain ⟨a, ha⟩ := (D.good (C.place f)).pos true b (by omega)
        have h := (D.shape (C.place f)).bd_dim _ _ _ ha
        exact ih a (by omega)
    exact key _ b₀ rfl
  have g_dim : ∀ e a, 3 ≤ C.deg e → C.deg e ≤ 6 → C.pointChain f b e a ≠ 0 →
      (D.shape (C.place e)).dim a + 3 = C.deg e := by
    intro e a _ _ ha
    by_cases h₃ : C.deg e = 3
    · rw [C.pointChain_of_eq h₃] at ha
      have h₁ := D.inc_dim (right_ne_zero_of_mul ha)
      omega
    · exact absurd (C.pointChain_of_ne h₃ a) ha
  have g_bd : ∀ e a, 3 + 1 ≤ C.deg e → C.deg e ≤ 6 →
      C.bdry (C.pointChain f b) e a = C.push (C.pointChain f b) e a := by
    intro e a he _
    have h₃ : C.deg e ≠ 3 := by omega
    rw [C.push_pointChain]
    exact Finset.sum_eq_zero fun b' _ => by rw [C.pointChain_of_ne h₃, zero_mul]
  have h₁ := C.wsum_represents (n := 2) (r := 3) (N := 6) (g := C.pointChain f b) rfl
    C.ζ_deg C.closed hy g_dim g_bd
  refine (C.wsum_by_head (k := 3) (fun e => C.bd e f) fun c => y 3 (C.place ∘ c)).symm.trans ?_
  refine Eq.trans (C.wsum_congr fun c hc => ?_) (h₁.symm.trans ?_)
  · have hc₂ := (C.weight_chain C.ζ_deg 3 c hc).2
    have h₃ : C.deg (c 0) = 3 := by omega
    refine congrArg (· * y 3 (C.place ∘ c)) (Eq.symm ?_)
    change ∑ a, C.pointChain f b (c 0) a = C.bd (c 0) f
    refine (Finset.sum_congr rfl fun a _ => C.pointChain_of_eq h₃ a).trans ?_
    rw [← Finset.mul_sum]
    by_cases h₄ : C.bd (c 0) f = 0
    · rw [h₄, zero_mul]
    · rw [D.inc_aug (C.bd_lt _ _ h₄).1 hb, mul_one]
  · refine Finset.sum_eq_zero fun e _ => ?_
    by_cases he : C.ζ e = 0
    · rw [he, zero_mul]
    · have h₂ := C.ζ_deg e he
      have h₃ : C.deg e ≠ 3 := by omega
      exact mul_eq_zero_of_right _
        (Finset.sum_eq_zero fun a _ => by rw [C.pointChain_of_ne h₃, zero_mul])

/-! ## Coboundaries -/

/-- A coboundary has the value zero on the cycle of all chains of seven cells. -/
theorem wsum_coboundary (W : (Fin 6 → D.P) → ZMod 2) :
    C.wsum C.ζ 6 (fun c => ∑ i : Fin 7, W ((C.place ∘ c) ∘ i.succAbove)) = 0 := by
  have h (c : Fin (5 + 1) → C.Q) (hc : C.weight C.ζ 5 c ≠ 0) : ∑ a, C.bd (c 0) a = 0 := by
    have hc₂ := (C.weight_chain C.ζ_deg 5 c hc).2
    exact C.ends _ (by omega)
  exact C.wsum_facets (ξ := C.ζ) (k := 5) C.closed h W

end CellCycle

end Diagram

/-! ## The criterion -/

/-- **If the value on a cycle of cells is 1, then the cup product is no coboundary.** -/
theorem cellCriterion : CellCriterion := by
  rintro E D z z' x y ⟨u, hx⟩ ⟨u', hy⟩ C m w hF hv ⟨W, hW⟩
  have B_deg : ∀ e, C.below C.ζ 3 (fun c => y 3 (C.place ∘ c)) e ≠ 0 → C.deg e = 3 := by
    intro e he
    have h := C.below_deg C.ζ_deg he
    omega
  -- the value is the sum of `z (m e) * B e`
  have t₁ := C.wsum_represents (n := 2) (r := 3) (N := 6) (g := w) rfl C.ζ_deg C.closed hy
    (fun e b h _ hb => hF.w_dim e b h hb) (fun e a h h' => hF.w_bd e a h h')
  have t₂ : C.wsum C.ζ 3 (fun c => (∑ b, w (c 0) b) * y 3 (C.place ∘ c)) =
      C.wsum C.ζ 3 fun c => (∑ b, m (c 0) b * z (C.place (c 0)) b) * y 3 (C.place ∘ c) := by
    refine C.wsum_congr fun c hc => ?_
    have hc₂ := (C.weight_chain C.ζ_deg 3 c hc).2
    have h₃ : C.deg (c 0) = 3 := by omega
    exact congrArg (· * y 3 (C.place ∘ c)) (hF.w_zero _ h₃)
  have t₃ := C.wsum_by_head (ξ := C.ζ) (fun e => ∑ b, m e b * z (C.place e) b)
    fun c : Fin (3 + 1) → C.Q => y 3 (C.place ∘ c)
  -- this is the sum of `x ∪ y` over the chains of seven cells
  have t₄ := C.wsum_represents (n := 2) (r := 0) (N := 3) (g := m) rfl B_deg
    (C.below_closed hy) hx (fun e b _ h hb => hF.m_dim e b h hb)
    (fun e a h h' => hF.m_bd e a h h')
  have t₅ : C.wsum (C.below C.ζ 3 fun c => y 3 (C.place ∘ c)) 3
      (fun c => (∑ b, m (c 0) b) * x 3 (C.place ∘ c)) =
      C.wsum (C.below C.ζ 3 fun c => y 3 (C.place ∘ c)) 3 fun c => x 3 (C.place ∘ c) := by
    refine C.wsum_congr fun c hc => ?_
    have hc₂ := (C.weight_chain B_deg 3 c hc).2
    have h₃ : C.deg (c 0) = 0 := by omega
    exact (congrArg (· * x 3 (C.place ∘ c)) (hF.m_zero _ h₃)).trans (one_mul _)
  have t₆ := C.wsum_split (ξ := C.ζ) (k := 3) (fun c => y 3 (C.place ∘ c)) 3
    fun c => x 3 (C.place ∘ c)
  -- which is zero
  have t₇ : C.wsum C.ζ 6 (fun c => x 3 (C.place ∘ Tuple.first 3 3 c) *
      y 3 (C.place ∘ Tuple.last 3 3 c)) = 0 :=
    (C.wsum_congr fun c hc => hW (C.place ∘ c) (C.weight_chain C.ζ_deg 6 c hc).1).trans
      (C.wsum_coboundary W)
  have h : (1 : ZMod 2) = 0 :=
    hv.symm.trans (t₁.trans (t₂.trans (t₃.trans (t₄.trans (t₅.trans (t₆.symm.trans t₇))))))
  exact absurd h (by decide)

end HenryConjecture641.Lib
