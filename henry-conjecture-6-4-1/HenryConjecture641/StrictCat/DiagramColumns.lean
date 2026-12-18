/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.SemiSimplicial.Columns
public import HenryConjecture641.StrictCat.Statement

/-!
# Two cochains that represent the same values on the shapes are cohomologous

A diagram of pasting shapes gives, modulo 2, a family of complexes over its partially ordered set
(`Diagram.columns`). The shapes are acyclic, so the comparison theorem for such families applies:
two cochains on the nerve that represent the same values on the shapes differ by a coboundary
(`Diagram.Represents.exists_eq`), and a cochain that represents zero is a coboundary
(`Diagram.Represents.exists_eq_of_zero`).
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641.Lib

/-- A good complex that is not empty has an element of dimension 0. -/
theorem DirCx.Good.exists_dim_zero {K : DirCx} (hK : K.Good) (b : K.B) :
    ∃ a : K.B, K.dim a = 0 := by
  have key : ∀ (n : ℕ) (b : K.B), K.dim b = n → ∃ a : K.B, K.dim a = 0 := by
    intro n
    induction n with
    | zero => exact fun b hb => ⟨b, hb⟩
    | succ n ih =>
      intro b hb
      obtain ⟨a, ha⟩ := hK.pos true b (by omega)
      have := K.bd_dim true b a ha
      exact ih a (by omega)
  exact key _ b rfl

namespace Diagram

variable {E : NUCat.{0}} (D : Diagram E)

open Classical in
/-- The matrix, modulo 2, of the map from the shape at `p` to the shape at `r`. -/
noncomputable def mat (p r : D.P) (b : (D.shape p).B) (a : (D.shape r).B) : ZMod 2 :=
  if h : p ≤ r then ((D.incl h).c b a : ZMod 2) else 0

theorem mat_of_le {p r : D.P} (h : p ≤ r) (b : (D.shape p).B) (a : (D.shape r).B) :
    D.mat p r b a = ((D.incl h).c b a : ZMod 2) := dite_eq_left h

/-- The chain complexes of the shapes, modulo 2, as a family over the partially ordered set. -/
noncomputable def columns : Columns D.P where
  B p := (D.shape p).B
  dim {p} b := (D.shape p).dim b
  d {p} b a := ((D.shape p).d b a : ZMod 2)
  F := D.mat
  d_dim {p b a} h := by
    by_contra h'
    exact h ((congrArg (fun z : ℤ => (z : ZMod 2)) (DirCx.d_eq_zero h')).trans Int.cast_zero)
  F_dim {p r b a} h h' := (D.incl h.le).dim_eq b a fun e =>
    h' ((D.mat_of_le h.le b a).trans
      ((congrArg (fun z : ℕ => (z : ZMod 2)) e).trans Nat.cast_zero))
  chain {p r} h b c := by
    have e := congrArg (fun z : ℤ => (z : ZMod 2)) ((D.incl h.le).comm b c)
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at e
    simp only [D.mat_of_le h.le]
    exact e
  aug {p r} h b hb := by
    have e := congrArg (fun z : ℕ => (z : ZMod 2)) ((D.incl h.le).aug b hb)
    simp only [Nat.cast_sum, Nat.cast_one] at e
    simp only [D.mat_of_le h.le]
    exact e
  comp {p r s} h k b c := by
    have e : (D.incl (h.trans k).le).c b c =
        ∑ a, (D.incl h.le).c b a * (D.incl k.le).c a c :=
      (congrArg (fun g => DirCx.ChMap.c g b c) (D.incl_comp h.le k.le)).symm
    simp only [D.mat_of_le h.le, D.mat_of_le k.le, D.mat_of_le (h.trans k).le, e, Nat.cast_sum,
      Nat.cast_mul]
  point p := by
    obtain ⟨b⟩ := (D.acyclic p).1
    exact (D.good p).exists_dim_zero b
  acyclic p c hc := (D.acyclic p).2 c hc

variable {D}

/-- **Two cochains that represent the same values on the shapes differ by a coboundary.** -/
theorem Represents.exists_eq {m : ℕ} {z : ∀ p, (D.shape p).B → ZMod 2}
    {x x' : ∀ k, (Fin (k + 1) → D.P) → ZMod 2}
    {u u' : ∀ k, (Fin (k + 1) → D.P) → ∀ p, (D.shape p).B → ZMod 2}
    (h : D.Represents (m + 1) z x u) (h' : D.Represents (m + 1) z x' u') :
    ∃ w : (Fin (m + 1) → D.P) → ZMod 2, ∀ t : Fin (m + 2) → D.P, StrictMono t →
      x (m + 1) t + x' (m + 1) t = ∑ i : Fin (m + 2), w (t ∘ i.succAbove) := by
  refine Columns.exists_eq_sum_of_total (K := D.columns) m (fun k t => x k t + x' k t)
    (fun k t p b => u k t p b + u' k t p b) (fun t b hb => ?_) (fun k t ht b hb => ?_)
  · have hb₁ : (D.shape (t 0)).dim b = m + 1 := hb
    have hb₀ : ¬ (D.shape (t 0)).dim b = 0 := by omega
    have e := h.zero t b hb₁
    have e' := h'.zero t b hb₁
    change (if (D.shape (t 0)).dim b = 0 then x 0 t + x' 0 t else 0) =
      ∑ a, ((D.shape (t 0)).d b a : ZMod 2) * (u 0 t (t 0) a + u' 0 t (t 0) a)
    simp only [ite_eq_right hb₀, add_zero] at e e'
    simp only [ite_eq_right hb₀, mul_add, Finset.sum_add_distrib]
    rw [← e, ← e', CharTwo.add_self_eq_zero]
  · have e := h.succ k t ht b hb
    have e' := h'.succ k t ht b hb
    change (if (D.shape (t 0)).dim b = 0 then x (k + 1) t + x' (k + 1) t else 0) =
      ∑ a, ((D.shape (t 0)).d b a : ZMod 2) * (u (k + 1) t (t 0) a + u' (k + 1) t (t 0) a) +
      ∑ i : Fin (k + 1),
        (u k (t ∘ i.succ.succAbove) (t 0) b + u' k (t ∘ i.succ.succAbove) (t 0) b) +
      ∑ a, D.mat (t 0) (t 1) b a * (u k (t ∘ Fin.succ) (t 1) a + u' k (t ∘ Fin.succ) (t 1) a)
    have hm (a : (D.shape (t 1)).B) : D.mat (t 0) (t 1) b a =
        ((D.incl (ht.monotone (Fin.zero_le 1))).c b a : ZMod 2) := D.mat_of_le _ b a
    simp only [hm, mul_add, Finset.sum_add_distrib]
    have s : (if (D.shape (t 0)).dim b = 0 then x (k + 1) t + x' (k + 1) t else 0) =
        (if (D.shape (t 0)).dim b = 0 then x (k + 1) t else 0) +
          if (D.shape (t 0)).dim b = 0 then x' (k + 1) t else 0 := by
      by_cases hd : (D.shape (t 0)).dim b = 0
      · simp only [ite_eq_left hd]
      · simp only [ite_eq_right hd, add_zero]
    rw [s, e, e']
    ring

/-- **A cochain that represents zero on the shapes is a coboundary.** -/
theorem Represents.exists_eq_of_zero {m : ℕ} {z : ∀ p, (D.shape p).B → ZMod 2}
    {x : ∀ k, (Fin (k + 1) → D.P) → ZMod 2}
    {u : ∀ k, (Fin (k + 1) → D.P) → ∀ p, (D.shape p).B → ZMod 2}
    (h : D.Represents (m + 1) z x u)
    (hz : ∀ p (b : (D.shape p).B), (D.shape p).dim b = m + 1 → z p b = 0) :
    ∃ w : (Fin (m + 1) → D.P) → ZMod 2, ∀ t : Fin (m + 2) → D.P, StrictMono t →
      x (m + 1) t = ∑ i : Fin (m + 2), w (t ∘ i.succAbove) := by
  have h' : D.Represents (m + 1) z (fun _ _ => 0) (fun _ _ _ _ => 0) :=
    { zero := fun t b hb => by
        simp only [hz _ b hb, ite_self, mul_zero, Finset.sum_const_zero, add_zero]
      succ := fun k t ht b _ => by
        simp only [ite_self, mul_zero, Finset.sum_const_zero, add_zero] }
  obtain ⟨w, hw⟩ := h.exists_eq h'
  exact ⟨w, fun t ht => (add_zero _).symm.trans (hw t ht)⟩

end Diagram

end HenryConjecture641.Lib
