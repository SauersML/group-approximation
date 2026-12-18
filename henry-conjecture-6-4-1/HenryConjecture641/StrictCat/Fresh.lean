/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Acyclic
public import HenryConjecture641.StrictCat.Glob
public import Mathlib.Algebra.CharP.Two

/-!
# Pastings of globes without holes

Let `G` be a finite non-empty globular set with a ranking. Call an element *fresh* if it has
positive dimension and is not the target of another element. If at most one element of dimension 0
is not a target, and different fresh elements have different targets, then `G` has zero reduced
homology modulo 2 (`Glob.acyclic`).

The reason. Let `c` be a cocycle. On the target of a fresh `b` put the value `c b` plus the value on
the source of `b`, and zero on all elements that are not the target of a fresh one. The coboundary
of this cochain is `c` on the fresh elements by definition. Every other `b` of positive dimension is
the target of some `e`; the source of `e` has the same ends as `b`, the same value of `c`, and a
smaller rank.
-/

set_option autoImplicit false

@[expose] public section

namespace HenryConjecture641.Lib

namespace Glob

variable (G : Glob)

/-- `b` is the target of an element. -/
def IsTgt (b : G.B) : Prop := ∃ e, 0 < G.dim e ∧ G.f true e = b

/-- `b` has positive dimension and is not a target. -/
def Fresh (b : G.B) : Prop := 0 < G.dim b ∧ ¬ G.IsTgt b

open Classical in
/-- The cochain whose coboundary is `c`. -/
noncomputable def prim (c : G.B → ZMod 2) (a : G.B) : ZMod 2 :=
  if h : ∃ b, G.Fresh b ∧ G.f true b = a then
    c (Classical.choose h) + prim c (G.f false (Classical.choose h)) else 0
termination_by G.rk a
decreasing_by
  have h' : G.Fresh (Classical.choose h) ∧ G.f true (Classical.choose h) = a :=
    Classical.choose_spec h
  have h₁ := G.rk_s _ h'.1.1
  have h₂ := G.rk_t _ h'.1.1
  rw [h'.2] at h₂
  exact h₁.trans h₂

variable {G}

theorem prim_fresh (h₂ : ∀ b b', G.Fresh b → G.Fresh b' → G.f true b = G.f true b' → b = b')
    (c : G.B → ZMod 2) {b : G.B} (hb : G.Fresh b) :
    G.prim c (G.f true b) = c b + G.prim c (G.f false b) := by
  have h : ∃ b', G.Fresh b' ∧ G.f true b' = G.f true b := ⟨b, hb, rfl⟩
  have h' : Classical.choose h = b :=
    h₂ _ _ (Classical.choose_spec h).1 hb (Classical.choose_spec h).2
  rw [prim, dite_eq_left h, h']

/-- A sum over the boundary of `e` has two terms. -/
theorem sum_d (F : G.B → ZMod 2) {e : G.B} (he : 0 < G.dim e) :
    ∑ b : G.B, (G.cx.d e b : ZMod 2) * F b = F (G.f true e) + F (G.f false e) := by
  have h₁ (s : Bool) : ∑ b : G.B, ((G.bd1 s e b : ℕ) : ZMod 2) * F b = F (G.f s e) := by
    rw [Finset.sum_eq_single (G.f s e)]
    · rw [G.bd1_self he, Nat.cast_one, one_mul]
    · intro b _ hb
      rw [G.bd1_ne hb, Nat.cast_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [← h₁ true, ← h₁ false, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h₂ : G.cx.d e b = (G.bd1 true e b : ℤ) - G.bd1 false e b := rfl
  rw [h₂, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, CharTwo.sub_eq_add, add_mul]

/-- An element of dimension 0 has no boundary. -/
theorem sum_d_zero (F : G.B → ZMod 2) {e : G.B} (he : ¬ 0 < G.dim e) :
    ∑ b : G.B, (G.cx.d e b : ZMod 2) * F b = 0 := by
  refine Finset.sum_eq_zero fun b _ => ?_
  have h₂ : G.cx.d e b = (G.bd1 true e b : ℤ) - G.bd1 false e b := rfl
  rw [h₂, G.bd1_zero he, G.bd1_zero he, sub_self, Int.cast_zero, zero_mul]

/-- **A criterion for zero homology.** -/
theorem acyclic (v : G.B) (h₀ : ∀ b, G.dim b = 0 → ¬ G.IsTgt b → b = v)
    (h₂ : ∀ b b', G.Fresh b → G.Fresh b' → G.f true b = G.f true b' → b = b') :
    G.cx.Acyclic := by
  refine ⟨⟨v⟩, fun c hc => ⟨G.prim c, c v, ?_⟩⟩
  have key (n : ℕ) : ∀ b : G.B, G.rk b = n → c b =
      if 0 < G.dim b then G.prim c (G.f true b) + G.prim c (G.f false b) else c v := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro b hb
      by_cases ht : G.IsTgt b
      · obtain ⟨e, he, rfl⟩ := ht
        have h₁ : c (G.f true e) = c (G.f false e) := by
          have h := (G.sum_d c he).symm.trans (hc e)
          exact sub_eq_zero.1 (by rw [CharTwo.sub_eq_add]; exact h)
        have h₃ := (G.rk_s e he).trans (G.rk_t e he)
        have h₄ := ih (G.rk (G.f false e)) (by omega) (G.f false e) rfl
        have d₁ := G.dim_f true e he
        have d₂ := G.dim_f false e he
        rw [h₁, h₄]
        by_cases hd : 1 < G.dim e
        · rw [ite_eq_left (by omega), ite_eq_left (by omega), G.ff true e hd, G.ff false e hd]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · by_cases hd : 0 < G.dim b
        · rw [ite_eq_left hd, prim_fresh h₂ c ⟨hd, ht⟩, add_assoc, CharTwo.add_self_eq_zero,
            add_zero]
        · rw [ite_eq_right hd, h₀ b (by omega) ht]
  intro b
  have h := key _ b rfl
  by_cases hd : 0 < G.dim b
  · have h₁ : ¬ G.cx.dim b = 0 := show ¬ G.dim b = 0 by omega
    rw [ite_eq_right h₁, add_zero]
    rw [ite_eq_left hd] at h
    exact h.trans (G.sum_d (G.prim c) hd).symm
  · have h₁ : G.cx.dim b = 0 := show G.dim b = 0 by omega
    rw [ite_eq_left h₁]
    rw [ite_eq_right hd] at h
    have h₂ := G.sum_d_zero (G.prim c) hd
    exact h.trans ((zero_add _).symm.trans (congrArg (· + c v) h₂.symm))

end Glob

end HenryConjecture641.Lib
