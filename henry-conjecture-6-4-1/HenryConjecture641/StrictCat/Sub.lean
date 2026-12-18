/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.Steiner.Attach
public import HenryConjecture641.StrictCat.Maps

/-!
# Parts of a complex, and gluing of functors

* `DirCx.sub`: the part of a complex on a set of basis elements that is closed under boundaries. It
  is good if the complex is (`DirCx.sub_good`).
* `DirCx.exists_glue`: functors on parts of `K` that cover `K` and agree on common atoms come from
  one functor on `νK`. This is a form of R. Steiner's theorem that `νK` is free on its atoms
  (arXiv:math/0403237, Theorem 6.1).
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641.Lib

namespace DirCx

variable {K L : DirCx}

/-! ## The part on a closed set -/

/-- With `b` the set `S` contains everything in the boundary of `b`. -/
def Closed (K : DirCx) (S : K.B → Prop) : Prop := ∀ e b a, S b → K.bd e b a ≠ 0 → S a

theorem Closed.bd_eq_zero {S : K.B → Prop} (hS : K.Closed S) (e : Bool) {b a : K.B} (hb : S b)
    (ha : ¬ S a) : K.bd e b a = 0 :=
  Classical.byContradiction fun h => ha (hS e b a hb h)

theorem Closed.d_eq_zero {S : K.B → Prop} (hS : K.Closed S) {b a : K.B} (hb : S b)
    (ha : ¬ S a) : K.d b a = 0 := by
  rw [d, hS.bd_eq_zero true hb ha, hS.bd_eq_zero false hb ha, sub_self]

/-- All of the atom of `b` lies in every closed set that contains `b`. -/
theorem IsAtom.mem {S : K.B → Prop} (hS : K.Closed S) {x : K.Cell} {b : K.B} (h : IsAtom x b)
    (hb : S b) (e : Bool) (a : K.B) (ha : x.x e a ≠ 0) : S a := by
  have key (j : ℕ) : ∀ a, K.dim b ≤ K.dim a + j → x.x e a ≠ 0 → S a := by
    induction j with
    | zero =>
      intro a hd hx
      rcases Nat.lt_or_ge (K.dim b) (K.dim a) with h' | h'
      · exact absurd (h.above e a h') hx
      · by_cases hab : a = b
        · rw [hab]
          exact hb
        · exact absurd ((h.top e a (by omega)).trans (ite_eq_right hab)) hx
    | succ j ih =>
      intro a hd hx
      rcases Nat.lt_or_ge (K.dim a) (K.dim b) with h' | h'
      · have h₁ : ∑ c, (x.x e c : ℤ) * K.d c a ≠ 0 := by
          rw [x.bdry e a]
          have h₂ := h.disj a h'
          cases e <;> omega
        obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₁
        have hc₁ : x.x e c ≠ 0 := fun h₀ => left_ne_zero_of_mul hc (by rw [h₀, Nat.cast_zero])
        have hc₂ : K.d c a ≠ 0 := right_ne_zero_of_mul hc
        have hd₂ := K.dim_of_d_ne_zero hc₂
        have hSc : S c := ih c (by omega) hc₁
        exact Classical.byContradiction fun ha' => hc₂ (hS.d_eq_zero hSc ha')
      · exact ih a (by omega) hx
  exact key (K.dim b) a (by omega) ha

theorem sum_part {X : Type} [Fintype X] {S : X → Prop} [DecidablePred S] {R : Type}
    [AddCommMonoid R] (F : X → R) (h : ∀ b, ¬ S b → F b = 0) :
    ∑ b : {b // S b}, F b.1 = ∑ b, F b :=
  Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
    (fun b hb => h b fun h' => hb ⟨⟨b, h'⟩, rfl⟩) fun _ => rfl

/-- The part of `K` on the closed set `S`. -/
def sub (K : DirCx) (S : K.B → Prop) [DecidablePred S] (hS : K.Closed S) : DirCx where
  B := {b // S b}
  dim b := K.dim b.1
  bd e b a := K.bd e b.1 a.1
  bd_dim e b a h := K.bd_dim e b.1 a.1 h
  bd_disj b a := K.bd_disj b.1 a.1
  bd_bd c a := by
    have h (b : K.B) (hb : ¬ S b) : K.d c.1 b * K.d b a.1 = 0 := by
      rw [hS.d_eq_zero c.2 hb, zero_mul]
    exact (sum_part (fun b => K.d c.1 b * K.d b a.1) h).trans (K.bd_bd c.1 a.1)
  aug b hb := by
    have h (e : Bool) := sum_part (S := S) (K.bd e b.1) fun a ha => hS.bd_eq_zero e b.2 ha
    exact (h true).trans ((K.aug b.1 hb).trans (h false).symm)

section Sub

variable {S : K.B → Prop} [DecidablePred S] (hS : K.Closed S)

/-- The part on `S`, as an inclusion. -/
def subIncl : Incl (K.sub S hS) K where
  toFun b := b.1
  inj _ _ h := Subtype.ext h
  dim_eq _ := rfl
  bd_eq _ _ _ := rfl
  closed e b c h := ⟨⟨c, hS e b.1 c b.2 h⟩, rfl⟩

theorem mem_range_subIncl {b : K.B} : b ∈ Set.range (subIncl hS).toFun ↔ S b := by
  constructor
  · rintro ⟨a, rfl⟩
    exact a.2
  · exact fun h => ⟨⟨b, h⟩, rfl⟩

/-- An inclusion with values in `S` is an inclusion into the part on `S`. -/
def Incl.toSub (i : Incl L K) (h : ∀ a, S (i.toFun a)) : Incl L (K.sub S hS) where
  toFun a := ⟨i.toFun a, h a⟩
  inj _ _ h' := i.inj (congrArg Subtype.val h')
  dim_eq a := i.dim_eq a
  bd_eq e a a' := i.bd_eq e a a'
  closed e a c hc := by
    obtain ⟨a', ha'⟩ := i.closed e a c.1 hc
    exact ⟨a', Subtype.ext ha'⟩

theorem Incl.toSub_trans (i : Incl L K) (h : ∀ a, S (i.toFun a)) :
    (i.toSub hS h).trans (subIncl hS) = i :=
  Incl.ext' fun _ => rfl

/-- An arrow that is zero outside `S` is an arrow of the part on `S`. -/
def restrict (x : K.Cell) (h : ∀ e a, ¬ S a → x.x e a = 0) : (K.sub S hS).Cell where
  x e a := x.x e a.1
  aug e := by
    have h₁ (b : K.B) (hb : ¬ S b) : (if K.dim b = 0 then x.x e b else 0) = 0 := by
      rw [h e b hb, ite_self]
    refine (Finset.sum_filter _ _).trans ((sum_part (fun b => if K.dim b = 0 then x.x e b else 0)
      h₁).trans ?_)
    exact (Finset.sum_filter (fun b => K.dim b = 0) fun b => x.x e b).symm.trans (x.aug e)
  bdry e a := by
    have h₁ (b : K.B) (hb : ¬ S b) : (x.x e b : ℤ) * K.d b a.1 = 0 := by
      rw [h e b hb, Nat.cast_zero, zero_mul]
    exact (sum_part (fun b => (x.x e b : ℤ) * K.d b a.1) h₁).trans (x.bdry e a.1)

theorem restrict_isAtom {x : K.Cell} (h : ∀ e a, ¬ S a → x.x e a = 0) {b : (K.sub S hS).B}
    (hb : IsAtom x b.1) : IsAtom (restrict hS x h) b where
  above e a ha := hb.above e a.1 ha
  top e a ha := by
    refine (hb.top e a.1 ha).trans ?_
    by_cases hab : a = b
    · rw [ite_eq_left hab, ite_eq_left (congrArg Subtype.val hab)]
    · rw [ite_eq_right hab, ite_eq_right fun h' => hab (Subtype.ext h')]
  disj a ha := hb.disj a.1 ha

/-- A closed part of a good complex is good. -/
theorem sub_good (hK : K.Good) : (K.sub S hS).Good where
  pos e b h := by
    obtain ⟨a, ha⟩ := hK.pos e b.1 h
    exact ⟨⟨a, hS e b.1 a b.2 ha⟩, ha⟩
  order := by
    obtain ⟨r, hr⟩ := hK.order
    exact ⟨fun b => r b.1, fun a b => hr a.1 b.1⟩
  unital e b := by
    have hb := isAtom_atom hK b.1
    have h (e : Bool) (a : K.B) (ha : ¬ S a) : (atom hK b.1).x e a = 0 :=
      Classical.byContradiction fun h' => ha (hb.mem hS b.2 e a h')
    exact (restrict_isAtom hS h hb).unital e

end Sub

/-! ## Gluing -/

/-- Functors on parts of `K` that cover `K` and agree on common atoms come from one functor. -/
theorem exists_glue (hK : K.Good) {D : NUCat.{0}} {J : Type} (P : J → DirCx)
    (hP : ∀ j, (P j).Good) (i : ∀ j, Incl (P j) K) (f : ∀ j, (P j).nu (hP j) ⟶ D)
    (cover : ∀ b : K.B, ∃ j a, (i j).toFun a = b)
    (agree : ∀ j j' a a', (i j).toFun a = (i j').toFun a' →
      (f j).toFun (atom (hP j) a) = (f j').toFun (atom (hP j') a')) :
    ∃ g : K.nu hK ⟶ D, ∀ j, (i j).functor (hP j) hK ≫ g = f j := by
  choose j a ha using cover
  obtain ⟨γ, hγ⟩ : ∃ γ : K.B → D.carrier,
      ∀ b, γ b = (f (j b)).toFun (atom (hP (j b)) (a b)) := ⟨_, fun _ => rfl⟩
  have hγi (j' : J) (a' : (P j').B) : γ ((i j').toFun a') = (f j').toFun (atom (hP j') a') :=
    (hγ _).trans (agree _ _ _ _ (ha _))
  have hdim (b : K.B) : D.str.HasDim (K.dim b) (γ b) := by
    have h := (f (j b)).map_dim _ _ (isAtom_atom (hP (j b)) (a b)).hasDim
    rw [← hγ b, ← (i (j b)).dim_eq (a b), ha b] at h
    exact h
  have hpush (b : K.B) (s : Bool) (n : ℕ) :
      (i (j b)).push ((atom (hP (j b)) (a b)).cut s n) = (atom hK b).cut s n := by
    have h := (i (j b)).functor_atom (hP (j b)) hK (a b)
    rw [ha b] at h
    exact ((i (j b)).toCh.push_cut s n _).trans (congrArg (Cell.cut s n) h)
  have hs (b : K.B) (n : ℕ) (_ : n < K.dim b) : (K.cat.prod D.str).Gen (graph hK γ)
      (K.cat.src n (atom hK b), D.str.src n (γ b)) := by
    have h : ((i (j b)).push ((atom (hP (j b)) (a b)).cut false n),
        (f (j b)).toFun ((atom (hP (j b)) (a b)).cut false n)) =
          (K.cat.src n (atom hK b), D.str.src n (γ b)) := by
      refine Prod.ext (hpush b false n) ?_
      exact ((f (j b)).map_src n _).trans (congrArg (D.str.src n) (hγ b).symm)
    rw [← h]
    exact gen_push (i (j b)) (hK := hK) (f (j b)) (hγi (j b)) _
  have ht (b : K.B) (n : ℕ) (_ : n < K.dim b) : (K.cat.prod D.str).Gen (graph hK γ)
      (K.cat.tgt n (atom hK b), D.str.tgt n (γ b)) := by
    have h : ((i (j b)).push ((atom (hP (j b)) (a b)).cut true n),
        (f (j b)).toFun ((atom (hP (j b)) (a b)).cut true n)) =
          (K.cat.tgt n (atom hK b), D.str.tgt n (γ b)) := by
      refine Prod.ext (hpush b true n) ?_
      exact ((f (j b)).map_tgt n _).trans (congrArg (D.str.tgt n) (hγ b).symm)
    rw [← h]
    exact gen_push (i (j b)) (hK := hK) (f (j b)) (hγi (j b)) _
  obtain ⟨g, hg⟩ := exists_functor hK hdim hs ht
  refine ⟨g, fun j' => nu_hom_ext fun a' => ?_⟩
  exact (congrArg g.toFun ((i j').functor_atom (hP j') hK a')).trans ((hg _).trans (hγi j' a'))

end DirCx

end HenryConjecture641.Lib
