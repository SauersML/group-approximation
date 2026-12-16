/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FirstOrderRadicalClass.Defs
public import FirstOrderRadicalClass.Example
public import FirstOrderRadicalClass.Radical
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Kourovka 6.39, first question: the sentence and the answer

The three conditions in `FirstOrderRadicalClass.InK` are written as one first order
sentence `phi`. The class of groups in which `phi` holds is radical (`isRadical_phi`), closed under
Cartesian products, contains a group that is not locally finite, namely `SL₂` over the field of
rational functions over the field with two elements, and does not contain the group of order 2.
In every group of the class every element generates a direct factor (`splitsOff_of_defined`).
-/

@[expose] public section

universe u

namespace FirstOrderRadicalClass

open FirstOrder

/-! ### Terms and formulas -/

/-- Terms in `n` bound variables. -/
abbrev Tm (n : ℕ) : Type := groupLanguage.Term (Empty ⊕ Fin n)

/-- The product of two terms. -/
def tmul {n : ℕ} (s t : Tm n) : Tm n :=
  Language.Functions.apply₂ (GroupFunctions.mul : groupLanguage.Functions 2) s t

/-- The inverse of a term. -/
def tinv {n : ℕ} (s : Tm n) : Tm n :=
  Language.Functions.apply₁ (GroupFunctions.inv : groupLanguage.Functions 1) s

/-- The bound variable with number `i`. -/
def tv {n : ℕ} (i : Fin n) : Tm n := Language.Term.var (Sum.inr i)

/-- The term for `cj`. -/
def tcj {n : ℕ} (x g : Tm n) : Tm n := tmul (tmul x g) (tinv x)

/-- The term for `wd`. -/
def twd {n : ℕ} (x₁ y₁ x₂ y₂ g : Tm n) : Tm n :=
  tmul (tmul (tmul (tcj x₁ g) (tcj y₁ (tinv g))) (tcj x₂ g)) (tcj y₂ (tinv g))

/-- The formula that says that two terms commute. -/
def tcomm {n : ℕ} (s t : Tm n) : groupLanguage.BoundedFormula Empty n :=
  Language.Term.bdEqual (tmul s t) (tmul t s)

section realize

variable {G : Type u} [Group G] {n : ℕ} (v : Empty ⊕ Fin n → G)

theorem realize_tmul (s t : Tm n) : (tmul s t).realize v = s.realize v * t.realize v := by
  rw [tmul, Language.Term.realize_functions_apply₂]
  rfl

theorem realize_tinv (s : Tm n) : (tinv s).realize v = (s.realize v)⁻¹ := by
  rw [tinv, Language.Term.realize_functions_apply₁]
  rfl

theorem realize_tv (i : Fin n) : (tv i).realize v = v (Sum.inr i) := rfl

theorem realize_tcj (x g : Tm n) :
    (tcj x g).realize v = cj (x.realize v) (g.realize v) := by
  rw [tcj, realize_tmul, realize_tmul, realize_tinv, cj]

theorem realize_twd (x₁ y₁ x₂ y₂ g : Tm n) :
    (twd x₁ y₁ x₂ y₂ g).realize v =
      wd (x₁.realize v) (y₁.realize v) (x₂.realize v) (y₂.realize v) (g.realize v) := by
  rw [twd, realize_tmul, realize_tmul, realize_tmul, realize_tcj, realize_tcj, realize_tcj,
    realize_tcj, realize_tinv, wd]

end realize

/-- `CondA` without its quantifiers; the variables are `g, x₁, y₁, x₂, y₂`. -/
def bodyA : groupLanguage.BoundedFormula Empty 5 :=
  Language.Term.bdEqual (tv 0) (twd (tv 1) (tv 2) (tv 3) (tv 4) (tv 0))

/-- `CondB` without its quantifiers; the variables are `g, h, x₁, y₁, x₂, y₂, z`. -/
def bodyB : groupLanguage.BoundedFormula Empty 7 :=
  tcomm (tmul (tinv (twd (tv 2) (tv 3) (tv 4) (tv 5) (tv 0))) (tv 1)) (tcj (tv 6) (tv 0))

/-- The conclusion of `CondC`; the variables are `g, x₁, x₂, y, z`. -/
def bodyC' : groupLanguage.BoundedFormula Empty 5 := tcomm (tv 3) (tcj (tv 4) (tv 0))

/-- `CondC` without its outer quantifiers; the variables are `g, x₁, x₂, y`. -/
def bodyC : groupLanguage.BoundedFormula Empty 4 :=
  (tcomm (tv 3) (tcj (tv 1) (tv 0))).imp
    ((tcomm (tv 3) (tcj (tv 2) (tv 0))).imp bodyC'.all)

/-- The sentence for `CondA`. -/
def phiA : groupLanguage.Sentence := bodyA.ex.ex.ex.ex.all

/-- The sentence for `CondB`. -/
def phiB : groupLanguage.Sentence := bodyB.all.ex.ex.ex.ex.all.all

/-- The sentence for `CondC`. -/
def phiC : groupLanguage.Sentence := bodyC.all.ex.ex.all

/-- The sentence that defines the class. -/
def phi : groupLanguage.Sentence := phiA ⊓ (phiB ⊓ phiC)

section realize

variable (G : Type u) [Group G]

theorem realize_tcomm {n : ℕ} (s t : Tm n) (v : Empty → G) (xs : Fin n → G) :
    (tcomm s t).Realize v xs ↔ s.realize (Sum.elim v xs) * t.realize (Sum.elim v xs) =
      t.realize (Sum.elim v xs) * s.realize (Sum.elim v xs) := by
  rw [tcomm, Language.BoundedFormula.realize_bdEqual, realize_tmul, realize_tmul]

theorem realize_bodyA (v : Empty → G) (xs : Fin 5 → G) :
    bodyA.Realize v xs ↔ xs 0 = wd (xs 1) (xs 2) (xs 3) (xs 4) (xs 0) := by
  rw [bodyA, Language.BoundedFormula.realize_bdEqual, realize_twd]
  exact Iff.rfl

theorem realize_bodyB (v : Empty → G) (xs : Fin 7 → G) :
    bodyB.Realize v xs ↔
      ((wd (xs 2) (xs 3) (xs 4) (xs 5) (xs 0))⁻¹ * xs 1) * cj (xs 6) (xs 0) =
        cj (xs 6) (xs 0) * ((wd (xs 2) (xs 3) (xs 4) (xs 5) (xs 0))⁻¹ * xs 1) := by
  rw [bodyB, realize_tcomm, realize_tmul, realize_tinv, realize_twd, realize_tcj]
  exact Iff.rfl

theorem realize_bodyC' (v : Empty → G) (xs : Fin 5 → G) :
    bodyC'.Realize v xs ↔ xs 3 * cj (xs 4) (xs 0) = cj (xs 4) (xs 0) * xs 3 := by
  rw [bodyC', realize_tcomm, realize_tcj]
  exact Iff.rfl

theorem realize_bodyC (v : Empty → G) (xs : Fin 4 → G) :
    bodyC.Realize v xs ↔ (xs 3 * cj (xs 1) (xs 0) = cj (xs 1) (xs 0) * xs 3 →
      xs 3 * cj (xs 2) (xs 0) = cj (xs 2) (xs 0) * xs 3 →
        ∀ z : G, xs 3 * cj z (xs 0) = cj z (xs 0) * xs 3) := by
  rw [bodyC, Language.BoundedFormula.realize_imp, Language.BoundedFormula.realize_imp,
    realize_tcomm, realize_tcomm, realize_tcj, realize_tcj]
  refine imp_congr Iff.rfl (imp_congr Iff.rfl ?_)
  refine Language.BoundedFormula.realize_all.trans (forall_congr' fun z => ?_)
  exact (realize_bodyC' G v _).trans Iff.rfl

theorem realize_phiA : Language.Sentence.Realize G phiA ↔ CondA G := by
  refine Language.BoundedFormula.realize_all.trans (forall_congr' fun g => ?_)
  refine Language.BoundedFormula.realize_ex.trans (exists_congr fun x₁ => ?_)
  refine Language.BoundedFormula.realize_ex.trans (exists_congr fun y₁ => ?_)
  refine Language.BoundedFormula.realize_ex.trans (exists_congr fun x₂ => ?_)
  refine Language.BoundedFormula.realize_ex.trans (exists_congr fun y₂ => ?_)
  exact (realize_bodyA G _ _).trans Iff.rfl

theorem realize_phiB : Language.Sentence.Realize G phiB ↔ CondB G := by
  refine Language.BoundedFormula.realize_all.trans (forall_congr' fun g => ?_)
  refine Language.BoundedFormula.realize_all.trans (forall_congr' fun h => ?_)
  refine Language.BoundedFormula.realize_ex.trans (exists_congr fun x₁ => ?_)
  refine Language.BoundedFormula.realize_ex.trans (exists_congr fun y₁ => ?_)
  refine Language.BoundedFormula.realize_ex.trans (exists_congr fun x₂ => ?_)
  refine Language.BoundedFormula.realize_ex.trans (exists_congr fun y₂ => ?_)
  refine Language.BoundedFormula.realize_all.trans (forall_congr' fun z => ?_)
  exact (realize_bodyB G _ _).trans Iff.rfl

theorem realize_phiC : Language.Sentence.Realize G phiC ↔ CondC G := by
  refine Language.BoundedFormula.realize_all.trans (forall_congr' fun g => ?_)
  refine Language.BoundedFormula.realize_ex.trans (exists_congr fun x₁ => ?_)
  refine Language.BoundedFormula.realize_ex.trans (exists_congr fun x₂ => ?_)
  refine Language.BoundedFormula.realize_all.trans (forall_congr' fun y => ?_)
  exact (realize_bodyC G _ _).trans Iff.rfl

theorem realize_phi : Language.Sentence.Realize G phi ↔ InK G := by
  refine Language.BoundedFormula.realize_inf.trans (and_congr (realize_phiA G) ?_)
  exact Language.BoundedFormula.realize_inf.trans (and_congr (realize_phiB G) (realize_phiC G))

theorem defined_iff : Defined.{u} {phi} G ↔ InK G := by
  constructor
  · intro h
    exact (realize_phi G).1 (h phi (Set.mem_singleton phi))
  · intro h ψ hψ
    rw [Set.mem_singleton_iff] at hψ
    rw [hψ]
    exact (realize_phi G).2 h

end realize

/-! ### The class is radical and closed under Cartesian products -/

theorem isRadical_phi : IsRadical (Defined.{u} {phi}) where
  image G H _ _ f hf h := (defined_iff H).2 (((defined_iff G).1 h).image f hf)
  normal G _ N hN h := (defined_iff N).2 (((defined_iff G).1 h).normal hN)
  generated G _ h := by
    refine (defined_iff G).2 (inK_of_sSup ?_)
    have e : {N : Subgroup G | N.Normal ∧ InK N} =
        {N : Subgroup G | N.Normal ∧ Defined.{u} {phi} N} := by
      ext N
      simp only [Set.mem_ofPred_eq, defined_iff]
    rw [e]
    exact h

theorem defined_pi (ι : Type u) (A : ι → Type u) [∀ i, Group (A i)]
    (h : ∀ i, Defined.{u} {phi} (A i)) : Defined.{u} {phi} (∀ i, A i) :=
  (defined_iff (∀ i, A i)).2 (inK_pi fun i => (defined_iff (A i)).1 (h i))

/-! ### A group in the class that is not locally finite -/

/-- The example, in any universe. -/
abbrev Ex : Type u := ULift.{u} (SL2 RatF)

theorem defined_ex : Defined.{u} {phi} Ex.{u} :=
  (defined_iff Ex.{u}).2
    (sl2_ratF_inK.image (MulEquiv.ulift.symm : SL2 RatF ≃* Ex.{u}).toMonoidHom
      (MulEquiv.ulift.symm : SL2 RatF ≃* Ex.{u}).surjective)

/-- A group with an element of infinite order is not locally finite. -/
theorem not_isLocallyFinite_of_pow_ne_one {G : Type u} [Group G] (x : G)
    (hx : ∀ n : ℕ, 0 < n → x ^ n ≠ 1) : ¬ IsLocallyFinite G := by
  intro H
  have fg : (Subgroup.zpowers x).FG :=
    (Subgroup.fg_iff _).2 ⟨{x}, (Subgroup.zpowers_eq_closure x).symm, Set.finite_singleton x⟩
  haveI : Finite (Subgroup.zpowers x) := H (Subgroup.zpowers x) fg
  obtain ⟨n, hn, e⟩ := (isOfFinOrder_of_finite
    (⟨x, Subgroup.mem_zpowers x⟩ : Subgroup.zpowers x)).exists_pow_eq_one
  exact hx n hn (congrArg Subtype.val e)

theorem not_isLocallyFinite_ex : ¬ IsLocallyFinite Ex.{u} := by
  refine not_isLocallyFinite_of_pow_ne_one
    (ULift.up (Dl ratX ratX⁻¹ ratX_mul_inv) : Ex.{u}) fun n hn e => ?_
  have e₂ : Dl ratX ratX⁻¹ ratX_mul_inv ^ n = 1 := congrArg ULift.down e
  exact Dl_pow_ne_one ratX_mul_inv ratX_pow_ne_one hn e₂

/-! ### A group outside the class -/

theorem not_defined_two : ¬ Defined.{u} {phi} (ULift.{u} (Multiplicative (ZMod 2))) := by
  intro h
  have K := (defined_iff (ULift.{u} (Multiplicative (ZMod 2)))).1 h
  obtain ⟨g, hg⟩ := exists_ne (1 : ULift.{u} (Multiplicative (ZMod 2)))
  exact hg (K.eq_one_of_comm (fun x y => mul_comm x y) g)

/-! ### The answer -/

/-- In a group of the class every element generates a direct factor. -/
theorem splitsOff_of_defined (G : Type u) [Group G] (h : Defined.{u} {phi} G) (g : G) :
    SplitsOff g :=
  ((defined_iff G).1 h).directProduct g

/-- One first order sentence defines a radical class that is closed under Cartesian products,
contains a group that is not locally finite, and is not the class of all groups. In every group of
this class every element generates a direct factor. -/
theorem directFactorAnswer : DirectFactorAnswer.{u} :=
  ⟨phi, isRadical_phi, fun ι A _ h => defined_pi ι A h,
    ⟨Ex.{u}, inferInstance, defined_ex, not_isLocallyFinite_ex⟩,
    ⟨ULift.{u} (Multiplicative (ZMod 2)), inferInstance, not_defined_two⟩,
    fun G _ h g => splitsOff_of_defined G h g⟩

/-- The same without the direct factors. -/
theorem strongAnswer : StrongAnswer.{u} := by
  obtain ⟨φ, h₁, h₂, h₃, h₄, _⟩ := directFactorAnswer.{u}
  exact ⟨φ, h₁, h₂, h₃, h₄⟩

theorem firstQuestion_of_strongAnswer : StrongAnswer.{u} → FirstQuestion.{u} := by
  rintro ⟨φ, h₁, _, h₃, h₄⟩
  exact ⟨{φ}, h₁, h₃, h₄⟩

/-- The first question of Problem 6.39 has the answer yes. -/
theorem firstQuestion : FirstQuestion.{u} :=
  firstQuestion_of_strongAnswer strongAnswer

end FirstOrderRadicalClass
