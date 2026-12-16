import GroupApproximation.Algebra.ProductFinitePresentation
import GroupApproximation.FiniteShadows.Main
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Two printed questions on computable finite quotients

This file states the theorem of `Main.lean` in the words of the two papers that ask for it.

**E. Rauzy, *Computability of finite quotients of finitely generated groups*, arXiv:2002.02541v2.**

> Definition 1.  A finitely generated group `G`, together with a generating set `S`, is said to have
> *Computable Finite Quotients* (CFQ) if there is an algorithm that, given a pair `(F, f)`, where
> `F` is a finite group (given by a finite presentation) and `f` is a function from `S` to `F`,
> determines whether the function `f` extends to a group morphism, that is whether there exists a
> group homomorphism `f̂ : G → F` such that for any `s` in `S`, `f(s) = f̂(s)`.

> Problem 19.  Find a finitely presented residually finite group with a finitely generated subgroup
> that does not have CFQ.

**R. Dong and E. Rauzy, *Torsion-freeness problem for matrix groups*, arXiv:2609.15378v1.**

> A group `G` with generating family `S` has *computable marked finite quotients* if there is an
> algorithm which, on input a finite group `F` and a function `f` from `S` to `F`, decides whether
> or not `f` can be extended to a group homomorphism.  This property is in fact independent of the
> choice of `S`.

> Problem 6.  Is there a finitely generated linear group with non-computable marked finite
> quotients?

The answers are `problem_19` and `problem_6`.  Both come from one finitely generated subgroup of
`F₂ × F₂` (`exists_subgroup`).

**How the finite group is given.**  The three definitions below differ only in this.

* `ByPresentations`: by a finite presentation, and the values of `f` by words in its generators.
  This is Definition 1.  A presentation is a number `k` of generators and a list of words.
* `ByTables`: by its multiplication table on `0, …, n - 1`, and the values of `f` by numbers.
* `ByMarkedTables`: the same, but only for values of `f` that generate the finite group.  This is
  the form with *marked finite groups* in Rauzy's Section 1.1.

**What an algorithm has to do.**  An algorithm is a partial recursive function in Mathlib's sense,
with values in `Bool`.  On every input that describes a finite group it has to stop with the right
answer.  On all other inputs it may give any answer or run for ever.  For presentations this
matters, since no program can test whether a presented group is finite.  To deny the existence of
such a partial algorithm says more than to deny that of a total one.

An algorithm for either of the first two gives one for the third (`ByPresentations.byMarkedTables`,
`ByTables.byMarkedTables`).  So the third is the weakest property, and the theorems deny all three.

**The generating family.**  Whether there is an algorithm does not depend on the finite generating
family (Rauzy, Proposition 4).  For marked finite groups this is `ByMarkedTables.of_generators`.
The theorems deny the three properties for *every* finite generating family.

**What is explicit.**  The group `F₂ × F₂` is explicit.  Of the finitely generated subgroup only the
existence is proved.
-/

namespace GroupApproximation
namespace FiniteShadows
namespace Printed

/-! ## The definitions -/

/-- The function `g i ↦ f i` extends to a homomorphism from `P` to `F`. -/
def Extends {P F : Type} [Group P] [Group F] {r : ℕ} (g : Fin r → P) (f : Fin r → F) : Prop :=
  ∃ φ : P →* F, ∀ i, φ (g i) = f i

/-- The relators of a presentation with generators `0, …, k - 1`, given as a list of words.  A word
is a list of letters; the letter `(x, true)` is `x` and the letter `(x, false)` is `x⁻¹`. -/
def relators {k : ℕ} (R : List (List (Fin k × Bool))) : Set (FreeGroup (Fin k)) :=
  {s | ∃ u ∈ R, FreeGroup.mk u = s}

/-- A word as an input for a program: its letters with the numbers of the generators. -/
def wordCode {k : ℕ} (u : List (Fin k × Bool)) : List (ℕ × Bool) :=
  u.map fun p ↦ ((p.1 : ℕ), p.2)

/-- The input for a finite presentation and a choice of `r` elements of the presented group: the
number of generators, the list of relators, and one word for each chosen element. -/
def presentationCode {r k : ℕ} (R : List (List (Fin k × Bool)))
    (f : Fin r → List (Fin k × Bool)) : ℕ × List (List (ℕ × Bool)) × List (List (ℕ × Bool)) :=
  (k, R.map wordCode, List.ofFn fun i ↦ wordCode (f i))

/-- **Computable finite quotients**, for a group with the generating family `g` (Rauzy,
Definition 1).  The finite group is given by a finite presentation. -/
def ByPresentations {P : Type} [Group P] {r : ℕ} (g : Fin r → P) : Prop :=
  ∃ A : ℕ × List (List (ℕ × Bool)) × List (List (ℕ × Bool)) →. Bool, Partrec A ∧
    ∀ (k : ℕ) (R : List (List (Fin k × Bool))) (f : Fin r → List (Fin k × Bool)),
      Finite (PresentedGroup (relators R)) →
        ∃ b ∈ A (presentationCode R f),
          (b = true ↔ Extends g fun i ↦ PresentedGroup.mk (relators R) (FreeGroup.mk (f i)))

/-- **Computable marked finite quotients**, for a group with the generating family `g` (Dong and
Rauzy, Section 5).  The finite group is given by its multiplication table. -/
def ByTables {P : Type} [Group P] {r : ℕ} (g : Fin r → P) : Prop :=
  ∃ A : List (List ℕ) × List ℕ →. Bool, Partrec A ∧
    ∀ (n : ℕ) [D : Group (Fin n)] (f : Fin r → Fin n),
      ∃ b ∈ A (tableCode D f), (b = true ↔ Extends g f)

/-- The same, where only *marked* finite groups are given: the values of `f` generate the finite
group (Rauzy, Section 1.1). -/
def ByMarkedTables {P : Type} [Group P] {r : ℕ} (g : Fin r → P) : Prop :=
  ∃ A : List (List ℕ) × List ℕ →. Bool, Partrec A ∧
    ∀ (n : ℕ) [D : Group (Fin n)] (f : Fin r → Fin n), Subgroup.closure (Set.range f) = ⊤ →
      ∃ b ∈ A (tableCode D f), (b = true ↔ Extends g f)

/-! ## Words in a finite group that is given by its table -/

section Words

variable {r n : ℕ}

/-- The value of a word.  The group structure is an explicit argument here, because the set
`0, …, n - 1` also has a multiplication of numbers. -/
def val {X : Type} (D : Group X) (d : Fin r → X) (w : FreeGroup (Fin r)) : X := FreeGroup.lift d w

theorem hom_lift {P F : Type} [Group P] [Group F] {g : Fin r → P} {f : Fin r → F} (φ : P →* F)
    (h : ∀ i, φ (g i) = f i) (w : FreeGroup (Fin r)) :
    φ (FreeGroup.lift g w) = FreeGroup.lift f w := by
  have h' : φ.comp (FreeGroup.lift g) = FreeGroup.lift f :=
    FreeGroup.ext_hom _ _ fun i ↦ by
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      exact h i
  exact DFunLike.congr_fun h' w

theorem exists_word {P : Type} [Group P] {g : Fin r → P}
    (hg : Subgroup.closure (Set.range g) = ⊤) (x : P) : ∃ w, FreeGroup.lift g w = x := by
  have h : x ∈ (FreeGroup.lift g).range := by
    rw [FreeGroup.range_lift_eq_closure, hg]
    exact Subgroup.mem_top x
  obtain ⟨w, hw⟩ := h
  exact ⟨w, hw⟩

theorem val_mem {X : Type} [D : Group X] (d : Fin r → X) (w : FreeGroup (Fin r)) :
    val D d w ∈ Subgroup.closure (Set.range d) := by
  rw [← FreeGroup.range_lift_eq_closure]
  exact ⟨w, rfl⟩

theorem val_one {X : Type} (D : Group X) (d : Fin r → X) : val D d 1 = D.one :=
  map_one (FreeGroup.lift d)

theorem val_of {X : Type} (D : Group X) (d : Fin r → X) (k : Fin r) :
    val D d (FreeGroup.of k) = d k := FreeGroup.lift_apply_of

theorem val_mul {X : Type} (D : Group X) (d : Fin r → X) (u w : FreeGroup (Fin r)) :
    val D d (u * w) = D.mul (val D d u) (val D d w) := map_mul (FreeGroup.lift d) u w

theorem val_inv {X : Type} (D : Group X) (d : Fin r → X) (w : FreeGroup (Fin r)) :
    val D d w⁻¹ = D.inv (val D d w) := map_inv (FreeGroup.lift d) w

theorem table_cancel {X : Type} (D : Group X) {x a b : X} (h : D.mul x a = D.mul x b) : a = b :=
  mul_left_cancel (a := x) h

theorem table_mul_one {X : Type} (D : Group X) (x : X) : D.mul x D.one = x := mul_one x

theorem table_mul_inv {X : Type} (D : Group X) (x : X) : D.mul x (D.inv x) = D.one :=
  mul_inv_cancel x

theorem getD_ofFn {σ : Type} (F : Fin n → σ) (x : Fin n) (c : σ) :
    (List.ofFn F).getD x c = F x := by
  simp

/-- The entry of a table in row `x` and column `y`. -/
def look (T : List (List ℕ)) (x y : ℕ) : ℕ := (T.getD x []).getD y 0

/-- The place of the entry `z` in row `x` of a table. -/
def quot (T : List (List ℕ)) (x z : ℕ) : ℕ := Tables.index (T.getD x []) z

theorem look_tableCode (D : Group (Fin n)) (d : Fin r → Fin n) (x y : Fin n) :
    look (tableCode D d).1 x y = (D.mul x y : ℕ) := by
  have h : (tableCode D d).1.getD x [] = List.ofFn fun y ↦ (D.mul x y : ℕ) :=
    getD_ofFn (fun x ↦ List.ofFn fun y ↦ (D.mul x y : ℕ)) x []
  rw [look, h]
  exact getD_ofFn (fun y ↦ (D.mul x y : ℕ)) y 0

theorem index_ofFn {F : Fin n → ℕ} (hF : Function.Injective F) (y : Fin n) :
    Tables.index (List.ofFn F) (F y) = y := by
  have h1 : Tables.index (List.ofFn F) (F y) < (List.ofFn F).length :=
    Tables.index_lt.mpr ((List.mem_ofFn' _ _).mpr ⟨y, rfl⟩)
  have h2 := Tables.getElem_index h1
  rw [List.getElem_ofFn] at h2
  exact congrArg Fin.val (hF h2)

theorem quot_tableCode (D : Group (Fin n)) (d : Fin r → Fin n) (x y z : Fin n)
    (h : D.mul x y = z) : quot (tableCode D d).1 x z = y := by
  have h1 : (tableCode D d).1.getD x [] = List.ofFn fun y ↦ (D.mul x y : ℕ) :=
    getD_ofFn (fun x ↦ List.ofFn fun y ↦ (D.mul x y : ℕ)) x []
  subst h
  rw [quot, h1]
  exact index_ofFn (F := fun y ↦ (D.mul x y : ℕ)) (fun a b hab ↦ table_cancel D (Fin.ext hab)) y

open Primrec in
theorem primrec_look : Primrec fun q : List (List ℕ) × ℕ × ℕ ↦ look q.1 q.2.1 q.2.2 :=
  (list_getD 0).comp ((list_getD []).comp fst (fst.comp snd)) (snd.comp snd)

open Primrec in
theorem primrec_quot : Primrec fun q : List (List ℕ) × ℕ × ℕ ↦ quot q.1 q.2.1 q.2.2 :=
  Tables.primrec_index.comp ((list_getD []).comp fst (fst.comp snd)) (snd.comp snd)

/-- For a fixed word, a program computes its value from the multiplication table. -/
theorem exists_program (w : FreeGroup (Fin r)) :
    ∃ E : List (List ℕ) × List ℕ → ℕ, Primrec E ∧
      ∀ (n : ℕ) (D : Group (Fin n)) (d : Fin r → Fin n),
        E (tableCode D d) = ((val D d w : Fin n) : ℕ) := by
  have hone : ∀ (n : ℕ) (D : Group (Fin n)) (d : Fin r → Fin n),
      quot (tableCode D d).1 0 0 = (D.one : ℕ) := by
    intro n D d
    have h0 : 0 < n := (Nat.zero_le _).trans_lt D.one.isLt
    exact quot_tableCode D d ⟨0, h0⟩ D.one ⟨0, h0⟩ (table_mul_one D _)
  have hentry : ∀ (k : Fin r) (n : ℕ) (D : Group (Fin n)) (d : Fin r → Fin n),
      (tableCode D d).2.getD k 0 = (d k : ℕ) := fun k n D d ↦
    getD_ofFn (fun i ↦ (d i : ℕ)) k 0
  have hpone : Primrec fun c : List (List ℕ) × List ℕ ↦ quot c.1 0 0 :=
    primrec_quot.comp (Primrec.fst.pair ((Primrec.const 0).pair (Primrec.const 0)))
  have hpentry : ∀ k : Fin r, Primrec fun c : List (List ℕ) × List ℕ ↦ c.2.getD (k : ℕ) 0 :=
    fun k ↦ (Primrec.list_getD 0).comp Primrec.snd (Primrec.const (k : ℕ))
  induction w using FreeGroup.induction_on with
  | C1 =>
    exact ⟨_, hpone, fun n D d ↦ (hone n D d).trans (congrArg Fin.val (val_one D d)).symm⟩
  | of k =>
    exact ⟨_, hpentry k, fun n D d ↦
      (hentry k n D d).trans (congrArg Fin.val (val_of D d k)).symm⟩
  | inv_of k _ =>
    refine ⟨fun c ↦ quot c.1 (c.2.getD (k : ℕ) 0) (quot c.1 0 0),
      primrec_quot.comp (Primrec.fst.pair ((hpentry k).pair hpone)), fun n D d ↦ ?_⟩
    change quot (tableCode D d).1 ((tableCode D d).2.getD (k : ℕ) 0)
      (quot (tableCode D d).1 0 0) = _
    rw [hentry, hone, quot_tableCode D d (d k) (D.inv (d k)) D.one (table_mul_inv D _)]
    exact congrArg Fin.val
      ((val_inv D d (FreeGroup.of k)).trans (congrArg D.inv (val_of D d k))).symm
  | mul u w hu hw =>
    obtain ⟨E, hE, h1⟩ := hu
    obtain ⟨E', hE', h2⟩ := hw
    refine ⟨fun c ↦ look c.1 (E c) (E' c),
      primrec_look.comp (Primrec.fst.pair (hE.pair hE')), fun n D d ↦ ?_⟩
    change look (tableCode D d).1 (E (tableCode D d)) (E' (tableCode D d)) = _
    rw [h1, h2, look_tableCode, val_mul]

end Words

/-! ## The generating family does not matter -/

/-- **The generating family does not matter** (Rauzy, Proposition 4), for marked finite groups. -/
theorem ByMarkedTables.of_generators {P : Type} [Group P] {r s : ℕ} {g : Fin r → P}
    {g' : Fin s → P} (h : ByMarkedTables g) (hg : Subgroup.closure (Set.range g) = ⊤)
    (hg' : Subgroup.closure (Set.range g') = ⊤) : ByMarkedTables g' := by
  obtain ⟨A, hA, hAd⟩ := h
  choose w hw using fun i ↦ exists_word hg (g' i)
  choose v hv using fun j ↦ exists_word hg' (g j)
  choose W hW hWv using fun i ↦ exists_program (w i)
  choose V hV hVv using fun j ↦ exists_program (v j)
  let T : List (List ℕ) × List ℕ → List (List ℕ) × List ℕ := fun c ↦
    (c.1, List.ofFn fun j ↦ V j c)
  have hT : Primrec T := Primrec.fst.pair (Primrec.list_ofFn hV)
  have hE : Primrec fun c : List (List ℕ) × List ℕ ↦
      decide ((List.ofFn fun i ↦ W i (T c)) = c.2) :=
    (Primrec.eq.comp (Primrec.list_ofFn fun i ↦ (hW i).comp hT) Primrec.snd).decide
  refine ⟨fun c ↦ cond (decide ((List.ofFn fun i ↦ W i (T c)) = c.2)) (A (T c)) (Part.some false),
    Partrec.cond hE.to_comp (hA.comp hT.to_comp) (Computable.const false).partrec,
    fun n D f hf ↦ ?_⟩
  have hTc : T (tableCode D f) = tableCode D fun j ↦ val D f (v j) :=
    Prod.ext rfl (congrArg List.ofFn (funext fun j ↦ hVv j n D f))
  have hWc : (List.ofFn fun i ↦ W i (T (tableCode D f))) = (tableCode D f).2 ↔
      ∀ i, val D (fun j ↦ val D f (v j)) (w i) = f i := by
    rw [hTc]
    constructor
    · intro h i
      have h1 : W i (tableCode D fun j ↦ val D f (v j)) = (f i : ℕ) :=
        congrFun (List.ofFn_injective h) i
      exact Fin.ext ((hWv i n D _).symm.trans h1)
    · intro h
      refine congrArg List.ofFn (funext fun i ↦ ?_)
      exact (hWv i n D _).trans (congrArg Fin.val (h i))
  have hgen : (∀ i, val D (fun j ↦ val D f (v j)) (w i) = f i) →
      Subgroup.closure (Set.range fun j ↦ val D f (v j)) = ⊤ := by
    intro h
    refine top_le_iff.mp (hf.symm.le.trans ((Subgroup.closure_le _).mpr ?_))
    rintro _ ⟨i, rfl⟩
    have h1 := val_mem (fun j ↦ val D f (v j)) (w i)
    rw [h i] at h1
    exact h1
  by_cases h1 : ∀ i, val D (fun j ↦ val D f (v j)) (w i) = f i
  · obtain ⟨b, hb, hb'⟩ := hAd n _ (hgen h1)
    have h2 : cond (decide ((List.ofFn fun i ↦ W i (T (tableCode D f))) = (tableCode D f).2))
        (A (T (tableCode D f))) (Part.some false) = A (tableCode D fun j ↦ val D f (v j)) :=
      (congrArg (fun e ↦ cond e (A (T (tableCode D f))) (Part.some false))
        (decide_eq_true (hWc.mpr h1))).trans (congrArg A hTc)
    refine ⟨b, Eq.mpr (congrArg (fun p : Part Bool ↦ b ∈ p) h2) hb, hb'.trans ⟨?_, ?_⟩⟩
    · rintro ⟨φ, hφ⟩
      exact ⟨φ, fun i ↦
        (congrArg φ (hw i)).symm.trans ((hom_lift φ hφ (w i)).trans (h1 i))⟩
    · rintro ⟨φ, hφ⟩
      exact ⟨φ, fun j ↦ (congrArg φ (hv j)).symm.trans (hom_lift φ hφ (v j))⟩
  · have h2 : cond (decide ((List.ofFn fun i ↦ W i (T (tableCode D f))) = (tableCode D f).2))
        (A (T (tableCode D f))) (Part.some false) = Part.some false :=
      congrArg (fun e ↦ cond e (A (T (tableCode D f))) (Part.some false))
        (decide_eq_false fun h ↦ h1 (hWc.mp h))
    refine ⟨false, Eq.mpr (congrArg (fun p : Part Bool ↦ false ∈ p) h2) (Part.mem_some false),
      fun h ↦ absurd h Bool.false_ne_true, ?_⟩
    rintro ⟨φ, hφ⟩
    have h3 : ∀ j, φ (g j) = val D f (v j) := fun j ↦
      (congrArg φ (hv j)).symm.trans (hom_lift φ hφ (v j))
    exact absurd (fun i ↦
      (hom_lift φ h3 (w i)).symm.trans ((congrArg φ (hw i)).trans (hφ i))) h1

/-! ## The three ways to give a finite group -/

theorem ByTables.byMarkedTables {P : Type} [Group P] {r : ℕ} {g : Fin r → P} (h : ByTables g) :
    ByMarkedTables g := by
  obtain ⟨A, hA, hAd⟩ := h
  exact ⟨A, hA, fun n _ f _ ↦ hAd n f⟩

/-- A group with the presentation read off from its multiplication table. -/
theorem exists_table_equiv {X : Type} (D : Group X) {S : Set (FreeGroup X)}
    (hS : ∀ s, s ∈ S ↔ ∃ x y : X, FreeGroup.mk [(x, true), (y, true), (D.mul x y, false)] = s) :
    ∃ κ : PresentedGroup S ≃* X, ∀ x, κ (PresentedGroup.of x) = x := by
  have h1 : ∀ s ∈ S, FreeGroup.lift (id : X → X) s = 1 := by
    intro s hs
    obtain ⟨x, y, rfl⟩ := (hS s).mp hs
    change FreeGroup.lift (id : X → X)
      (FreeGroup.of x * FreeGroup.of y * (FreeGroup.of (x * y))⁻¹) = 1
    rw [map_mul, map_mul, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of]
    exact mul_inv_cancel (x * y)
  have h2 : ∀ x y : X, (PresentedGroup.of (x * y) : PresentedGroup S) =
      PresentedGroup.of x * PresentedGroup.of y := by
    intro x y
    have h : (FreeGroup.of x * FreeGroup.of y * (FreeGroup.of (x * y))⁻¹ : FreeGroup X) ∈ S :=
      (hS _).mpr ⟨x, y, rfl⟩
    have h' := PresentedGroup.one_of_mem h
    rw [map_mul, map_mul, map_inv] at h'
    exact (mul_inv_eq_one.mp h').symm
  let κ : PresentedGroup S →* X := PresentedGroup.toGroup h1
  let ν : X →* PresentedGroup S := MonoidHom.mk' PresentedGroup.of h2
  have h3 : ∀ x, κ (PresentedGroup.of x) = x := fun x ↦ PresentedGroup.toGroup.of h1
  have h4 : ν.comp κ = MonoidHom.id _ := PresentedGroup.ext fun x ↦ congrArg ν (h3 x)
  have h5 : Function.Injective κ :=
    Function.LeftInverse.injective (g := ν) fun x ↦ DFunLike.congr_fun h4 x
  exact ⟨MulEquiv.ofBijective κ ⟨h5, fun x ↦ ⟨_, h3 x⟩⟩, h3⟩

/-- The group presented by the table is finite, and it can take the place of the group with the
table. -/
theorem extends_table_iff {P X : Type} [Group P] [Finite X] (D : Group X) {S : Set (FreeGroup X)}
    (hS : ∀ s, s ∈ S ↔ ∃ x y : X, FreeGroup.mk [(x, true), (y, true), (D.mul x y, false)] = s)
    {r : ℕ} (g : Fin r → P) (f : Fin r → X) :
    Finite (PresentedGroup S) ∧
      ((Extends g fun i ↦ (PresentedGroup.of (f i) : PresentedGroup S)) ↔ Extends g f) := by
  obtain ⟨κ, hκ⟩ := exists_table_equiv D hS
  refine ⟨Finite.of_injective κ κ.injective, ?_, ?_⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨κ.toMonoidHom.comp φ, fun i ↦ (congrArg κ (hφ i)).trans (hκ (f i))⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨κ.symm.toMonoidHom.comp φ, fun i ↦
      (congrArg κ.symm (hφ i)).trans (κ.symm_apply_eq.mpr (hκ (f i)).symm)⟩

section Presentations

variable {r n : ℕ}

/-- The relators `x y z⁻¹`, one for each entry `z = x y` of the multiplication table. -/
def tableRelators (D : Group (Fin n)) : List (List (Fin n × Bool)) :=
  (List.ofFn fun x ↦ List.ofFn fun y ↦ [(x, true), (y, true), (D.mul x y, false)]).flatten

theorem mem_relators_tableRelators (D : Group (Fin n)) (s : FreeGroup (Fin n)) :
    s ∈ relators (tableRelators D) ↔
      ∃ x y : Fin n, FreeGroup.mk [(x, true), (y, true), (D.mul x y, false)] = s := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨l, hl, hul⟩ := List.mem_flatten.mp hu
    obtain ⟨x, rfl⟩ := (List.mem_ofFn' _ _).mp hl
    obtain ⟨y, rfl⟩ := (List.mem_ofFn' _ _).mp hul
    exact ⟨x, y, rfl⟩
  · rintro ⟨x, y, rfl⟩
    exact ⟨_, List.mem_flatten.mpr ⟨_, (List.mem_ofFn' _ _).mpr ⟨x, rfl⟩,
      (List.mem_ofFn' _ _).mpr ⟨y, rfl⟩⟩, rfl⟩

/-- The program that turns a table into a presentation. -/
def presentationOf (c : List (List ℕ) × List ℕ) :
    ℕ × List (List (ℕ × Bool)) × List (List (ℕ × Bool)) :=
  (c.1.length,
    ((List.range c.1.length).map fun x ↦ (List.range c.1.length).map fun y ↦
      [(x, true), (y, true), (look c.1 x y, false)]).flatten,
    c.2.map fun a ↦ [(a, true)])

theorem range_map {σ : Type} (F : ℕ → σ) :
    (List.range n).map F = List.ofFn fun x : Fin n ↦ F x := by
  refine List.ext_getElem (by simp) fun x h1 h2 ↦ ?_
  simp

theorem presentationOf_tableCode (D : Group (Fin n)) (d : Fin r → Fin n) :
    presentationOf (tableCode D d) =
      presentationCode (tableRelators D) fun i ↦ [(d i, true)] := by
  have hlen : (tableCode D d).1.length = n := List.length_ofFn
  refine Prod.ext hlen (Prod.ext ?_ ?_)
  · change ((List.range (tableCode D d).1.length).map fun x ↦
        (List.range (tableCode D d).1.length).map fun y ↦
          [(x, true), (y, true), (look (tableCode D d).1 x y, false)]).flatten =
      (List.ofFn fun x ↦ List.ofFn fun y ↦
        [(x, true), (y, true), (D.mul x y, false)]).flatten.map wordCode
    rw [hlen, List.map_flatten, List.map_ofFn, range_map]
    refine congrArg List.flatten (congrArg List.ofFn (funext fun x ↦ ?_))
    change ((List.range n).map fun y ↦
        [((x : ℕ), true), (y, true), (look (tableCode D d).1 x y, false)]) =
      (List.ofFn fun y ↦ [(x, true), (y, true), (D.mul x y, false)]).map wordCode
    rw [List.map_ofFn, range_map]
    refine congrArg List.ofFn (funext fun y ↦ ?_)
    change [((x : ℕ), true), ((y : ℕ), true), (look (tableCode D d).1 x y, false)] =
      [((x : ℕ), true), ((y : ℕ), true), ((D.mul x y : ℕ), false)]
    rw [look_tableCode]
  · change (List.ofFn fun i ↦ (d i : ℕ)).map (fun a ↦ [(a, true)]) =
      List.ofFn fun i ↦ wordCode [(d i, true)]
    rw [List.map_ofFn]
    rfl

open Primrec in
theorem primrec_presentationOf : Primrec presentationOf := by
  have hlen : Primrec fun c : List (List ℕ) × List ℕ ↦ c.1.length := list_length.comp fst
  have hletter : ∀ b : Bool, Primrec fun x : ℕ ↦ (x, b) := fun b ↦ Primrec.id.pair (const b)
  have hword : Primrec fun q : ((List (List ℕ) × List ℕ) × ℕ) × ℕ ↦
      [(q.1.2, true), (q.2, true), (look q.1.1.1 q.1.2 q.2, false)] :=
    list_cons.comp ((hletter true).comp (snd.comp fst))
      (list_cons.comp ((hletter true).comp snd)
        (list_cons.comp ((hletter false).comp
          (primrec_look.comp ((fst.comp (fst.comp fst)).pair ((snd.comp fst).pair snd))))
          (const [])))
  have hrel : Primrec fun c : List (List ℕ) × List ℕ ↦
      ((List.range c.1.length).map fun x ↦ (List.range c.1.length).map fun y ↦
        [(x, true), (y, true), (look c.1 x y, false)]).flatten :=
    list_flatten.comp (list_map (list_range.comp hlen)
      (list_map (list_range.comp (hlen.comp fst)) hword.to₂).to₂)
  have hval : Primrec fun c : List (List ℕ) × List ℕ ↦ c.2.map fun a ↦ [(a, true)] :=
    list_map snd (list_cons.comp ((hletter true).comp snd) (const [])).to₂
  exact hlen.pair (hrel.pair hval)

/-- An algorithm for finite groups given by presentations gives one for finite groups given by
their tables, since a program can write down a presentation from the table. -/
theorem ByPresentations.byMarkedTables {P : Type} [Group P] {g : Fin r → P}
    (h : ByPresentations g) : ByMarkedTables g := by
  obtain ⟨A, hA, hAd⟩ := h
  refine ⟨fun c ↦ A (presentationOf c), hA.comp primrec_presentationOf.to_comp,
    fun n D f _ ↦ ?_⟩
  obtain ⟨hfin, h1⟩ := extends_table_iff D (mem_relators_tableRelators D) g f
  obtain ⟨b, hb, hb'⟩ := hAd n (tableRelators D) (fun i ↦ [(f i, true)]) hfin
  refine ⟨b, ?_, hb'.trans h1⟩
  change b ∈ A (presentationOf (tableCode D f))
  rw [presentationOf_tableCode]
  exact hb

end Presentations

/-! ## The product of two free groups of rank two -/

/-- A matrix that is not the identity is not the identity modulo some number. -/
theorem exists_modulus {m : ℕ} (M : Matrix.SpecialLinearGroup (Fin m) ℤ) (hM : M ≠ 1) :
    ∃ k : ℕ, Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (k + 1))) M ≠ 1 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, M.1 i j ≠ (1 : Matrix.SpecialLinearGroup (Fin m) ℤ).1 i j := by
    by_contra h
    exact hM (Subtype.ext (Matrix.ext fun i j ↦ not_not.mp fun hij ↦ h ⟨i, j, hij⟩))
  let z : ℤ := M.1 i j - (1 : Matrix.SpecialLinearGroup (Fin m) ℤ).1 i j
  refine ⟨z.natAbs, fun h ↦ hij (sub_eq_zero.mp ?_)⟩
  have h1 := h.trans (map_one (Matrix.SpecialLinearGroup.map
    (Int.castRingHom (ZMod (z.natAbs + 1))))).symm
  have h2 : Int.castRingHom (ZMod (z.natAbs + 1)) (M.1 i j) =
      Int.castRingHom (ZMod (z.natAbs + 1))
        ((1 : Matrix.SpecialLinearGroup (Fin m) ℤ).1 i j) :=
    congrFun (congrFun (congrArg Subtype.val h1) i) j
  have h3 : ((z : ℤ) : ZMod (z.natAbs + 1)) = 0 :=
    (map_sub (Int.castRingHom (ZMod (z.natAbs + 1))) (M.1 i j)
      ((1 : Matrix.SpecialLinearGroup (Fin m) ℤ).1 i j)).trans (sub_eq_zero.mpr h2)
  have h4 : ((z.natAbs + 1 : ℕ) : ℤ) ∣ z := (CharP.intCast_eq_zero_iff _ (z.natAbs + 1) z).mp h3
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h4
    ((Nat.lt_succ_self _).trans_eq (Int.natAbs_natCast _).symm)

/-- `F₂ × F₂` is residually finite. -/
theorem residuallyFinite_F2_times_F2 :
    Group.ResiduallyFinite (FreeGroup (Fin 2) × FreeGroup (Fin 2)) := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  intro x hx
  have h1 : Matrices.embed x ≠ 1 := fun h ↦
    hx (Matrices.embed_injective (h.trans (map_one Matrices.embed).symm))
  obtain ⟨k, hk⟩ := exists_modulus _ h1
  exact ⟨Matrix.SpecialLinearGroup (Fin 4) (ZMod (k + 1)), inferInstance, inferInstance,
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (k + 1)))).comp Matrices.embed, hk⟩

/-- `F₂ × F₂` is finitely presented. -/
theorem isFinitelyPresented_F2_times_F2 :
    Group.IsFinitelyPresented (FreeGroup (Fin 2) × FreeGroup (Fin 2)) :=
  ProductFinitePresentation.instProd

/-! ## The answers -/

/-- A finite list in `F₂ × F₂` such that the group that it generates does not have computable marked
finite quotients. -/
theorem exists_list :
    ∃ (m : ℕ) (l : Fin m → FreeGroup (Fin 2) × FreeGroup (Fin 2)), ¬ ByMarkedTables (gen l) := by
  obtain ⟨W, _, _, i, hi⟩ := exists_overgroup Program.rePred_haltSet
  obtain ⟨m, l, c, d, hc, hcd, h⟩ := Program.exists_reduction i hi
  obtain ⟨c', hc', h'⟩ := Tables.exists_tables
    (Primrec.nat_mul.comp Program.primrec_places (Primrec.const 3)) hc d hcd
  refine ⟨m, l, ?_⟩
  rintro ⟨A, hA, hAd⟩
  have key : ∀ j, ∃ b, b ∈ A (c' j) ∧ (b = true ↔ IsShadow l (d j)) := by
    intro j
    obtain ⟨n, D, d', h1, h2, h3⟩ := h' j
    obtain ⟨b, hb, hb'⟩ := hAd n d' h1
    rw [h2]
    exact ⟨b, hb, Iff.trans hb' (h3 _ l)⟩
  choose B hB hBd using key
  refine Program.not_computable (f := B) ((hA.comp hc').of_eq_tot hB) fun a ↦ ?_
  rw [hBd, h]

/-- If the group that a list generates does not have computable marked finite quotients, then it has
none of the three properties, for any finite generating family. -/
theorem not_computable_of_list {G : Type} [Group G] {m : ℕ} {l : Fin m → G}
    (h : ¬ ByMarkedTables (gen l)) {r : ℕ} (g : Fin r → Subgroup.closure (Set.range l))
    (hg : Subgroup.closure (Set.range g) = ⊤) :
    ¬ ByPresentations g ∧ ¬ ByTables g ∧ ¬ ByMarkedTables g := by
  have hl : Subgroup.closure (Set.range (gen l)) = ⊤ :=
    (FreeGroup.range_lift_eq_closure (f := gen l)).symm.trans
      (MonoidHom.range_eq_top.mpr (lift_gen_surjective l))
  have h1 : ¬ ByMarkedTables g := fun h2 ↦ h (h2.of_generators hg hl)
  exact ⟨fun h2 ↦ h1 h2.byMarkedTables, fun h2 ↦ h1 h2.byMarkedTables, h1⟩

/-- **A finitely generated subgroup of `F₂ × F₂` without computable finite quotients.** -/
theorem exists_subgroup :
    ∃ P : Subgroup (FreeGroup (Fin 2) × FreeGroup (Fin 2)), P.FG ∧
      ∀ (r : ℕ) (g : Fin r → P), Subgroup.closure (Set.range g) = ⊤ →
        ¬ ByPresentations g ∧ ¬ ByTables g ∧ ¬ ByMarkedTables g := by
  obtain ⟨m, l, h⟩ := exists_list
  exact ⟨Subgroup.closure (Set.range l),
    (Subgroup.fg_iff _).mpr ⟨Set.range l, rfl, Set.finite_range l⟩,
    fun _ g hg ↦ not_computable_of_list h g hg⟩

/-- **Rauzy, Problem 19.**  The group `F₂ × F₂` is finitely presented and residually finite, and it
has a finitely generated subgroup that does not have computable finite quotients. -/
theorem problem_19 :
    Group.IsFinitelyPresented (FreeGroup (Fin 2) × FreeGroup (Fin 2)) ∧
      Group.ResiduallyFinite (FreeGroup (Fin 2) × FreeGroup (Fin 2)) ∧
        ∃ P : Subgroup (FreeGroup (Fin 2) × FreeGroup (Fin 2)), P.FG ∧
          ∀ (r : ℕ) (g : Fin r → P), Subgroup.closure (Set.range g) = ⊤ →
            ¬ ByPresentations g := by
  obtain ⟨P, hP, h⟩ := exists_subgroup
  exact ⟨isFinitelyPresented_F2_times_F2, residuallyFinite_F2_times_F2, P, hP,
    fun r g hg ↦ (h r g hg).1⟩

/-- `F₂ × F₂` in `GL(4, ℚ)`. -/
noncomputable def embedRat :
    FreeGroup (Fin 2) × FreeGroup (Fin 2) →* Matrix.GeneralLinearGroup (Fin 4) ℚ :=
  Matrix.SpecialLinearGroup.toGL.comp
    ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ)).comp Matrices.embed)

theorem embedRat_injective : Function.Injective embedRat := by
  intro x y h
  have h1 : Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) (Matrices.embed x) =
      Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) (Matrices.embed y) :=
    Matrix.SpecialLinearGroup.toGL_injective h
  exact Matrices.embed_injective (Matrix.SpecialLinearGroup.map_intCast_injective h1)

/-- **Dong and Rauzy, Problem 6.**  There is a finitely generated linear group with non-computable
marked finite quotients: a finitely generated group of rational matrices of size four.  It has none
of the three properties. -/
theorem problem_6 :
    ∃ P : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℚ), P.FG ∧
      ∀ (r : ℕ) (g : Fin r → P), Subgroup.closure (Set.range g) = ⊤ →
        ¬ ByPresentations g ∧ ¬ ByTables g ∧ ¬ ByMarkedTables g := by
  obtain ⟨m, l, h⟩ := exists_list
  have h' : ¬ ByMarkedTables (gen fun i ↦ embedRat (l i)) := by
    rintro ⟨A, hA, hAd⟩
    refine h ⟨A, hA, fun n D f hf ↦ ?_⟩
    obtain ⟨b, hb, hb'⟩ := hAd n f hf
    exact ⟨b, hb, Iff.trans hb' (isShadow_map embedRat embedRat_injective)⟩
  exact ⟨Subgroup.closure (Set.range fun i ↦ embedRat (l i)),
    (Subgroup.fg_iff _).mpr ⟨_, rfl, Set.finite_range _⟩,
    fun _ g hg ↦ not_computable_of_list h' g hg⟩

end Printed
end FiniteShadows
end GroupApproximation
