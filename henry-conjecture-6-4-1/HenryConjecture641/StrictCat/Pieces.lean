/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HenryConjecture641.StrictCat.Statement

/-!
# The pieces between a strict cup product and the contradiction

Definitions, and one theorem that puts the pieces together. The pieces themselves are statements
(`Prop`) here. They are proved in other files: `hasNerveMap`, `transfer_of_hasNerveMap`,
`cellCriterion`, `cellCertificate`.

* `HasNerveMap`: a diagram of shapes over `E` gives a semi-simplicial map from the nerve of the
  poset to the nerve of `E`, and strict cocycles are represented along it.
* `Transfer` (in `Statement`): on such a diagram the cup product is a coboundary.
* `CellCriterion`: a cycle that is given by few cells detects that the cup product is no coboundary.
* `CellCertificate`: over every strict cup product there are a diagram and a cycle of cells on it
  with value 1.
-/

set_option autoImplicit false

@[expose] public section

open CategoryTheory

namespace HenryConjecture641.Lib

namespace Diagram

variable {E : NUCat.{0}} (D : Diagram E)

/-! ## The map of nerves -/

/-- The values of a strict cocycle on the shapes, modulo 2 through `φ`; zero outside dimension
`n`. -/
def onShapes {A : Type} [AddCommGroup A] {n : ℕ} (z : E ⟶ EM A n) (φ : A →+ ZMod 2) (p : D.P)
    (b : (D.shape p).B) : ZMod 2 :=
  if (D.shape p).dim b = n then
    φ (EM.val (z.toFun ((D.map p).toFun (DirCx.atom (D.good p) b)))) else 0

/-- A semi-simplicial map from the nerve of the poset to the nerve of `E`. -/
structure NerveMap where
  app : ∀ {k : ℕ} (t : Fin (k + 1) → D.P), StrictMono t → (oriental k ⟶ E)
  face : ∀ {m n : ℕ} (f : Fin (m + 1) ↪o Fin (n + 1)) (t : Fin (n + 1) → D.P) (ht : StrictMono t),
    faceOf f (app t ht) = app (t ∘ f) (ht.comp f.strictMono)

open Classical in
/-- A strict cocycle pulled back to the nerve of the poset. -/
noncomputable def NerveMap.onChains {D : Diagram E} (s : D.NerveMap) {A : Type} [AddCommGroup A]
    {n : ℕ} (z : E ⟶ EM A n) (φ : A →+ ZMod 2) (k : ℕ) (t : Fin (k + 1) → D.P) : ZMod 2 :=
  if h : StrictMono t then φ (EM.val (z.toFun ((s.app t h).toFun (top k)))) else 0

/-! ## Cycles given by cells -/

/-- A cycle of dimension 6 on the nerve of the poset, given by finitely many cells. Each cell has a
place in the poset and a boundary among the cells at smaller places. The cycle on the nerve is the
sum of all chains `e₀, …, e₆` in which every cell occurs in the boundary of the next one and `e₆`
in `ζ`. -/
structure CellCycle where
  Q : Type
  [fin : Fintype Q]
  place : Q → D.P
  deg : Q → ℕ
  bd : Q → Q → ZMod 2
  ζ : Q → ZMod 2
  bd_lt : ∀ e f, bd e f ≠ 0 → place f < place e ∧ deg f + 1 = deg e
  ζ_deg : ∀ e, ζ e ≠ 0 → deg e = 6
  bd_bd : ∀ e g, ∑ f, bd e f * bd f g = 0
  ends : ∀ e, deg e = 1 → ∑ f, bd e f = 0
  closed : ∀ f, ∑ e, ζ e * bd e f = 0

attribute [instance] CellCycle.fin

namespace CellCycle

variable {D} (C : D.CellCycle)

/-- Chains on the shapes of the cells. -/
abbrev Chain : Type := ∀ e : C.Q, (D.shape (C.place e)).B → ZMod 2

open Classical in
/-- The sum over the boundary of the cell `e` of the chains `m f`, carried into the shape of `e`. -/
noncomputable def push (m : C.Chain) (e : C.Q) (a : (D.shape (C.place e)).B) : ZMod 2 :=
  ∑ f, if h : C.place f < C.place e then
    C.bd e f * ∑ b, m f b * ((D.incl h.le).c b a : ZMod 2) else 0

/-- The boundary of the chain `m e` in the shape of `e`. -/
def bdry (m : C.Chain) (e : C.Q) (a : (D.shape (C.place e)).B) : ZMod 2 :=
  ∑ b, m e b * ((D.shape (C.place e)).d b a : ZMod 2)

/-- Two families of chains: `m` fills the cells of degree at most 3; `w` begins with the values of
`z` on `m` in degree 3 and fills the cells of degree 4 to 6. -/
structure Fills (z : ∀ p, (D.shape p).B → ZMod 2) (m w : C.Chain) : Prop where
  m_dim : ∀ e b, C.deg e ≤ 3 → m e b ≠ 0 → (D.shape (C.place e)).dim b = C.deg e
  m_zero : ∀ e, C.deg e = 0 → ∑ b, m e b = 1
  m_bd : ∀ e a, 1 ≤ C.deg e → C.deg e ≤ 3 → C.bdry m e a = C.push m e a
  w_dim : ∀ e b, 3 ≤ C.deg e → w e b ≠ 0 → (D.shape (C.place e)).dim b + 3 = C.deg e
  w_zero : ∀ e, C.deg e = 3 → ∑ b, w e b = ∑ b, m e b * z (C.place e) b
  w_bd : ∀ e a, 4 ≤ C.deg e → C.deg e ≤ 6 → C.bdry w e a = C.push w e a

/-- The value of the cup product on the cycle. -/
def value (z : ∀ p, (D.shape p).B → ZMod 2) (w : C.Chain) : ZMod 2 :=
  ∑ e, C.ζ e * ∑ b, w e b * z (C.place e) b

end CellCycle

end Diagram

/-! ## The pieces -/

/-- Proved as `hasNerveMap`: the functors on the shapes extend to a map of nerves, and the pullback
of a strict cocycle represents its values on the shapes. -/
def HasNerveMap : Prop :=
  ∀ (E : NUCat.{0}) (p : E ⟶ EM (ZMod 2 × ZMod 2) 3), NUCat.TrivFib p → ∀ D : Diagram E,
    ∃ s : D.NerveMap, ∀ (A : Type) [AddCommGroup A] (n : ℕ) (z : E ⟶ EM A n) (φ : A →+ ZMod 2),
      ∃ u, D.Represents n (D.onShapes z φ) (s.onChains z φ) u

/-- Proved as `cellCriterion`: if the value on a cycle of cells is 1, then the cup product is no
coboundary. -/
def CellCriterion : Prop :=
  ∀ (E : NUCat.{0}) (D : Diagram E) (z z' : ∀ p, (D.shape p).B → ZMod 2)
    (x y : ∀ k, (Fin (k + 1) → D.P) → ZMod 2),
    (∃ u, D.Represents 3 z x u) → (∃ u, D.Represents 3 z' y u) →
    ∀ (C : D.CellCycle) (m w : C.Chain), C.Fills z m w → C.value z' w = 1 → ¬ D.CupZero x y

/-- Proved as `cellCertificate`: over every strict cup product there are a diagram and a cycle of
cells on it with value 1. Both may depend on the strict cup product. -/
def CellCertificate : Prop :=
  ∀ S : StrictCup, ∃ (D : Diagram S.E) (C : D.CellCycle) (m w : C.Chain),
    C.Fills (S.fst D) m w ∧ C.value (S.snd D) w = 1

/-- The pieces together exclude a strict cup product. -/
theorem StrictCup.isEmpty_of_pieces (h₁ : HasNerveMap) (h₂ : Transfer) (h₃ : CellCriterion)
    (h₄ : CellCertificate) : IsEmpty StrictCup :=
  ⟨fun S => by
    obtain ⟨D, C, m, w, hC, hv⟩ := h₄ S
    obtain ⟨s, hs⟩ := h₁ S.E S.p S.p_triv D
    have hx := hs (ZMod 2 × ZMod 2) 3 S.p (AddMonoidHom.fst (ZMod 2) (ZMod 2))
    have hy := hs (ZMod 2 × ZMod 2) 3 S.p (AddMonoidHom.snd (ZMod 2) (ZMod 2))
    exact h₃ S.E D (S.fst D) (S.snd D) _ _ hx hy C m w hC hv (h₂ S D _ _ hx hy)⟩

end HenryConjecture641.Lib
