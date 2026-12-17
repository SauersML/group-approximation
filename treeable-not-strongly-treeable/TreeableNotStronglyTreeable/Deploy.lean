/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import TreeableNotStronglyTreeable.Pull

/-!
# Dividing the edges of a graph over an amalgam

`P true` and `P false` are an amalgam over `P₀`. A graph on `Z` is given by edges in `P true`, edges in
`P false`, and finitely many pieces, whose edges are products of steps in `P true` and `P false`
(`Piece`). `deploy` finds graphs `F true` and `F false` in the two relations that generate, together
with `P₀`, everything the given graph generates, and

`cost (F true) + cost (F false) + μ Z ≤ cost + kappa (P₀ ∩ Q) + ε`,

where `Q` is the relation that the given graph generates.

This is the deployment of a graphing of D. Gaboriau, *Coût des relations d'équivalence et des
groupes*, Invent. Math. 139 (2000), IV.28-IV.32, in the form of Section 4 of OpenAI, *A group without
fixed price* (2026). Here the edges are divided one letter at a time. Each time the space is replaced by
its double. A point of the second sheet is the new vertex of an edge, or, if there is no such edge, a
copy of the point below it. The cost and the measure of the space grow by the same number.
-/

@[expose] public section

set_option autoImplicit false

namespace TreeableNotStronglyTreeable

open MeasureTheory
open scoped ENNReal

universe u v

/-! ### Pieces -/

section Pieces

variable {G Z : Type*}

/-- One edge from every point of `dom`, divided into the steps of `word`, the first step first. -/
structure Piece (G Z : Type*) where
  /-- the points where the edges start -/
  dom : Z → Prop
  /-- the types and the displacements of the steps -/
  word : List (Bool × G)

variable [Group G]

/-- The product of the steps. -/
def chainVal : List (Bool × G) → G
  | [] => 1
  | a :: w => chainVal w * a.2

variable [MulAction G Z]

/-- The steps of `w`, one after another from `z` on, are steps of the relations `P`. -/
def Steps (P : Bool → Z → G → Prop) : Z → List (Bool × G) → Prop
  | _, [] => True
  | z, a :: w => P a.1 z a.2 ∧ Steps P (a.2 • z) w

theorem Steps.mono {P P' : Bool → Z → G → Prop} (h : ∀ i z g, P i z g → P' i z g)
    (w : List (Bool × G)) : ∀ z, Steps P z w → Steps P' z w := by
  induction w with
  | nil => exact fun _ _ => trivial
  | cons a w ih => exact fun z hz => ⟨h _ _ _ hz.1, ih _ hz.2⟩

/-- The edges in the two relations and the pieces together. -/
def tot (E : Bool → Z → G → Prop) (L : List (Piece G Z)) (z : Z) (g : G) : Prop :=
  (∃ i, E i z g) ∨ ∃ p ∈ L, p.dom z ∧ chainVal p.word = g

/-- The number of steps and pieces. -/
def weight (L : List (Piece G Z)) : ℕ := (L.map fun p => p.word.length + 1).sum

/-- The edges in the two relations and the pieces are as they should be. The last condition says that
the graph generates every single step. -/
structure IsGood [MeasurableSpace Z] (P : Bool → Z → G → Prop) (E : Bool → Z → G → Prop)
    (L : List (Piece G Z)) : Prop where
  measE : ∀ i g, Meas fun z => E i z g
  measL : ∀ p ∈ L, Meas p.dom
  leE : ∀ i z g, E i z g → P i z g
  steps : ∀ p ∈ L, ∀ z, p.dom z → Steps P z p.word
  gen : ∀ p ∈ L, ∀ z, p.dom z → Steps (fun _ => Gen (tot E L)) z p.word

/-- The cost of the graph. -/
noncomputable def totCost [MeasurableSpace Z] (μ : Measure Z) (E : Bool → Z → G → Prop)
    (L : List (Piece G Z)) : ℝ≥0∞ :=
  wordCost μ (E true) + wordCost μ (E false) + (L.map fun p => μ {z | p.dom z}).sum

omit [MulAction G Z] in
/-- The edges of a graph with finitely many pieces are measurable. -/
theorem meas_tot [MeasurableSpace Z] {E : Bool → Z → G → Prop} {L : List (Piece G Z)}
    (hE : ∀ i g, Meas fun z => E i z g) (hL : ∀ p ∈ L, Meas p.dom) (g : G) :
    Meas fun z => tot E L z g := by
  refine (Meas.exists fun i => hE i g).or ?_
  have e : (fun z => ∃ p ∈ L, p.dom z ∧ chainVal p.word = g)
      = fun z => ∃ p : {p // p ∈ L}, p.1.dom z ∧ chainVal p.1.word = g := by
    funext z
    exact propext ⟨fun ⟨p, h3, h4⟩ => ⟨⟨p, h3⟩, h4⟩, fun ⟨p, h4⟩ => ⟨p.1, p.2, h4⟩⟩
  rw [e]
  have : Countable {p // p ∈ L} := (List.finite_toSet L).countable.to_subtype
  exact Meas.exists fun p => (hL p.1 p.2).and (meas_const _)

/-- The statement of the theorem `deploy`. -/
def Deployed [MeasurableSpace Z] (μ : Measure Z) (P : Bool → Z → G → Prop) (P₀ : Z → G → Prop)
    (E : Bool → Z → G → Prop) (L : List (Piece G Z)) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ F : Bool → Z → G → Prop, (∀ i g, Meas fun z => F i z g) ∧
    (∀ i z g, F i z g → P i z g) ∧
    (∀ z g, Gen (tot E L) z g → Gen (join P₀ (both F)) z g) ∧
    wordCost μ (F true) + wordCost μ (F false) + μ Set.univ ≤
      totCost μ E L + kappa μ (fun z g => P₀ z g ∧ Gen (tot E L) z g) + ε

end Pieces

/-! ### Small facts on costs -/

section Costs

variable {G Z : Type*} [MeasurableSpace Z] {μ : Measure Z}

theorem wordCost_or_le (A B : Z → G → Prop) :
    wordCost μ (fun z g => A z g ∨ B z g) ≤ wordCost μ A + wordCost μ B := by
  rw [wordCost, wordCost, wordCost, ← ENNReal.tsum_add]
  exact tsum_le_tsum fun g => measure_union_le {z | A z g} {z | B z g}

theorem wordCost_piece (p : Z → Prop) (g : G) :
    wordCost μ (fun z k => p z ∧ k = g) = μ {z | p z} := by
  rw [wordCost, tsum_eq_single g]
  · refine congrArg μ (Set.ext fun z => ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩)
  · intro k hk
    have e : {z | p z ∧ k = g} = ∅ := Set.eq_empty_of_forall_notMem fun z hz => hk hz.2
    rw [e, measure_empty]

variable [Group G] [MulAction G Z]

omit [MeasurableSpace Z] in
/-- Pushed edges stay in a relation that contains the old edges and the moves. -/
theorem push_le {Q E : Z → G → Prop} (hQ : IsSubrel Q) {m : Z → G} (hm : ∀ z, Q z (m z))
    (hE : ∀ z g, E z g → Q z g) {z : Z} {g : G} (h : push E m z g) : Q z g := by
  obtain ⟨a, k, ⟨h1, h2⟩, rfl⟩ := h
  have h3 := hm (a⁻¹ • z)
  rw [h2] at h3
  have h4 := hQ.inv h3
  rw [smul_inv_smul] at h4
  exact hQ.mul h4 (hQ.mul (hE _ _ h1) (hm _))

end Costs

/-! ### The double with new vertices -/

section Double

variable {G Z : Type*} [Group G] [MulAction G Z]

open Classical in
/-- The point `(z, true)` lies over `g₁ • z`, if `z` is in `D`. All other points lie over their first
coordinate. -/
noncomputable def homeStep (D : Z → Prop) (g₁ : G) (z : Z × Bool) : G :=
  if z.2 = true ∧ D z.1 then g₁ else 1

variable {D : Z → Prop} {g₁ : G}

omit [MulAction G Z] in
theorem homeStep_false (z : Z) : homeStep D g₁ (z, false) = 1 := ite_eq_right fun h => Bool.false_ne_true h.1

omit [MulAction G Z] in
theorem homeStep_true {z : Z} (h : D z) : homeStep D g₁ (z, true) = g₁ := ite_eq_left ⟨rfl, h⟩

omit [MulAction G Z] in
theorem homeStep_true' {z : Z} (h : ¬ D z) : homeStep D g₁ (z, true) = 1 := ite_eq_right fun h' => h h'.2

/-- The relation on the double that lies over the relation `P`. -/
def dpull (D : Z → Prop) (g₁ : G) (P : Z → G → Prop) : Z × Bool → G × Equiv.Perm Bool → Prop :=
  pull (MonoidHom.fst G (Equiv.Perm Bool)) Prod.fst (homeStep D g₁) P

theorem isSubrel_dpull {P : Z → G → Prop} (hP : IsSubrel P) : IsSubrel (dpull D g₁ P) :=
  hP.pull fun _ _ => rfl

theorem dpull_base {P : Z → G → Prop} (z : Z) (g : G) :
    dpull D g₁ P (z, false) (g, 1) ↔ P z g := by
  change P (homeStep D g₁ (z, false) • z)
    (homeStep D g₁ (g • z, false) * g * (homeStep D g₁ (z, false))⁻¹) ↔ P z g
  rw [homeStep_false, homeStep_false, one_smul, one_mul, inv_one, mul_one]

/-- The way from a point to the point of the first sheet that it lies over. -/
noncomputable def down (D : Z → Prop) (g₁ : G) (z : Z × Bool) : G × Equiv.Perm Bool :=
  (homeStep D g₁ z, if z.2 = true then Equiv.boolNot else 1)

omit [MulAction G Z] in
theorem down_snd (z : Z × Bool) : (down D g₁ z).2 z.2 = false := by
  obtain ⟨z, b⟩ := z
  cases b <;> rfl

theorem down_smul (z : Z × Bool) : down D g₁ z • z = (homeStep D g₁ z • z.1, false) :=
  Prod.ext rfl (down_snd z)

theorem dpull_down {P : Z → G → Prop} (hP : IsSubrel P) (z : Z × Bool) :
    dpull D g₁ P z (down D g₁ z) := by
  change P (homeStep D g₁ z • z.1) (homeStep D g₁ (down D g₁ z • z) * homeStep D g₁ z * (homeStep D g₁ z)⁻¹)
  rw [mul_inv_cancel_right, down_smul, homeStep_false]
  exact hP.one _

/-- A word on the first sheet. -/
def upWord (w : List (Bool × G)) : List (Bool × (G × Equiv.Perm Bool)) :=
  w.map fun a => (a.1, (a.2, 1))

omit [MulAction G Z] in
theorem chainVal_upWord (w : List (Bool × G)) : chainVal (upWord w) = (chainVal w, 1) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change chainVal (upWord w) * (a.2, 1) = (chainVal w * a.2, 1)
    rw [ih, Prod.mk_mul_mk, one_mul]

theorem steps_upWord {P : Bool → Z → G → Prop} {P' : Bool → Z × Bool → G × Equiv.Perm Bool → Prop}
    (h : ∀ i z g, P i z g → P' i (z, false) (g, 1)) (w : List (Bool × G)) :
    ∀ z, Steps P z w → Steps P' (z, false) (upWord w) := by
  induction w with
  | nil => exact fun _ _ => trivial
  | cons a w ih => exact fun z hz => ⟨h _ _ _ hz.1, ih _ hz.2⟩

/-- A piece on the first sheet. -/
def upPiece (p : Piece G Z) : Piece (G × Equiv.Perm Bool) (Z × Bool) :=
  ⟨fun z => z.2 = false ∧ p.dom z.1, upWord p.word⟩

/-- The edges in the two relations on the double: the old ones, and the first steps of the divided
edges. -/
def upE (E : Bool → Z → G → Prop) (i : Bool) (j : Bool) (z : Z × Bool) (g : G × Equiv.Perm Bool) :
    Prop :=
  (z.2 = false ∧ g.2 = 1 ∧ E j z.1 g.1) ∨ ((j = i ∧ z.2 = false) ∧ g = (1, Equiv.boolNot))

/-- The other steps of the divided edges. The first of these starts on the second sheet. -/
def restPiece (D : Z → Prop) (g₁ : G) (i₂ : Bool) (g₂ : G) (w : List (Bool × G)) :
    Piece (G × Equiv.Perm Bool) (Z × Bool) :=
  ⟨fun z => z.2 = true ∧ D z.1, (i₂, (g₂ * g₁, Equiv.boolNot)) :: upWord w⟩

variable {E : Bool → Z → G → Prop} {L : List (Piece G Z)} {i i₂ : Bool} {g₂ : G}
  {w : List (Bool × G)}

/-- The graph on the double. -/
def upTot (E : Bool → Z → G → Prop) (L : List (Piece G Z)) (D : Z → Prop) (g₁ : G) (i i₂ : Bool)
    (g₂ : G) (w : List (Bool × G)) : Z × Bool → G × Equiv.Perm Bool → Prop :=
  tot (upE E i) (restPiece D g₁ i₂ g₂ w :: L.map upPiece)

theorem boolNot_mul_self : (Equiv.boolNot * Equiv.boolNot : Equiv.Perm Bool) = 1 :=
  Equiv.ext fun b => by cases b <;> rfl

theorem gen_up (z : Z) : Gen (upTot E L D g₁ i i₂ g₂ w) (z, false) (1, Equiv.boolNot) :=
  Gen.edge (Or.inl ⟨i, Or.inr ⟨⟨rfl, rfl⟩, rfl⟩⟩)

theorem gen_up' (z : Z) : Gen (upTot E L D g₁ i i₂ g₂ w) (z, true) (1, Equiv.boolNot) := by
  have h := (isSubrel_gen (upTot E L D g₁ i i₂ g₂ w)).inv (gen_up z)
  have e1 : ((1, Equiv.boolNot) : G × Equiv.Perm Bool) • ((z, false) : Z × Bool) = (z, true) :=
    Prod.ext (one_smul G z) rfl
  have e2 : ((1, Equiv.boolNot) : G × Equiv.Perm Bool)⁻¹ = (1, Equiv.boolNot) :=
    inv_eq_of_mul_eq_one_left (Prod.ext (one_mul 1) boolNot_mul_self)
  rwa [e1, e2] at h

/-- What the old graph generates is generated on the first sheet. -/
theorem gen_lift {z : Z} {g : G}
    (h : Gen (tot E (⟨D, (i, g₁) :: (i₂, g₂) :: w⟩ :: L)) z g) :
    Gen (upTot E L D g₁ i i₂ g₂ w) (z, false) (g, 1) := by
  have hQ := isSubrel_gen (upTot E L D g₁ i i₂ g₂ w)
  have hR : IsSubrel fun (z : Z) (g : G) => Gen (upTot E L D g₁ i i₂ g₂ w) (z, false) (g, 1) := by
    refine ⟨fun z => hQ.one (z, false), fun {z g h} h1 h2 => ?_, fun {z h} h1 => ?_⟩
    · have h3 := hQ.mul h1 (g := (g, 1)) h2
      rwa [Prod.mk_mul_mk, one_mul] at h3
    · have h3 := hQ.inv h1
      rwa [Prod.inv_mk, inv_one] at h3
  refine Gen.le hR ?_ h
  rintro z g (⟨j, hj⟩ | ⟨p, hp, h1, h2⟩)
  · exact Gen.edge (Or.inl ⟨j, Or.inl ⟨rfl, rfl, hj⟩⟩)
  · rcases List.mem_cons.1 hp with rfl | hp
    · -- the divided edge
      have h3 : Gen (upTot E L D g₁ i i₂ g₂ w) (z, true)
          (chainVal (upWord w) * (g₂ * g₁, Equiv.boolNot)) :=
        Gen.edge (Or.inr ⟨_, List.mem_cons_self, ⟨rfl, h1⟩, rfl⟩)
      have e1 : ((1, Equiv.boolNot) : G × Equiv.Perm Bool) • ((z, false) : Z × Bool) = (z, true) :=
        Prod.ext (one_smul G z) rfl
      have h4 := hQ.mul (gen_up z) (g := chainVal (upWord w) * (g₂ * g₁, Equiv.boolNot))
        (by rw [e1]; exact h3)
      have e2 : chainVal (upWord w) * (g₂ * g₁, Equiv.boolNot) * (1, Equiv.boolNot)
          = ((g, 1) : G × Equiv.Perm Bool) := by
        rw [chainVal_upWord, ← h2]
        refine Prod.ext ?_ ?_
        · change chainVal w * (g₂ * g₁) * 1 = chainVal w * g₂ * g₁
          rw [mul_one, mul_assoc]
        · change (1 * Equiv.boolNot * Equiv.boolNot : Equiv.Perm Bool) = 1
          rw [one_mul, boolNot_mul_self]
      rwa [e2] at h4
    · refine Gen.edge (Or.inr ⟨upPiece p, List.mem_cons_of_mem _ (List.mem_map_of_mem hp),
        ⟨rfl, h1⟩, ?_⟩)
      change chainVal (upWord p.word) = (g, 1)
      rw [chainVal_upWord, h2]

variable [MeasurableSpace Z]

omit [Group G] [MulAction G Z] in
theorem meas_snd_eq (b : Bool) : Meas fun z : Z × Bool => z.2 = b :=
  meas_double fun c => meas_const (c = b)

omit [MulAction G Z] in
theorem meas_homeStep (hD : Meas D) : Meas (homeStep D g₁) :=
  Meas.select (meas_double fun b => (meas_const (b = true)).and hD) (meas_const g₁) (meas_const 1)

omit [MulAction G Z] in
theorem meas_down [Countable G] (hD : Meas D) : Meas (down D g₁) :=
  (meas_homeStep hD).map₂ (meas_double (f := Prod.snd) fun b => meas_const b) fun a b =>
    (a, if b = true then Equiv.boolNot else 1)

theorem isGood_double {P : Bool → Z → G → Prop} (hP : ∀ i, IsSubrel (P i))
    (h : IsGood P E (⟨D, (i, g₁) :: (i₂, g₂) :: w⟩ :: L)) :
    IsGood (fun j => dpull D g₁ (P j)) (upE E i) (restPiece D g₁ i₂ g₂ w :: L.map upPiece) := by
  have hD : Meas D := h.measL _ List.mem_cons_self
  have hst := h.steps _ List.mem_cons_self
  have hge := h.gen _ List.mem_cons_self
  have hQ := isSubrel_gen (upTot E L D g₁ i i₂ g₂ w)
  refine ⟨fun j g => ?_, fun p hp => ?_, fun j z g hz => ?_, fun p hp z hz => ?_,
    fun p hp z hz => ?_⟩
  · exact (meas_double fun b => (meas_const (b = false)).and
      ((meas_const (g.2 = 1)).and (h.measE j g.1))).or
        (((meas_const (j = i)).and (meas_snd_eq false)).and (meas_const _))
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact meas_double fun b => (meas_const (b = true)).and hD
    · obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hp
      exact meas_double fun b => (meas_const (b = false)).and
        (h.measL p (List.mem_cons_of_mem _ hp'))
  · obtain ⟨z, b⟩ := z
    obtain ⟨g, k⟩ := g
    rcases hz with ⟨rfl, rfl, h1⟩ | ⟨⟨rfl, rfl⟩, h1⟩
    · exact (dpull_base z g).2 (h.leE j z g h1)
    · rw [h1]
      change P j (homeStep D g₁ (z, false) • z)
        (homeStep D g₁ ((1 : G) • z, true) * 1 * (homeStep D g₁ (z, false))⁻¹)
      rw [homeStep_false, one_smul, inv_one, mul_one, mul_one]
      by_cases h2 : D z
      · rw [homeStep_true h2]
        exact (hst z h2).1
      · rw [homeStep_true' h2]
        exact (hP j).one z
  · obtain ⟨z, b⟩ := z
    rcases List.mem_cons.1 hp with rfl | hp
    · obtain ⟨rfl, h1⟩ := hz
      obtain ⟨-, h2, h3⟩ := hst z h1
      refine ⟨?_, ?_⟩
      · change P i₂ (homeStep D g₁ (z, true) • z)
          (homeStep D g₁ ((g₂ * g₁) • z, false) * (g₂ * g₁) * (homeStep D g₁ (z, true))⁻¹)
        rw [homeStep_true h1, homeStep_false, one_mul, mul_inv_cancel_right]
        exact h2
      · change Steps _ ((g₂ * g₁) • z, false) (upWord w)
        refine steps_upWord (P := P) (fun j z g h => (dpull_base z g).2 h) w _ ?_
        rw [mul_smul]
        exact h3
    · obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hp
      obtain ⟨rfl, h1⟩ := hz
      exact steps_upWord (P := P) (fun j z g h => (dpull_base z g).2 h) _ _
        (h.steps p (List.mem_cons_of_mem _ hp') z h1)
  · obtain ⟨z, b⟩ := z
    rcases List.mem_cons.1 hp with rfl | hp
    · obtain ⟨rfl, h1⟩ := hz
      obtain ⟨h2, h3, h4⟩ := hge z h1
      refine ⟨?_, ?_⟩
      · have h5 := hQ.mul (gen_lift h2) (g := (g₂, 1)) (gen_lift h3)
        have e1 : ((1, Equiv.boolNot) : G × Equiv.Perm Bool) • ((z, true) : Z × Bool) = (z, false) :=
          Prod.ext (one_smul G z) rfl
        have h6 := hQ.mul (gen_up' z) (by rw [e1]; exact h5)
        have e2 : ((g₂, 1) : G × Equiv.Perm Bool) * (g₁, 1) * (1, Equiv.boolNot)
            = (g₂ * g₁, Equiv.boolNot) :=
          Prod.ext (mul_one _) (by
            change (1 * 1 * Equiv.boolNot : Equiv.Perm Bool) = Equiv.boolNot
            rw [one_mul, one_mul])
        rw [e2] at h6
        exact h6
      · change Steps _ ((g₂ * g₁) • z, false) (upWord w)
        refine steps_upWord (P := fun _ => Gen (tot E (⟨D, (i, g₁) :: (i₂, g₂) :: w⟩ :: L)))
          (fun j z g h => gen_lift h) w _ ?_
        rw [mul_smul]
        exact h4
    · obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hp
      obtain ⟨rfl, h1⟩ := hz
      exact steps_upWord (P := fun _ => Gen (tot E (⟨D, (i, g₁) :: (i₂, g₂) :: w⟩ :: L)))
        (fun j z g h => gen_lift h) _ _ (h.gen p (List.mem_cons_of_mem _ hp') z h1)

/-! ### Costs on the double -/

variable {μ : Measure Z}

omit [Group G] [MulAction G Z] in
theorem double_false {p : Z → Prop} (hp : Meas p) :
    doubleMeasure μ {z | z.2 = false ∧ p z.1} = μ {z | p z} := by
  rw [doubleMeasure_setOf fun b => (meas_const (b = false)).and hp]
  simp

omit [Group G] [MulAction G Z] in
theorem double_true {p : Z → Prop} (hp : Meas p) :
    doubleMeasure μ {z | z.2 = true ∧ p z.1} = μ {z | p z} := by
  rw [doubleMeasure_setOf fun b => (meas_const (b = true)).and hp]
  simp

omit [MulAction G Z] in
theorem wordCost_upE_le (hE : ∀ i g, Meas fun z => E i z g) (j : Bool) :
    wordCost (doubleMeasure μ) (upE E i j) ≤ wordCost μ (E j) + if j = i then μ Set.univ else 0 := by
  refine (wordCost_or_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
  · have h1 : wordCost (doubleMeasure μ)
        (fun (z : Z × Bool) (g : G × Equiv.Perm Bool) => z.2 = false ∧ g.2 = 1 ∧ E j z.1 g.1)
          = ∑' (g : G) (k : Equiv.Perm Bool),
            doubleMeasure μ {z : Z × Bool | z.2 = false ∧ k = 1 ∧ E j z.1 g} :=
      ENNReal.tsum_prod
        (f := fun g k => doubleMeasure μ {z : Z × Bool | z.2 = false ∧ k = 1 ∧ E j z.1 g})
    rw [h1]
    refine tsum_congr fun g => ?_
    rw [tsum_eq_single 1]
    · rw [← double_false (hE j g)]
      refine congrArg _ (Set.ext fun z => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, rfl, h.2⟩⟩)
    · intro k hk
      have e : {z : Z × Bool | z.2 = false ∧ k = 1 ∧ E j z.1 g} = ∅ :=
        Set.eq_empty_of_forall_notMem fun z hz => hk hz.2.1
      rw [e, measure_empty]
  · rw [wordCost_piece]
    by_cases h : j = i
    · rw [ite_eq_left h]
      have h1 := double_false (μ := μ) (p := fun _ => True) (meas_const True)
      rw [Set.ofPred_true] at h1
      rw [← h1]
      exact measure_mono fun z hz => ⟨hz.2, trivial⟩
    · have e : {z : Z × Bool | j = i ∧ z.2 = false} = ∅ :=
        Set.eq_empty_of_forall_notMem fun z hz => h hz.1
      rw [e, measure_empty]
      exact zero_le

omit [MulAction G Z] in
theorem totCost_double_le (hE : ∀ i g, Meas fun z => E i z g) (hD : Meas D)
    (hL : ∀ p ∈ L, Meas p.dom) (a : Bool × G) (v : List (Bool × G)) :
    totCost (doubleMeasure μ) (upE E i) (restPiece D g₁ i₂ g₂ w :: L.map upPiece)
      ≤ totCost μ E (⟨D, a :: v⟩ :: L) + μ Set.univ := by
  have h1 : wordCost (doubleMeasure μ) (upE E i true) + wordCost (doubleMeasure μ) (upE E i false)
      ≤ wordCost μ (E true) + wordCost μ (E false) + μ Set.univ := by
    refine (add_le_add (wordCost_upE_le hE true) (wordCost_upE_le hE false)).trans (le_of_eq ?_)
    cases i with
    | true =>
      rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true]
      ring
    | false =>
      rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true.symm]
      ring
  have h2 : ((L.map upPiece).map fun p => doubleMeasure μ {z | p.dom z}).sum
      = (L.map fun p => μ {z | p.dom z}).sum := by
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun p hp => double_false (hL p hp))
  have h3 : doubleMeasure μ {z | (restPiece D g₁ i₂ g₂ w).dom z} = μ {z | D z} := double_true hD
  rw [totCost, totCost, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, h2, h3]
  calc wordCost (doubleMeasure μ) (upE E i true) + wordCost (doubleMeasure μ) (upE E i false)
        + (μ {z | D z} + (L.map fun p => μ {z | p.dom z}).sum)
      ≤ wordCost μ (E true) + wordCost μ (E false) + μ Set.univ
        + (μ {z | D z} + (L.map fun p => μ {z | p.dom z}).sum) := by gcongr
    _ = _ := by ring

variable [Countable G] [IsFiniteMeasure μ]

/-- The relation in the common part does not have more classes on the double. -/
theorem kappa_double_le (hF : IsFreeSpace G μ) {P₀ : Z → G → Prop} (hP₀ : IsSubrel P₀)
    (hP₀m : ∀ g, Meas fun z => P₀ z g)
    (hQm : ∀ g, Meas fun z => Gen (tot E (⟨D, (i, g₁) :: (i₂, g₂) :: w⟩ :: L)) z g)
    (hQm' : ∀ g, Meas fun z => Gen (upTot E L D g₁ i i₂ g₂ w) z g)
    (hP₀m' : ∀ g, Meas fun z => dpull D g₁ P₀ z g)
    (hge : ∀ z, D z → Gen (tot E (⟨D, (i, g₁) :: (i₂, g₂) :: w⟩ :: L)) z g₁) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    kappa (doubleMeasure μ) (fun z g => dpull D g₁ P₀ z g ∧ Gen (upTot E L D g₁ i i₂ g₂ w) z g)
      ≤ kappa μ (fun z g => P₀ z g ∧ Gen (tot E (⟨D, (i, g₁) :: (i₂, g₂) :: w⟩ :: L)) z g) + ε := by
  obtain ⟨r, hr, hr', hr0⟩ := hF.order
  have hQ := isSubrel_gen (tot E (⟨D, (i, g₁) :: (i₂, g₂) :: w⟩ :: L))
  have hQ' := isSubrel_gen (upTot E L D g₁ i i₂ g₂ w)
  have hS' := isSubrel_inter (isSubrel_dpull (D := D) (g₁ := g₁) hP₀) hQ'
  obtain ⟨M, hM, hMc, hMle⟩ := exists_complete hF.inv hr hr' (fun z => (hr0 z).1) hF.free
    (isSubrel_inter hP₀ hQ) (fun g => (hP₀m g).and (hQm g)) hε
  -- every point is connected with a point of the first sheet
  have hdown : ∀ z, dpull D g₁ P₀ z (down D g₁ z) ∧
      Gen (upTot E L D g₁ i i₂ g₂ w) z (down D g₁ z) := by
    refine fun z => ⟨dpull_down hP₀ z, ?_⟩
    obtain ⟨z, b⟩ := z
    cases b with
    | false =>
      have e : down D g₁ (z, false) = 1 := Prod.ext (homeStep_false (D := D) (g₁ := g₁) z) rfl
      rw [e]
      exact hQ'.one _
    | true =>
      have e1 : ((1, Equiv.boolNot) : G × Equiv.Perm Bool) • ((z, true) : Z × Bool) = (z, false) :=
        Prod.ext (one_smul G z) rfl
      have h1 : Gen (tot E (⟨D, (i, g₁) :: (i₂, g₂) :: w⟩ :: L)) z (homeStep D g₁ (z, true)) := by
        by_cases h2 : D z
        · rw [homeStep_true h2]
          exact hge z h2
        · rw [homeStep_true' h2]
          exact hQ.one z
      have h3 := hQ'.mul (gen_up' z) (g := (homeStep D g₁ (z, true), 1)) (by rw [e1]; exact gen_lift h1)
      have e2 : ((homeStep D g₁ (z, true), 1) : G × Equiv.Perm Bool) * (1, Equiv.boolNot)
          = down D g₁ (z, true) := Prod.ext (mul_one _) (one_mul Equiv.boolNot)
      rwa [e2] at h3
  refine (kappa_le_of_complete hF.double.inv hS' (fun g => (hP₀m' g).and (hQm' g))
    (M := fun z => z.2 = false ∧ M z.1)
    (meas_double fun b => (meas_const (b = false)).and hM) fun z => ?_).trans ?_
  · obtain ⟨h, ⟨h1, h2⟩, h3⟩ := hMc (homeStep D g₁ z • z.1)
    refine ⟨(h, 1) * down D g₁ z, hS'.mul (hdown z) ?_, ?_⟩
    · rw [down_smul]
      exact ⟨(dpull_base _ _).2 h1, gen_lift h2⟩
    · rw [mul_smul, down_smul]
      exact ⟨rfl, h3⟩
  · rw [double_false hM]
    exact hMle

/-- **Back to the first sheet.** -/
theorem deployed_of_double (hF : IsFreeSpace G μ) {P : Bool → Z → G → Prop} {P₀ : Z → G → Prop}
    (hP : ∀ i, IsSubrel (P i)) (hP₀ : IsSubrel P₀) (hP₀m : ∀ g, Meas fun z => P₀ z g)
    (h : IsGood P E (⟨D, (i, g₁) :: (i₂, g₂) :: w⟩ :: L))
    (hd : Deployed (doubleMeasure μ) (fun j => dpull D g₁ (P j)) (dpull D g₁ P₀) (upE E i)
      (restPiece D g₁ i₂ g₂ w :: L.map upPiece)) :
    Deployed μ P P₀ E (⟨D, (i, g₁) :: (i₂, g₂) :: w⟩ :: L) := by
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hact := hF.inv.measurable
  have hact' := hF.double.inv.measurable
  have hD : Meas D := h.measL _ List.mem_cons_self
  have hgood := isGood_double hP h
  obtain ⟨F', hF', hF'P, hF'g, hF'c⟩ := hd (ε / 2) hε2
  have hm := meas_down (g₁ := g₁) hD
  let F : Bool → Z → G → Prop := fun j z g => push (F' j) (down D g₁) (z, false) (g, 1)
  have hpm : ∀ j g, Meas fun z => push (F' j) (down D g₁) z g := fun j =>
    meas_push hact' (hF' j) hm
  refine ⟨F, fun j g => (hpm j (g, 1)).comp (measurable_sheet false), fun j z g hz => ?_,
    fun z g hz => ?_, ?_⟩
  · exact (dpull_base z g).1 (push_le (isSubrel_dpull (hP j)) (dpull_down (hP j)) (hF'P j) hz)
  · -- generation
    have hR := isSubrel_gen (join P₀ (both F))
    refine (dpull_base (D := D) (g₁ := g₁) z g).1
      (Gen.le (isSubrel_dpull hR) ?_ (hF'g _ _ (gen_lift hz)))
    rintro z k (h1 | ⟨j, h1⟩)
    · exact Gen.edge (Or.inl h1)
    · refine Gen.edge (Or.inr ⟨j, ?_⟩)
      change push (F' j) (down D g₁) (homeStep D g₁ z • z.1, false)
        (homeStep D g₁ (k • z) * k.1 * (homeStep D g₁ z)⁻¹, 1)
      have h2 := push_edge (down D g₁) h1
      rw [down_smul] at h2
      have e : down D g₁ (k • z) * k * (down D g₁ z)⁻¹
          = (homeStep D g₁ (k • z) * k.1 * (homeStep D g₁ z)⁻¹, 1) := by
        refine Prod.ext rfl (perm_eq (b := false) ?_)
        change (down D g₁ (k • z)).2 (k.2 ((down D g₁ z).2⁻¹ false)) = false
        have h3 : (down D g₁ z).2⁻¹ false = z.2 := by
          rw [← down_snd (D := D) (g₁ := g₁) z]
          exact (down D g₁ z).2.symm_apply_apply z.2
        rw [h3]
        exact down_snd (k • z)
      rwa [e] at h2
  · -- the cost
    have h1 : ∀ j, wordCost μ (F j) ≤ wordCost (doubleMeasure μ) (F' j) := by
      intro j
      refine le_trans ?_ (wordCost_push_le hF.double.inv (hF' j) hm)
      have h2 : Function.Injective fun g : G => ((g, 1) : G × Equiv.Perm Bool) := fun a b hab =>
        congrArg Prod.fst hab
      refine le_trans (tsum_le_tsum fun g => ?_) (ENNReal.tsum_comp_le_tsum_of_injective h2
        fun g => doubleMeasure μ {z | push (F' j) (down D g₁) z g})
      change μ {z | F j z g} ≤ doubleMeasure μ {z | push (F' j) (down D g₁) z (g, 1)}
      rw [doubleMeasure_setOf fun b => (hpm j (g, 1)).comp (measurable_sheet b)]
      exact le_self_add
    have h2 := kappa_double_le hF hP₀ hP₀m
      (meas_gen hact (meas_tot h.measE h.measL)) (meas_gen hact' (meas_tot hgood.measE hgood.measL))
      (meas_pull hact hact' measurable_fst (meas_homeStep hD) hP₀m)
      (fun z hz => (h.gen _ List.mem_cons_self z hz).1) hε2
    have h3 := totCost_double_le (μ := μ) (g₁ := g₁) (i := i) (i₂ := i₂) (g₂ := g₂) (w := w) h.measE hD
      (fun p hp => h.measL p (List.mem_cons_of_mem _ hp)) (i, g₁) ((i₂, g₂) :: w)
    rw [doubleMeasure_univ] at hF'c
    refine (ENNReal.add_le_add_iff_right (measure_ne_top μ Set.univ)).1 ?_
    calc wordCost μ (F true) + wordCost μ (F false) + μ Set.univ + μ Set.univ
        ≤ wordCost (doubleMeasure μ) (F' true) + wordCost (doubleMeasure μ) (F' false)
          + (μ Set.univ + μ Set.univ) := by
          rw [add_assoc]
          exact add_le_add (add_le_add (h1 true) (h1 false)) le_rfl
      _ ≤ _ := hF'c
      _ ≤ totCost μ E (⟨D, (i, g₁) :: (i₂, g₂) :: w⟩ :: L) + μ Set.univ
          + (kappa μ (fun z g => P₀ z g ∧
            Gen (tot E (⟨D, (i, g₁) :: (i₂, g₂) :: w⟩ :: L)) z g) + ε / 2) + ε / 2 :=
          add_le_add (add_le_add h3 h2) le_rfl
      _ = totCost μ E (⟨D, (i, g₁) :: (i₂, g₂) :: w⟩ :: L)
          + kappa μ (fun z g => P₀ z g ∧
            Gen (tot E (⟨D, (i, g₁) :: (i₂, g₂) :: w⟩ :: L)) z g) + (ε / 2 + ε / 2)
              + μ Set.univ := by ring
      _ = _ := by rw [ENNReal.add_halves]

end Double

/-! ### The theorem -/

theorem Deployed.of_le {G Z : Type*} [Group G] [MulAction G Z] [MeasurableSpace Z]
    {μ : Measure Z} {P : Bool → Z → G → Prop} {P₀ : Z → G → Prop} {E E' : Bool → Z → G → Prop}
    {L L' : List (Piece G Z)} (h : Deployed μ P P₀ E' L')
    (h1 : ∀ z g, Gen (tot E L) z g → Gen (tot E' L') z g)
    (h2 : totCost μ E' L' ≤ totCost μ E L) : Deployed μ P P₀ E L := by
  intro ε hε
  obtain ⟨F, hF, hFP, hFg, hFc⟩ := h ε hε
  refine ⟨F, hF, hFP, fun z g hz => hFg z g (h1 z g hz), hFc.trans ?_⟩
  exact add_le_add (add_le_add h2 (kappa_anti fun z g hz => ⟨hz.1, h1 z g hz.2⟩)) le_rfl

/-- **Deployment.** -/
theorem deploy (n : ℕ) : ∀ {G : Type u} [Group G] [Countable G] {Z : Type v} [MulAction G Z]
    [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ] (_ : IsFreeSpace G μ)
    {P : Bool → Z → G → Prop} {P₀ : Z → G → Prop} (_ : IsAmalgam P P₀)
    (_ : ∀ g, Meas fun z => P₀ z g) {E : Bool → Z → G → Prop} {L : List (Piece G Z)}
    (_ : IsGood P E L), weight L ≤ n → Deployed μ P P₀ E L := by
  classical
  -- without pieces this is known
  have base : ∀ {G : Type u} [Group G] [Countable G] {Z : Type v} [MulAction G Z]
      [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ] (_ : IsFreeSpace G μ)
      {P : Bool → Z → G → Prop} {P₀ : Z → G → Prop} (_ : IsAmalgam P P₀)
      (_ : ∀ g, Meas fun z => P₀ z g) {E : Bool → Z → G → Prop}
      (_ : IsGood P E []), Deployed μ P P₀ E [] := by
    intro G _ _ Z _ _ μ _ hF P P₀ hP hP₀m E h ε hε
    obtain ⟨r, hr, hr', hr0⟩ := hF.order
    obtain ⟨F, hF', hFP, hFg, hFc⟩ := exists_factor_graphs hF.inv hr hr' (fun z => (hr0 z).1) hF.free
      hP hP₀m h.measE h.leE hε
    have h1 : ∀ z g, Gen (tot E []) z g → Gen (both E) z g := fun z g hz => hz.mono (by
      rintro z g (h2 | ⟨p, hp, _⟩)
      · exact h2
      · exact absurd hp List.not_mem_nil)
    refine ⟨F, hF', hFP, fun z g hz => hFg z g (h1 z g hz), hFc.trans ?_⟩
    have h2 : totCost μ E [] = wordCost μ (E true) + wordCost μ (E false) := by
      rw [totCost, List.map_nil, List.sum_nil, add_zero]
    rw [h2]
    exact add_le_add (add_le_add le_rfl (kappa_anti fun z g hz => ⟨hz.1, h1 z g hz.2⟩)) le_rfl
  induction n with
  | zero =>
    intro G _ _ Z _ _ μ _ hF P P₀ hP hP₀m E L h hn
    cases L with
    | nil => exact base μ hF hP hP₀m h
    | cons p L =>
      rw [weight, List.map_cons, List.sum_cons] at hn
      omega
  | succ n ih =>
    intro G _ _ Z _ _ μ _ hF P P₀ hP hP₀m E L h hn
    cases L with
    | nil => exact base μ hF hP hP₀m h
    | cons p L =>
      obtain ⟨D, w⟩ := p
      have hn' : w.length + 1 + weight L ≤ n + 1 := by
        rw [weight, List.map_cons, List.sum_cons] at hn
        exact hn
      match w, h, hn' with
      | [], h, hn' =>
        -- a piece without steps is not needed
        have h1 : ∀ z g, Gen (tot E (⟨D, []⟩ :: L)) z g → Gen (tot E L) z g := fun z g hz =>
          Gen.le (isSubrel_gen _) (by
            rintro z g (h2 | ⟨p, hp, h2, h3⟩)
            · exact Gen.edge (Or.inl h2)
            · rcases List.mem_cons.1 hp with rfl | hp
              · rw [← h3]
                exact (isSubrel_gen _).one z
              · exact Gen.edge (Or.inr ⟨p, hp, h2, h3⟩)) hz
        refine (ih μ hF hP hP₀m (E := E) (L := L) ⟨h.measE,
          fun p hp => h.measL p (List.mem_cons_of_mem _ hp), h.leE,
          fun p hp => h.steps p (List.mem_cons_of_mem _ hp),
          fun p hp z hz => (h.gen p (List.mem_cons_of_mem _ hp) z hz).mono
            (fun _ z g => h1 z g) _ _⟩ (by omega)).of_le h1 ?_
        rw [totCost, totCost, List.map_cons, List.sum_cons]
        exact add_le_add le_rfl le_add_self
      | [(i, g₁)], h, hn' =>
        -- a piece with one step belongs to one of the two relations
        have hD : Meas D := h.measL _ List.mem_cons_self
        let E' : Bool → Z → G → Prop := fun j z g => E j z g ∨ ((j = i ∧ D z) ∧ g = g₁)
        have h1 : ∀ z g, Gen (tot E (⟨D, [(i, g₁)]⟩ :: L)) z g → Gen (tot E' L) z g := by
          refine fun z g hz => hz.mono ?_
          rintro z g (⟨j, h2⟩ | ⟨p, hp, h2, h3⟩)
          · exact Or.inl ⟨j, Or.inl h2⟩
          · rcases List.mem_cons.1 hp with rfl | hp
            · have h4 : g = g₁ := by
                rw [← h3]
                exact one_mul g₁
              exact Or.inl ⟨i, Or.inr ⟨⟨rfl, h2⟩, h4⟩⟩
            · exact Or.inr ⟨p, hp, h2, h3⟩
        refine (ih μ hF hP hP₀m (E := E') (L := L) ⟨fun j g => ?_,
          fun p hp => h.measL p (List.mem_cons_of_mem _ hp), ?_,
          fun p hp => h.steps p (List.mem_cons_of_mem _ hp),
          fun p hp z hz => (h.gen p (List.mem_cons_of_mem _ hp) z hz).mono
            (fun _ z g => h1 z g) _ _⟩ ?_).of_le h1 ?_
        · exact (h.measE j g).or (((meas_const (j = i)).and hD).and (meas_const _))
        · rintro j z g (h2 | ⟨⟨rfl, h2⟩, rfl⟩)
          · exact h.leE j z g h2
          · exact (h.steps _ List.mem_cons_self z h2).1
        · rw [List.length_cons] at hn'
          omega
        · have h2 : ∀ j, wordCost μ (E' j) ≤ wordCost μ (E j) + if j = i then μ {z | D z} else 0 := by
            intro j
            refine (wordCost_or_le _ _).trans (add_le_add le_rfl ?_)
            rw [wordCost_piece]
            by_cases h3 : j = i
            · rw [ite_eq_left h3]
              exact measure_mono fun z hz => hz.2
            · have e : {z : Z | j = i ∧ D z} = ∅ :=
                Set.eq_empty_of_forall_notMem fun z hz => h3 hz.1
              rw [e, measure_empty]
              exact zero_le
          have h3 : wordCost μ (E' true) + wordCost μ (E' false)
              ≤ wordCost μ (E true) + wordCost μ (E false) + μ {z | D z} := by
            refine (add_le_add (h2 true) (h2 false)).trans (le_of_eq ?_)
            cases i with
            | true =>
              rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true]
              ring
            | false =>
              rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true.symm]
              ring
          rw [totCost, totCost, List.map_cons, List.sum_cons, ← add_assoc]
          exact add_le_add h3 le_rfl
      | (i, g₁) :: (i₂, g₂) :: w, h, hn' =>
        -- a piece with more steps is divided
        have hgood := isGood_double hP.subrel h
        have hP₀m' : ∀ g, Meas fun z => dpull D g₁ P₀ z g :=
          meas_pull hF.inv.measurable hF.double.inv.measurable measurable_fst
            (meas_homeStep (h.measL _ List.mem_cons_self)) hP₀m
        refine deployed_of_double hF hP.subrel hP.subrel₀ hP₀m h
          (ih (doubleMeasure μ) hF.double (hP.pull fun _ _ => rfl) hP₀m' hgood ?_)
        have h1 : weight (L.map (upPiece (G := G) (Z := Z))) = weight L := by
          rw [weight, weight, List.map_map]
          refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
          change (upWord p.word).length + 1 = p.word.length + 1
          rw [upWord, List.length_map]
        have h2 : weight (restPiece D g₁ i₂ g₂ w :: L.map upPiece) = w.length + 1 + 1 + weight L := by
          rw [← h1]
          change ((upWord w).length + 1 + 1) + _ = _
          rw [upWord, List.length_map]
          rfl
        rw [h2]
        rw [List.length_cons, List.length_cons] at hn'
        omega

end TreeableNotStronglyTreeable
