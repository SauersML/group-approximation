/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.WallAspherical

/-!
# Deformation retracts, and what a wall does to a full transport

* `Retract Y Z`: `Z` is a strong deformation retract of `Y`.  Then both maps are injective on loops,
  `Y` is aspherical if `Z` is (`Retract.isAsph`), and a full and faithful transport on `Z` gives one
  on `Y` (`Retract.full_comap`, `Retract.faithful_comap`).
* `isAsph_of_subsingleton`: a point is aspherical.
* `Wall.full`: if the transport off the wall is full, and its values together with the element of one
  crossing generate the group, then the transport on the whole space is full.
* `Wall.injectiveOnLoops_incl`: if the transport off the wall is faithful, and its group is contained
  in the group of the whole space, then the loops of the complement inject.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Topology CategoryTheory
open scoped unitInterval

noncomputable section

/-- `Z` is a strong deformation retract of `Y`. -/
structure Retract (Y Z : Type*) [TopologicalSpace Y] [TopologicalSpace Z] where
  i : C(Z, Y)
  r : C(Y, Z)
  H : C(I × Y, Y)
  r_i : ∀ z, r (i z) = z
  H_zero : ∀ y, H (0, y) = y
  H_one : ∀ y, H (1, y) = i (r y)
  H_i : ∀ t z, H (t, i z) = i z

theorem injectiveOnLoops_id (X : Type*) [TopologicalSpace X] :
    InjectiveOnLoops (ContinuousMap.id X) :=
  fun _ _ h ↦ h

namespace Retract

section Loops

variable {Y Z G : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [Group G] (R : Retract Y Z)

theorem injective_i : InjectiveOnLoops R.i := by
  have h : R.r.comp R.i = ContinuousMap.id Z := ContinuousMap.ext R.r_i
  have h1 : InjectiveOnLoops (R.r.comp R.i) := by
    rw [h]
    exact injectiveOnLoops_id Z
  exact h1.of_comp

/-- The deformation, as a homotopy. -/
def homotopy : (ContinuousMap.id Y).Homotopy (R.i.comp R.r) where
  toContinuousMap := R.H
  map_zero_left := R.H_zero
  map_one_left := R.H_one

theorem injective_r : InjectiveOnLoops R.r :=
  ((injectiveOnLoops_id Y).of_homotopy R.homotopy.symm).of_comp

theorem faithful_comap {T : Transport Z G} (h : T.Faithful) : (T.comap R.r).Faithful :=
  fun y p hp ↦ R.injective_r y p (h _ _ hp)

theorem full_comap {T : Transport Z G} (h : T.Full) : (T.comap R.r).Full := by
  intro y y' g
  let a : Path y (R.i (R.r y)) := R.homotopy.evalAt y
  let b : Path y' (R.i (R.r y')) := R.homotopy.evalAt y'
  obtain ⟨q, hq⟩ := h (R.r y) (R.r y') (((T.comap R.r).hol a)⁻¹ * g * (T.comap R.r).hol b)
  have e : (T.comap R.r).hol (q.map R.i.continuous) = T.hol q := by
    rw [Transport.hol_eq_ev, Transport.ev_comap, T.hol_eq_ev q]
    exact congrArg T.ev (ContinuousMap.ext fun t ↦ R.r_i (q t))
  refine ⟨(a.trans (q.map R.i.continuous)).trans b.symm, ?_⟩
  rw [Transport.hol_trans, Transport.hol_trans, Transport.hol_symm, e, hq]
  group

end Loops

/-- **A space is aspherical if a deformation retract is.** -/
theorem isAsph {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (R : Retract Y Z)
    (h : IsAsph Z) : IsAsph Y := by
  intro E _ p hp hE i
  have hj : IsEmbedding R.i :=
    Function.LeftInverse.isEmbedding R.r_i R.r.continuous R.i.continuous
  obtain ⟨c, hc, hcp⟩ := exists_covering_over hp hj
  refine isZero_homology_of_deformation hp R.H (S := Set.range R.i) R.H_zero
    (fun y ↦ ⟨R.r y, (R.H_one y).symm⟩) ?_ ?_
  · rintro t _ ⟨z, rfl⟩
    exact R.H_i t z
  · exact h _ c hc (loopsContract_of_square hE (q := ⟨p, hp.continuous⟩) hc
      (k := ⟨Subtype.val, continuous_subtypeVal⟩) R.injective_i hcp) i

end Retract

/-- A point is aspherical, and so is the empty space. -/
theorem isAsph_of_subsingleton (X : Type) [TopologicalSpace X] [Subsingleton X] : IsAsph X := by
  intro E _ p hp _ i
  haveI : TotallyDisconnectedSpace (TopCat.of E) :=
    ⟨fun _ _ ht _ ha _ hb ↦ hp.constOn_of_comp (g := (id : E → E)) ht continuousOn_id
      (fun _ _ _ _ ↦ Subsingleton.elim _ _) ha hb⟩
  exact AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat.{0} ℤ) (i + 1) (ModuleCat.of ℤ ℤ) (TopCat.of E) (by omega)

namespace Wall

variable {X W G G₀ : Type*} [TopologicalSpace X] [TopologicalSpace W] [Group G] [Group G₀]
  (w : Wall X W)

theorem hol_incl {T : Transport X G} {T₀ : Transport w.rest G₀} {ι : G₀ →* G}
    (h : T.comap w.incl = T₀.push ι) {x y : w.rest} (p : Path x y) :
    T.hol (p.map w.incl.continuous) = ι (T₀.hol p) :=
  congrArg (fun S : Transport w.rest G ↦ S.hol p) h

/-- If the group of the complement is contained in the group of the space, loops inject. -/
theorem injectiveOnLoops_incl {T : Transport X G} {T₀ : Transport w.rest G₀} {ι : G₀ →* G}
    (h : T.comap w.incl = T₀.push ι) (hι : Function.Injective ι) (h₀ : T₀.Faithful) :
    InjectiveOnLoops w.incl := by
  intro x p hp
  refine h₀ x p (hι ?_)
  rw [← w.hol_incl h, T.hol_congr hp, T.hol_refl, map_one]

/-- **A transport over a wall is full** if it is full off the wall and the group is generated by the
values off the wall and the element of one crossing. -/
theorem full {T : Transport X G} {T₀ : Transport w.rest G₀} {ι : G₀ →* G}
    (h : T.comap w.incl = T₀.push ι) (h₀ : T₀.Full) (v : W)
    (hgen : ∀ S : Subgroup G, (∀ a, ι a ∈ S) → T.hol (w.cross v) ∈ S → ∀ g, g ∈ S) :
    T.Full := by
  let S : Subgroup G :=
    { carrier := {g | ∃ p : Path (w.incl (w.after v)) (w.incl (w.after v)), T.hol p = g}
      mul_mem' := by
        rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
        exact ⟨p.trans q, T.hol_trans p q⟩
      one_mem' := ⟨Path.refl _, T.hol_refl _⟩
      inv_mem' := by
        rintro _ ⟨p, rfl⟩
        exact ⟨p.symm, T.hol_symm p⟩ }
  have hS : ∀ g, ∃ p : Path (w.incl (w.after v)) (w.incl (w.after v)), T.hol p = g := by
    refine hgen S (fun a ↦ ?_) ?_
    · change ∃ p : Path (w.incl (w.after v)) (w.incl (w.after v)), T.hol p = ι a
      obtain ⟨p, hp⟩ := h₀ (w.after v) (w.after v) a
      exact ⟨p.map w.incl.continuous, by rw [w.hol_incl h, hp]⟩
    · change ∃ p : Path (w.incl (w.after v)) (w.incl (w.after v)), T.hol p = T.hol (w.cross v)
      obtain ⟨p, hp⟩ := h₀ (w.after v) (w.before v) 1
      refine ⟨(p.map w.incl.continuous).trans (w.cross v), ?_⟩
      rw [T.hol_trans, w.hol_incl h, hp, map_one, one_mul]
  have toBase : ∀ x, Nonempty (Path x (w.incl (w.after v))) := by
    intro x
    have hr : ∀ y : w.rest, Nonempty (Path (w.incl y) (w.incl (w.after v))) := fun y ↦
      ⟨(h₀ y (w.after v) 1).choose.map w.incl.continuous⟩
    rcases w.rest_or x with hx | ⟨q, -, rfl⟩
    · exact hr ⟨x, hx⟩
    · exact ⟨(w.ray q).trans (hr (w.after q.1)).some⟩
  intro x y g
  obtain ⟨a⟩ := toBase x
  obtain ⟨b⟩ := toBase y
  obtain ⟨p, hp⟩ := hS ((T.hol a)⁻¹ * g * T.hol b)
  refine ⟨(a.trans p).trans b.symm, ?_⟩
  rw [T.hol_trans, T.hol_trans, T.hol_symm, hp]
  group

end Wall

end

end AsphericalHopfQuestion.Aspherical
