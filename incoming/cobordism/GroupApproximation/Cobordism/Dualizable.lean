import GroupApproximation.Cobordism.Index

/-!
# Fully dualizable objects

An object is fully dualizable if it has a dual, the evaluation and the coevaluation have adjoints on both
sides, the units and counits of these adjunctions have adjoints on both sides, and so on up to
dimension `n - 1` (Lurie, arXiv:0905.0465, Section 2.3).

Lurie defines this through the largest part of the category that has duals (Claim 2.3.19 and Definition 2.3.21).
Here it is a family of morphisms closed under adjoints (`ClosedUnderAdjoints`). Both give the same objects,
since closing such a family under tensor products and composition gives a part with duals. This is an argument on
paper, not a theorem in these files.

A symmetric monoidal category is treated as a category with one object, so that a dual is an adjoint.
All adjunctions are then the same thing in a bisimplicial set `W`: the first direction composes the
morphisms in question, the second one the morphisms between them. The adjunction equations are
written with explicit simplices. Since the presheaves in question are injectively fibrant, such strict
simplices exist as soon as the equations hold in the homotopy 2-category.
-/

set_option autoImplicit false

open CategoryTheory Opposite

universe u

namespace GroupApproximation.Cobordism

-- `open Simplicial` would also bring in `|X|` for the geometric realization, and then `{x : T | p x}` is not
-- understood any more.
local notation "⦋" n "⦌" => SimplexCategory.mk n

/-! ## Adjunctions in a bisimplicial set -/

section Adjunction

variable (W : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u)

/-- The action of `Δ` in the first direction (composition of arrows). -/
abbrev hz {a a' b : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (x : W.obj (op ⦋a⦌, op ⦋b⦌)) : W.obj (op ⦋a'⦌, op ⦋b⦌) :=
  W.map (Prod.mkHom θ.op (𝟙 (op ⦋b⦌))) x

/-- The action of `Δ` in the second direction (composition of 2-arrows). -/
abbrev vt {a b b' : ℕ} (θ : ⦋b'⦌ ⟶ ⦋b⦌) (x : W.obj (op ⦋a⦌, op ⦋b⦌)) : W.obj (op ⦋a⦌, op ⦋b'⦌) :=
  W.map (Prod.mkHom (𝟙 (op ⦋a⦌)) θ.op) x

/-- `f` is left adjoint to `g`. Arrows are elements of `W(1,0)`, 2-arrows elements of `W(1,1)`; `δ 1` is the
source and `δ 0` the target. Composites are written in the order of the arrows, so the unit goes
from the identity of the source of `f` to `f` followed by `g`. -/
structure AdjData (f g : W.obj (op ⦋1⦌, op ⦋0⦌)) where
  /-- a composite of `f` and `g` -/
  s : W.obj (op ⦋2⦌, op ⦋0⦌)
  s_fst : hz W (SimplexCategory.δ 2) s = f
  s_snd : hz W (SimplexCategory.δ 0) s = g
  /-- a composite of `g` and `f` -/
  t : W.obj (op ⦋2⦌, op ⦋0⦌)
  t_fst : hz W (SimplexCategory.δ 2) t = g
  t_snd : hz W (SimplexCategory.δ 0) t = f
  /-- the unit `1 ⇒ f g` -/
  unit : W.obj (op ⦋1⦌, op ⦋1⦌)
  unit_source : vt W (SimplexCategory.δ 1) unit =
    hz W (SimplexCategory.σ 0) (hz W (SimplexCategory.δ 1) f)
  unit_target : vt W (SimplexCategory.δ 0) unit = hz W (SimplexCategory.δ 1) s
  /-- the counit `g f ⇒ 1` -/
  counit : W.obj (op ⦋1⦌, op ⦋1⦌)
  counit_source : vt W (SimplexCategory.δ 1) counit = hz W (SimplexCategory.δ 1) t
  counit_target : vt W (SimplexCategory.δ 0) counit =
    hz W (SimplexCategory.σ 0) (hz W (SimplexCategory.δ 0) f)
  /-- the threefold composite `f g f` with its two bracketings -/
  fgf : W.obj (op ⦋3⦌, op ⦋0⦌)
  fgf_left : hz W (SimplexCategory.δ 3) fgf = s
  fgf_right : hz W (SimplexCategory.δ 0) fgf = t
  /-- the unit followed by `f`: `f = 1 f ⇒ (f g) f` -/
  unitF : W.obj (op ⦋2⦌, op ⦋1⦌)
  unitF_fst : hz W (SimplexCategory.δ 2) unitF = unit
  unitF_snd : hz W (SimplexCategory.δ 0) unitF = vt W (SimplexCategory.σ 0) f
  unitF_source : vt W (SimplexCategory.δ 1) unitF = hz W (SimplexCategory.σ 0) f
  unitF_target : vt W (SimplexCategory.δ 0) unitF = hz W (SimplexCategory.δ 1) fgf
  /-- `f` followed by the counit: `f (g f) ⇒ f 1 = f` -/
  fCounit : W.obj (op ⦋2⦌, op ⦋1⦌)
  fCounit_fst : hz W (SimplexCategory.δ 2) fCounit = vt W (SimplexCategory.σ 0) f
  fCounit_snd : hz W (SimplexCategory.δ 0) fCounit = counit
  fCounit_source : vt W (SimplexCategory.δ 1) fCounit = hz W (SimplexCategory.δ 2) fgf
  fCounit_target : vt W (SimplexCategory.δ 0) fCounit = hz W (SimplexCategory.σ 1) f
  /-- the first triangle identity: `f ⇒ f g f ⇒ f` is the identity of `f` -/
  triF : W.obj (op ⦋1⦌, op ⦋2⦌)
  triF_fst : vt W (SimplexCategory.δ 2) triF = hz W (SimplexCategory.δ 1) unitF
  triF_snd : vt W (SimplexCategory.δ 0) triF = hz W (SimplexCategory.δ 1) fCounit
  triF_comp : vt W (SimplexCategory.δ 1) triF = vt W (SimplexCategory.σ 0) f
  triF_left : hz W (SimplexCategory.δ 1) triF =
    vt W (SimplexCategory.σ 0) (vt W (SimplexCategory.σ 0) (hz W (SimplexCategory.δ 1) f))
  triF_right : hz W (SimplexCategory.δ 0) triF =
    vt W (SimplexCategory.σ 0) (vt W (SimplexCategory.σ 0) (hz W (SimplexCategory.δ 0) f))
  /-- the threefold composite `g f g` with its two bracketings -/
  gfg : W.obj (op ⦋3⦌, op ⦋0⦌)
  gfg_left : hz W (SimplexCategory.δ 3) gfg = t
  gfg_right : hz W (SimplexCategory.δ 0) gfg = s
  /-- `g` followed by the unit: `g = g 1 ⇒ g (f g)` -/
  gUnit : W.obj (op ⦋2⦌, op ⦋1⦌)
  gUnit_fst : hz W (SimplexCategory.δ 2) gUnit = vt W (SimplexCategory.σ 0) g
  gUnit_snd : hz W (SimplexCategory.δ 0) gUnit = unit
  gUnit_source : vt W (SimplexCategory.δ 1) gUnit = hz W (SimplexCategory.σ 1) g
  gUnit_target : vt W (SimplexCategory.δ 0) gUnit = hz W (SimplexCategory.δ 2) gfg
  /-- the counit followed by `g`: `(g f) g ⇒ 1 g = g` -/
  counitG : W.obj (op ⦋2⦌, op ⦋1⦌)
  counitG_fst : hz W (SimplexCategory.δ 2) counitG = counit
  counitG_snd : hz W (SimplexCategory.δ 0) counitG = vt W (SimplexCategory.σ 0) g
  counitG_source : vt W (SimplexCategory.δ 1) counitG = hz W (SimplexCategory.δ 1) gfg
  counitG_target : vt W (SimplexCategory.δ 0) counitG = hz W (SimplexCategory.σ 0) g
  /-- the second triangle identity: `g ⇒ g f g ⇒ g` is the identity of `g` -/
  triG : W.obj (op ⦋1⦌, op ⦋2⦌)
  triG_fst : vt W (SimplexCategory.δ 2) triG = hz W (SimplexCategory.δ 1) gUnit
  triG_snd : vt W (SimplexCategory.δ 0) triG = hz W (SimplexCategory.δ 1) counitG
  triG_comp : vt W (SimplexCategory.δ 1) triG = vt W (SimplexCategory.σ 0) g
  triG_left : hz W (SimplexCategory.δ 1) triG =
    vt W (SimplexCategory.σ 0) (vt W (SimplexCategory.σ 0) (hz W (SimplexCategory.δ 1) g))
  triG_right : hz W (SimplexCategory.δ 0) triG =
    vt W (SimplexCategory.σ 0) (vt W (SimplexCategory.σ 0) (hz W (SimplexCategory.δ 0) g))

end Adjunction

/-! ## The planes in which the adjunctions live -/

/-- The index of `k`-morphisms: one object of `Γ`, a `1` in the first `k` directions, then zeros. -/
def cell (n k : ℕ) : Idx n :=
  (⟨1⟩, fun j => if j.val < k then op ⦋1⦌ else op ⦋0⦌)

/-- The plane in which `k`-morphisms are composed and compared. For `k = 0` the objects are composed by
the tensor product, along the simplicial circle, and compared in the direction `0`. For `k + 1` the
morphisms are composed in the direction `k` and compared in the direction `k + 1`. -/
def plane (n : ℕ) : ℕ → (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Idx n)
  | 0 =>
    Functor.prod' (CategoryTheory.Prod.fst _ _ ⋙ circle)
      (Functor.pi' (C := fun _ : Fin n => SimplexCategoryᵒᵖ) fun j =>
        if j.val = 0 then CategoryTheory.Prod.snd _ _ else (Functor.const _).obj (op ⦋0⦌))
  | k + 1 =>
    Functor.prod' ((Functor.const _).obj ⟨1⟩)
      (Functor.pi' (C := fun _ : Fin n => SimplexCategoryᵒᵖ) fun j =>
        if j.val < k then (Functor.const _).obj (op ⦋1⦌)
        else if j.val = k then CategoryTheory.Prod.fst _ _
        else if j.val = k + 1 then CategoryTheory.Prod.snd _ _
        else (Functor.const _).obj (op ⦋0⦌))

/-- The arrows of the plane `k` are the `k`-morphisms. -/
lemma plane_arrow (n k : ℕ) : (plane n k).obj (op ⦋1⦌, op ⦋0⦌) = cell n k := by
  cases k with
  | zero =>
    refine Prod.ext rfl (funext fun j => ?_)
    change (if j.val = 0 then CategoryTheory.Prod.snd _ _ else
      (Functor.const _).obj (op ⦋0⦌) : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ).obj
        (op ⦋1⦌, op ⦋0⦌) = if j.val < 0 then op ⦋1⦌ else op ⦋0⦌
    rw [if_neg (Nat.not_lt_zero _)]
    split_ifs <;> rfl
  | succ k =>
    refine Prod.ext rfl (funext fun j => ?_)
    change (if j.val < k then (Functor.const _).obj (op ⦋1⦌)
      else if j.val = k then CategoryTheory.Prod.fst _ _
      else if j.val = k + 1 then CategoryTheory.Prod.snd _ _
      else (Functor.const _).obj (op ⦋0⦌) :
        SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ).obj
        (op ⦋1⦌, op ⦋0⦌) = if j.val < k + 1 then op ⦋1⦌ else op ⦋0⦌
    split_ifs <;> first | rfl | (exfalso; omega)

/-- The 2-arrows of the plane `k` are the `(k + 1)`-morphisms. -/
lemma plane_twoArrow (n k : ℕ) : (plane n k).obj (op ⦋1⦌, op ⦋1⦌) = cell n (k + 1) := by
  cases k with
  | zero =>
    refine Prod.ext rfl (funext fun j => ?_)
    change (if j.val = 0 then CategoryTheory.Prod.snd _ _ else
      (Functor.const _).obj (op ⦋0⦌) : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ).obj
        (op ⦋1⦌, op ⦋1⦌) = if j.val < 0 + 1 then op ⦋1⦌ else op ⦋0⦌
    split_ifs <;> first | rfl | (exfalso; omega)
  | succ k =>
    refine Prod.ext rfl (funext fun j => ?_)
    change (if j.val < k then (Functor.const _).obj (op ⦋1⦌)
      else if j.val = k then CategoryTheory.Prod.fst _ _
      else if j.val = k + 1 then CategoryTheory.Prod.snd _ _
      else (Functor.const _).obj (op ⦋0⦌) :
        SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ).obj
        (op ⦋1⦌, op ⦋1⦌) = if j.val < k + 1 + 1 then op ⦋1⦌ else op ⦋0⦌
    split_ifs <;> first | rfl | (exfalso; omega)

/-! ## Fully dualizable objects -/

section FullyDualizable

variable {n : ℕ} (X : Idx n ⥤ SSet.{u})

/-- The `k`-morphisms of `X`: the vertices of the space at the index `cell n k`. -/
abbrev Mor (k : ℕ) : Type u := (X.obj (cell n k)).obj (op ⦋0⦌)

/-- The bisimplicial set of vertices of `X` over the plane `k`. -/
abbrev grid (k : ℕ) : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u :=
  plane n k ⋙ X ⋙ SSet.evaluation.obj (op ⦋0⦌)

/-- A `k`-morphism as an arrow of the plane `k`. -/
def toArrow {k : ℕ} (f : Mor X k) : (grid X k).obj (op ⦋1⦌, op ⦋0⦌) :=
  (X.map (eqToHom (plane_arrow n k).symm)).app (op ⦋0⦌) f

/-- A 2-arrow of the plane `k` as a `(k + 1)`-morphism. -/
def ofTwoArrow {k : ℕ} (a : (grid X k).obj (op ⦋1⦌, op ⦋1⦌)) : Mor X (k + 1) :=
  (X.map (eqToHom (plane_twoArrow n k))).app (op ⦋0⦌) a

/-- A family `S` of morphisms in all dimensions is closed under adjoints if each `k`-morphism in it, `k < n`,
has a right adjoint and a left adjoint in `S`, and the units and counits are in `S` as long as
their dimension `k + 1` is still below `n`. For `k = 0` the adjoints are duals. -/
def ClosedUnderAdjoints (S : ∀ k, Set (Mor X k)) : Prop :=
  ∀ k, k < n → ∀ f ∈ S k,
    (∃ g ∈ S k, ∃ A : AdjData (grid X k) (toArrow X f) (toArrow X g),
      k + 1 < n → ofTwoArrow X A.unit ∈ S (k + 1) ∧ ofTwoArrow X A.counit ∈ S (k + 1)) ∧
    (∃ g ∈ S k, ∃ A : AdjData (grid X k) (toArrow X g) (toArrow X f),
      k + 1 < n → ofTwoArrow X A.unit ∈ S (k + 1) ∧ ofTwoArrow X A.counit ∈ S (k + 1))

/-- An object is fully dualizable if it lies in a family of morphisms that is closed under adjoints. -/
def IsFullyDualizable (x : Mor X 0) : Prop :=
  ∃ S : ∀ k, Set (Mor X k), x ∈ S 0 ∧ ClosedUnderAdjoints X S

/-- The space of fully dualizable objects: the simplices all of whose vertices are fully dualizable. -/
def fullyDualizable : (X.obj (cell n 0)).Subcomplex where
  obj L := {σ | ∀ v : Fin (L.unop.len + 1),
    IsFullyDualizable X ((X.obj (cell n 0)).map (SimplexCategory.const ⦋0⦌ L.unop v).op σ)}
  map {L L'} θ := fun σ hσ v => by
    have e : (X.obj (cell n 0)).map
        (SimplexCategory.const ⦋0⦌ L.unop (θ.unop.toOrderHom v)).op σ =
        (X.obj (cell n 0)).map (SimplexCategory.const ⦋0⦌ L'.unop v).op
          ((X.obj (cell n 0)).map θ σ) :=
      ConcreteCategory.congr_hom
        (CategoryTheory.Functor.map_comp (X.obj (cell n 0)) θ (SimplexCategory.const ⦋0⦌ L'.unop v).op) σ
    have h := hσ (θ.unop.toOrderHom v)
    rw [e] at h
    exact h

end FullyDualizable

end GroupApproximation.Cobordism
