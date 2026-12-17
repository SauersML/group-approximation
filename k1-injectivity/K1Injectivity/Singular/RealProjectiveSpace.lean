/-
Adapted from https://github.com/akopjan/HamSandwich (Apache License 2.0). Its files have no
copyright line. Copyright (c) 2026 Sauers for the changes.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Singular.Homotopy

/-! # Real projective space as an antipodal quotient -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.Singular

/--
The antipodal relation on the sphere: `x ~ y` iff `x = y` or `x = -y`.
-/
def AntipodalRel {n : ℕ} (x y : Sphere n) : Prop :=
  x = y ∨ x = -y

/-- The antipodal relation is an equivalence relation. -/
instance AntipodalSetoid (n : ℕ) : Setoid (Sphere n) where
  r := AntipodalRel
  iseqv := by
    refine ⟨?refl, ?symm, ?trans⟩
    · intro x
      left
      rfl
    · intro x y hxy
      rcases hxy with hxy | hxy
      · left
        exact hxy.symm
      · right
        calc
          y = -(-y) := by simp
          _ = -x := by rw [← hxy]
    · intro x y z hxy hyz
      rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
      · left
        exact hxy.trans hyz
      · right
        exact hxy.trans hyz
      · right
        calc
          x = -y := hxy
          _ = -z := by rw [hyz]
      · left
        calc
          x = -y := hxy
          _ = -(-z) := by rw [hyz]
          _ = z := by simp

/-- Real projective `n`-space, modeled as `S^n/(x ~ -x)`. -/
abbrev RP (n : ℕ) : Type :=
  Quotient (AntipodalSetoid n)

/-- The quotient projection `S^n -> RP n`. -/
def proj (n : ℕ) : C(Sphere n, RP n) where
  toFun := Quotient.mk'
  continuous_toFun := continuous_quotient_mk'

@[simp]
theorem proj_apply {n : ℕ} (x : Sphere n) :
    proj n x = Quotient.mk' x :=
  rfl

/-! ### Induction, recursion, and extensionality -/

/-- Induction principle for `RP n`: to prove a property of every point of
`RP n`, it suffices to prove it for every `proj n x`. -/
@[elab_as_elim]
theorem RP.ind {n : ℕ} {motive : RP n → Prop}
    (h : ∀ x : Sphere n, motive (proj n x)) (q : RP n) : motive q :=
  Quotient.inductionOn q h

/-- Every point of `RP n` is the image under `proj n` of some sphere point. -/
theorem RP.exists_rep {n : ℕ} (q : RP n) : ∃ x : Sphere n, proj n x = q :=
  Quotient.inductionOn q (fun x => ⟨x, rfl⟩)

/-- Extensionality for continuous maps out of `RP n`: two continuous maps are
equal if they agree on all representatives `proj n x`. Tagged `@[ext]`, so the
`ext` tactic reduces a goal `f = g` between maps `C(RP n, β)` directly to the
goal `f (proj n x) = g (proj n x)` on a representative `x : Sphere n`. -/
@[ext]
theorem RP.hom_ext {n : ℕ} {β : Type*} [TopologicalSpace β]
    {f g : C(RP n, β)} (h : ∀ x : Sphere n, f (proj n x) = g (proj n x)) :
    f = g :=
  ContinuousMap.ext (RP.ind h)

/-! ### Fibers of the projection -/

/-- Two sphere points have the same image under `proj n` iff they are equal or
antipodal. This is the membership criterion for the fibers of the quotient
projection. -/
theorem proj_eq_iff {n : ℕ} {x y : Sphere n} :
    proj n y = proj n x ↔ y = x ∨ y = -x :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Membership criterion for the fiber of `proj n` over `proj n x`: a point `y`
lies in the fiber iff it equals `x` or its antipode `-x`. This is the `simp`-form
of `proj_eq_iff` phrased as fiber membership. -/
@[simp]
theorem mem_proj_fiber {n : ℕ} {x y : Sphere n} :
    y ∈ proj n ⁻¹' {proj n x} ↔ y = x ∨ y = -x := by
  rw [Set.mem_preimage, Set.mem_singleton_iff]
  exact proj_eq_iff

end K1Injectivity.Singular
