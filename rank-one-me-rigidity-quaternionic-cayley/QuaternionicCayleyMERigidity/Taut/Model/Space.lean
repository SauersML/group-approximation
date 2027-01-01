/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Model.Group
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Hyperbolic space and its boundary as types with an action of the group

`Hyp K n` is the open unit ball of `K ^ n` and `Bdry K n` the unit sphere. They are types of their
own, so that `Hyp K n` can carry the hyperbolic distance; its topology is that of the ball. The group
`hypGroup K n` acts on both by the same formula.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open scoped RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut

/-- Hyperbolic space of dimension `n` over `K`: the open unit ball of `K ^ n`. -/
def Hyp (K : Type*) [NormedDivisionRing K] (n : ℕ) : Type _ := Metric.ball (0 : V K n) 1

/-- The boundary at infinity of `Hyp K n`: the unit sphere of `K ^ n`. -/
def Bdry (K : Type*) [NormedDivisionRing K] (n : ℕ) : Type _ := Metric.sphere (0 : V K n) 1

section Basic

variable {K : Type*} [NormedDivisionRing K] {n : ℕ}

/-- The point of the unit ball. -/
@[coe] def Hyp.val (x : Hyp K n) : V K n := Subtype.val x

/-- The point of the unit sphere. -/
@[coe] def Bdry.val (ξ : Bdry K n) : V K n := Subtype.val ξ

instance : CoeOut (Hyp K n) (V K n) := ⟨Hyp.val⟩

instance : CoeOut (Bdry K n) (V K n) := ⟨Bdry.val⟩

/-- The point of hyperbolic space given by a vector of norm less than `1`. -/
def Hyp.mk (x : V K n) (hx : ‖x‖ < 1) : Hyp K n := ⟨x, mem_ball_zero_iff.2 hx⟩

/-- The point of the boundary given by a unit vector. -/
def Bdry.mk (x : V K n) (hx : ‖x‖ = 1) : Bdry K n := ⟨x, mem_sphere_zero_iff_norm.2 hx⟩

@[simp] theorem Hyp.val_mk (x : V K n) (hx : ‖x‖ < 1) : (Hyp.mk x hx : V K n) = x := rfl

@[simp] theorem Bdry.val_mk (x : V K n) (hx : ‖x‖ = 1) : (Bdry.mk x hx : V K n) = x := rfl

theorem Hyp.norm_lt (x : Hyp K n) : ‖(x : V K n)‖ < 1 := mem_ball_zero_iff.1 x.2

theorem Bdry.norm_eq (ξ : Bdry K n) : ‖(ξ : V K n)‖ = 1 := mem_sphere_zero_iff_norm.1 ξ.2

theorem Hyp.val_injective : Function.Injective (Hyp.val : Hyp K n → V K n) :=
  Subtype.val_injective

theorem Bdry.val_injective : Function.Injective (Bdry.val : Bdry K n → V K n) :=
  Subtype.val_injective

@[ext] theorem Hyp.ext {x y : Hyp K n} (h : (x : V K n) = y) : x = y := Hyp.val_injective h

@[ext] theorem Bdry.ext {ξ η : Bdry K n} (h : (ξ : V K n) = η) : ξ = η := Bdry.val_injective h

/-- The centre of the ball. -/
instance : Zero (Hyp K n) := ⟨Hyp.mk 0 (by simp)⟩

@[simp] theorem Hyp.val_zero : ((0 : Hyp K n) : V K n) = 0 := rfl

instance : Nonempty (Hyp K n) := ⟨0⟩

instance : TopologicalSpace (Hyp K n) :=
  inferInstanceAs (TopologicalSpace (Metric.ball (0 : V K n) 1))

instance : TopologicalSpace (Bdry K n) :=
  inferInstanceAs (TopologicalSpace (Metric.sphere (0 : V K n) 1))

instance : T2Space (Bdry K n) := inferInstanceAs (T2Space (Metric.sphere (0 : V K n) 1))

instance : TopologicalSpace.MetrizableSpace (Bdry K n) :=
  inferInstanceAs (TopologicalSpace.MetrizableSpace (Metric.sphere (0 : V K n) 1))

theorem Hyp.isOpenEmbedding_val : Topology.IsOpenEmbedding (Hyp.val : Hyp K n → V K n) :=
  Metric.isOpen_ball.isOpenEmbedding_subtypeVal

theorem Bdry.isClosedEmbedding_val : Topology.IsClosedEmbedding (Bdry.val : Bdry K n → V K n) :=
  Metric.isClosed_sphere.isClosedEmbedding_subtypeVal

@[fun_prop] theorem Hyp.continuous_val : Continuous (Hyp.val : Hyp K n → V K n) :=
  continuous_subtype_val

@[fun_prop] theorem Bdry.continuous_val : Continuous (Bdry.val : Bdry K n → V K n) :=
  continuous_subtype_val

instance : MeasurableSpace (Hyp K n) := borel _

instance : BorelSpace (Hyp K n) := ⟨rfl⟩

instance : MeasurableSpace (Bdry K n) := borel _

instance : BorelSpace (Bdry K n) := ⟨rfl⟩

end Basic

section Action

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

instance : ProperSpace (V K n) := FiniteDimensional.proper ℝ _

instance : CompactSpace (Bdry K n) :=
  inferInstanceAs (CompactSpace (Metric.sphere (0 : V K n) 1))

noncomputable instance : MulAction (hypGroup K n) (Hyp K n) where
  smul g x := Hyp.mk (frac g x) (norm_frac_lt g x.norm_lt)
  one_smul _ := Hyp.ext (frac_one _)
  mul_smul g h x := Hyp.ext (frac_mul g h x.norm_lt.le)

noncomputable instance : MulAction (hypGroup K n) (Bdry K n) where
  smul g ξ := Bdry.mk (frac g ξ) (norm_frac_eq g ξ.norm_eq)
  one_smul _ := Bdry.ext (frac_one _)
  mul_smul g h ξ := Bdry.ext (frac_mul g h ξ.norm_eq.le)

@[simp] theorem Hyp.val_smul (g : hypGroup K n) (x : Hyp K n) :
    ((g • x : Hyp K n) : V K n) = frac g x := rfl

@[simp] theorem Bdry.val_smul (g : hypGroup K n) (ξ : Bdry K n) :
    ((g • ξ : Bdry K n) : V K n) = frac g ξ := rfl

end Action

end QuaternionicCayleyMERigidity.Lib.Taut
