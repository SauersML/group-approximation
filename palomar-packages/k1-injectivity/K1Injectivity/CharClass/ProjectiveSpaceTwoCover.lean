/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ProjectiveSpaceRetract

/-! # The Mayer–Vietoris cover of `ℂP^{d+1}`, and the base case `ℂP^0` -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open Matrix
open K1Injectivity.STW59

namespace CPn

variable {d : ℕ}

/-! ## 1. The base point sits in the chart, at the origin -/

theorem chartInv_basePoint (d : ℕ) : chartInv (basePoint d) = 0 := by
  funext i
  show entry (basePoint d) i.succ 0 / entry (basePoint d) 0 0 = 0
  rw [basePoint_entry, baseVec_apply_of_ne (Fin.succ_ne_zero i)]
  simp

/-- The base point of `ℂP^d` is the origin of the affine chart. -/
theorem chartAt_eq_basePoint_iff {w : Fin d → ℂ} : chartAt w = basePoint d ↔ w = 0 := by
  constructor
  · intro h
    have h1 : chartInv (chartAt w) = chartInv (basePoint d) := by rw [h]
    rw [chartInv_chartAt, chartInv_basePoint] at h1
    exact h1
  · rintro rfl
    exact chartAt_zero d

/-! ## 2. The cover -/

/-- **The Mayer–Vietoris cover of `ℂP^{d+1}`**: the affine chart together with the
complement of the base point. -/
theorem union_eq_univ (d : ℕ) : chartSet (d + 1) ∪ punctured d = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  by_cases hx : entry x 0 0 = 0
  · refine Or.inr ?_
    intro hbase
    rw [hbase, basePoint_entry_zero_zero] at hx
    exact one_ne_zero hx
  · exact Or.inl hx

/-! ## 3. The intersection is `ℂ^{d+1} ∖ {0}` -/

/-- Nested subtypes of a subspace and of an intersection agree, topologically. -/
def subtypeInterHomeo {X : Type*} [TopologicalSpace X] (s : Set X) (q : X → Prop) :
    {x : ↥s // q (x : X)} ≃ₜ ↥(s ∩ {x | q x}) where
  toFun x := ⟨(x : X), x.1.2, x.2⟩
  invFun y := ⟨⟨(y : X), y.2.1⟩, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _
  continuous_invFun :=
    Continuous.subtype_mk (Continuous.subtype_mk continuous_subtypeVal _) _

/-- The affine chart carries the punctured coordinate space onto the intersection of the
Mayer–Vietoris cover. So that intersection is `ℂ^d ∖ {0}`, whose homotopy type is
`S^{2d-1}`. -/
def chartPuncturedHomeo (d : ℕ) :
    {w : Fin d → ℂ // w ≠ 0} ≃ₜ ↥(chartSet d ∩ {x : CP d | x ≠ basePoint d}) :=
  ((chartHomeo d).subtype (p := fun w : Fin d → ℂ => w ≠ 0)
      (q := fun x : ↥(chartSet d) => (x : CP d) ≠ basePoint d)
      (fun w => by
        constructor
        · intro hw hbase
          exact hw (chartAt_eq_basePoint_iff.mp hbase)
        · intro hne hw
          exact hne (by rw [hw]; exact chartAt_zero d))).trans
    (subtypeInterHomeo (chartSet d) (fun x : CP d => x ≠ basePoint d))

/-! ## 4. The base case: `ℂP^0` is a point -/

theorem entry_zero_zero_eq_one (x : CP 0) : entry x 0 0 = 1 :=
  (Matrix.trace_fin_one (x : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℂ)).symm.trans (trace_coe x)

theorem eq_basePoint_zero (x : CP 0) : x = basePoint 0 := by
  refine ext fun a b => ?_
  have ha : a = 0 := Fin.ext (by omega)
  have hb : b = 0 := Fin.ext (by omega)
  subst ha; subst hb
  rw [entry_zero_zero_eq_one, basePoint_entry_zero_zero]

instance subsingleton_CP_zero : Subsingleton (CP 0) :=
  ⟨fun x y => by rw [eq_basePoint_zero x, eq_basePoint_zero y]⟩

end CPn

end K1Injectivity.CharClass
