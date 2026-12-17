/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.AcyclicModels

/-! # The periodic free resolution of `ZMod 2` over a `ℤ/2`-group ring -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

universe u

namespace K1Injectivity.CharClass

open CategoryTheory

section Periodic

variable {Λ : Type} [CommRing Λ] (T : Λ)

/-- The repeated differential of the periodic resolution: left multiplication
by `1 + T`. -/
noncomputable def periodicDiff : ModuleCat.of Λ Λ ⟶ ModuleCat.of Λ Λ :=
  ModuleCat.ofHom (LinearMap.mulLeft Λ (1 + T))

@[simp] theorem periodicDiff_apply (x : Λ) : (periodicDiff T) x = (1 + T) * x := by
  simp [periodicDiff]

/-- **The chain-complex condition**, from `T * T = 1` and characteristic `2`:
`(1+T)² = 1 + 2T + T² = 1 + 0 + 1 = 2 = 0`. -/
theorem periodicDiff_comp_periodicDiff (hT : T * T = 1) (h2 : (2 : Λ) = 0) :
    periodicDiff T ≫ periodicDiff T = 0 := by
  have key : (1 + T) * (1 + T) = 0 := by
    linear_combination hT + (1 + T) * h2
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp only [periodicDiff, ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_zero,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply]
  calc (1 + T) * ((1 + T) * x) = (1 + T) * (1 + T) * x := by ring
    _ = 0 * x := by rw [key]
    _ = 0 := by ring

/-- **The periodic resolution.**  `Λ` in every degree, differential `1 + T` in
every step.  At `Λ := (ZMod 2)[ℤ/2]` with `T` the class of the generator, this
is the standard free resolution of `ZMod 2` by the group ring, reduced mod `2`
so that its two classically-alternating differentials coincide. -/
noncomputable def periodicResolution (hT : T * T = 1) (h2 : (2 : Λ) = 0) :
    ChainComplex (ModuleCat.{0} Λ) ℕ :=
  ChainComplex.of (fun _ => ModuleCat.of Λ Λ) (fun _ => periodicDiff T)
    (fun _ => periodicDiff_comp_periodicDiff T hT h2)

@[simp] theorem periodicResolution_X (hT : T * T = 1) (h2 : (2 : Λ) = 0) (k : ℕ) :
    (periodicResolution T hT h2).X k = ModuleCat.of Λ Λ :=
  rfl

@[simp] theorem periodicResolution_d (hT : T * T = 1) (h2 : (2 : Λ) = 0) (k : ℕ) :
    (periodicResolution T hT h2).d (k + 1) k = periodicDiff T := by
  unfold periodicResolution
  exact ChainComplex.of_d (fun _ : ℕ => ModuleCat.of Λ Λ) (fun _ : ℕ => periodicDiff T) k

end Periodic

end K1Injectivity.CharClass
