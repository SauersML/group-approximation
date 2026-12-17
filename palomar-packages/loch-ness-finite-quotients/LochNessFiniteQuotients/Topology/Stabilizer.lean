/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Defs

/-!
# Isotopies that fix points, and the stabilizer of a point

`X` is a topological space, `Γ` a group of homeomorphisms of `X` and `p` a point of `X`.

* `isotopic P`: the homeomorphisms that are isotopic to the identity, where the points of `P` stay
  fixed during the isotopy. For `P = ∅` this is the group `isotopicToId X` (`isotopicToId_eq`).
* `fixing Γ p`: the elements of `Γ` that fix `p`. `toHomeo` sees them as homeomorphisms.
-/

@[expose] public section

set_option autoImplicit false

namespace LochNessFiniteQuotients

open Set

variable {X : Type*} [TopologicalSpace X]

/-- The homeomorphisms that are isotopic to the identity by an isotopy that fixes the points
of `P`. -/
def isotopic (P : Set X) : Subgroup (X ≃ₜ X) where
  carrier := {h | ∃ F : unitInterval → (X ≃ₜ X),
    Continuous (fun q : unitInterval × X => F q.1 q.2) ∧ F 0 = 1 ∧ F 1 = h ∧
      ∀ t, ∀ x ∈ P, F t x = x}
  one_mem' := ⟨fun _ => 1, continuous_snd, rfl, rfl, fun _ _ _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨F, hF, F0, F1, FP⟩ ⟨G, hG, G0, G1, GP⟩
    refine ⟨fun t => F t * G t, hF.comp (continuous_fst.prodMk hG), ?_, ?_, fun t x hx => ?_⟩
    · change F 0 * G 0 = 1
      rw [F0, G0, one_mul]
    · change F 1 * G 1 = g * h
      rw [F1, G1]
    · change F t (G t x) = x
      rw [GP t x hx, FP t x hx]
  inv_mem' := by
    rintro h ⟨F, hF, F0, F1, FP⟩
    refine ⟨fun t => h⁻¹ * F (unitInterval.symm t), ?_, ?_, ?_, fun t x hx => ?_⟩
    · exact h.symm.continuous.comp
        (hF.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))
    · change h⁻¹ * F (unitInterval.symm 0) = 1
      rw [unitInterval.symm_zero, F1, inv_mul_cancel]
    · change h⁻¹ * F (unitInterval.symm 1) = h⁻¹
      rw [unitInterval.symm_one, F0, mul_one]
    · change h.symm (F (unitInterval.symm t) x) = x
      rw [FP _ x hx, Homeomorph.symm_apply_eq, ← F1, FP 1 x hx]

/-- With no point to fix this is the group of all homeomorphisms isotopic to the identity. -/
theorem isotopicToId_eq : isotopicToId X = isotopic (∅ : Set X) := by
  ext h
  constructor
  · rintro ⟨F, hF, F0, F1⟩
    exact ⟨F, hF, F0, F1, fun _ x hx => absurd hx (notMem_empty x)⟩
  · rintro ⟨F, hF, F0, F1, -⟩
    exact ⟨F, hF, F0, F1⟩

theorem conj_mem_isotopic {P : Set X} {g h : X ≃ₜ X} (hg : ∀ x ∈ P, g.symm x ∈ P)
    (hh : h ∈ isotopic P) : g * h * g⁻¹ ∈ isotopic P := by
  obtain ⟨F, hF, F0, F1, FP⟩ := hh
  refine ⟨fun t => g * F t * g⁻¹, ?_, ?_, ?_, fun t x hx => ?_⟩
  · exact g.continuous.comp
      (hF.comp (continuous_fst.prodMk (g.symm.continuous.comp continuous_snd)))
  · change g * F 0 * g⁻¹ = 1
    rw [F0, mul_one, mul_inv_cancel]
  · change g * F 1 * g⁻¹ = g * h * g⁻¹
    rw [F1]
  · change g (F t (g.symm x)) = x
    rw [FP t _ (hg x hx), g.apply_symm_apply]

section Fixing

variable (Γ : Subgroup (X ≃ₜ X)) (p : X)

/-- The elements of `Γ` that fix `p`. -/
def fixing : Subgroup Γ where
  carrier := {h | (h : X ≃ₜ X) p = p}
  one_mem' := rfl
  mul_mem' := by
    intro g h hg hh
    have hh' : (h : X ≃ₜ X) p = p := hh
    change (g : X ≃ₜ X) ((h : X ≃ₜ X) p) = p
    rw [hh']
    exact hg
  inv_mem' := by
    intro g hg
    change (g : X ≃ₜ X).symm p = p
    rw [Homeomorph.symm_apply_eq]
    exact hg.symm

variable {Γ p}

/-- An element of `fixing Γ p` as a homeomorphism. -/
def toHomeo (h : fixing Γ p) : X ≃ₜ X := ((h : Γ) : X ≃ₜ X)

theorem toHomeo_mul (g h : fixing Γ p) : toHomeo (g * h) = toHomeo g * toHomeo h := rfl

theorem toHomeo_inv (g : fixing Γ p) : toHomeo g⁻¹ = (toHomeo g)⁻¹ := rfl

theorem toHomeo_one : toHomeo (1 : fixing Γ p) = 1 := rfl

theorem toHomeo_fix (h : fixing Γ p) : toHomeo h p = p := h.2

variable (Γ p)

variable {Γ p} {c : Set X}

end Fixing

end LochNessFiniteQuotients
