/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Projection.Weak
public import LochNessFiniteQuotients.Topology.PointPush
public import LochNessFiniteQuotients.Topology.Stabilizer

/-!
# From homeomorphisms that fix a point to all homeomorphisms

`X` is a surface, and `Γ` is a group of homeomorphisms of `X` that contains everything isotopic to
the identity.

* `exists_mul_eq`: every element of `Γ` is `c * h`, with `c` of compact support and `h` fixing `p`.
* `exists_mul_eq_of_isotopic`: if it is isotopic to the identity, then `h` can be chosen isotopic to
  the identity by an isotopy that fixes `p`.
-/

@[expose] public section

set_option autoImplicit false

namespace LochNessFiniteQuotients

open Set

instance {X : Type*} [TopologicalSpace X] : (isotopic (∅ : Set X)).Normal :=
  ⟨fun _ hh _ => conj_mem_isotopic (fun x hx => absurd hx (notMem_empty x)) hh⟩

section Surface

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]

/-- Pull `γ p` back to `p` along a path. -/
theorem exists_correction {Γ : Subgroup (X ≃ₜ X)} (hΓ : isotopic ∅ ≤ Γ) (p : X) (γ : Γ)
    (α : C(unitInterval, X)) (h0 : α 0 = p) (h1 : α 1 = (γ : X ≃ₜ X) p) :
    ∃ u : unitInterval → (X ≃ₜ X), Continuous (fun q : unitInterval × X => u q.1 q.2) ∧ u 0 = 1 ∧
      (∀ t, u t (α t) = p) ∧ ∃ c ∈ (compactSupport X).subgroupOf Γ, ∃ h : fixing Γ p,
        c * h = γ ∧ ((h : Γ) : X ≃ₜ X) = u 1 * γ := by
  obtain ⟨u, u1, u2, u3, u4⟩ := exists_push_along_path α
  have hu : u 1 ∈ Γ := hΓ ⟨u, u1, u2, rfl, fun _ x hx => absurd hx (notMem_empty x)⟩
  let v : Γ := ⟨u 1, hu⟩
  have hv : v ∈ (compactSupport X).subgroupOf Γ := Subgroup.mem_subgroupOf.2 (u3 1)
  have hfix : v * γ ∈ fixing Γ p := by
    change u 1 ((γ : X ≃ₜ X) p) = p
    rw [← h1, u4, h0]
  exact ⟨u, u1, u2, fun t => (u4 t).trans h0, v⁻¹, Subgroup.inv_mem _ hv, ⟨v * γ, hfix⟩,
    inv_mul_cancel_left v γ, rfl⟩

theorem exists_mul_eq [PathConnectedSpace X] {Γ : Subgroup (X ≃ₜ X)} (hΓ : isotopic ∅ ≤ Γ) (p : X)
    (γ : Γ) : ∃ c ∈ (compactSupport X).subgroupOf Γ, ∃ h : fixing Γ p, c * h = γ := by
  let α : Path p ((γ : X ≃ₜ X) p) := PathConnectedSpace.somePath _ _
  obtain ⟨u, -, -, -, c, hc, h, e, -⟩ :=
    exists_correction hΓ p γ α.toContinuousMap α.source α.target
  exact ⟨c, hc, h, e⟩

theorem exists_mul_eq_of_isotopic {Γ : Subgroup (X ≃ₜ X)} (hΓ : isotopic ∅ ≤ Γ) (p : X) (γ : Γ)
    (hγ : (γ : X ≃ₜ X) ∈ isotopic (∅ : Set X)) :
    ∃ c ∈ (compactSupport X).subgroupOf Γ, ∃ h : fixing Γ p, c * h = γ ∧
      ((h : Γ) : X ≃ₜ X) ∈ isotopic ({p} : Set X) := by
  obtain ⟨F, F1, F3, F4, -⟩ := hγ
  let α : C(unitInterval, X) := ⟨fun t => F t p, F1.comp (continuous_id.prodMk continuous_const)⟩
  have h0 : α 0 = p := by
    change F 0 p = p
    rw [F3]
    rfl
  have h1 : α 1 = (γ : X ≃ₜ X) p := by
    change F 1 p = _
    rw [F4]
  obtain ⟨u, u1, u2, u3, c, hc, h, e, e'⟩ := exists_correction hΓ p γ α h0 h1
  refine ⟨c, hc, h, e, ?_⟩
  rw [e']
  refine ⟨fun t => u t * F t, u1.comp (continuous_fst.prodMk F1), ?_, ?_, fun t x hx => ?_⟩
  · change u 0 * F 0 = 1
    rw [u2, F3, one_mul]
  · change u 1 * F 1 = u 1 * γ
    rw [F4]
  · rw [mem_singleton_iff.1 hx]
    exact u3 t

end Surface

end LochNessFiniteQuotients
