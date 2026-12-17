/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Topology.Isotopy

/-!
# Homomorphisms from the stabilizer of a point to all homeomorphisms modulo isotopy

* `Twist.hom_extends`: let `Γ = C * H` with `C` normal. A homomorphism on `H` that is trivial on
  `C ∩ H` extends to a homomorphism on `Γ` that is trivial on `C`.
* `exists_hom_quotient`: let `Γ` be a group of homeomorphisms of a surface that contains everything
  isotopic to the identity. A homomorphism on the stabilizer of a point `p` gives a homomorphism on
  `Γ` modulo isotopy, if it is trivial on the elements with compact support and on the elements that
  are isotopic to the identity by an isotopy that fixes `p`.
-/

@[expose] public section

set_option autoImplicit false

namespace LochNessFiniteQuotients

open Set

/-- **Extension of a homomorphism.** Let every element of `Γ` be a product of an element of the
normal subgroup `C` and an element of `H`. A homomorphism on `H` that is trivial on `C ∩ H` extends
to a homomorphism on `Γ` that is trivial on `C`. -/
theorem Twist.hom_extends {Γ : Type*} [Group Γ] (C H : Subgroup Γ) [C.Normal]
    (hCH : ∀ γ : Γ, ∃ c ∈ C, ∃ h : H, c * h = γ) {Q : Type*} [Group Q] (ρ : H →* Q)
    (hC : ∀ h : H, (h : Γ) ∈ C → ρ h = 1) :
    ∃ ρ' : Γ →* Q, (∀ c ∈ C, ρ' c = 1) ∧ ∀ h : H, ρ' h = ρ h := by
  have h0 : ∀ c ∈ C, QuotientGroup.mk' C c = 1 := fun c hc => (QuotientGroup.eq_one_iff c).2 hc
  -- `H` maps onto the quotient by `C`, and `ρ` is trivial on the kernel
  let f : H →* Γ ⧸ C := (QuotientGroup.mk' C).comp H.subtype
  have hf : Function.Surjective f := fun q => by
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk'_surjective C q
    obtain ⟨c, hc, h, rfl⟩ := hCH γ
    have h1 : QuotientGroup.mk' C (c * h) = QuotientGroup.mk' C (h : Γ) := by
      rw [map_mul, h0 c hc, one_mul]
    exact ⟨h, h1.symm⟩
  have hk : f.ker ≤ ρ.ker := fun h hh =>
    MonoidHom.mem_ker.2 (hC h ((QuotientGroup.eq_one_iff (h : Γ)).1 (MonoidHom.mem_ker.1 hh)))
  let ρ₁ : Γ ⧸ C →* Q :=
    f.liftOfRightInverse (Function.surjInv hf) (Function.rightInverse_surjInv hf) ⟨ρ, hk⟩
  have h2 : ∀ h : H, ρ₁ (f h) = ρ h := fun h =>
    f.liftOfRightInverse_comp_apply (Function.surjInv hf) (Function.rightInverse_surjInv hf)
      ⟨ρ, hk⟩ h
  refine ⟨ρ₁.comp (QuotientGroup.mk' C), fun c hc => ?_, h2⟩
  rw [MonoidHom.comp_apply, h0 c hc, map_one]

section Surface

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [PathConnectedSpace X]

/-- **From the stabilizer of a point to `Γ` modulo isotopy.** The homomorphism `ρ'` has the value
`ρ h` at the class of `h`, for every `h` in `Γ` that fixes `p`, and it is trivial on the classes of
the elements with compact support. -/
theorem exists_hom_quotient {Γ : Subgroup (X ≃ₜ X)} (hΓ : isotopic ∅ ≤ Γ) (p : X) {Q : Type*}
    [Group Q] (ρ : fixing Γ p →* Q)
    (hC : ∀ h : fixing Γ p, ((h : Γ) : X ≃ₜ X) ∈ compactSupport X → ρ h = 1)
    (hI : ∀ h : fixing Γ p, ((h : Γ) : X ≃ₜ X) ∈ isotopic ({p} : Set X) → ρ h = 1) :
    ∃ ρ' : (Γ ⧸ (isotopic (∅ : Set X)).subgroupOf Γ) →* Q,
      (∀ c : Γ, (c : X ≃ₜ X) ∈ compactSupport X → ρ' (QuotientGroup.mk c) = 1) ∧
        ∀ h : fixing Γ p, ρ' (QuotientGroup.mk (h : Γ)) = ρ h := by
  obtain ⟨ρ₁, h1, h2⟩ := Twist.hom_extends ((compactSupport X).subgroupOf Γ) (fixing Γ p)
    (exists_mul_eq hΓ p) ρ fun h hh => hC h (Subgroup.mem_subgroupOf.1 hh)
  have h3 : (isotopic (∅ : Set X)).subgroupOf Γ ≤ ρ₁.ker := fun γ hγ => by
    obtain ⟨c, hc, h, e, hh⟩ := exists_mul_eq_of_isotopic hΓ p γ (Subgroup.mem_subgroupOf.1 hγ)
    rw [MonoidHom.mem_ker, ← e, map_mul, h1 c hc, one_mul, h2, hI h hh]
  exact ⟨QuotientGroup.lift _ ρ₁ h3, fun c hc => h1 c (Subgroup.mem_subgroupOf.2 hc), h2⟩

end Surface

end LochNessFiniteQuotients
