/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Projection.Words
public import LochNessFiniteQuotients.Topology.HomExtend

/-!
# The criterion for finite quotients of the homeomorphisms of a surface modulo isotopy

`exists_hom_of_surface`: let the stabilizer of a point `p` act on infinitely many sets with
projections, with two elements and two twists in each of them. Let infinite products of the twists
exist, let an element with compact support move only finitely many of the chosen elements, and let
an isotopy that fixes `p` move none. Let `Q` be a finite group, and let there be labels for a set of
generators of `Q` (`Twist.WeakSystem.Labels`). Then the homeomorphisms modulo isotopy map onto `Q`.
`Levels.lean` finds such sets for the Loch Ness monster surface: they consist of images of circles.
-/

@[expose] public section

set_option autoImplicit false

namespace LochNessFiniteQuotients

open Set

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [PathConnectedSpace X]

/-- **The criterion for a surface.** `Γ` is a group of homeomorphisms that contains everything
isotopic to the identity, and `N` is a group of homeomorphisms that contains the infinite products
of twists, for example the orientation-preserving ones. The input is, for every `n`, a set `W n`
with projections on which the stabilizer of `p` acts, with two elements and two twists, and labels
for generators `s i` of `Q`. The homomorphism is trivial on the elements with compact support, and
every element of `Q` is the value at an element of `N`. -/
theorem exists_hom_of_surface {Γ : Subgroup (X ≃ₜ X)} (hΓ : isotopic ∅ ≤ Γ) (p : X)
    {W : ℕ → Type*} [∀ n, MulAction (fixing Γ p) (W n)]
    (P : ∀ n, Twist.WeakSystem (fixing Γ p) (W n)) (a b : ∀ n, W n) (hab : ∀ n, a n ≠ b n)
    (Ta Tb : ℕ → fixing Γ p) (ha : ∀ n, Ta n • a n = a n) (hb : ∀ n, Tb n • b n = b n)
    (ua : ∀ n R, ∃ m : ℕ, R < (P n).d (a n) (b n) (Ta n ^ m • b n))
    (ub : ∀ n R, ∃ m : ℕ, R < (P n).d (b n) (a n) (Tb n ^ m • a n)) (N : Subgroup (X ≃ₜ X))
    (hprod : ∀ f : ℕ → fixing Γ p,
      (∀ n, f n ∈ Subgroup.closure ({Ta n, Tb n} : Set (fixing Γ p))) →
        ∃ F : fixing Γ p, ((F : Γ) : X ≃ₜ X) ∈ N ∧ ∀ n, F • b n = f n • b n)
    (hC : ∀ h : fixing Γ p, ((h : Γ) : X ≃ₜ X) ∈ compactSupport X →
      ∃ N₀, ∀ n, N₀ ≤ n → h • b n = b n)
    (hI : ∀ h : fixing Γ p, ((h : Γ) : X ≃ₜ X) ∈ isotopic ({p} : Set X) → ∀ n, h • b n = b n)
    {Q : Type*} [Group Q] [Finite Q] {m : ℕ} (s : Fin m → Q)
    (hs : ∀ n i, ∃ c, (P n).Labels (s i) c) (hQ : Subgroup.closure (Set.range s) = ⊤) :
    ∃ ρ : (Γ ⧸ (isotopic (∅ : Set X)).subgroupOf Γ) →* Q,
      (∀ c : Γ, (c : X ≃ₜ X) ∈ compactSupport X → ρ (QuotientGroup.mk c) = 1) ∧
        ∀ q, ∃ f : Γ, (f : X ≃ₜ X) ∈ N ∧ ρ (QuotientGroup.mk f) = q := by
  obtain ⟨ρ₀, h1, h2⟩ := Twist.exists_hom_of_twists P a b hab Ta Tb ha hb ua ub
    (N.comap (Γ.subtype.comp (fixing Γ p).subtype)) hprod s hs hQ
  obtain ⟨ρ, h3, h4⟩ := exists_hom_quotient hΓ p ρ₀ (fun h hh => h2 h (hC h hh)) fun h hh =>
    h2 h ⟨0, fun n _ => hI h hh n⟩
  refine ⟨ρ, h3, fun q => ?_⟩
  obtain ⟨F, hF, e⟩ := h1 q
  exact ⟨F, hF, (h4 F).trans e⟩

end LochNessFiniteQuotients
