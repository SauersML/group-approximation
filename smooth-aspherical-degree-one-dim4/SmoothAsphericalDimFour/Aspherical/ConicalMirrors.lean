/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Aspherical.ChamberMirrors
public import SmoothAsphericalDimFour.Aspherical.ConicalPiece
public import SmoothAsphericalDimFour.Aspherical.Davis
public import SmoothAsphericalDimFour.Aspherical.MirrorExchange

/-!
# The lifts of the mirrors after the exchange of a conical neighbourhood

Let `W` be a space with mirrors, the zeros of functions `m j ≥ 0`, and exchange the core of a
conical open subset `O` that meets no mirror.  By `IsConical.exchange_cover` the covering `Pull c'`
of the new space is simply connected and has no homology in positive degrees.

* `WeaklyContractible.of_acyclic`: such a space is weakly contractible.
* `IsConical.weaklyContractible_mirror`: a lift of a mirror to `Pull c'`, cut with other mirrors, is
  weakly contractible, if this holds for the lifts to the universal covering of `W`.

These are the hypotheses on the covering in `davis_manifold`.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace SmoothAsphericalDimFour.Aspherical

open CategoryTheory.Limits Set Topology
open SmoothAsphericalDimFour.Construction
open SmoothAsphericalDimFour.Construction.Detect (StepFun Cls proj)
open scoped NNReal

noncomputable section

/-- **A simply connected space without homology in positive degrees is weakly contractible.** -/
theorem WeaklyContractible.of_acyclic {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    (hX : ∀ i : ℕ, 0 < i → IsZero (Homology i X)) : WeaklyContractible (univ : Set X) :=
  WeaklyContractible.of_higherHomotopyTrivial fun k _ x ↦
    ZeroHomology.subsingleton_homotopyGroup hX k x

/-- The same for a subset. -/
theorem WeaklyContractible.of_acyclic_coe {X : Type} [TopologicalSpace X] {s : Set X}
    [SimplyConnectedSpace s] (hs : ∀ i : ℕ, 0 < i → IsZero (Homology i s)) :
    WeaklyContractible s :=
  WeaklyContractible.of_higherHomotopyTrivial_coe fun k _ x ↦
    ZeroHomology.subsingleton_homotopyGroup hs k x

namespace IsConical

variable {O W M J : Type} [TopologicalSpace O] [MulAction ℝ≥0 O] {ρ : O → ℝ≥0}
  [TopologicalSpace W] [TopologicalSpace M]

/-- **The lifts of the mirrors after the exchange.**

* `p : E → W` is a covering with group `N`; the homomorphism `φ : N → Q` is onto, and `F` and `c`
  belong to it.
* The functions `m j` are at least `ε > 0` on `O`.  The map `c'` on the new space agrees with `c`
  outside of `ρ < 1`.
* `hfree`: an element of the kernel of `φ` that maps a lift of the mirror `j` to itself is `1`.
* `hlift`: a lift of the mirror `j` to `E`, cut with the mirrors in `s`, is simply connected and has
  no homology in positive degrees.

Then a lift of the mirror `j` to `Pull c'`, cut with the mirrors in `s`, is weakly contractible. -/
theorem weaklyContractible_mirror {S E N Q : Type} [TopologicalSpace S] [TopologicalSpace E]
    [Group N] [Group Q] [MulAction N E] [T2Space S] [T2Space W] {i : O → W} {i' : O → Circle × S}
    {m : J → W → ℝ} {ε : ℝ} {p : E → W} {φ : N →* Q} {F : C(E, StepFun Q)} {c : C(W, Cls Q)}
    (hp : IsQuotientCoveringMap p N) (hφ : Function.Surjective φ)
    (hF : ∀ (n : N) (e : E), F (n • e) = φ n • F e) (hc : ∀ e, c (p e) = proj (F e))
    (h : IsConical ρ) (hi : IsOpenEmbedding i) (hi' : IsOpenEmbedding i')
    (hm : ∀ j, Continuous (m j)) (hε : ∀ j x, ε ≤ m j (i x)) (h0 : 0 < ε)
    {c' : C(h.Exchange hi.injective hi'.injective, Cls Q)}
    (hcc : ∀ w : Off i ρ, w.1 ∉ i '' {x | ρ x < 1} →
      c' (h.old hi.injective hi'.injective w) = c w.1)
    {j : J} {s : Finset J} (hloc : LocallyJoined {w | m j w = 0})
    (hfree : ∀ (n : N) (x : E), φ n = 1 → m j (p x) = 0 →
      n • x ∈ connectedComponentIn {z | m j (p z) = 0} x → n = 1)
    (hlift : ∀ x : E, m j (p x) = 0 →
      SimplyConnectedSpace {z : E | z ∈ connectedComponentIn {z | m j (p z) = 0} x ∧
        ∀ k ∈ s, m k (p z) = 0} ∧ ∀ i : ℕ, 0 < i → IsZero (Homology i
          {z : E | z ∈ connectedComponentIn {z | m j (p z) = 0} x ∧ ∀ k ∈ s, m k (p z) = 0}))
    {x' : Pull c'} (hx' : h.mirrorAfter hi.injective hi'.injective hm hε j x'.down = 0) :
    WeaklyContractible {z : Pull c' | z ∈ connectedComponentIn
      (Pull.down ⁻¹' {y | h.mirrorAfter hi.injective hi'.injective hm hε j y = 0}) x' ∧
        ∀ k ∈ s, z.down ∈ {y | h.mirrorAfter hi.injective hi'.injective hm hε k y = 0}} := by
  -- the mirrors lie in the common part
  have ho := h.isOpenEmbedding_outsideMap hi hi'
  obtain ⟨e, he⟩ : ∃ e : range (h.outsideMap hi.injective hi'.injective) ≃ₜ outside i ρ,
      ∀ w, e ⟨h.outsideMap hi.injective hi'.injective w, mem_range_self w⟩ = w :=
    ⟨ho.isEmbedding.toHomeomorph.symm, ho.isEmbedding.toHomeomorph.symm_apply_apply⟩
  have hcc' : ∀ y : range (h.outsideMap hi.injective hi'.injective), c' y = c (e y) := by
    rintro ⟨_, w, rfl⟩
    rw [he]
    refine hcc _ fun hw ↦ w.2 ?_
    obtain ⟨x, hx, hxw⟩ := hw
    have hx' : ρ x < 1 := hx
    exact ⟨x, (hx'.le : ρ x ≤ 1), hxw⟩
  have hT : ∀ k, {w | m k w = 0} ⊆ outside i ρ := by
    rintro k _ hw ⟨x, -, rfl⟩
    exact (h0.trans_le (hε k x)).ne' hw
  have hT' : ∀ k, {y | h.mirrorAfter hi.injective hi'.injective hm hε k y = 0} ⊆
      range (h.outsideMap hi.injective hi'.injective) := by
    intro k y hy
    obtain ⟨a, rfl, ha⟩ := h.exists_old_of_mirror hi.injective hi'.injective hm hε k h0 hy
    exact ⟨⟨a.1, hT k ha⟩, rfl⟩
  have hTT : ∀ (k : J) (y : range (h.outsideMap hi.injective hi'.injective)),
      (y : h.Exchange hi.injective hi'.injective) ∈
        {y | h.mirrorAfter hi.injective hi'.injective hm hε k y = 0} ↔
          (e y : W) ∈ {w | m k w = 0} := by
    rintro k ⟨_, w, rfl⟩
    rw [he]
    exact h.mirrorAfter_old_eq_zero_iff hi.injective hi'.injective hm hε k h0 (outsideOff w)
  -- the lift in `E`
  obtain ⟨x, hx, ⟨f⟩⟩ := exists_mirror_homeo hp hφ hF hc e hcc' hT hT' hTT (j := j)
    (fun y hy ↦ hloc.eventually_preimage hp.isCoveringMap hy)
    (fun n x y hn hy hny ↦ by
      have h1 : y ∈ p ⁻¹' {w | m j w = 0} := connectedComponentIn_subset _ _ hy
      rw [connectedComponentIn_eq hy] at hny
      exact hfree n y hn h1 hny) s hx'
  obtain ⟨h1, h2⟩ := hlift x hx
  refine @WeaklyContractible.of_acyclic_coe _ _ _ ?_ fun i hi ↦
    isZero_homology_of_homeomorph f (h2 i hi)
  exact ContinuousMap.HomotopyEquiv.simplyConnectedSpace (hY := h1) f.toHomotopyEquiv

end IsConical

end

end SmoothAsphericalDimFour.Aspherical
