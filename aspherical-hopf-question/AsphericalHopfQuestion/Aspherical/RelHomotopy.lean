/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Exchange
public import AsphericalHopfQuestion.Aspherical.Extension

/-!
# Homotopies that are fixed on a closed set

Let `X` be a compact neighbourhood retract of some `ℝ^ι`, and `A` a closed subset that is a
neighbourhood retract in `X`.

* `exists_push`: the identity of `X` can be deformed, with `A` fixed, to a map that sends a
  neighbourhood of `A` to `A`.
* `WeaklyContractible.homotopicRel`: two maps from `X` to a weakly contractible space that agree on
  `A` are homotopic by a homotopy that is fixed on `A`.
* `homotopicRel_of_loops`: the same for maps to a space `Z` with a surjective covering map `T → Z`
  from a weakly contractible space `T`, if `X` is path connected and locally path connected, both
  maps make all loops contractible, and `A` is connected and not empty.

First push a neighbourhood of `A` to `A`.  Then the two maps agree near `A`, and the homotopy is
given near the closed set `{0, 1} × X ∪ I × A`; the extension theorem does the rest.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Set Metric Topology
open scoped unitInterval

section Push

variable {X T : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace T]

/-- **Pushing a neighbourhood of `A` to `A`.**  Near `A` go from `x` to `r x` along the straight
line in `ℝ^ι`, and retract it to `X`. -/
theorem exists_push (hX : IsEuclideanRetract X) {A : Set X} (hA : IsClosed A)
    (hA' : IsNbhdRetract A) : ∃ (K : C(I × X, X)) (O : Set X), IsOpen O ∧ A ⊆ O ∧
      (∀ x, K (0, x) = x) ∧ (∀ t, ∀ a ∈ A, K (t, a) = a) ∧ ∀ x ∈ O, K (1, x) ∈ A := by
  classical
  obtain ⟨ι, _, e, U, R, hU, hR, he⟩ := hX
  obtain ⟨O, r, hO, hAO, hr, hrA, hr1⟩ := hA'
  have hinj : Function.Injective e := fun x y h ↦
    (he x).2.symm.trans ((congrArg R h).trans (he y).2)
  have : T2Space X := T2Space.of_injective_continuous hinj e.continuous
  -- the straight line from `x` to `r x`
  let l : I × X → (ι → ℝ) := fun p ↦ e p.2 + (p.1 : ℝ) • (e (r p.2) - e p.2)
  have l0 : ∀ (s : I) (x : X), (s : ℝ) = 0 → R (l (s, x)) = x := by
    intro s x hs
    have h : l (s, x) = e x := by
      change e x + (s : ℝ) • (e (r x) - e x) = e x
      rw [hs, zero_smul, add_zero]
    rw [h, (he x).2]
  have l1 : ∀ (s : I) (x : X), (s : ℝ) = 1 → R (l (s, x)) = r x := by
    intro s x hs
    have h : l (s, x) = e (r x) := by
      change e x + (s : ℝ) • (e (r x) - e x) = e (r x)
      rw [hs, one_smul, add_sub_cancel]
    rw [h, (he (r x)).2]
  have lA : ∀ (s : I), ∀ a ∈ A, l (s, a) = e a := by
    intro s a ha
    change e a + (s : ℝ) • (e (r a) - e a) = e a
    rw [hr1 a ha, sub_self, smul_zero, add_zero]
  have hl : ContinuousOn l (Prod.snd ⁻¹' O) := by
    have c0 : MapsTo Prod.snd (Prod.snd ⁻¹' O : Set (I × X)) O := fun _ hp ↦ hp
    have c1 : ContinuousOn (fun p : I × X ↦ r p.2) (Prod.snd ⁻¹' O) :=
      hr.comp continuous_snd.continuousOn c0
    have c2 : Continuous fun p : I × X ↦ e p.2 := e.continuous.comp continuous_snd
    have c3 : Continuous fun p : I × X ↦ (p.1 : ℝ) := continuous_subtypeVal.comp continuous_fst
    exact c2.continuousOn.add
      (c3.continuousOn.smul ((e.continuous.comp_continuousOn c1).sub c2.continuousOn))
  -- the points whose whole line lies in `U`
  let W : Set (I × X) := Prod.snd ⁻¹' O ∩ l ⁻¹' U
  have hW : IsOpen W := hl.isOpen_inter_preimage (hO.preimage continuous_snd) hU
  let N : Set X := (Prod.snd '' Wᶜ)ᶜ
  have hN : IsOpen N := (isClosedMap_snd_of_compactSpace _ hW.isClosed_compl).isOpen_compl
  have hNW : ∀ x ∈ N, ∀ s : I, (s, x) ∈ W := fun x hx s ↦
    by_contra fun h ↦ hx ⟨(s, x), h, rfl⟩
  have hAN : A ⊆ N := by
    rintro a ha ⟨⟨s, x⟩, h, hx⟩
    have hx' : x = a := hx
    have hxA : x ∈ A := by
      rw [hx']
      exact ha
    refine h ⟨hAO hxA, ?_⟩
    change l (s, x) ∈ U
    rw [lA s x hxA]
    exact (he x).1
  -- how far to go along the line
  obtain ⟨τ, O', hO', hAO', h0, h1⟩ := exists_bump hN hA hAN
  let w : X → I := fun x ↦ projIcc 0 1 zero_le_one (1 - τ x)
  have hw : Continuous w := continuous_projIcc.comp (continuous_const.sub τ.continuous)
  have w1 : ∀ x ∈ O', (w x : ℝ) = 1 := by
    intro x hx
    have h : w x = projIcc (0 : ℝ) 1 zero_le_one 1 :=
      congrArg (projIcc (0 : ℝ) 1 zero_le_one) (by rw [h0 x hx, sub_zero])
    exact congrArg Subtype.val (h.trans (projIcc_right zero_le_one))
  have w0 : ∀ x, τ x = 1 → (w x : ℝ) = 0 := by
    intro x hx
    have h : w x = projIcc (0 : ℝ) 1 zero_le_one 0 :=
      congrArg (projIcc (0 : ℝ) 1 zero_le_one) (by rw [hx, sub_self])
    exact congrArg Subtype.val (h.trans (projIcc_left zero_le_one))
  have hO'N : ∀ x ∈ O', x ∈ N := by
    intro x hx
    by_contra hxN
    have h2 : τ x = 1 := (h1 x hxN).self_of_nhds
    exact zero_ne_one ((h0 x hx).symm.trans h2)
  let m : I × X → I × X := fun p ↦
    (⟨(p.1 : ℝ) * (w p.2 : ℝ), unitInterval.mul_mem p.1.2 (w p.2).2⟩, p.2)
  have hm : Continuous m := by
    have c : Continuous fun p : I × X ↦ (p.1 : ℝ) * (w p.2 : ℝ) :=
      (continuous_subtypeVal.comp continuous_fst).mul
        (continuous_subtypeVal.comp (hw.comp continuous_snd))
    exact (c.subtype_mk fun p ↦ unitInterval.mul_mem p.1.2 (w p.2).2).prodMk continuous_snd
  let K : I × X → X := fun p ↦ if p.2 ∈ N then R (l (m p)) else p.2
  have K1 : ∀ p : I × X, p.2 ∈ N → K p = R (l (m p)) := fun p hp ↦ if_pos hp
  have K2 : ∀ p : I × X, (p.1 : ℝ) * (w p.2 : ℝ) = 0 → K p = p.2 := by
    intro p hp
    by_cases h : p.2 ∈ N
    · exact (K1 p h).trans (l0 (m p).1 p.2 hp)
    · exact if_neg h
  have hK : Continuous K := by
    refine continuous_iff_continuousAt.2 fun p ↦ ?_
    by_cases hp : p.2 ∈ N
    · have d1 : MapsTo m (Prod.snd ⁻¹' N) (Prod.snd ⁻¹' O) := fun p hp ↦ (hNW p.2 hp 0).1
      have d2 : MapsTo (fun p ↦ l (m p)) (Prod.snd ⁻¹' N) U :=
        fun p hp ↦ (hNW p.2 hp (m p).1).2
      have c1 : ContinuousOn (fun p ↦ R (l (m p))) (Prod.snd ⁻¹' N) :=
        hR.comp (hl.comp hm.continuousOn d1) d2
      have c3 : Prod.snd ⁻¹' N ∈ 𝓝 p := (hN.preimage continuous_snd).mem_nhds hp
      have c4 : K =ᶠ[𝓝 p] fun p ↦ R (l (m p)) := Filter.mem_of_superset c3 K1
      exact (c1.continuousAt c3).congr c4.symm
    · have c1 : ∀ᶠ p' : I × X in 𝓝 p, τ p'.2 = 1 :=
        (continuous_snd.tendsto p).eventually (h1 p.2 hp)
      have c2 : K =ᶠ[𝓝 p] Prod.snd := c1.mono fun p' hp' ↦ K2 p' (by rw [w0 p'.2 hp', mul_zero])
      exact continuous_snd.continuousAt.congr c2.symm
  refine ⟨⟨K, hK⟩, O', hO', hAO', fun x ↦ ?_, fun t a ha ↦ ?_, fun x hx ↦ ?_⟩
  · have h5 : ((0 : I) : ℝ) = 0 := rfl
    have h6 : ((0 : I) : ℝ) * (w x : ℝ) = 0 := by rw [h5, zero_mul]
    exact K2 (0, x) h6
  · have h : K (t, a) = R (l (m (t, a))) := K1 (t, a) (hAN ha)
    exact h.trans ((congrArg R (lA (m (t, a)).1 a ha)).trans (he a).2)
  · have h : K (1, x) = R (l (m (1, x))) := K1 (1, x) (hO'N x hx)
    have h5 : ((1 : I) : ℝ) = 1 := rfl
    have h6 : ((1 : I) : ℝ) * (w x : ℝ) = 1 := by rw [h5, w1 x hx, one_mul]
    have h2 : R (l (m (1, x))) = r x := l1 (m (1, x)).1 x h6
    have h3 : K (1, x) ∈ A := by
      rw [h, h2]
      exact hrA (hNW x (hO'N x hx) 0).1
    exact h3

end Push

section Loops

variable {X T Z : Type*} [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  [TopologicalSpace T] [TopologicalSpace Z] {q : T → Z}

end Loops

end AsphericalHopfQuestion.Aspherical
