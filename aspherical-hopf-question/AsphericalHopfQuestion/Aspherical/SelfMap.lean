/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Exchange

/-!
# Extending a map over the new piece, and a loop that is forgotten

Let `Y` be the union of closed sets `A` and `B`, and let `g : A → Z` be a map.  Near `A ∩ B` let `B`
be mapped to a space `V`, by a map `i`, and let `u : V → Z` be a map with `u ∘ i = g` on `A ∩ B`.
If `u` is homotopic to a constant map, then `g` extends to `Y`: `exists_extension_of_homotopy`.
On `B` run through the homotopy, from `A ∩ B` outwards, and be constant on the rest.

In the application `Y` is the space after the exchange, `V` is a compact neighbourhood of the old
piece, and `u` is a map of the old space to the new one; `V` has to be compact because the homotopy
comes from `nullhomotopic_of_loops`.  (In `Exchange.lean` the letter `V` stands for the infinite
cyclic covering of a neighbourhood of the old piece.)  A loop of `V` that lies in `A` is forgotten
by the extension, because `u` forgets it: `map_homotopic_refl_of_extension`.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Set Topology
open scoped unitInterval

section SelfMap

variable {Y V Z : Type*} [TopologicalSpace Y] [TopologicalSpace V] [TopologicalSpace Z]
  {A B O : Set Y}

/-- **Extension by a null-homotopy.**  The values on `B` are values of the homotopy, or `z`. -/
theorem exists_extension_of_homotopy [NormalSpace Y] (hA : IsClosed A) (hB : IsClosed B)
    (hAB : A ∪ B = univ) (hO : IsOpen O) (hABO : A ∩ B ⊆ O) {g : Y → Z} (hg : ContinuousOn g A)
    {i : Y → V} (hi : ContinuousOn i (O ∩ B)) {u : C(V, Z)} (hu : ∀ y ∈ A ∩ B, u (i y) = g y)
    {z : Z} (H : u.Homotopy (ContinuousMap.const V z)) :
    ∃ f : C(Y, Z), (∀ y ∈ A, f y = g y) ∧ ∀ y ∈ B, f y = z ∨ ∃ q, f y = H q := by
  classical
  obtain ⟨τ, U, -, hU, h0, h1⟩ := exists_bump hO (hA.inter hB) hABO
  -- the bump function with values in the interval
  let s : Y → I := fun y ↦ projIcc 0 1 zero_le_one (τ y)
  have hs : Continuous s := continuous_projIcc.comp τ.continuous
  have hs0 : ∀ y ∈ U, s y = 0 := fun y hy ↦
    (congrArg (projIcc 0 1 zero_le_one) (h0 y hy)).trans (projIcc_left zero_le_one)
  have hs1 : ∀ y, y ∉ O → ∀ᶠ y' in 𝓝 y, s y' = 1 := by
    intro y hy
    filter_upwards [h1 y hy] with y' hy'
    exact (congrArg (projIcc 0 1 zero_le_one) hy').trans (projIcc_right zero_le_one)
  -- the map on `B`
  let b : Y → Z := fun y ↦ if y ∈ O then H (s y, i y) else z
  have hbO : ∀ y ∈ O, b y = H (s y, i y) := fun y hy ↦ if_pos hy
  have hb1 : ∀ y, s y = 1 → b y = z := by
    intro y hy
    by_cases hyO : y ∈ O
    · rw [hbO y hyO, hy]
      exact H.apply_one (i y)
    · exact if_neg hyO
  have hb : ContinuousOn b B := by
    intro y hy
    by_cases hyO : y ∈ O
    · have h2 : ContinuousWithinAt i B y := (hi y ⟨hyO, hy⟩).mono_of_mem_nhdsWithin
        (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hyO)) self_mem_nhdsWithin)
      have h3 : ContinuousWithinAt (fun y ↦ (s y, i y)) B y := hs.continuousWithinAt.prodMk h2
      have h4 := (map_continuous H).continuousAt.comp_continuousWithinAt h3
      have h5 : ∀ᶠ y' in 𝓝[B] y, b y' = H (s y', i y') :=
        mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (hO.mem_nhds hyO) hbO)
      exact h4.congr_of_eventuallyEq_of_mem h5 hy
    · have h2 : ∀ᶠ y' in 𝓝[B] y, b y' = z :=
        mem_nhdsWithin_of_mem_nhds ((hs1 y hyO).mono hb1)
      have h3 : ContinuousWithinAt (fun _ : Y ↦ z) B y := continuousWithinAt_const
      exact h3.congr_of_eventuallyEq_of_mem h2 hy
  -- glue
  let f : Y → Z := fun y ↦ if y ∈ A then g y else b y
  have hfA : ∀ y ∈ A, f y = g y := fun y hy ↦ if_pos hy
  have hfB : ∀ y ∈ B, f y = b y := by
    intro y hy
    by_cases hyA : y ∈ A
    · rw [hfA y hyA, hbO y (hABO ⟨hyA, hy⟩), hs0 y (hU ⟨hyA, hy⟩), ← hu y ⟨hyA, hy⟩]
      exact (H.apply_zero (i y)).symm
    · exact if_neg hyA
  have h2 : ContinuousOn f (A ∪ B) :=
    ContinuousOn.union_of_isClosed (hg.congr hfA) (hb.congr hfB) hA hB
  rw [hAB] at h2
  refine ⟨⟨f, continuousOn_univ.mp h2⟩, hfA, fun y hy ↦ ?_⟩
  change f y = z ∨ ∃ q, f y = H q
  rw [hfB y hy]
  by_cases hyO : y ∈ O
  · exact Or.inr ⟨(s y, i y), hbO y hyO⟩
  · exact Or.inl (if_neg hyO)

/-- **A loop that is forgotten.**  Let `γ` be a loop in `A`, and `δ` a loop in `V` with
`g ∘ γ = u ∘ δ`.  If `u` makes `δ` contractible, then every extension of `g` makes `γ`
contractible. -/
theorem map_homotopic_refl_of_extension {g : Y → Z} {u : C(V, Z)} {f : C(Y, Z)}
    (hf : ∀ y ∈ A, f y = g y) {y : Y} {v : V} (γ : Path y y) (δ : Path v v) (hγ : ∀ t, γ t ∈ A)
    (hδ : ∀ t, u (δ t) = g (γ t)) (hu : (δ.map u.continuous).Homotopic (Path.refl (u v))) :
    (γ.map f.continuous).Homotopic (Path.refl (f y)) := by
  have h1 : ∀ t, f (γ t) = u (δ t) := fun t ↦ (hf _ (hγ t)).trans (hδ t).symm
  have h2 : f y = u v := by
    have h3 := h1 0
    rwa [γ.source, δ.source] at h3
  have h4 : γ.map f.continuous = (δ.map u.continuous).cast h2 h2 :=
    Path.ext (funext h1)
  have h5 : Path.refl (f y) = (Path.refl (u v)).cast h2 h2 := Path.ext (funext fun _ ↦ h2)
  rw [h4, h5]
  exact hu.pathCast h2 h2

end SelfMap

end AsphericalHopfQuestion.Aspherical
