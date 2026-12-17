/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The definitions of the statement

The shared block below is the one of `Challenge.lean`, byte for byte. It defines the surface, the
properties that characterize the Loch Ness monster surface, the homeomorphisms that preserve the
orientation, and the mapping class group.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `LochNessFiniteQuotients/Challenge.lean` and `LochNessFiniteQuotients/Defs.lean`)

set_option autoImplicit false

namespace LochNessFiniteQuotients

open Set Filter Topology

/-! ### The surface -/

/-- **The surface**: the points `(z, w)` of `ℂ × ℂ` with `w ^ 2 = sin (π z)`. -/
abbrev Surface : Type := {q : ℂ × ℂ // q.2 ^ 2 = Complex.sin (Real.pi * q.1)}

/-- The coordinate `z` on the surface. -/
def zCoord (q : Surface) : ℂ := q.1.1

/-- The coordinate `w` on the surface. -/
def wCoord (q : Surface) : ℂ := q.1.2

open Classical in
/-- A holomorphic coordinate near `x`: it is `z` if `w ≠ 0` at `x`, and `w` if `w = 0` at `x`. -/
noncomputable def coord (x q : Surface) : ℂ := if wCoord x = 0 then wCoord q else zCoord q

/-! ### The Loch Ness monster surface -/

/-- Every point of `X` has a chart to an open part of the plane, and the changes of charts are
holomorphic. For a Hausdorff space with a countable basis this says that `X` is an orientable
surface without boundary. -/
def HasHolomorphicAtlas (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ A : Set (OpenPartialHomeomorph X ℂ), (∀ x, ∃ e ∈ A, x ∈ e.source) ∧
    ∀ e ∈ A, ∀ e' ∈ A,
      DifferentiableOn ℂ (fun v => e' (e.symm v)) (e.target ∩ e.symm ⁻¹' e'.source)

/-- Every compact set lies in a compact set whose complement is connected and not empty. For a
connected surface this says that it is not compact and has exactly one end. -/
def OneEnd (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ K : Set X, IsCompact K → ∃ K' : Set X, IsCompact K' ∧ K ⊆ K' ∧ IsConnected K'ᶜ

/-- For every `n` there are `n` disjoint simple closed curves whose union does not separate `X`. The
genus of a connected orientable surface is the largest number of such curves. -/
def InfiniteGenus (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ n : ℕ, ∃ c : Fin n → Metric.sphere (0 : ℂ) 1 → X,
    (∀ i, Continuous (c i) ∧ Function.Injective (c i)) ∧
      (∀ i j, i ≠ j → Disjoint (range (c i)) (range (c j))) ∧ IsConnected (⋃ i, range (c i))ᶜ

/-- **The properties that characterize the Loch Ness monster surface**: a connected orientable
surface without boundary, with one end and infinite genus. -/
structure IsLochNessMonster (X : Type*) [TopologicalSpace X] : Prop where
  hausdorff : T2Space X
  countableBasis : SecondCountableTopology X
  connected : ConnectedSpace X
  orientable : HasHolomorphicAtlas X
  oneEnd : OneEnd X
  infiniteGenus : InfiniteGenus X

/-! ### Homeomorphisms that preserve the orientation -/

/-- The curve `γ` avoids `0` and goes `k` times round `0`: it is `exp ∘ ℓ` for a continuous `ℓ` that
grows by `2πik`. -/
def Winds (γ : unitInterval → ℂ) (k : ℤ) : Prop :=
  ∃ ℓ : unitInterval → ℂ, Continuous ℓ ∧ (∀ s, Complex.exp (ℓ s) = γ s) ∧
    ℓ 1 - ℓ 0 = k * (2 * Real.pi * Complex.I)

/-- `f` keeps the winding numbers of all small closed curves around `x`: there is a neighbourhood
`U` of `x` such that a closed curve in `U` without `x` that goes `k` times round `x` is mapped to a
curve that goes `k` times round `f x`. -/
def KeepsWinding (f : Surface → Surface) (x : Surface) : Prop :=
  ∃ U ∈ 𝓝 x, ∀ γ : unitInterval → Surface, Continuous γ → (∀ s, γ s ∈ U ∧ γ s ≠ x) → γ 0 = γ 1 →
    ∀ k, Winds (fun s => coord x (γ s) - coord x x) k →
      Winds (fun s => coord (f x) (f (γ s)) - coord (f x) (f x)) k

theorem keepsWinding_id (x : Surface) : KeepsWinding id x :=
  ⟨univ, univ_mem, fun _ _ _ _ _ hk => hk⟩

theorem KeepsWinding.comp {f g : Surface ≃ₜ Surface} {x : Surface} (hg : KeepsWinding g (f x))
    (hf : KeepsWinding f x) : KeepsWinding (g * f : Surface ≃ₜ Surface) x := by
  obtain ⟨U, hU, h1⟩ := hf
  obtain ⟨V, hV, h2⟩ := hg
  refine ⟨U ∩ f ⁻¹' V, inter_mem hU (f.continuous.continuousAt hV), fun γ hγ hs hc k hk => ?_⟩
  exact h2 (fun s => f (γ s)) (f.continuous.comp hγ)
    (fun s => ⟨(hs s).1.2, fun h => (hs s).2 (f.injective h)⟩) (congrArg f hc) k
    (h1 γ hγ (fun s => ⟨(hs s).1.1, (hs s).2⟩) hc k hk)

/-- **The homeomorphisms that preserve the orientation**: they and their inverses keep the winding
numbers of all small closed curves around every point. The condition on the inverse is no extra
assumption: it follows from the one on `h`, and it makes clear at once that this is a group. -/
def orientationPreserving : Subgroup (Surface ≃ₜ Surface) where
  carrier := {h | ∀ x, KeepsWinding h x ∧ KeepsWinding h.symm x}
  one_mem' := fun x => ⟨keepsWinding_id x, keepsWinding_id x⟩
  mul_mem' := fun {g h} hg hh x =>
    ⟨(hg (h x)).1.comp (hh x).1,
      KeepsWinding.comp (f := g.symm) (g := h.symm) (hh (g.symm x)).2 (hg x).2⟩
  inv_mem' := fun {_} hh x => ⟨(hh x).2, (hh x).1⟩

/-! ### Isotopy and compact support -/

/-- **The homeomorphisms that are isotopic to the identity**: there is a continuous family `F t` of
homeomorphisms, for `t` in `[0, 1]`, that begins with the identity and ends with `h`. -/
def isotopicToId (X : Type*) [TopologicalSpace X] : Subgroup (X ≃ₜ X) where
  carrier := {h | ∃ F : unitInterval → (X ≃ₜ X),
    Continuous (fun q : unitInterval × X => F q.1 q.2) ∧ F 0 = 1 ∧ F 1 = h}
  one_mem' := ⟨fun _ => 1, continuous_snd, rfl, rfl⟩
  mul_mem' := by
    rintro g h ⟨F, hF, F0, F1⟩ ⟨G, hG, G0, G1⟩
    refine ⟨fun t => F t * G t, hF.comp (continuous_fst.prodMk hG), ?_, ?_⟩
    · change F 0 * G 0 = 1
      rw [F0, G0, one_mul]
    · change F 1 * G 1 = g * h
      rw [F1, G1]
  inv_mem' := by
    rintro h ⟨F, hF, F0, F1⟩
    refine ⟨fun t => h⁻¹ * F (unitInterval.symm t), ?_, ?_, ?_⟩
    · exact h.symm.continuous.comp
        (hF.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))
    · change h⁻¹ * F (unitInterval.symm 0) = 1
      rw [unitInterval.symm_zero, F1, inv_mul_cancel]
    · change h⁻¹ * F (unitInterval.symm 1) = h⁻¹
      rw [unitInterval.symm_one, F0, mul_one]

instance isotopicToId_normal (X : Type*) [TopologicalSpace X] : (isotopicToId X).Normal where
  conj_mem := by
    rintro h ⟨F, hF, F0, F1⟩ g
    refine ⟨fun t => g * F t * g⁻¹, ?_, ?_, ?_⟩
    · exact g.continuous.comp
        (hF.comp (continuous_fst.prodMk (g.symm.continuous.comp continuous_snd)))
    · change g * F 0 * g⁻¹ = 1
      rw [F0, mul_one, mul_inv_cancel]
    · change g * F 1 * g⁻¹ = g * h * g⁻¹
      rw [F1]

/-- The homeomorphisms that are the identity outside a compact set. -/
def compactSupport (X : Type*) [TopologicalSpace X] : Subgroup (X ≃ₜ X) where
  carrier := {h | ∃ K : Set X, IsCompact K ∧ ∀ x, x ∉ K → h x = x}
  one_mem' := ⟨∅, isCompact_empty, fun _ _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨K, hK, hg⟩ ⟨K', hK', hh⟩
    refine ⟨K ∪ K', hK.union hK', fun x hx => ?_⟩
    change g (h x) = x
    rw [hh x fun hx' => hx (Or.inr hx'), hg x fun hx' => hx (Or.inl hx')]
  inv_mem' := by
    rintro g ⟨K, hK, hg⟩
    refine ⟨K, hK, fun x hx => ?_⟩
    change g.symm x = x
    rw [Homeomorph.symm_apply_eq, hg x hx]

/-- **The mapping class group of the surface**: the homeomorphisms that preserve the orientation,
up to isotopy. -/
abbrev MappingClassGroup : Type :=
  orientationPreserving ⧸ (isotopicToId Surface).subgroupOf orientationPreserving

-- END SHARED BLOCK

end LochNessFiniteQuotients
