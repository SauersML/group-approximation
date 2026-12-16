/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/Sofic/NullMonoidSofic.lean` in the repository SauersML/group-approximation.
-/
module

public import KambitesQuestion54.Lamps
public import KambitesQuestion54.Monoids
public import KambitesQuestion54.Mostly
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Finset.Preimage
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# The monoid with trivial products of non-units is sofic

Let `Γ` be a subgroup of a residually finite group `G` such that every finite subset of `Γ` lies in a finite
subgroup of `Γ`, and let `P` be a submonoid of a residually finite group. Then the monoid `NullMonoid G P (G ⧸ Γ)`
is sofic (`NullMonoid.isSoficMonoid`).

A finite model consists of many copies of a finite quotient `G'` of `G`, and of a small rest: a finite quotient
`H'` of the group around `P`, the cosets of the image of a finite subgroup of `Γ` in `G'`, and one more point.
The products are exact at the points of the copies of `G'`.
-/

@[expose] public section

set_option autoImplicit false

namespace KambitesQuestion54

namespace NullMonoid

section Model

variable {G P G' H' : Type} [Group G] [Monoid P] [Group G'] [Group H'] {Γ : Subgroup G}
variable {L : ℕ}

/-- The finite model. -/
abbrev Model (G' H' : Type) [Group G'] (Γ' : Subgroup G') (L : ℕ) : Type :=
  (G' × Fin L) ⊕ (H' ⊕ Option (G' ⧸ Γ'))

/-- The maps on the finite model. -/
noncomputable def modelAct (π : G →* G') (θ : P →* H') (Γ' : Subgroup G') :
    NullMonoid G P (G ⧸ Γ) → Model G' H' Γ' L → Model G' H' Γ' L
  | unit g, .inl (y, l) => .inl (π g * y, l)
  | unit _, .inr z => .inr z
  | comp p, .inl _ => .inr (.inl (θ p))
  | comp p, .inr (.inl b) => .inr (.inl (θ p * b))
  | comp _, .inr (.inr _) => .inr (.inr none)
  | pt x, .inl (y, _) => .inr (.inr (some (QuotientGroup.mk (y⁻¹ * π x.out))))
  | pt _, .inr _ => .inr (.inr none)
  | zero, _ => .inr (.inr none)

variable (π : G →* G') (θ : P →* H') (Γ' : Subgroup G')

theorem modelAct_one (z : Model G' H' Γ' L) :
    modelAct (Γ := Γ) π θ Γ' (1 : NullMonoid G P (G ⧸ Γ)) z = z := by
  rcases z with ⟨y, l⟩ | z
  · show (Sum.inl (π 1 * y, l) : Model G' H' Γ' L) = Sum.inl (y, l)
    rw [map_one, one_mul]
  · rfl

/-- The products are exact at the points of the copies of `G'`, provided that `Γ'` contains the
images of the elements that compare the chosen representatives. -/
theorem modelAct_mul (s t : NullMonoid G P (G ⧸ Γ)) (y : G') (l : Fin L)
    (hΓ' : ∀ (g : G) (x : G ⧸ Γ), s = pt x → t = unit g →
      π ((g⁻¹ * x.out)⁻¹ * (g⁻¹ • x).out) ∈ Γ') :
    modelAct π θ Γ' s (modelAct π θ Γ' t (.inl (y, l))) =
      modelAct π θ Γ' (s * t) (Sum.inl (y, l) : Model G' H' Γ' L) := by
  rcases s with g | p | x | _ <;> rcases t with h | q | z | _
  · show (Sum.inl (π g * (π h * y), l) : Model G' H' Γ' L) = Sum.inl (π (g * h) * y, l)
    rw [map_mul, mul_assoc]
  · rfl
  · rfl
  · rfl
  · rfl
  · show (Sum.inr (Sum.inl (θ p * θ q)) : Model G' H' Γ' L) = Sum.inr (Sum.inl (θ (p * q)))
    rw [map_mul]
  · rfl
  · rfl
  · show (Sum.inr (Sum.inr (some (QuotientGroup.mk ((π h * y)⁻¹ * π x.out)))) :
        Model G' H' Γ' L) =
      Sum.inr (Sum.inr (some (QuotientGroup.mk (y⁻¹ * π (h⁻¹ • x).out))))
    have hmem := hΓ' h x rfl rfl
    have hcos : (QuotientGroup.mk ((π h * y)⁻¹ * π x.out) : G' ⧸ Γ') =
        QuotientGroup.mk (y⁻¹ * π (h⁻¹ • x).out) := by
      rw [QuotientGroup.eq]
      have hcalc : ((π h * y)⁻¹ * π x.out)⁻¹ * (y⁻¹ * π (h⁻¹ • x).out) =
          π ((h⁻¹ * x.out)⁻¹ * (h⁻¹ • x).out) := by
        rw [map_mul, map_inv, map_mul, map_inv]
        group
      rw [hcalc]
      exact hmem
    rw [hcos]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- Different elements have different values at the points of the copies of `G'`, provided that the
finite quotients separate them. -/
theorem modelAct_ne (s t : NullMonoid G P (G ⧸ Γ)) (hst : s ≠ t) (y : G') (l : Fin L)
    (h1 : ∀ g h : G, s = unit g → t = unit h → π g ≠ π h)
    (h2 : ∀ p q : P, s = comp p → t = comp q → θ p ≠ θ q)
    (h3 : ∀ x z : G ⧸ Γ, s = pt x → t = pt z → (π x.out)⁻¹ * π z.out ∉ Γ') :
    modelAct π θ Γ' s (Sum.inl (y, l) : Model G' H' Γ' L) ≠ modelAct π θ Γ' t (.inl (y, l)) := by
  intro h
  rcases s with g | p | x | _ <;> rcases t with g' | p' | x' | _
  · have h' : (Sum.inl (π g * y, l) : Model G' H' Γ' L) = Sum.inl (π g' * y, l) := h
    exact h1 g g' rfl rfl (mul_right_cancel (congrArg Prod.fst (Sum.inl.inj h')))
  · exact Sum.inl_ne_inr h
  · exact Sum.inl_ne_inr h
  · exact Sum.inl_ne_inr h
  · exact Sum.inr_ne_inl h
  · have h' : (Sum.inr (Sum.inl (θ p)) : Model G' H' Γ' L) = Sum.inr (Sum.inl (θ p')) := h
    exact h2 p p' rfl rfl (Sum.inl.inj (Sum.inr.inj h'))
  · have h' : (Sum.inr (Sum.inl (θ p)) : Model G' H' Γ' L) =
        Sum.inr (Sum.inr (some (QuotientGroup.mk (y⁻¹ * π x'.out)))) := h
    exact Sum.inl_ne_inr (Sum.inr.inj h')
  · have h' : (Sum.inr (Sum.inl (θ p)) : Model G' H' Γ' L) = Sum.inr (Sum.inr none) := h
    exact Sum.inl_ne_inr (Sum.inr.inj h')
  · exact Sum.inr_ne_inl h
  · have h' : (Sum.inr (Sum.inr (some (QuotientGroup.mk (y⁻¹ * π x.out)))) : Model G' H' Γ' L) =
        Sum.inr (Sum.inl (θ p')) := h
    exact Sum.inr_ne_inl (Sum.inr.inj h')
  · have h' : (Sum.inr (Sum.inr (some (QuotientGroup.mk (y⁻¹ * π x.out)))) : Model G' H' Γ' L) =
        Sum.inr (Sum.inr (some (QuotientGroup.mk (y⁻¹ * π x'.out)))) := h
    have hcos : (QuotientGroup.mk (y⁻¹ * π x.out) : G' ⧸ Γ') =
        QuotientGroup.mk (y⁻¹ * π x'.out) := Option.some.inj (Sum.inr.inj (Sum.inr.inj h'))
    rw [QuotientGroup.eq] at hcos
    refine h3 x x' rfl rfl ?_
    have hcalc : (y⁻¹ * π x.out)⁻¹ * (y⁻¹ * π x'.out) = (π x.out)⁻¹ * π x'.out := by group
    rw [hcalc] at hcos
    exact hcos
  · have h' : (Sum.inr (Sum.inr (some (QuotientGroup.mk (y⁻¹ * π x.out)))) : Model G' H' Γ' L) =
        Sum.inr (Sum.inr none) := h
    exact Option.some_ne_none _ (Sum.inr.inj (Sum.inr.inj h'))
  · exact Sum.inr_ne_inl h
  · have h' : (Sum.inr (Sum.inr none) : Model G' H' Γ' L) = Sum.inr (Sum.inl (θ p')) := h
    exact Sum.inr_ne_inl (Sum.inr.inj h')
  · have h' : (Sum.inr (Sum.inr none) : Model G' H' Γ' L) =
        Sum.inr (Sum.inr (some (QuotientGroup.mk (y⁻¹ * π x'.out)))) := h
    exact Option.some_ne_none _ (Sum.inr.inj (Sum.inr.inj h')).symm
  · exact hst rfl

end Model

/-- A property of all points in many copies of a set holds mostly, if there are enough copies. -/
theorem mostly_of_forall_inl {A B : Type} [Finite A] [Nonempty A] [Finite B] {L : ℕ} {ε : ℝ}
    (hL : (Nat.card B : ℝ) ≤ ε * L) (hε : 0 ≤ ε) {p : (A × Fin L) ⊕ B → Prop}
    (h : ∀ (y : A) (l : Fin L), p (.inl (y, l))) : Mostly ε p := by
  have hsub : {z | ¬ p z} ⊆ Set.range (Sum.inr : B → (A × Fin L) ⊕ B) := by
    rintro (⟨y, l⟩ | b) hz
    · exact absurd (h y l) hz
    · exact ⟨b, rfl⟩
  have hcard : {z | ¬ p z}.ncard ≤ Nat.card B := by
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans ?_
    rw [Set.ncard_univ]
  have hmain : (L : ℝ) ≤ Nat.card ((A × Fin L) ⊕ B) := by
    rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin L), Fintype.card_fin]
    have h1 : 1 ≤ Nat.card A := Nat.card_pos
    exact_mod_cast (Nat.le_mul_of_pos_left L h1).trans (Nat.le_add_right _ _)
  rw [Mostly]
  calc
    ({z | ¬ p z}.ncard : ℝ) ≤ Nat.card B := Nat.cast_le.mpr hcard
    _ ≤ ε * L := hL
    _ ≤ ε * Nat.card ((A × Fin L) ⊕ B) := mul_le_mul_of_nonneg_left hmain hε

/-- **The monoid with trivial products of non-units is sofic**, if `G` is residually finite, `Γ` is
locally finite, and `P` embeds in a residually finite group. -/
theorem isSoficMonoid {G P H : Type} [Group G] [Group.ResiduallyFinite G] [Monoid P] [Group H]
    [Group.ResiduallyFinite H] (v : P →* H) (hv : Function.Injective v) (Γ : Subgroup G)
    (hΓ : ∀ F : Finset G, (∀ g ∈ F, g ∈ Γ) →
      ∃ Γ₀ : Subgroup G, Finite ↥Γ₀ ∧ Γ₀ ≤ Γ ∧ ∀ g ∈ F, g ∈ Γ₀) :
    IsSoficMonoid (NullMonoid G P (G ⧸ Γ)) := by
  classical
  intro K ε hε
  have huinj : Function.Injective (unit : G → NullMonoid G P (G ⧸ Γ)) := fun _ _ h => unit.inj h
  have hcinj : Function.Injective (comp : P → NullMonoid G P (G ⧸ Γ)) := fun _ _ h => comp.inj h
  have hpinj : Function.Injective (pt : G ⧸ Γ → NullMonoid G P (G ⧸ Γ)) := fun _ _ h => pt.inj h
  obtain ⟨KG, hKG⟩ : ∃ KG : Finset G, ∀ g, (unit g : NullMonoid G P (G ⧸ Γ)) ∈ K → g ∈ KG :=
    ⟨K.preimage unit huinj.injOn, fun g hg => Finset.mem_preimage.mpr hg⟩
  obtain ⟨KP, hKP⟩ : ∃ KP : Finset P, ∀ p, (comp p : NullMonoid G P (G ⧸ Γ)) ∈ K → p ∈ KP :=
    ⟨K.preimage comp hcinj.injOn, fun p hp => Finset.mem_preimage.mpr hp⟩
  obtain ⟨KX, hKX⟩ : ∃ KX : Finset (G ⧸ Γ), ∀ x, (pt x : NullMonoid G P (G ⧸ Γ)) ∈ K → x ∈ KX :=
    ⟨K.preimage pt hpinj.injOn, fun x hx => Finset.mem_preimage.mpr hx⟩
  -- a finite subgroup of `Γ` that compares the representatives
  obtain ⟨Γ₀, hΓ₀fin, hΓ₀le, hΓ₀⟩ := hΓ
    ((KG ×ˢ KX).image fun q => (q.1⁻¹ * q.2.out)⁻¹ * (q.1⁻¹ • q.2).out) (by
      intro g hg
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hg
      refine QuotientGroup.eq.mp ?_
      rw [QuotientGroup.out_eq']
      show q.1⁻¹ • (QuotientGroup.mk q.2.out : G ⧸ Γ) = q.1⁻¹ • q.2
      rw [QuotientGroup.out_eq'])
  have : Fintype ↥Γ₀ := Fintype.ofFinite _
  -- a finite quotient of `G`
  obtain ⟨G', _, _, π, hπ⟩ := exists_finite_quotient_avoiding
    ((((Finset.univ : Finset ↥Γ₀) ×ˢ (KX ×ˢ KX)).image fun q =>
        (q.1 : G)⁻¹ * ((q.2.1.out)⁻¹ * q.2.2.out)).erase 1 ∪
      ((KG ×ˢ KG).image fun q => q.1⁻¹ * q.2).erase 1) (by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (Finset.mem_erase.mp hx).1
      · exact (Finset.mem_erase.mp hx).1)
  -- a finite quotient of `H`
  obtain ⟨H', _, _, ψ, hψ⟩ := exists_finite_quotient_avoiding
    (((KP ×ˢ KP).image fun q => (v q.1)⁻¹ * v q.2).erase 1)
    fun x hx => (Finset.mem_erase.mp hx).1
  obtain ⟨L, hL⟩ : ∃ L : ℕ,
      (Nat.card (H' ⊕ Option (G' ⧸ Γ₀.map π)) : ℝ) / ε ≤ L := exists_nat_ge _
  have hL' : (Nat.card (H' ⊕ Option (G' ⧸ Γ₀.map π)) : ℝ) ≤ ε * L := by
    rw [div_le_iff₀ hε, mul_comm] at hL
    exact hL
  have : Nonempty G' := ⟨1⟩
  refine ⟨Model G' H' (Γ₀.map π) L, inferInstance, ⟨.inr (.inr none)⟩,
    modelAct π (ψ.comp v) (Γ₀.map π), ⟨modelAct_one π (ψ.comp v) (Γ₀.map π), ?_, ?_⟩⟩
  · intro s hs t ht
    have : Nonempty (Model G' H' (Γ₀.map π) L) := ⟨.inr (.inr none)⟩
    refine Mostly.le_proportion (mostly_of_forall_inl hL' hε.le fun y l => ?_)
    refine modelAct_mul π (ψ.comp v) (Γ₀.map π) s t y l fun g x hsx htg => ?_
    rw [hsx] at hs
    rw [htg] at ht
    exact Subgroup.mem_map_of_mem π (hΓ₀ _
      (Finset.mem_image.mpr ⟨(g, x), Finset.mem_product.mpr ⟨hKG g ht, hKX x hs⟩, rfl⟩))
  · intro s hs t ht hst
    have : Nonempty (Model G' H' (Γ₀.map π) L) := ⟨.inr (.inr none)⟩
    refine Mostly.proportion_le (mostly_of_forall_inl hL' hε.le fun y l => ?_)
    refine modelAct_ne π (ψ.comp v) (Γ₀.map π) s t hst y l ?_ ?_ ?_
    · intro g h hsg hth hgh
      rw [hsg] at hs hst
      rw [hth] at ht hst
      refine hπ (g⁻¹ * h) (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, ?_⟩)) ?_
      · intro hone
        exact hst (congrArg unit (inv_mul_eq_one.mp hone))
      · exact Finset.mem_image.mpr ⟨(g, h), Finset.mem_product.mpr ⟨hKG g hs, hKG h ht⟩, rfl⟩
      · rw [map_mul, map_inv, hgh, inv_mul_cancel]
    · intro p q hsp htq hpq
      rw [hsp] at hs hst
      rw [htq] at ht hst
      refine hψ ((v p)⁻¹ * v q) (Finset.mem_erase.mpr ⟨?_, ?_⟩) ?_
      · intro hone
        exact hst (congrArg comp (hv (inv_mul_eq_one.mp hone)))
      · exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hKP p hs, hKP q ht⟩, rfl⟩
      · have hpq' : ψ (v p) = ψ (v q) := hpq
        rw [map_mul, map_inv, hpq', inv_mul_cancel]
    · intro x z hsx htz hmem
      rw [hsx] at hs hst
      rw [htz] at ht hst
      obtain ⟨γ, hγ, hγe⟩ := Subgroup.mem_map.mp hmem
      refine hπ (γ⁻¹ * (x.out⁻¹ * z.out)) (Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨?_, ?_⟩)) ?_
      · intro hone
        have hγ' : x.out⁻¹ * z.out ∈ Γ := by
          rw [← inv_mul_eq_one.mp hone]
          exact hΓ₀le hγ
        refine hst (congrArg pt ?_)
        have hcos := QuotientGroup.eq.mpr hγ'
        rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at hcos
        exact hcos
      · exact Finset.mem_image.mpr ⟨(⟨γ, hγ⟩, (x, z)), Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨hKX x hs, hKX z ht⟩⟩, rfl⟩
      · rw [map_mul, map_inv, hγe, map_mul, map_inv, inv_mul_cancel]

end NullMonoid

end KambitesQuestion54
