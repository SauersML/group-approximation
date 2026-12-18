/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Couplings.Compose
public import HyperbolicLatticeCouplings.Taut.Couplings.Unique

/-!
# The homomorphism of a group that is measure equivalent to `Γ`

Let `Ω` be a coupling of `Γ` and `Λ`. Two copies of `Ω`, divided by `Λ`, are a self-coupling of `Γ`.
If it has an equivariant map to `G`, and `G` is strongly ICC relative to `Γ`, then this map splits
as `(ω₁, ω₂) ↦ Ψ ω₁ * Ψ' ω₂`, and `Λ` acts on `Ψ` by a homomorphism `ρ : Λ →* G` (`exists_hom`).
This is the first half of Theorem 2.5 of U. Bader, A. Furman and R. Sauer, arXiv:1006.5193.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace HyperbolicLatticeCouplings.Lib.Taut.Couplings

universe u

/-- An equivariant map from two copies of the coupling is a cocycle: `F (x, y) = F (x, w) F (w, y)`
for almost all `w`, `x`, `y`. -/
theorem cocycle_of_equivariant {Γ Λ G Ω : Type*} [Group Γ] [Countable Γ] [Group Λ] [Countable Λ]
    [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] {ι : Γ →* G}
    (hICC : StronglyICC ι) [MeasurableSpace Ω] [MulAction (Γ × Λ) Ω] {m : Measure Ω} {Y X : Set Ω}
    (h : StrictCoupling Γ Λ m Y X) {F : Ω × Ω → G} (hF : Measurable F)
    (hFe : ∀ (a c : Γ) (l : Λ), ∀ᵐ p ∂m.prod m,
      F ((a, l) • p.1, (c, l) • p.2) = ι a * F p * (ι c)⁻¹) :
    ∀ᵐ z ∂m.prod (m.prod m), F z.2 = F (z.2.1, z.1) * F (z.1, z.2.2) := by
  haveI := h.sigmaFinite
  letI act : MulAction ((Γ × Γ) × Λ) (Ω × (Ω × Ω)) :=
    { smul := fun k z =>
        ((k.1.2, k.2) • z.1, ((k.1.1, k.2) • z.2.1, ((1 : Γ), k.2) • z.2.2))
      one_smul := fun z => Prod.ext (one_smul (Γ × Λ) z.1)
        (Prod.ext (one_smul (Γ × Λ) z.2.1) (one_smul (Γ × Λ) z.2.2))
      mul_smul := fun k k' z => Prod.ext (mul_smul (k.1.2, k.2) (k'.1.2, k'.2) z.1)
        (Prod.ext (mul_smul (k.1.1, k.2) (k'.1.1, k'.2) z.2.1) (by
          change ((1 : Γ), k.2 * k'.2) • z.2.2 = ((1 : Γ), k.2) • ((1 : Γ), k'.2) • z.2.2
          rw [smul_smul, Prod.mk_mul_mk, one_mul])) }
  have hone : ∀ ω : Ω, ((1 : Γ), (1 : Λ)) • ω = ω := fun ω => one_smul (Γ × Λ) ω
  have q₁ : QuasiMeasurePreserving (fun z : Ω × (Ω × Ω) => (z.2.1, z.1))
      (m.prod (m.prod m)) (m.prod m) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.comp
      (MeasureTheory.QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id m)
        Measure.quasiMeasurePreserving_fst)
  have q₂ : QuasiMeasurePreserving (fun z : Ω × (Ω × Ω) => (z.1, z.2.2))
      (m.prod (m.prod m)) (m.prod m) :=
    MeasureTheory.QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id m)
      Measure.quasiMeasurePreserving_snd
  have q₃ : QuasiMeasurePreserving (fun z : Ω × (Ω × Ω) => z.2)
      (m.prod (m.prod m)) (m.prod m) := Measure.quasiMeasurePreserving_snd
  have r₁ : Measurable fun z : Ω × (Ω × Ω) => (z.2.1, z.1) :=
    (measurable_fst.comp measurable_snd).prodMk measurable_fst
  have r₂ : Measurable fun z : Ω × (Ω × Ω) => (z.1, z.2.2) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have key : ∀ᵐ z ∂m.prod (m.prod m), (F z.2)⁻¹ * (F (z.2.1, z.1) * F (z.1, z.2.2)) = 1 := by
    refine ae_eq_one_of_conj hICC (K := (Γ × Γ) × Λ)
      (fun k => (h.mp (k.1.2, k.2)).prod ((h.mp (k.1.1, k.2)).prod (h.mp (1, k.2))))
      (W := Y ×ˢ (Y ×ˢ X)) (h.measY.prod (h.measY.prod h.measX)) ?_
      (Filter.Eventually.of_forall fun z => ?_)
      (t := fun c z => (z.1, (z.2.1, (c, (1 : Λ)) • z.2.2)))
      (fun c => (MeasurePreserving.id m).prod ((MeasurePreserving.id m).prod (h.mp (c, 1))))
      (fun c k z => ?_)
      ((hF.comp measurable_snd).inv.mul ((hF.comp r₁).mul (hF.comp r₂)))
      (fun k => ?_) fun c => ?_
    · rw [Measure.prod_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top h.finY (ENNReal.mul_ne_top h.finY h.finX)
    · obtain ⟨l, hl, hlu⟩ := h.domX z.2.2
      obtain ⟨a, ha, hau⟩ := h.domY (((1 : Γ), l) • z.2.1)
      obtain ⟨b, hb, hbu⟩ := h.domY (((1 : Γ), l) • z.1)
      have e : ∀ (a' : Γ) (ω : Ω), (a', (1 : Λ)) • ((1 : Γ), l) • ω = (a', l) • ω := fun a' ω => by
        rw [smul_smul, Prod.mk_mul_mk, mul_one, one_mul]
      refine ⟨((a, b), l), ⟨?_, ?_, hl⟩, ?_⟩
      · change (b, l) • z.1 ∈ Y
        rw [← e]
        exact hb
      · change (a, l) • z.2.1 ∈ Y
        rw [← e]
        exact ha
      · rintro ⟨⟨a', b'⟩, l'⟩ ⟨h1, h2, h3⟩
        have hl' : l' = l := hlu l' h3
        have h1' : (b', l') • z.1 ∈ Y := h1
        have h2' : (a', l') • z.2.1 ∈ Y := h2
        rw [hl'] at h1' h2'
        have hb' : b' = b := hbu b' (by
          change (b', (1 : Λ)) • ((1 : Γ), l) • z.1 ∈ Y
          rw [e]
          exact h1')
        have ha' : a' = a := hau a' (by
          change (a', (1 : Λ)) • ((1 : Γ), l) • z.2.1 ∈ Y
          rw [e]
          exact h2')
        rw [hl', ha', hb']
    · change (_, (_, (c, (1 : Λ)) • ((1 : Γ), k.2) • z.2.2)) =
        (_, (_, ((1 : Γ), k.2) • (c, (1 : Λ)) • z.2.2))
      rw [smul_smul, smul_smul, Prod.mk_mul_mk, Prod.mk_mul_mk, one_mul, mul_one, one_mul, mul_one]
      rfl
    · filter_upwards [q₃.ae (hFe k.1.1 1 k.2), q₁.ae (hFe k.1.1 k.1.2 k.2),
        q₂.ae (hFe k.1.2 1 k.2)] with z a b c
      have a' : F ((k.1.1, k.2) • z.2.1, ((1 : Γ), k.2) • z.2.2) =
        ι k.1.1 * F z.2 * (ι 1)⁻¹ := a
      have b' : F ((k.1.1, k.2) • z.2.1, (k.1.2, k.2) • z.1) =
        ι k.1.1 * F (z.2.1, z.1) * (ι k.1.2)⁻¹ := b
      have c' : F ((k.1.2, k.2) • z.1, ((1 : Γ), k.2) • z.2.2) =
        ι k.1.2 * F (z.1, z.2.2) * (ι 1)⁻¹ := c
      change (F ((k.1.1, k.2) • z.2.1, ((1 : Γ), k.2) • z.2.2))⁻¹ *
        (F ((k.1.1, k.2) • z.2.1, (k.1.2, k.2) • z.1) *
          F ((k.1.2, k.2) • z.1, ((1 : Γ), k.2) • z.2.2)) = _
      rw [a', b', c', map_one]
      group
    · filter_upwards [q₃.ae (hFe 1 c 1), q₂.ae (hFe 1 c 1)] with z a b
      have a' : F (((1 : Γ), (1 : Λ)) • z.2.1, (c, (1 : Λ)) • z.2.2) =
        ι 1 * F z.2 * (ι c)⁻¹ := a
      have b' : F (((1 : Γ), (1 : Λ)) • z.1, (c, (1 : Λ)) • z.2.2) =
        ι 1 * F (z.1, z.2.2) * (ι c)⁻¹ := b
      rw [hone, map_one, one_mul] at a' b'
      change (F (z.2.1, (c, (1 : Λ)) • z.2.2))⁻¹ *
        (F (z.2.1, z.1) * F (z.1, (c, (1 : Λ)) • z.2.2)) = _
      rw [a', b']
      group
  filter_upwards [key] with z hz
  exact inv_mul_eq_one.1 hz

/-- **The homomorphism.** `ρ` and `Ψ` for a coupling of `Γ` with another countable group `Λ`. -/
theorem exists_hom {Γ G Ω : Type u} {Λ : Type*} [Group Γ] [Countable Γ] [Group Λ] [Countable Λ]
    [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] {ι : Γ →* G}
    (hICC : StronglyICC ι) (hT : CouplingsTaut ι) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MulAction (Γ × Λ) Ω] {m : Measure Ω} {Y X : Set Ω} (h : StrictCoupling Γ Λ m Y X) :
    ∃ (ρ : Λ →* G) (Ψ : Ω → G), Measurable Ψ ∧
      ∀ (a : Γ) (l : Λ), ∀ᵐ ω ∂m, Ψ ((a, l) • ω) = ι a * Ψ ω * (ρ l)⁻¹ := by
  haveI := h.sigmaFinite
  haveI : (ae m).NeBot := ae_neBot.2 h.ne_zero
  obtain ⟨S, _, _, _, M, r, hMc, hr, hrq⟩ := h.comp h
  obtain ⟨Φ, hΦ⟩ := hT S M hMc
  obtain ⟨F, hF, hFe⟩ : ∃ F : Ω × Ω → G, Measurable F ∧ ∀ (a c : Γ) (l : Λ), ∀ᵐ p ∂m.prod m,
      F ((a, l) • p.1, (c, l) • p.2) = ι a * F p * (ι c)⁻¹ := by
    -- `r` is only almost everywhere measurable, so take a measurable map that agrees with it
    obtain ⟨r₀, hr₀, hrr⟩ : ∃ r₀ : Ω × Ω → S, Measurable r₀ ∧ ∀ᵐ p ∂m.prod m, r p = r₀ p :=
      ⟨_, hrq.aemeasurable.measurable_mk, hrq.aemeasurable.ae_eq_mk.eventually⟩
    refine ⟨fun p => Φ (r₀ p), hΦ.measurable.comp hr₀, fun a c l => ?_⟩
    have hq := ((h.mp (a, l)).prod (h.mp (c, l))).quasiMeasurePreserving
    filter_upwards [hrq.ae (hΦ.equivariant a c), hrr, hq.ae hrr] with p hp h1 h2
    have h3 : r ((a, l) • p.1, (c, l) • p.2) = r₀ ((a, l) • p.1, (c, l) • p.2) := h2
    change Φ (r₀ ((a, l) • p.1, (c, l) • p.2)) = ι a * Φ (r₀ p) * (ι c)⁻¹
    rw [← h3, ← h1, hr]
    exact hp
  have hone : ∀ ω : Ω, ((1 : Γ), (1 : Λ)) • ω = ω := fun ω => one_smul (Γ × Λ) ω
  -- choose the point `w`
  have h1 : ∀ᵐ w ∂m, ∀ᵐ p ∂m.prod m, F p = F (p.1, w) * F (w, p.2) :=
    Measure.ae_ae_of_ae_prod (cocycle_of_equivariant hICC h hF hFe)
  have h2 : ∀ᵐ w ∂m, ∀ a : Γ, ∀ᵐ x ∂m, F ((a, (1 : Λ)) • x, w) = ι a * F (x, w) := by
    rw [ae_all_iff]
    intro a
    have h3 : ∀ᵐ p ∂m.prod m, F ((a, (1 : Λ)) • p.2, p.1) = ι a * F (p.2, p.1) := by
      filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae (hFe a 1 1)]
        with p hp
      have hp' : F ((a, (1 : Λ)) • p.2, ((1 : Γ), (1 : Λ)) • p.1) =
        ι a * F (p.2, p.1) * (ι 1)⁻¹ := hp
      rwa [hone, map_one, inv_one, mul_one] at hp'
    exact Measure.ae_ae_of_ae_prod h3
  obtain ⟨w, hw1, hw2⟩ := (h1.and h2).exists
  -- `Λ` changes `Ψ` by a constant
  have h4 : ∀ l : Λ, ∃ c : G, ∀ᵐ x ∂m, F (((1 : Γ), l) • x, w) = F (x, w) * c⁻¹ := by
    intro l
    have h5 : ∀ᵐ p ∂m.prod m, F (((1 : Γ), l) • p.2, w) * F (w, ((1 : Γ), l) • p.1) =
        F (p.2, w) * F (w, p.1) := by
      have h6 : ∀ᵐ p ∂m.prod m, F (((1 : Γ), l) • p.1, w) * F (w, ((1 : Γ), l) • p.2) =
          F (p.1, w) * F (w, p.2) := by
        filter_upwards [((h.mp (1, l)).prod (h.mp (1, l))).quasiMeasurePreserving.ae hw1,
          hFe 1 1 l, hw1] with p a b c
        have a' : F (((1 : Γ), l) • p.1, ((1 : Γ), l) • p.2) =
          F (((1 : Γ), l) • p.1, w) * F (w, ((1 : Γ), l) • p.2) := a
        rw [← a', b, c, map_one, one_mul, inv_one, mul_one]
      exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h6
    obtain ⟨y, hy⟩ := (Measure.ae_ae_of_ae_prod h5).exists
    refine ⟨F (w, ((1 : Γ), l) • y) * (F (w, y))⁻¹, ?_⟩
    filter_upwards [hy] with x hx
    have hx' : F (((1 : Γ), l) • x, w) * F (w, ((1 : Γ), l) • y) = F (x, w) * F (w, y) := hx
    rw [mul_inv_rev, inv_inv, ← mul_assoc, ← hx', mul_inv_cancel_right]
  choose ρ₀ hρ₀ using h4
  have hmul : ∀ a b : Λ, ρ₀ (a * b) = ρ₀ a * ρ₀ b := by
    intro a b
    obtain ⟨x, e1, e2, e3⟩ := ((hρ₀ (a * b)).and
      (((h.mp (1, b)).quasiMeasurePreserving.ae (hρ₀ a)).and (hρ₀ b))).exists
    have e2' : F (((1 : Γ), a) • ((1 : Γ), b) • x, w) = F (((1 : Γ), b) • x, w) * (ρ₀ a)⁻¹ := e2
    have e : ((1 : Γ), a * b) • x = ((1 : Γ), a) • ((1 : Γ), b) • x := by
      rw [smul_smul, Prod.mk_mul_mk, one_mul]
    rw [e, e2', e3, mul_assoc, ← mul_inv_rev] at e1
    exact (inv_injective (mul_left_cancel e1)).symm
  refine ⟨MonoidHom.mk' ρ₀ hmul, fun x => F (x, w), hF.comp measurable_prodMk_right, fun a l => ?_⟩
  filter_upwards [(h.mp (1, l)).quasiMeasurePreserving.ae (hw2 a), hρ₀ l] with x e1 e2
  have e1' : F ((a, (1 : Λ)) • ((1 : Γ), l) • x, w) = ι a * F (((1 : Γ), l) • x, w) := e1
  have e : (a, l) • x = (a, (1 : Λ)) • ((1 : Γ), l) • x := by
    rw [smul_smul, Prod.mk_mul_mk, one_mul, mul_one]
  change F ((a, l) • x, w) = ι a * F (x, w) * (ρ₀ l)⁻¹
  rw [e, e1', e2, mul_assoc]

end HyperbolicLatticeCouplings.Lib.Taut.Couplings
