/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Couplings.Nonergodic

/-!
# From a lattice to the whole group

Let `Γ` be a lattice in the unimodular group `G`, let all self-couplings of `Γ` have equivariant maps
to `G`, and let `G` be strongly ICC relative to `Γ`. Then `G` is taut (`wholeGroupStatement`). This is
one half of Proposition 2.9 of U. Bader, A. Furman and R. Sauer, arXiv:1006.5193.

A coupling `Ω` of `G` with itself is also a coupling of `Γ` with itself (`isCoupling_restrict`), so it
has a map `Φ` that is equivariant under `Γ × Γ`. For `g = (g₁, g₂)` let
`F (ω, g) = g₁⁻¹ * Φ (g ω) * g₂`. This does not change if `g` is multiplied by `Γ × Γ` from the left, so
it lives on a space of finite measure in `g`, and `F (ω, g)⁻¹ * F (ω, g')` is transformed by
conjugation when the second factor acts on `ω`. So it is `1`, and `F (ω, g)` does not depend on `g`. As
a function of `ω` it is equivariant under `G × G`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace QuaternionicCayleyMERigidity.Lib.Taut.Couplings

universe u

section Restrict

variable {Γ G Ω : Type*} [Group Γ] [Countable Γ] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {ι : Γ →* G}
  [MeasurableSpace Ω] {m : Measure Ω}

/-- A lattice has an exact fundamental domain of finite measure for the multiplication from the
left. -/
theorem exists_left_domain (hι : Function.Injective ι) (hΓ : IsLattice μ ι.range) :
    ∃ D : Set G, MeasurableSet D ∧ μ D ≠ ∞ ∧ ∀ g : G, ∃! k : Γ, ι k * g ∈ D := by
  obtain ⟨D, hDm, hDfin, hD⟩ := exists_domain_of_isLattice hι hΓ
  have e : ∀ (k : Γ) (g : G), ι k * g ∈ D⁻¹ ↔ g⁻¹ * (ι k)⁻¹ ∈ D := fun k g => by
    rw [Set.mem_inv, mul_inv_rev]
  refine ⟨D⁻¹, hDm.inv, measure_inv_ne_top hDfin, fun g => ?_⟩
  obtain ⟨k, hk, hu⟩ := hD g⁻¹
  exact ⟨k, (e k g).2 hk, fun k' hk' => hu k' ((e k' g).1 hk')⟩

/-- If `G` acts on `Ω ≅ G × Y` by multiplication on `G`, then a lattice has a fundamental domain of
finite measure in `Ω`. -/
theorem exists_domain_of_model (hι : Function.Injective ι) (hΓ : IsLattice μ ι.range)
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν] {act : G → Ω → Ω}
    {i : G × Y → Ω} {i' : Ω → G × Y} (hi : MeasurePreserving i (μ.prod ν) m) (hi' : Measurable i')
    (h1 : ∀ᵐ p ∂μ.prod ν, i' (i p) = p) (h2 : ∀ᵐ ω ∂m, i (i' ω) = ω)
    (h3 : ∀ g : G, ∀ᵐ p ∂μ.prod ν, i (g * p.1, p.2) = act g (i p)) :
    ∃ W : Set Ω, MeasurableSet W ∧ m W ≠ ∞ ∧ ∀ᵐ ω ∂m, ∃! k : Γ, act (ι k) ω ∈ W := by
  obtain ⟨D, hDm, hDfin, hD⟩ := exists_left_domain hι hΓ
  have hW : MeasurableSet {ω | (i' ω).1 ∈ D} := (measurable_fst.comp hi') hDm
  have hi'q : MeasureTheory.QuasiMeasurePreserving i' m (μ.prod ν) := by
    have h4 : (μ.prod ν).map (i' ∘ i) = (μ.prod ν).map id := Measure.map_congr h1
    have h5 : m.map i' = μ.prod ν := by
      rw [← hi.map_eq, Measure.map_map hi' hi.measurable, h4, Measure.map_id]
    exact ⟨hi'.aemeasurable, Measure.absolutelyContinuous_of_eq h5⟩
  have h5 : ∀ g : G, ∀ᵐ ω ∂m, i' (act g ω) = (g * (i' ω).1, (i' ω).2) := by
    intro g
    have h6 : ∀ᵐ p ∂μ.prod ν, i' (i (g * p.1, p.2)) = (g * p.1, p.2) :=
      ((measurePreserving_mul_left μ g).prod (MeasurePreserving.id ν)).quasiMeasurePreserving.ae h1
    filter_upwards [h2, hi'q.ae h6, hi'q.ae (h3 g)] with ω a b c
    rw [c, a] at b
    exact b
  refine ⟨{ω | (i' ω).1 ∈ D}, hW, ?_, ?_⟩
  · have h6 : i ⁻¹' {ω | (i' ω).1 ∈ D} =ᵐ[μ.prod ν] D ×ˢ (univ : Set Y) := by
      filter_upwards [h1] with p hp
      change ((i' (i p)).1 ∈ D) ↔ (p.1 ∈ D ∧ p.2 ∈ univ)
      rw [hp]
      simp only [mem_univ, and_true]
    rw [← hi.measure_preimage hW.nullMeasurableSet, measure_congr h6, Measure.prod_prod]
    exact ENNReal.mul_ne_top hDfin (measure_ne_top ν univ)
  · filter_upwards [ae_all_iff.2 fun k : Γ => h5 (ι k)] with ω hω
    have e : ∀ k : Γ, act (ι k) ω ∈ {ω | (i' ω).1 ∈ D} ↔ ι k * (i' ω).1 ∈ D := fun k =>
      iff_of_eq (congrArg (fun q : G × Y => q.1 ∈ D) (hω k))
    obtain ⟨k, hk, hu⟩ := hD (i' ω).1
    exact ⟨k, (e k).2 hk, fun k' hk' => hu k' ((e k').1 hk')⟩

end Restrict

/-- A coupling of `G` with itself is a coupling of each lattice with itself. -/
theorem isCoupling_restrict {Γ : Type*} {G Ω : Type u} [Group Γ] [Countable Γ] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {ι : Γ →* G} (hι : Function.Injective ι) (hΓ : IsLattice μ ι.range) [MeasurableSpace Ω]
    [MulAction (G × G) Ω] {m : Measure Ω} (h : IsHaarCoupling μ m) :
    @IsCoupling Γ Γ _ _ Ω _ (MulAction.compHom Ω (MonoidHom.prodMap ι ι)) m := by
  letI act : MulAction (Γ × Γ) Ω := MulAction.compHom Ω (MonoidHom.prodMap ι ι)
  have hs : ∀ (a b : Γ) (ω : Ω), (a, b) • ω = (ι a, ι b) • ω := fun a b ω => rfl
  obtain ⟨Y, _, ν, _, i, i', hi, hi', h1, h2, h3⟩ := h.left
  obtain ⟨X, _, η, _, j, j', hj, hj', h1', h2', h3'⟩ := h.right
  obtain ⟨W, hW, hWfin, hWd⟩ := exists_domain_of_model (act := fun g ω => (g, (1 : G)) • ω)
    hι hΓ hi hi' h1 h2 h3
  obtain ⟨V, hV, hVfin, hVd⟩ := exists_domain_of_model (act := fun g ω => ((1 : G), g) • ω)
    hι hΓ hj hj' h1' h2' h3'
  have hM : ∀ g : Γ × Γ, Measurable fun ω : Ω => (ι g.1, ι g.2) • ω := fun g =>
    h.measurable_smul.comp measurable_prodMk_left
  have hI : ∀ g : Γ × Γ, m.map (fun ω : Ω => (ι g.1, ι g.2) • ω) = m := fun g =>
    h.invariant (ι g.1, ι g.2)
  refine ⟨hM, hI, h.ne_zero, ⟨W, hW, hWfin, ?_⟩, ⟨V, hV, hVfin, ?_⟩⟩
  · filter_upwards [hWd] with ω hω
    simpa only [hs, map_one] using hω
  · filter_upwards [hVd] with ω hω
    simpa only [hs, map_one] using hω

section Extension

variable {Γ G Ω : Type*} [Group Γ] [Countable Γ] [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  [MeasurableInv G] {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  {ι : Γ →* G} [MeasurableSpace Ω] [MulAction (G × G) Ω] {m : Measure Ω} [SFinite m]

/-- The map `Φ`, moved by `g`. -/
def moved (Φ : Ω → G) (p : Ω × (G × G)) : G := p.2.1⁻¹ * Φ (p.2 • p.1) * p.2.2

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSpace Ω] in
theorem moved_smul (Φ : Ω → G) (h : G × G) (ω : Ω) (g : G × G) :
    moved Φ (h • ω, g) = h.1 * moved Φ (ω, g * h) * h.2⁻¹ := by
  change g.1⁻¹ * Φ (g • h • ω) * g.2 = h.1 * ((g.1 * h.1)⁻¹ * Φ ((g * h) • ω) * (g.2 * h.2)) * h.2⁻¹
  rw [smul_smul]
  group

/-- `F (ω, g)` does not depend on `g`. -/
theorem ae_moved_eq (hICC : StronglyICC ι)
    (hsm : Measurable fun p : (G × G) × Ω => p.1 • p.2)
    (hinv : ∀ g : G × G, m.map (fun ω => g • ω) = m) {D : Set G} (hDm : MeasurableSet D)
    (hDfin : μ D ≠ ∞) (hD : ∀ g : G, ∃! k : Γ, ι k * g ∈ D) {W : Set Ω} (hW : MeasurableSet W)
    (hWfin : m W ≠ ∞) (hWd : ∀ᵐ ω ∂m, ∃! k : Γ, (ι k, (1 : G)) • ω ∈ W) {Φ : Ω → G}
    (hΦ : Measurable Φ)
    (hΦe : ∀ a b : Γ, ∀ᵐ ω ∂m, Φ ((ι a, ι b) • ω) = ι a * Φ ω * (ι b)⁻¹) :
    ∀ᵐ z ∂m.prod ((μ.prod μ).prod (μ.prod μ)), moved Φ (z.1, z.2.1) = moved Φ (z.1, z.2.2) := by
  have hmp : ∀ g : G × G, MeasurePreserving (fun ω : Ω => g • ω) m m := fun g =>
    ⟨hsm.comp measurable_prodMk_left, hinv g⟩
  -- the action of `Γ × (Γ × Γ) × (Γ × Γ)`
  letI act : MulAction (Γ × ((Γ × Γ) × (Γ × Γ))) (Ω × ((G × G) × (G × G))) :=
    { smul := fun k z => ((ι k.1, (1 : G)) • z.1,
        ((ι k.2.1.1 * z.2.1.1 * (ι k.1)⁻¹, ι k.2.1.2 * z.2.1.2),
          (ι k.2.2.1 * z.2.2.1 * (ι k.1)⁻¹, ι k.2.2.2 * z.2.2.2)))
      one_smul := fun z => by
        have e1 : (ι 1, (1 : G)) • z.1 = z.1 := by rw [map_one, Prod.mk_one_one, one_smul]
        have e2 : ∀ x : G, ι 1 * x * (ι 1)⁻¹ = x := fun x => by
          rw [map_one, inv_one, mul_one, one_mul]
        have e3 : ∀ x : G, ι 1 * x = x := fun x => by rw [map_one, one_mul]
        exact Prod.ext e1 (Prod.ext (Prod.ext (e2 _) (e3 _)) (Prod.ext (e2 _) (e3 _)))
      mul_smul := fun k k' z => by
        have e1 : (ι (k.1 * k'.1), (1 : G)) • z.1 =
            (ι k.1, (1 : G)) • (ι k'.1, (1 : G)) • z.1 := by
          rw [smul_smul, Prod.mk_mul_mk, map_mul, mul_one]
        have e2 : ∀ (a b c d : Γ) (x : G), ι (a * b) * x * (ι (c * d))⁻¹ =
            ι a * (ι b * x * (ι d)⁻¹) * (ι c)⁻¹ := fun a b c d x => by
          rw [map_mul, map_mul]
          group
        have e3 : ∀ (a b : Γ) (x : G), ι (a * b) * x = ι a * (ι b * x) := fun a b x => by
          rw [map_mul, mul_assoc]
        exact Prod.ext e1 (Prod.ext
          (Prod.ext (e2 k.2.1.1 k'.2.1.1 k.1 k'.1 z.2.1.1) (e3 k.2.1.2 k'.2.1.2 z.2.1.2))
          (Prod.ext (e2 k.2.2.1 k'.2.2.1 k.1 k'.1 z.2.2.1) (e3 k.2.2.2 k'.2.2.2 z.2.2.2))) }
  have hFm : Measurable (moved Φ : Ω × (G × G) → G) :=
    ((measurable_fst.comp measurable_snd).inv.mul
      (hΦ.comp (hsm.comp (measurable_snd.prodMk measurable_fst)))).mul
        (measurable_snd.comp measurable_snd)
  have hF₁ : Measurable fun z : Ω × ((G × G) × (G × G)) => moved Φ (z.1, z.2.1) :=
    hFm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hF₂ : Measurable fun z : Ω × ((G × G) × (G × G)) => moved Φ (z.1, z.2.2) :=
    hFm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  -- `F` changes by a factor from the left only
  have hsq : MeasureTheory.QuasiMeasurePreserving (fun p : Ω × (G × G) => p.2 • p.1)
      (m.prod (μ.prod μ)) m := by
    have hsm' : Measurable fun p : Ω × (G × G) => p.2 • p.1 :=
      hsm.comp (measurable_snd.prodMk measurable_fst)
    refine ⟨hsm'.aemeasurable, Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_⟩
    rw [Measure.map_apply hsm' hN, Measure.prod_apply_symm (hsm' hN)]
    refine (lintegral_congr fun g => ?_).trans lintegral_zero
    exact ((hmp g).measure_preimage hN.nullMeasurableSet).trans h0
  have hFl : ∀ c a b : Γ, ∀ᵐ p ∂m.prod (μ.prod μ),
      moved Φ ((ι c, (1 : G)) • p.1, (ι a * p.2.1 * (ι c)⁻¹, ι b * p.2.2)) =
        ι c * moved Φ p := by
    intro c a b
    filter_upwards [hsq.ae (hΦe a b)] with p hp
    have e : (ι a * p.2.1 * (ι c)⁻¹, ι b * p.2.2) * (ι c, (1 : G)) = (ι a, ι b) * p.2 :=
      Prod.ext (inv_mul_cancel_right (ι a * p.2.1) (ι c)) (mul_one (ι b * p.2.2))
    rw [moved_smul, e]
    change ι c * ((ι a * p.2.1)⁻¹ * Φ (((ι a, ι b) * p.2) • p.1) * (ι b * p.2.2)) * (1 : G)⁻¹ =
      ι c * (p.2.1⁻¹ * Φ (p.2 • p.1) * p.2.2)
    rw [mul_smul, hp]
    group
  have q₁ : MeasureTheory.QuasiMeasurePreserving (fun z : Ω × ((G × G) × (G × G)) => (z.1, z.2.1))
      (m.prod ((μ.prod μ).prod (μ.prod μ))) (m.prod (μ.prod μ)) :=
    MeasureTheory.QuasiMeasurePreserving.prodMap (MeasureTheory.QuasiMeasurePreserving.id m)
      Measure.quasiMeasurePreserving_fst
  have q₂ : MeasureTheory.QuasiMeasurePreserving (fun z : Ω × ((G × G) × (G × G)) => (z.1, z.2.2))
      (m.prod ((μ.prod μ).prod (μ.prod μ))) (m.prod (μ.prod μ)) :=
    MeasureTheory.QuasiMeasurePreserving.prodMap (MeasureTheory.QuasiMeasurePreserving.id m)
      Measure.quasiMeasurePreserving_snd
  have hlr : ∀ a c : Γ, MeasurePreserving (fun x : G => ι a * x * (ι c)⁻¹) μ μ := fun a c =>
    (measurePreserving_mul_right μ (ι c)⁻¹).comp (measurePreserving_mul_left μ (ι a))
  have hl : ∀ a : Γ, MeasurePreserving (fun x : G => ι a * x) μ μ := fun a =>
    measurePreserving_mul_left μ (ι a)
  have hr : ∀ a : Γ, MeasurePreserving (fun x : G => x * (ι a)⁻¹) μ μ := fun a =>
    measurePreserving_mul_right μ (ι a)⁻¹
  have key : ∀ᵐ z ∂m.prod ((μ.prod μ).prod (μ.prod μ)),
      (moved Φ (z.1, z.2.1))⁻¹ * moved Φ (z.1, z.2.2) = 1 := by
    refine ae_eq_one_of_conj hICC (K := Γ × ((Γ × Γ) × (Γ × Γ)))
      (fun k => (hmp (ι k.1, 1)).prod (((hlr k.2.1.1 k.1).prod (hl k.2.1.2)).prod
        ((hlr k.2.2.1 k.1).prod (hl k.2.2.2))))
      (W := W ×ˢ ((D ×ˢ D) ×ˢ (D ×ˢ D)))
      (hW.prod ((hDm.prod hDm).prod (hDm.prod hDm))) ?_ ?_
      (t := fun c z => (((1 : G), ι c) • z.1,
        ((z.2.1.1, z.2.1.2 * (ι c)⁻¹), (z.2.2.1, z.2.2.2 * (ι c)⁻¹))))
      (fun c => (hmp (1, ι c)).prod (((MeasurePreserving.id μ).prod (hr c)).prod
        ((MeasurePreserving.id μ).prod (hr c))))
      (fun c k z => ?_) (hF₁.inv.mul hF₂) (fun k => ?_) fun c => ?_
    · rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top hWfin (ENNReal.mul_ne_top (ENNReal.mul_ne_top hDfin hDfin)
        (ENNReal.mul_ne_top hDfin hDfin))
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hWd] with z hz
      obtain ⟨c, hc, hcu⟩ := hz
      obtain ⟨a₁, h₁, u₁⟩ := hD (z.2.1.1 * (ι c)⁻¹)
      obtain ⟨a₂, h₂, u₂⟩ := hD z.2.1.2
      obtain ⟨a₃, h₃, u₃⟩ := hD (z.2.2.1 * (ι c)⁻¹)
      obtain ⟨a₄, h₄, u₄⟩ := hD z.2.2.2
      refine ⟨(c, ((a₁, a₂), (a₃, a₄))), ⟨hc, ⟨?_, h₂⟩, ⟨?_, h₄⟩⟩, ?_⟩
      · change ι a₁ * z.2.1.1 * (ι c)⁻¹ ∈ D
        rw [mul_assoc]
        exact h₁
      · change ι a₃ * z.2.2.1 * (ι c)⁻¹ ∈ D
        rw [mul_assoc]
        exact h₃
      · rintro ⟨c', ⟨⟨b₁, b₂⟩, ⟨b₃, b₄⟩⟩⟩ ⟨g0, ⟨g1, g2⟩, ⟨g3, g4⟩⟩
        have ec : c' = c := hcu c' g0
        have g1' : ι b₁ * z.2.1.1 * (ι c')⁻¹ ∈ D := g1
        have g3' : ι b₃ * z.2.2.1 * (ι c')⁻¹ ∈ D := g3
        rw [ec, mul_assoc] at g1' g3'
        rw [ec, u₁ b₁ g1', u₂ b₂ g2, u₃ b₃ g3', u₄ b₄ g4]
    · have e1 : ((1 : G), ι c) • (ι k.1, (1 : G)) • z.1 =
          (ι k.1, (1 : G)) • ((1 : G), ι c) • z.1 := by
        rw [smul_smul, smul_smul, Prod.mk_mul_mk, Prod.mk_mul_mk, one_mul, mul_one, one_mul,
          mul_one]
      exact Prod.ext e1 (Prod.ext (Prod.ext rfl (mul_assoc _ _ _))
        (Prod.ext rfl (mul_assoc _ _ _)))
    · filter_upwards [q₁.ae (hFl k.1 k.2.1.1 k.2.1.2), q₂.ae (hFl k.1 k.2.2.1 k.2.2.2)] with z a b
      change (moved Φ ((ι k.1, (1 : G)) • z.1,
          (ι k.2.1.1 * z.2.1.1 * (ι k.1)⁻¹, ι k.2.1.2 * z.2.1.2)))⁻¹ *
        moved Φ ((ι k.1, (1 : G)) • z.1,
          (ι k.2.2.1 * z.2.2.1 * (ι k.1)⁻¹, ι k.2.2.2 * z.2.2.2)) = _
      have a' : moved Φ ((ι k.1, (1 : G)) • z.1,
          (ι k.2.1.1 * z.2.1.1 * (ι k.1)⁻¹, ι k.2.1.2 * z.2.1.2)) =
        ι k.1 * moved Φ (z.1, z.2.1) := a
      have b' : moved Φ ((ι k.1, (1 : G)) • z.1,
          (ι k.2.2.1 * z.2.2.1 * (ι k.1)⁻¹, ι k.2.2.2 * z.2.2.2)) =
        ι k.1 * moved Φ (z.1, z.2.2) := b
      rw [a', b', mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    · refine Filter.Eventually.of_forall fun z => ?_
      have e : ∀ x : G × G, moved Φ (((1 : G), ι c) • z.1, (x.1, x.2 * (ι c)⁻¹)) =
          moved Φ (z.1, x) * (ι c)⁻¹ := fun x => by
        have e' : (x.1, x.2 * (ι c)⁻¹) * ((1 : G), ι c) = x :=
          Prod.ext (mul_one x.1) (inv_mul_cancel_right x.2 (ι c))
        rw [moved_smul, e']
        change (1 : G) * moved Φ (z.1, x) * (ι c)⁻¹ = _
        rw [one_mul]
      change (moved Φ (((1 : G), ι c) • z.1, (z.2.1.1, z.2.1.2 * (ι c)⁻¹)))⁻¹ *
        moved Φ (((1 : G), ι c) • z.1, (z.2.2.1, z.2.2.2 * (ι c)⁻¹)) = _
      rw [e z.2.1, e z.2.2, mul_inv_rev, inv_inv]
      simp only [mul_assoc]
  filter_upwards [key] with z hz
  exact inv_mul_eq_one.1 hz

/-- A map that is equivariant under the lattice gives one that is equivariant under `G × G`. -/
theorem exists_equivariant (hICC : StronglyICC ι) (hμ0 : μ ≠ 0)
    (hsm : Measurable fun p : (G × G) × Ω => p.1 • p.2)
    (hinv : ∀ g : G × G, m.map (fun ω => g • ω) = m) {D : Set G} (hDm : MeasurableSet D)
    (hDfin : μ D ≠ ∞) (hD : ∀ g : G, ∃! k : Γ, ι k * g ∈ D) {W : Set Ω} (hW : MeasurableSet W)
    (hWfin : m W ≠ ∞) (hWd : ∀ᵐ ω ∂m, ∃! k : Γ, (ι k, (1 : G)) • ω ∈ W) {Φ : Ω → G}
    (hΦ : Measurable Φ)
    (hΦe : ∀ a b : Γ, ∀ᵐ ω ∂m, Φ ((ι a, ι b) • ω) = ι a * Φ ω * (ι b)⁻¹) :
    ∃ Ψ : Ω → G, IsTautening (MonoidHom.id G) m Ψ := by
  have hmp : ∀ g : G × G, MeasurePreserving (fun ω : Ω => g • ω) m m := fun g =>
    ⟨hsm.comp measurable_prodMk_left, hinv g⟩
  haveI : (ae μ).NeBot := ae_neBot.2 hμ0
  haveI : (ae (μ.prod μ)).NeBot := by
    refine ae_neBot.2 fun h0 => ?_
    have h1 : μ.prod μ (univ ×ˢ univ) = 0 := by rw [h0]; simp
    rw [Measure.prod_prod, mul_eq_zero, or_self, Measure.measure_univ_eq_zero] at h1
    exact hμ0 h1
  have h1 := ae_moved_eq hICC hsm hinv hDm hDfin hD hW hWfin hWd hΦ hΦe
  -- move the last coordinate to the front and fix it
  have h2 : ∀ᵐ p ∂(μ.prod μ).prod (m.prod (μ.prod μ)),
      moved Φ (p.2.1, p.2.2) = moved Φ (p.2.1, p.1) := by
    have h3 : ∀ᵐ p ∂(m.prod (μ.prod μ)).prod (μ.prod μ),
        moved Φ (p.1.1, p.1.2) = moved Φ (p.1.1, p.2) :=
      (measurePreserving_prodAssoc m (μ.prod μ) (μ.prod μ)).quasiMeasurePreserving.ae h1
    exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h3
  obtain ⟨g₀, hg₀⟩ := (Measure.ae_ae_of_ae_prod h2).exists
  have h4 : ∀ᵐ ω ∂m, ∀ᵐ g ∂μ.prod μ, moved Φ (ω, g) = moved Φ (ω, g₀) := by
    have h5 := Measure.ae_ae_of_ae_prod hg₀
    exact h5
  refine ⟨fun ω => moved Φ (ω, g₀), ?_, fun a b => ?_⟩
  · have h5 : Measurable fun ω : Ω => g₀.1⁻¹ * Φ (g₀ • ω) * g₀.2 :=
      (measurable_const.mul (hΦ.comp (hmp g₀).measurable)).mul measurable_const
    exact h5
  · filter_upwards [h4, (hmp (a, b)).quasiMeasurePreserving.ae h4] with ω e1 e2
    have hr : MeasurePreserving (fun g : G × G => (g.1 * a, g.2 * b)) (μ.prod μ) (μ.prod μ) :=
      (measurePreserving_mul_right μ a).prod (measurePreserving_mul_right μ b)
    obtain ⟨g, u1, u2⟩ := ((hr.quasiMeasurePreserving.ae e1).and e2).exists
    have u1' : moved Φ (ω, g * (a, b)) = moved Φ (ω, g₀) := u1
    have u2' : moved Φ ((a, b) • ω, g) = moved Φ ((a, b) • ω, g₀) := u2
    change moved Φ ((a, b) • ω, g₀) = a * moved Φ (ω, g₀) * b⁻¹
    exact u2'.symm.trans ((moved_smul Φ (a, b) ω g).trans
      (congrArg (fun x : G => a * x * b⁻¹) u1'))

end Extension

/-- **From the lattice to the whole group.** -/
theorem wholeGroupStatement : WholeGroupStatement := by
  intro Γ G _ _ _ _ _ _ _ _ _ μ _ _ ι hι hΓ hICC hT Ω _ _ _ m h
  letI act : MulAction (Γ × Γ) Ω := MulAction.compHom Ω (MonoidHom.prodMap ι ι)
  have hc : IsCoupling Γ Γ m := isCoupling_restrict hι hΓ h
  have hres : ∀ Φ : Ω → G, IsTautening (MonoidHom.id G) m Φ → IsTautening ι m Φ := fun Φ hΦ =>
    ⟨hΦ.measurable, fun a b => hΦ.equivariant (ι a) (ι b)⟩
  refine ⟨?_, fun Φ Ψ hΦ hΨ => (hres Φ hΦ).ae_eq hICC hc (hres Ψ hΨ)⟩
  obtain ⟨Φ, hΦ⟩ := couplingsTaut_of_ergodic hICC hT Ω m hc
  obtain ⟨D, hDm, hDfin, hD⟩ := exists_left_domain hι hΓ
  obtain ⟨Y, _, ν, _, i, i', hi, hi', h1, h2, h3⟩ := h.left
  obtain ⟨W, hW, hWfin, hWd⟩ := exists_domain_of_model (act := fun g ω => (g, (1 : G)) • ω)
    hι hΓ hi hi' h1 h2 h3
  haveI : SFinite m := by
    rw [← hi.map_eq]
    infer_instance
  have hμ0 : μ ≠ 0 := by
    intro h0
    have h4 : μ univ ≠ 0 := (isOpen_univ.measure_pos μ univ_nonempty).ne'
    exact h4 (Measure.measure_univ_eq_zero.2 h0)
  exact exists_equivariant hICC hμ0 h.measurable_smul h.invariant hDm hDfin hD hW hWfin hWd
    hΦ.measurable hΦ.equivariant

end QuaternionicCayleyMERigidity.Lib.Taut.Couplings
