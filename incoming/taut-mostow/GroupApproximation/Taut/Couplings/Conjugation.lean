import GroupApproximation.Taut.Couplings.Discrete
import GroupApproximation.Taut.Couplings.Quotient
import GroupApproximation.Taut.Couplings.Statement

/-!
# Isomorphisms between lattices in a taut group

Let `G` be a unimodular taut group. Then every isomorphism between two lattices in `G` is
conjugation by exactly one element of `G` (`IsTaut.existsUnique_conj_lattice`). This is Lemma 1.4 of
U. Bader, A. Furman and R. Sauer, arXiv:1006.5193. For the isometry group of a hyperbolic space it
is the theorem of G. D. Mostow and, for lattices that are not cocompact, of G. Prasad.

Let `ι` and `κ` embed `Γ` as a lattice in `G` in two ways. The group `G × G` acts from the left on
its quotient by the elements `(ι c, κ c)`. This is a coupling of `G` with itself
(`exists_graph_coupling`), since each coordinate of a pair can be moved into a fundamental domain of
finite measure, and then the other coordinate is free. An equivariant map `Φ` from the quotient to
`G` gives the function `a⁻¹ * Φ (a, b) * b` on `G × G`, which does not change under translations
from the left. So it is a constant `x`, and `Φ (a, b) = a * x * b⁻¹`. This has the same value at
`(a * ι c, b * κ c)`, and so `κ c = x⁻¹ * ι c * x`.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace GroupApproximation.Taut.Couplings

universe u

/-! ### Two fundamental domains for one quotient -/

section Domains

variable {L Q Z : Type*} [Group L] [Group Q] [MulAction (L × Q) Z] {D D' : Set Z}

theorem rep_rep (hD : ∀ z : Z, ∃! q : Q, ((1 : L), q) • z ∈ D)
    (hD' : ∀ z : Z, ∃! q : Q, ((1 : L), q) • z ∈ D') (z : Z) :
    rep hD (rep hD' z : Z) = rep hD z := by
  rw [coe_rep hD', rep_smul_right]

variable [MeasurableSpace Z] {M : Measure Z}

/-- Two fundamental domains for `Q` are isomorphic as measure spaces, by the map that moves each
point in its orbit. -/
theorem measurePreserving_rep [Countable Q]
    (hM : ∀ g : L × Q, MeasurePreserving (fun z : Z => g • z) M M)
    (hD : ∀ z : Z, ∃! q : Q, ((1 : L), q) • z ∈ D)
    (hD' : ∀ z : Z, ∃! q : Q, ((1 : L), q) • z ∈ D') (hDm : MeasurableSet D)
    (hDm' : MeasurableSet D') :
    MeasurePreserving (fun d : D' => rep hD (d : Z)) (M.comap ((↑) : D' → Z))
      (M.comap ((↑) : D → Z)) := by
  have hr : Measurable (rep hD) := measurable_rep hD (fun g => (hM g).measurable) hDm
  have hr' : Measurable fun d : D' => rep hD (d : Z) := hr.comp measurable_subtype_coe
  refine ⟨hr', Measure.ext fun E hE => ?_⟩
  have h1 : ((↑) : D' → Z) '' ((fun d : D' => rep hD (d : Z)) ⁻¹' E) = rep hD ⁻¹' E ∩ D' := by
    ext z
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨hd, d.2⟩
    · rintro ⟨hz, hzD⟩
      exact ⟨⟨z, hzD⟩, hz, rfl⟩
  rw [Measure.map_apply hr' hE, comap_subtype_coe_apply hDm', comap_subtype_coe_apply hDm,
    image_coe_eq hD E, h1]
  letI : MulAction Q Z := MulAction.compHom Z (MonoidHom.inr L Q)
  refine measure_inter_domain_eq (K := Q) (fun q => hM (1, q)) hDm' hDm
    (Filter.Eventually.of_forall hD') (Filter.Eventually.of_forall hD) (hr hE)
    fun q => Filter.Eventually.of_forall fun z => ?_
  change rep hD (((1 : L), q) • z) ∈ E ↔ rep hD z ∈ E
  rw [rep_smul_right]

/-- A map into a set `D` preserves the measure if it does so as a map to the whole space. -/
theorem measurePreserving_codRestrict {X : Type*} [MeasurableSpace X] {η : Measure X} {φ : X → Z}
    (hφ : Measurable φ) (hD : ∀ x, φ x ∈ D) (hDm : MeasurableSet D)
    (h : η.map φ = M.restrict D) :
    MeasurePreserving (fun x => (⟨φ x, hD x⟩ : D)) η (M.comap ((↑) : D → Z)) := by
  have h1 : Measurable fun x => (⟨φ x, hD x⟩ : D) := hφ.subtype_mk
  refine ⟨h1, Measure.ext fun E hE => ?_⟩
  have h2 : MeasurableSet (((↑) : D → Z) '' E) := hDm.subtype_image hE
  have h3 : (fun x => (⟨φ x, hD x⟩ : D)) ⁻¹' E = φ ⁻¹' (((↑) : D → Z) '' E) := by
    ext x
    constructor
    · exact fun hx => ⟨⟨φ x, hD x⟩, hx, rfl⟩
    · rintro ⟨d, hd, e⟩
      have e' : (⟨φ x, hD x⟩ : D) = d := Subtype.ext e.symm
      change (⟨φ x, hD x⟩ : D) ∈ E
      rw [e']
      exact hd
  have h4 : ((↑) : D → Z) '' E ∩ D = ((↑) : D → Z) '' E := by
    refine inter_eq_left.2 ?_
    rintro _ ⟨d, -, rfl⟩
    exact d.2
  rw [Measure.map_apply h1 hE, h3, ← Measure.map_apply hφ h2, h, Measure.restrict_apply h2, h4,
    comap_subtype_coe_apply hDm]

end Domains

/-! ### The quotient by the graph -/

/-- `G × G` acts on itself from the left, and `Γ` acts from the right through `(ι, κ)`. -/
@[reducible]
def graphAct {Γ G : Type*} [Group Γ] [Group G] (ι κ : Γ →* G) :
    MulAction ((G × G) × Γ) (G × G) where
  smul p z := (p.1.1 * z.1 * (ι p.2)⁻¹, p.1.2 * z.2 * (κ p.2)⁻¹)
  one_smul z := by
    refine Prod.ext ?_ ?_
    · change 1 * z.1 * (ι 1)⁻¹ = z.1
      rw [map_one, inv_one, mul_one, one_mul]
    · change 1 * z.2 * (κ 1)⁻¹ = z.2
      rw [map_one, inv_one, mul_one, one_mul]
  mul_smul p q z := by
    refine Prod.ext ?_ ?_
    · change p.1.1 * q.1.1 * z.1 * (ι (p.2 * q.2))⁻¹ =
        p.1.1 * (q.1.1 * z.1 * (ι q.2)⁻¹) * (ι p.2)⁻¹
      rw [map_mul]
      group
    · change p.1.2 * q.1.2 * z.2 * (κ (p.2 * q.2))⁻¹ =
        p.1.2 * (q.1.2 * z.2 * (κ q.2)⁻¹) * (κ p.2)⁻¹
      rw [map_mul]
      group

section Graph

variable {Γ : Type*} {G : Type u} [Group Γ] [Countable Γ] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {ι κ : Γ →* G}

/-- **The coupling of a graph.** Let `ι` and `κ` embed `Γ` as a lattice in `G`. The quotient of
`G × G` by the elements `(ι c, κ c)` is a coupling of `G` with itself. Here it is given with its
projection `r`, which is equivariant and onto. -/
theorem exists_graph_coupling (hι : Function.Injective ι) (hκ : Function.Injective κ)
    (h₁ : IsLattice μ ι.range) (h₂ : IsLattice μ κ.range) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : MulAction (G × G) Ω)
      (m : Measure Ω) (r : G × G → Ω), IsHaarCoupling μ m ∧
        Measure.QuasiMeasurePreserving r (μ.prod μ) m ∧
        (∀ g z : G × G, r (g * z) = g • r z) ∧
        (∀ (c : Γ) (z : G × G), r (z.1 * (ι c)⁻¹, z.2 * (κ c)⁻¹) = r z) ∧
        Function.Surjective r ∧
        ∀ F : G × G → G, Measurable F →
          (∀ (c : Γ) (z : G × G), F (z.1 * (ι c)⁻¹, z.2 * (κ c)⁻¹) = F z) →
            ∃ F' : Ω → G, Measurable F' ∧ ∀ z, F' (r z) = F z := by
  obtain ⟨F₁, hF₁m, hF₁fin, hF₁⟩ := exists_domain_of_isLattice hι h₁
  obtain ⟨F₂, hF₂m, hF₂fin, hF₂⟩ := exists_domain_of_isLattice hκ h₂
  letI act : MulAction ((G × G) × Γ) (G × G) := graphAct ι κ
  have hg : ∀ g z : G × G, (g, (1 : Γ)) • z = g * z := fun g z => by
    refine Prod.ext ?_ ?_
    · change g.1 * z.1 * (ι 1)⁻¹ = g.1 * z.1
      rw [map_one, inv_one, mul_one]
    · change g.2 * z.2 * (κ 1)⁻¹ = g.2 * z.2
      rw [map_one, inv_one, mul_one]
  have hc : ∀ (c : Γ) (z : G × G),
      ((1 : G × G), c) • z = (z.1 * (ι c)⁻¹, z.2 * (κ c)⁻¹) := fun c z => by
    refine Prod.ext ?_ ?_
    · change 1 * z.1 * (ι c)⁻¹ = z.1 * (ι c)⁻¹
      rw [one_mul]
    · change 1 * z.2 * (κ c)⁻¹ = z.2 * (κ c)⁻¹
      rw [one_mul]
  have hM : ∀ g : (G × G) × Γ, MeasurePreserving (fun z : G × G => g • z) (μ.prod μ) (μ.prod μ) :=
    fun g => by
      have h := ((measurePreserving_mul_right μ (ι g.2)⁻¹).comp
        (measurePreserving_mul_left μ g.1.1)).prod
          ((measurePreserving_mul_right μ (κ g.2)⁻¹).comp (measurePreserving_mul_left μ g.1.2))
      exact h
  have hm : ∀ g : (G × G) × Γ, Measurable fun z : G × G => g • z := fun g => (hM g).measurable
  -- the two domains
  have hD : ∀ z : G × G, ∃! c : Γ, ((1 : G × G), c) • z ∈ (univ : Set G) ×ˢ F₂ := fun z => by
    have e : ∀ c : Γ, ((1 : G × G), c) • z ∈ (univ : Set G) ×ˢ F₂ ↔ z.2 * (κ c)⁻¹ ∈ F₂ :=
      fun c => by
        rw [hc]
        exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    obtain ⟨c, h, hu⟩ := hF₂ z.2
    exact ⟨c, (e c).2 h, fun c' h' => hu c' ((e c').1 h')⟩
  have hD' : ∀ z : G × G, ∃! c : Γ, ((1 : G × G), c) • z ∈ F₁ ×ˢ (univ : Set G) := fun z => by
    have e : ∀ c : Γ, ((1 : G × G), c) • z ∈ F₁ ×ˢ (univ : Set G) ↔ z.1 * (ι c)⁻¹ ∈ F₁ :=
      fun c => by
        rw [hc]
        exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
    obtain ⟨c, h, hu⟩ := hF₁ z.1
    exact ⟨c, (e c).2 h, fun c' h' => hu c' ((e c').1 h')⟩
  have hDm : MeasurableSet ((univ : Set G) ×ˢ F₂) := MeasurableSet.univ.prod hF₂m
  have hDm' : MeasurableSet (F₁ ×ˢ (univ : Set G)) := hF₁m.prod MeasurableSet.univ
  have hrm : Measurable (rep hD) := measurable_rep hD hm hDm
  have hrq := quasiMeasurePreserving_rep hD hM hDm
  have hfin : ∀ F : Set G, MeasurableSet F → μ F ≠ ∞ →
      IsFiniteMeasure (μ.comap ((↑) : F → G)) := fun F hF h => by
    refine ⟨?_⟩
    rw [comap_subtype_coe_apply hF, image_univ, Subtype.range_coe]
    exact h.lt_top
  have hsub : ∀ F : Set G, MeasurableSet F → μ F ≠ ∞ → MeasurePreserving
      (Prod.map id ((↑) : F → G)) (μ.prod (μ.comap ((↑) : F → G))) (μ.prod (μ.restrict F)) := by
    intro F hF h
    haveI := hfin F hF h
    exact (MeasurePreserving.id μ).prod (measurePreserving_subtype_coe hF)
  letI qact : MulAction (G × G) ((univ : Set G) ×ˢ F₂ : Set (G × G)) := quotAct hD
  refine ⟨((univ : Set G) ×ˢ F₂ : Set (G × G)), inferInstance, hDm.standardBorel, qact,
    (μ.prod μ).comap (↑), rep hD, ⟨?_, fun g => map_quotAct hD hM hDm g, ?_, ?_, ?_⟩, hrq,
    fun g z => ?_, fun c z => ?_, fun d => ⟨d, rep_coe hD d⟩, fun F hF hFc => ?_⟩
  · -- the action is measurable
    have a : Measurable fun p : (G × G) × ((univ : Set G) ×ˢ F₂ : Set (G × G)) => p.1 :=
      measurable_fst
    have b : Measurable fun p : (G × G) × ((univ : Set G) ×ˢ F₂ : Set (G × G)) =>
        (p.2 : G × G) := measurable_subtype_coe.comp measurable_snd
    have h0 : Measurable fun p : (G × G) × ((univ : Set G) ×ˢ F₂ : Set (G × G)) =>
        ((p.1, (1 : Γ)) : (G × G) × Γ) • (p.2 : G × G) := by
      have h1 := (((measurable_fst.comp a).mul (measurable_fst.comp b)).mul_const (ι 1)⁻¹).prodMk
        (((measurable_snd.comp a).mul (measurable_snd.comp b)).mul_const (κ 1)⁻¹)
      exact h1
    exact hrm.comp h0
  · -- the measure is not zero
    intro h0
    have h1 : (μ.prod μ).map (rep hD) univ = 0 :=
      hrq.absolutelyContinuous (by rw [h0, Measure.coe_zero, Pi.zero_apply])
    rw [Measure.map_apply hrm MeasurableSet.univ, preimage_univ, ← univ_prod_univ,
      Measure.prod_prod, mul_eq_zero, or_self] at h1
    exact (isOpen_univ.measure_pos μ univ_nonempty).ne' h1
  · -- the first factor: the domain itself is `G × F₂`
    refine ⟨F₂, inferInstance, μ.comap (↑), hfin F₂ hF₂m hF₂fin,
      fun p => ⟨(p.1, (p.2 : G)), mk_mem_prod (mem_univ _) p.2.2⟩,
      fun d => ((d : G × G).1, ⟨(d : G × G).2, d.2.2⟩), ?_, ?_,
      Filter.Eventually.of_forall fun p => rfl, Filter.Eventually.of_forall fun d => rfl,
      fun g => Filter.Eventually.of_forall fun p => ?_⟩
    · refine measurePreserving_codRestrict (φ := fun p : G × F₂ => (p.1, (p.2 : G)))
        (hsub F₂ hF₂m hF₂fin).measurable (fun p => mk_mem_prod (mem_univ _) p.2.2) hDm ?_
      refine (hsub F₂ hF₂m hF₂fin).map_eq.trans ?_
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    · exact (measurable_fst.comp measurable_subtype_coe).prodMk
        (measurable_snd.comp measurable_subtype_coe).subtype_mk
    · obtain ⟨d, hd⟩ : ∃ d : ((univ : Set G) ×ˢ F₂ : Set (G × G)),
          d = ⟨(g * p.1, (p.2 : G)), mk_mem_prod (mem_univ _) p.2.2⟩ := ⟨_, rfl⟩
      have e : (g, (1 : G)) * (p.1, (p.2 : G)) = (d : G × G) := by
        rw [hd]
        exact Prod.ext rfl (one_mul _)
      change (⟨(g * p.1, (p.2 : G)), mk_mem_prod (mem_univ _) p.2.2⟩ :
        ((univ : Set G) ×ˢ F₂ : Set (G × G))) = rep hD (((g, (1 : G)), (1 : Γ)) • (p.1, (p.2 : G)))
      rw [hg, e, rep_coe, hd]
  · -- the second factor: go to the domain `F₁ × G`
    have hk : MeasurePreserving
        (fun p : G × F₁ => (⟨((p.2 : G), p.1), mk_mem_prod p.2.2 (mem_univ _)⟩ :
          (F₁ ×ˢ (univ : Set G) : Set (G × G))))
        (μ.prod (μ.comap (↑))) ((μ.prod μ).comap (↑)) := by
      have h1 := Measure.measurePreserving_swap.comp (hsub F₁ hF₁m hF₁fin)
      refine measurePreserving_codRestrict (φ := fun p : G × F₁ => ((p.2 : G), p.1))
        h1.measurable (fun p => mk_mem_prod p.2.2 (mem_univ _)) hDm' ?_
      refine h1.map_eq.trans ?_
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have hr' : Measurable fun d : ((univ : Set G) ×ˢ F₂ : Set (G × G)) =>
        (rep hD' (d : G × G) : G × G) :=
      measurable_subtype_coe.comp ((measurable_rep hD' hm hDm').comp measurable_subtype_coe)
    have hb : MeasurePreserving (fun p : G × F₁ => rep hD ((p.2 : G), p.1))
        (μ.prod (μ.comap (↑))) ((μ.prod μ).comap (↑)) :=
      (measurePreserving_rep hM hD hD' hDm hDm').comp hk
    refine ⟨F₁, inferInstance, μ.comap (Subtype.val : F₁ → G), hfin F₁ hF₁m hF₁fin,
      fun p => rep hD ((p.2 : G), p.1),
      fun d => ((rep hD' (d : G × G) : G × G).2,
        ⟨(rep hD' (d : G × G) : G × G).1, (rep hD' (d : G × G)).2.1⟩),
      hb, (measurable_snd.comp hr').prodMk (measurable_fst.comp hr').subtype_mk,
      Filter.Eventually.of_forall fun p => ?_, Filter.Eventually.of_forall fun d => ?_,
      fun g => Filter.Eventually.of_forall fun p => ?_⟩
    · have e : rep hD' (rep hD ((p.2 : G), p.1) : G × G) =
          (⟨((p.2 : G), p.1), mk_mem_prod p.2.2 (mem_univ _)⟩ :
            (F₁ ×ˢ (univ : Set G) : Set (G × G))) := by
        rw [rep_rep]
        exact rep_coe hD' ⟨((p.2 : G), p.1), mk_mem_prod p.2.2 (mem_univ _)⟩
      exact Prod.ext (congrArg (fun d : (F₁ ×ˢ (univ : Set G) : Set (G × G)) => (d : G × G).2) e)
        (Subtype.ext (congrArg (fun d : (F₁ ×ˢ (univ : Set G) : Set (G × G)) => (d : G × G).1) e))
    · change rep hD (rep hD' (d : G × G) : G × G) = d
      rw [rep_rep, rep_coe]
    · change rep hD ((p.2 : G), g * p.1) =
        rep hD ((((1 : G), g), (1 : Γ)) • (rep hD ((p.2 : G), p.1) : G × G))
      rw [rep_smul_rep, hg]
      exact congrArg (rep hD) (Prod.ext (one_mul _).symm rfl)
  · -- `r` is equivariant
    change rep hD (g * z) = rep hD ((g, (1 : Γ)) • (rep hD z : G × G))
    rw [rep_smul_rep, hg]
  · rw [← hc c z, rep_smul_right]
  · refine ⟨fun d => F d, hF.comp measurable_subtype_coe, fun z => ?_⟩
    change F (rep hD z : G × G) = F z
    rw [coe_rep hD z, hc, hFc]

end Graph

/-! ### Functions that do not change under translations -/

/-- A measurable function on a group that is invariant under every translation from the left, up to
a null set that may depend on the translation, is constant almost everywhere. -/
theorem exists_ae_eq_const {H G : Type*} [Group H] [MeasurableSpace H] [MeasurableMul₂ H]
    {ν : Measure H} [SFinite ν] (hν : ν ≠ 0)
    (hr : ∀ a : H, MeasurePreserving (fun w : H => w * a) ν ν) [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSingletonClass G] {F : H → G}
    (hF : Measurable F) (h : ∀ g : H, ∀ᵐ z ∂ν, F (g * z) = F z) : ∃ x, ∀ᵐ z ∂ν, F z = x := by
  haveI : (ae ν).NeBot := ae_neBot.2 hν
  have hS : MeasurableSet {p : H × H | F (p.1 * p.2) = F p.2} := by
    have h1 : Measurable fun p : H × H => (F (p.1 * p.2))⁻¹ * F p.2 :=
      (hF.comp (measurable_fst.mul measurable_snd)).inv.mul (hF.comp measurable_snd)
    have h2 : {p : H × H | F (p.1 * p.2) = F p.2} =
        (fun p : H × H => (F (p.1 * p.2))⁻¹ * F p.2) ⁻¹' {1} := by
      ext p
      exact inv_mul_eq_one.symm
    rw [h2]
    exact h1 (measurableSet_singleton 1)
  have h3 : ∀ᵐ p ∂ν.prod ν, F (p.1 * p.2) = F p.2 :=
    (Measure.ae_prod_mem_iff_ae_ae_mem hS).2 (Filter.Eventually.of_forall h)
  have h4 : ∀ᵐ p ∂ν.prod ν, F (p.2 * p.1) = F p.1 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae h3
  obtain ⟨z, hz⟩ := (Measure.ae_ae_of_ae_prod h4).exists
  refine ⟨F z, ?_⟩
  filter_upwards [(hr z⁻¹).quasiMeasurePreserving.ae hz] with w hw
  have hw' : F (w * z⁻¹ * z) = F z := hw
  rwa [inv_mul_cancel_right] at hw'

/-! ### The theorem -/

section Conjugation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [PolishSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
  [μ.IsMulRightInvariant]

/-- Two embeddings of a group as a lattice in a taut group differ by conjugation with exactly one
element. -/
theorem IsTaut.existsUnique_conj (hT : IsTaut μ) {Γ : Type*} [Group Γ] [Countable Γ] {ι κ : Γ →* G}
    (hι : Function.Injective ι) (hκ : Function.Injective κ) (h₁ : IsLattice μ ι.range)
    (h₂ : IsLattice μ κ.range) : ∃! x : G, ∀ c : Γ, κ c = x⁻¹ * ι c * x := by
  obtain ⟨Ω, _, _, _, m, r, hm, hr, hrg, hrc, hsurj, hlift⟩ := exists_graph_coupling hι hκ h₁ h₂
  obtain ⟨⟨Φ, hΦ⟩, huniq⟩ := hT Ω m hm
  have hμ : μ.prod μ ≠ 0 := by
    intro h0
    have h1 : μ.prod μ (univ ×ˢ univ) = 0 := by rw [h0, Measure.coe_zero, Pi.zero_apply]
    rw [Measure.prod_prod, mul_eq_zero, or_self] at h1
    exact (isOpen_univ.measure_pos μ univ_nonempty).ne' h1
  haveI : (ae (μ.prod μ)).NeBot := ae_neBot.2 hμ
  -- every solution gives an equivariant map
  have hE : ∀ x : G, (∀ c : Γ, κ c = x⁻¹ * ι c * x) →
      ∃ Ψ : Ω → G, IsTautening (MonoidHom.id G) m Ψ ∧ ∀ z, Ψ (r z) = z.1 * x * z.2⁻¹ := by
    intro x hx
    obtain ⟨Ψ, hΨm, hΨ⟩ := hlift (fun z => z.1 * x * z.2⁻¹)
      ((measurable_fst.mul_const x).mul measurable_snd.inv) (fun c z => by
        change z.1 * (ι c)⁻¹ * x * (z.2 * (κ c)⁻¹)⁻¹ = z.1 * x * z.2⁻¹
        rw [hx c]
        group)
    refine ⟨Ψ, ⟨hΨm, fun g h => Filter.Eventually.of_forall fun ω => ?_⟩, hΨ⟩
    obtain ⟨z, rfl⟩ := hsurj ω
    rw [← hrg, hΨ, hΨ]
    change g * z.1 * x * (h * z.2)⁻¹ = g * (z.1 * x * z.2⁻¹) * h⁻¹
    group
  -- the equivariant map of the coupling gives a solution
  obtain ⟨x, hx⟩ : ∃ x, ∀ᵐ z ∂μ.prod μ, z.1⁻¹ * Φ (r z) * z.2 = x := by
    refine exists_ae_eq_const (F := fun z : G × G => z.1⁻¹ * Φ (r z) * z.2) hμ
      (fun a => by
        have h := (measurePreserving_mul_right μ a.1).prod (measurePreserving_mul_right μ a.2)
        exact h)
      ((measurable_fst.inv.mul (hΦ.measurable.comp hr.measurable)).mul measurable_snd) fun g => ?_
    filter_upwards [hr.ae (hΦ.equivariant g.1 g.2)] with z hz
    have hz' : Φ (g • r z) = g.1 * Φ (r z) * g.2⁻¹ := hz
    change (g.1 * z.1)⁻¹ * Φ (r (g * z)) * (g.2 * z.2) = z.1⁻¹ * Φ (r z) * z.2
    rw [hrg, hz']
    group
  have hx' : ∀ c : Γ, κ c = x⁻¹ * ι c * x := by
    intro c
    have hq : MeasurePreserving (fun z : G × G => (z.1 * (ι c)⁻¹, z.2 * (κ c)⁻¹)) (μ.prod μ)
        (μ.prod μ) := by
      have h := (measurePreserving_mul_right μ (ι c)⁻¹).prod
        (measurePreserving_mul_right μ (κ c)⁻¹)
      exact h
    obtain ⟨z, h3, h4⟩ := (hx.and (hq.quasiMeasurePreserving.ae hx)).exists
    have h5 : (z.1 * (ι c)⁻¹)⁻¹ * Φ (r (z.1 * (ι c)⁻¹, z.2 * (κ c)⁻¹)) * (z.2 * (κ c)⁻¹) = x := h4
    rw [hrc c z] at h5
    have h6 : ι c * x * (κ c)⁻¹ = x :=
      calc ι c * x * (κ c)⁻¹ = ι c * (z.1⁻¹ * Φ (r z) * z.2) * (κ c)⁻¹ := by rw [h3]
        _ = (z.1 * (ι c)⁻¹)⁻¹ * Φ (r z) * (z.2 * (κ c)⁻¹) := by group
        _ = x := h5
    rw [mul_assoc, mul_inv_eq_iff_eq_mul.1 h6, inv_mul_cancel_left]
  refine ⟨x, hx', fun y hy => ?_⟩
  obtain ⟨Ψ, hΨ, e⟩ := hE x hx'
  obtain ⟨Ψ', hΨ', e'⟩ := hE y hy
  have h8 : ∀ᵐ ω ∂m, Ψ ω = Ψ' ω := huniq Ψ Ψ' hΨ hΨ'
  obtain ⟨z, hz⟩ := (hr.ae h8).exists
  have h7 : z.1 * x * z.2⁻¹ = z.1 * y * z.2⁻¹ := (e z).symm.trans (hz.trans (e' z))
  exact (mul_left_cancel (mul_right_cancel h7)).symm

/-- **Rigidity of lattices in a taut group.** Every isomorphism between two lattices in a unimodular
taut group is conjugation by exactly one element of the group. -/
theorem IsTaut.existsUnique_conj_lattice (hT : IsTaut μ) {Γ₁ Γ₂ : Subgroup G}
    (h₁ : IsLattice μ Γ₁) (h₂ : IsLattice μ Γ₂) (f : Γ₁ ≃* Γ₂) :
    ∃! x : G, ∀ c : Γ₁, (f c : G) = x⁻¹ * c * x := by
  haveI : Countable Γ₁ := countable_of_discrete h₁.discrete
  have e₁ : Γ₁.subtype.range = Γ₁ := Γ₁.range_subtype
  have e₂ : (Γ₂.subtype.comp f.toMonoidHom).range = Γ₂ := by
    ext g
    constructor
    · rintro ⟨c, rfl⟩
      exact (f c).2
    · intro hg
      refine ⟨f.symm ⟨g, hg⟩, ?_⟩
      change ((f (f.symm ⟨g, hg⟩) : Γ₂) : G) = g
      rw [f.apply_symm_apply]
  exact hT.existsUnique_conj (ι := Γ₁.subtype) (κ := Γ₂.subtype.comp f.toMonoidHom)
    Γ₁.subtype_injective (Γ₂.subtype_injective.comp f.injective) (by rw [e₁]; exact h₁)
    (by rw [e₂]; exact h₂)

end Conjugation

end GroupApproximation.Taut.Couplings
