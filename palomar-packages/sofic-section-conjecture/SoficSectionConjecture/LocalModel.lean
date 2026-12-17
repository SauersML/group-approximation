/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Defs
public import SoficSectionConjecture.Unroll

/-!
# From sofic approximations in the sense of Bowen and Burton to finite data

Let `c : C → G` be an injective homomorphism from an abelian group into the centre of a locally
compact group `G`, with compact open image: a *clock*. Let `M` be a local `G`-space in the sense of
Bowen and Burton with `vol(M) < ∞`, and let `U ⊂ G` be an open set which is a union of cosets of the
clock. Then `M[U]` is a union of whole orbits of the clock. These orbits are open, pairwise disjoint
and of the same measure as the clock, so there are finitely many of them. The finite set of orbits
is the set `V` of a `CocycleModel`: an element `g` of a countable group `E → G` sends the orbit of
`p` to the orbit of `p.g⁻¹`, and the cocycle says where on the orbit one arrives.

The points at which `g` does not act are few: if the orbit of `p` is sent out of `M[U]`, then it is
sent to a set of the measure of the clock outside `M[U]`, and different orbits are sent to disjoint
sets.

Together with `false_of_cocycleModels` this gives `not_isSofic_of_clock`: a group `G` with a clock
is not sofic if it receives a homomorphism from an infinite countable group `E` with property (T)
in which exactly the powers of one element `z` are sent to the clock, and `z` is sent to an element
of infinite order.
-/

@[expose] public section

namespace SoficSectionConjecture

open MeasureTheory Set Topology Filter
open scoped Pointwise ENNReal

universe u

/-! ### The sets `M[U]` -/

section Core

variable {G : Type u} [Group G] [TopologicalSpace G] {M : Type u} [TopologicalSpace M]
  {α : PartialRightAction G M}

theorem PartialRightAction.IsHomeoOn.injOn {p : M} {U : Set G} (h : α.IsHomeoOn p U) :
    InjOn (α.act p) U := by
  intro x hx y hy hxy
  have h1 := h.isOpenEmbedding.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy
  exact congrArg Subtype.val h1

theorem PartialRightAction.IsHomeoOn.isOpen_image {p : M} {U : Set G} (h : α.IsHomeoOn p U)
    {W : Set G} (hW : W ⊆ U) (hWo : IsOpen W) : IsOpen (α.act p '' W) := by
  have h1 : α.act p '' W = (fun g : U ↦ α.act p g) '' (Subtype.val ⁻¹' W) := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hW hx⟩, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [h1]
  exact h.isOpenEmbedding.isOpenMap _ (hWo.preimage continuous_subtypeVal)

/-- The measure of the image of an open set. -/
theorem PartialRightAction.IsCanonicalMeasure.image [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace M] [BorelSpace M] {vol : Measure M}
    (hvol : α.IsCanonicalMeasure vol) {p : M} {U : Set G} (hU : IsOpen U) (h1 : 1 ∈ U)
    (h : α.IsHomeoOn p U) {W : Set G} (hW : W ⊆ U) (hWo : IsOpen W) :
    vol (α.act p '' W) = Measure.haar W := by
  rw [hvol p U hU h1 h _ (h.isOpen_image hW hWo).measurableSet (image_mono hW)]
  congr 1
  ext g
  constructor
  · rintro ⟨hg, hgW⟩
    exact (h.injOn.mem_image_iff hW hg).1 hgW
  · intro hg
    exact ⟨hW hg, mem_image_of_mem _ hg⟩

/-- The set `M[U]` grows when the neighborhood `U` of `1` shrinks. -/
theorem PartialRightAction.core_anti {U U' : Set G} (hU' : IsOpen U') (h1 : 1 ∈ U') (h : U' ⊆ U) :
    α.core U ⊆ α.core U' := by
  rintro p ⟨hp, hh⟩
  refine ⟨fun x hx y hy hxy ↦ hp x (h hx) y (h hy) (h hxy), ?_, ?_, ?_⟩
  · exact fun x hx ↦ hh.mem_dom x (h hx)
  · have h2 : IsOpenEmbedding (inclusion h) :=
      IsOpenEmbedding.inclusion h (hU'.preimage continuous_subtypeVal)
    exact hh.isOpenEmbedding.comp h2
  · exact ⟨1, h1, α.act_one p⟩

variable [IsTopologicalGroup G] {C : Type*} [CommGroup C] (c : C →* G)

/-- `U` is open, contains the clock, and is a union of cosets of the clock. -/
structure IsClockSet (U : Set G) : Prop where
  isOpen : IsOpen U
  clock_mem : ∀ a, c a ∈ U
  mul_mem : ∀ x ∈ U, ∀ a, x * c a ∈ U

variable {c}

/-- The set `M[U]` is invariant under the clock. -/
theorem act_clock_mem_core (hc : ∀ a x, c a * x = x * c a) {U : Set G} (hU : IsClockSet c U) {p : M}
    (hp : p ∈ α.core U) (a : C) : α.act p (c a) ∈ α.core U := by
  obtain ⟨ha, hh⟩ := hp
  have hcU : ∀ x ∈ U, c a * x ∈ U := fun x hx ↦ by
    rw [hc]
    exact hU.mul_mem x hx a
  have hk : ∀ x ∈ U, α.act (α.act p (c a)) x = α.act p (c a * x) := fun x hx ↦
    (ha _ (hU.clock_mem a) x hx (hcU x hx)).2.2.2
  have hkd : ∀ x ∈ U, (α.act p (c a), x) ∈ α.dom := fun x hx ↦
    (ha _ (hU.clock_mem a) x hx (hcU x hx)).2.1
  refine ⟨fun x hx y hy hxy ↦ ?_, hkd, ?_, ?_⟩
  · have h1 := ha (c a * x) (hcU x hx) y hy (by rw [mul_assoc]; exact hcU _ hxy)
    refine ⟨hkd x hx, ?_, hkd _ hxy, ?_⟩
    · rw [hk x hx]
      exact h1.2.1
    · rw [hk x hx, hk _ hxy, h1.2.2.2, mul_assoc]
  · have hcU' : ∀ x ∈ U, (c a)⁻¹ * x ∈ U := fun x hx ↦ by
      rw [← map_inv, hc]
      exact hU.mul_mem x hx a⁻¹
    have hc1 : Continuous fun x : U ↦ c a * (x : G) :=
      continuous_const.mul continuous_subtypeVal
    have hc2 : Continuous fun x : U ↦ (c a)⁻¹ * (x : G) :=
      continuous_const.mul continuous_subtypeVal
    let e : U ≃ₜ U :=
      { toFun := fun x ↦ ⟨c a * x, hcU x x.2⟩
        invFun := fun x ↦ ⟨(c a)⁻¹ * x, hcU' x x.2⟩
        left_inv := fun x ↦ Subtype.ext (inv_mul_cancel_left _ _)
        right_inv := fun x ↦ Subtype.ext (mul_inv_cancel_left _ _)
        continuous_toFun := hc1.subtype_mk fun x ↦ hcU x x.2
        continuous_invFun := hc2.subtype_mk fun x ↦ hcU' x x.2 }
    have h1 := hh.isOpenEmbedding.comp e.isOpenEmbedding
    have h2 : (fun g : U ↦ α.act (α.act p (c a)) g) = (fun g : U ↦ α.act p g) ∘ e := by
      funext x
      exact hk x x.2
    rw [h2]
    exact h1
  · exact ⟨1, by rw [← map_one c]; exact hU.clock_mem 1, α.act_one _⟩

end Core

/-! ### The finite data -/

section Models

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {C : Type*} [CommGroup C] {c : C →* G}
  {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {E : Type} [Group E]

/-- **The finite data of a local `G`-space.** -/
theorem exists_cocycleModel (α : PartialRightAction G M) {vol : Measure M}
    (hvol : α.IsCanonicalMeasure vol) (hfin : vol univ < ∞) (hpos : 0 < vol univ)
    (hcinj : Function.Injective c) (hc : ∀ a x, c a * x = x * c a) (hco : IsOpen (range c))
    (hcc : IsCompact (range c)) (ι : E →* G) (z : E) (ζ : C) (hzζ : ι z = (c ζ)⁻¹)
    (hz : ∀ g, ι g ∈ range c → g ∈ Subgroup.zpowers z) {U : Set G} (hU : IsClockSet c U)
    (T : Finset E) (hTU : ∀ g ∈ T, ι g ∈ U ∧ (ι g)⁻¹ ∈ U) {δ ε : ℝ} (hδ : 0 ≤ δ) (hδ2 : 2 * δ ≤ 1)
    (hδε : 2 * δ ≤ ε) (hcore : ENNReal.ofReal (1 - δ) * vol univ ≤ vol (α.core U)) :
    Nonempty (CocycleModel z ζ T ε) := by
  classical
  have h1U : (1 : G) ∈ U := by
    rw [← map_one c]
    exact hU.clock_mem 1
  have hact : ∀ p ∈ α.core U, ∀ x ∈ U, ∀ y ∈ U, x * y ∈ U →
      α.act (α.act p x) y = α.act p (x * y) :=
    fun p hp x hx y hy hxy ↦ (hp.1 x hx y hy hxy).2.2.2
  have hdom : ∀ p ∈ α.core U, ∀ x ∈ U, (p, x) ∈ α.dom := fun p hp ↦ hp.2.mem_dom
  -- the orbits of the clock
  let s : Setoid (α.core U) :=
    { r := fun p q ↦ ∃ a, α.act p (c a) = q
      iseqv :=
        { refl := fun p ↦ ⟨1, by rw [map_one, α.act_one]⟩
          symm := by
            rintro p q ⟨a, ha⟩
            exact ⟨a⁻¹, by rw [← ha, map_inv, α.act_inv _ _ (hdom p p.2 _ (hU.clock_mem a))]⟩
          trans := by
            rintro p q r ⟨a, ha⟩ ⟨b, hb⟩
            refine ⟨a * b, ?_⟩
            rw [map_mul, ← hact p p.2 _ (hU.clock_mem a) _ (hU.clock_mem b)
              (hU.mul_mem _ (hU.clock_mem a) b), ha, hb] } }
  let V : Type := Quotient s
  let r : V → M := fun v ↦ (Quotient.out v : α.core U)
  have hr : ∀ v, r v ∈ α.core U := fun v ↦ (Quotient.out v : α.core U).2
  have hclass : ∀ (q : M) (hq : q ∈ α.core U),
      ∃ a, α.act (r (Quotient.mk s ⟨q, hq⟩)) (c a) = q := fun q hq ↦
    Quotient.mk_out (s := s) ⟨q, hq⟩
  have hsame : ∀ (v w : V) (a : C), α.act (r v) (c a) = r w → v = w := by
    intro v w a h
    have h1 : Quotient.mk s (Quotient.out v) = Quotient.mk s (Quotient.out w) :=
      Quotient.sound ⟨a, h⟩
    rwa [Quotient.out_eq, Quotient.out_eq] at h1
  have hback : ∀ p ∈ α.core U, ∀ p' ∈ α.core U, ∀ x ∈ U, ∀ x' ∈ U, x'⁻¹ ∈ U → ∀ a,
      x * x'⁻¹ = c a → α.act p x = α.act p' x' → α.act p (c a) = p' := by
    intro p hp p' hp' x hx x' hx' hxi a ha hxx
    rw [← ha, ← hact p hp x hx _ hxi (by rw [ha]; exact hU.clock_mem a), hxx,
      α.act_inv _ _ (hdom p' hp' x' hx')]
  have hcU : range c ⊆ U := by
    rintro _ ⟨a, rfl⟩
    exact hU.clock_mem a
  -- each orbit has the measure of the clock
  have hη : Measure.haar (range c) ≠ ∞ := hcc.measure_lt_top.ne
  have hη0 : 0 < (Measure.haar (range c) : ℝ≥0∞) := hco.measure_pos _ ⟨1, 1, map_one c⟩
  let O : V → Set M := fun v ↦ α.act (r v) '' range c
  have hOo : ∀ v, IsOpen (O v) := fun v ↦ (hr v).2.isOpen_image hcU hco
  have hOvol : ∀ v, vol (O v) = Measure.haar (range c) := fun v ↦
    hvol.image hU.isOpen h1U (hr v).2 hcU hco
  have hOdisj : Pairwise (Function.onFun Disjoint O) := by
    intro v w hvw
    refine Set.disjoint_left.mpr ?_
    rintro q ⟨_, ⟨a, rfl⟩, h1⟩ ⟨_, ⟨b, rfl⟩, h2⟩
    refine hvw (hsame v w (a * b⁻¹) ?_)
    refine hback _ (hr v) _ (hr w) (c a) (hU.clock_mem a) (c b) (hU.clock_mem b) ?_ _ ?_
      (h1.trans h2.symm)
    · rw [← map_inv]
      exact hU.clock_mem _
    · rw [map_mul, map_inv]
  haveI : Finite V := by
    have h1 := Measure.finite_const_le_meas_of_disjoint_iUnion vol hη0
      (fun v ↦ (hOo v).measurableSet) hOdisj (measure_lt_top_of_subset (subset_univ _) hfin.ne).ne
    have h2 : {v : V | Measure.haar (range c) ≤ vol (O v)} = univ := by
      ext v
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact (hOvol v).ge
    rw [h2] at h1
    exact Set.finite_univ_iff.mp h1
  letI : Fintype V := Fintype.ofFinite V
  have hOunion : ⋃ v, O v = α.core U := by
    refine Subset.antisymm (iUnion_subset fun v ↦ ?_) fun q hq ↦ ?_
    · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact act_clock_mem_core hc hU (hr v) a
    · obtain ⟨a, ha⟩ := hclass q hq
      exact mem_iUnion.mpr ⟨_, _, ⟨a, rfl⟩, ha⟩
  have hcoreo : IsOpen (α.core U) := by
    rw [← hOunion]
    exact isOpen_iUnion hOo
  have hcorevol : vol (α.core U) = Fintype.card V * Measure.haar (range c) := by
    rw [← hOunion, measure_iUnion hOdisj fun v ↦ (hOo v).measurableSet, tsum_fintype,
      Finset.sum_congr rfl fun v _ ↦ hOvol v, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- the partial action
  let D : E → Finset V := fun g ↦ Finset.univ.filter fun v ↦ α.act (r v) (ι g)⁻¹ ∈ α.core U
  have hD : ∀ g v, v ∈ D g ↔ α.act (r v) (ι g)⁻¹ ∈ α.core U := fun g v ↦ by simp [D]
  let act : E → V → V := fun g v ↦
    if h : α.act (r v) (ι g)⁻¹ ∈ α.core U then Quotient.mk s ⟨_, h⟩ else v
  have hκ : ∀ (g : E) (v : V), ∃ a : C, v ∈ D g →
      α.act (r (act g v)) (c a) = α.act (r v) (ι g)⁻¹ := by
    intro g v
    by_cases h : α.act (r v) (ι g)⁻¹ ∈ α.core U
    · obtain ⟨a, ha⟩ := hclass _ h
      refine ⟨a, fun _ ↦ ?_⟩
      have h1 : act g v = Quotient.mk s ⟨_, h⟩ := dif_pos h
      rw [h1]
      exact ha
    · exact ⟨1, fun h' ↦ absurd ((hD g v).1 h') h⟩
  choose κ hκ using hκ
  -- a point in the orbit of `r w` determines `w` and its place in the orbit
  have hplace : ∀ (v w : V) (a b : C), α.act (r v) (c a) = α.act (r w) (c b) → v = w ∧ a = b := by
    intro v w a b h
    have h1 : v = w := by
      by_contra hvw
      exact Set.disjoint_left.mp (hOdisj hvw) ⟨_, ⟨a, rfl⟩, rfl⟩ ⟨_, ⟨b, rfl⟩, h.symm⟩
    subst h1
    exact ⟨rfl, hcinj ((hr v).2.injOn (hU.clock_mem a) (hU.clock_mem b) h)⟩
  -- the volume of the points at which `g` does not act
  have hbadvol : ∀ g ∈ T, ((Finset.univ.filter fun v ↦ v ∉ D g).card : ℝ≥0∞) *
      Measure.haar (range c) ≤ vol (α.core U)ᶜ := by
    intro g hg
    obtain ⟨hgU, hgiU⟩ := hTU g hg
    let W : Set G := (fun x ↦ ι g * x) ⁻¹' range c
    have hWmem : ∀ x ∈ W, ∃ a, x = (ι g)⁻¹ * c a := by
      rintro x ⟨a, ha⟩
      exact ⟨a, by rw [ha, inv_mul_cancel_left]⟩
    have hWU : W ⊆ U := by
      intro x hx
      obtain ⟨a, rfl⟩ := hWmem x hx
      exact hU.mul_mem _ hgiU a
    have hWo : IsOpen W := hco.preimage (continuous_const.mul continuous_id)
    have hWvol : Measure.haar W = Measure.haar (range c) :=
      measure_preimage_mul Measure.haar (ι g) (range c)
    let B : {v : V // v ∉ D g} → Set M := fun v ↦ α.act (r v.1) '' W
    have hBo : ∀ v, IsOpen (B v) := fun v ↦ (hr v.1).2.isOpen_image hWU hWo
    have hBdisj : Pairwise (Function.onFun Disjoint B) := by
      intro v w hvw
      refine Set.disjoint_left.mpr ?_
      rintro q ⟨x, hx, h1⟩ ⟨y, hy, h2⟩
      obtain ⟨a, rfl⟩ := hWmem x hx
      obtain ⟨b, rfl⟩ := hWmem y hy
      refine hvw (Subtype.ext (hsame v.1 w.1 (a * b⁻¹) ?_))
      refine hback _ (hr v.1) _ (hr w.1) _ (hWU hx) _ (hWU hy) ?_ _ ?_ (h1.trans h2.symm)
      · rw [mul_inv_rev, inv_inv, ← map_inv, hc]
        exact hU.mul_mem _ hgU _
      · rw [mul_inv_rev, inv_inv, ← map_inv c, hc b⁻¹, mul_assoc, ← mul_assoc (c a), hc a (ι g),
          mul_assoc, inv_mul_cancel_left, map_mul]
    have hBsub : ⋃ v, B v ⊆ (α.core U)ᶜ := by
      refine iUnion_subset fun v ↦ ?_
      rintro _ ⟨x, hx, rfl⟩ hq
      obtain ⟨a, rfl⟩ := hWmem x hx
      refine v.2 ((hD g v.1).2 ?_)
      have h1 := act_clock_mem_core hc hU hq a⁻¹
      rw [hact _ (hr v.1) _ (hWU hx) _ (hU.clock_mem _) (hU.mul_mem _ (hWU hx) _), mul_assoc,
        ← map_mul, mul_inv_cancel, map_one, mul_one] at h1
      exact h1
    have hBvol : ∀ v, vol (B v) = Measure.haar (range c) := fun v ↦
      (hvol.image hU.isOpen h1U (hr v.1).2 hWU hWo).trans hWvol
    calc ((Finset.univ.filter fun v ↦ v ∉ D g).card : ℝ≥0∞) * Measure.haar (range c)
        = vol (⋃ v, B v) := by
          rw [measure_iUnion hBdisj fun v ↦ (hBo v).measurableSet, tsum_fintype,
            Finset.sum_congr rfl fun v _ ↦ hBvol v, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, Fintype.card_subtype]
      _ ≤ vol (α.core U)ᶜ := measure_mono hBsub
  -- real numbers
  set A : ℝ := (vol univ).toReal with hA
  set h₀ : ℝ := (Measure.haar (range c)).toReal with hh₀
  have hA0 : 0 < A := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hh0 : 0 < h₀ := ENNReal.toReal_pos hη0.ne' hη
  have hcorefin : vol (α.core U) ≠ ∞ := (measure_lt_top_of_subset (subset_univ _) hfin.ne).ne
  have hcompfin : vol (α.core U)ᶜ ≠ ∞ := (measure_lt_top_of_subset (subset_univ _) hfin.ne).ne
  have hr1 : (vol (α.core U)).toReal = Fintype.card V * h₀ := by
    rw [hcorevol, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hr2 : (vol (α.core U)).toReal + (vol (α.core U)ᶜ).toReal = A := by
    rw [← ENNReal.toReal_add hcorefin hcompfin, measure_add_measure_compl hcoreo.measurableSet]
  have hr3 : (1 - δ) * A ≤ Fintype.card V * h₀ := by
    have h1 := ENNReal.toReal_mono hcorefin hcore
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), hr1] at h1
  have hr4 : ∀ g ∈ T, ((Finset.univ.filter fun v ↦ v ∉ D g).card : ℝ) * h₀ ≤ δ * A := by
    intro g hg
    have h1 := ENNReal.toReal_mono hcompfin (hbadvol g hg)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1
    change _ * h₀ ≤ _ at h1
    linarith
  have hVpos : (0 : ℝ) < Fintype.card V := by
    have h1 : 0 < (Fintype.card V : ℝ) * h₀ := lt_of_lt_of_le (mul_pos (by linarith) hA0) hr3
    exact pos_of_mul_pos_left h1 hh0.le
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by exact_mod_cast hVpos)
  refine ⟨{
    V := V
    D := D
    act := act
    κ := κ
    bad := ?_
    inj := ?_
    mul := ?_
    central := ?_
    free := ?_ }⟩
  · intro g hg
    have h1 := hr4 g hg
    have h2 : A ≤ 2 * (Fintype.card V * h₀) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hδ2) hA0.le]
    have h3 : δ * A ≤ δ * (2 * (Fintype.card V * h₀)) := mul_le_mul_of_nonneg_left h2 hδ
    have h4 : 2 * δ * (Fintype.card V * h₀) ≤ ε * (Fintype.card V * h₀) :=
      mul_le_mul_of_nonneg_right hδε (mul_pos hVpos hh0).le
    have h5 : ((Finset.univ.filter fun v ↦ v ∉ D g).card : ℝ) * h₀ ≤
        ε * Fintype.card V * h₀ := by linarith
    exact le_of_mul_le_mul_right h5 hh0
  · intro g hg v hv w hw hvw
    obtain ⟨hgU, hgiU⟩ := hTU g hg
    have h1 := hκ g v hv
    have h2 := hκ g w hw
    rw [hvw] at h1
    -- both points are moved to the base point of the common orbit
    have h3 : ∀ (u : V) (a : C), α.act (r (act g w)) (c a) = α.act (r u) (ι g)⁻¹ →
        α.act (r u) ((ι g)⁻¹ * c a⁻¹) = r (act g w) := by
      intro u a h
      rw [← hact _ (hr u) _ hgiU _ (hU.clock_mem _) (hU.mul_mem _ hgiU _), ← h, map_inv,
        α.act_inv _ _ (hdom _ (hr _) _ (hU.clock_mem a))]
    have h4 := h3 v _ h1
    have h5 := h3 w _ h2
    refine hsame v w ((κ g v)⁻¹ * κ g w) ?_
    refine hback _ (hr v) _ (hr w) _ (hU.mul_mem _ hgiU _) _ (hU.mul_mem _ hgiU _) ?_ _ ?_
      (h4.trans h5.symm)
    · rw [mul_inv_rev, inv_inv, ← map_inv, inv_inv, hc]
      exact hU.mul_mem _ hgU _
    · rw [mul_inv_rev, inv_inv, ← map_inv c, inv_inv, hc (κ g w), mul_assoc,
        ← mul_assoc (c (κ g v)⁻¹), hc (κ g v)⁻¹ (ι g), mul_assoc, inv_mul_cancel_left, map_mul]
  · intro g hg h hh hgh v hv hv' hv''
    have hx := (hTU h hh).2
    have hy := (hTU g hg).2
    have hxy := (hTU (g * h) hgh).2
    have h1 := hκ h v hv
    have h2 := hκ g (act h v) hv'
    have h3 := hκ (g * h) v hv''
    have h4 : (ι (g * h))⁻¹ = (ι h)⁻¹ * (ι g)⁻¹ := by rw [map_mul, mul_inv_rev]
    rw [h4] at hxy h3
    rw [← hact _ (hr v) _ hx _ hy hxy, ← h1,
      hact _ (hr _) _ (hU.clock_mem _) _ hy (by rw [hc]; exact hU.mul_mem _ hy _), hc,
      ← hact _ (hr _) _ hy _ (hU.clock_mem _) (hU.mul_mem _ hy _), ← h2,
      hact _ (hr _) _ (hU.clock_mem _) _ (hU.clock_mem _) (hU.mul_mem _ (hU.clock_mem _) _),
      ← map_mul] at h3
    obtain ⟨h5, h6⟩ := hplace _ _ _ _ h3
    exact ⟨h5, h6.trans (mul_comm _ _)⟩
  · intro j _ v
    have h1 : (ι (z ^ j))⁻¹ = c (ζ ^ j) := by
      rw [map_zpow, hzζ, map_zpow, inv_zpow, inv_inv]
    have h2 : v ∈ D (z ^ j) := by
      rw [hD, h1]
      exact act_clock_mem_core hc hU (hr v) _
    have h3 := hκ (z ^ j) v h2
    rw [h1] at h3
    obtain ⟨h4, h5⟩ := hplace _ _ _ _ h3
    exact ⟨h2, h4, h5⟩
  · intro g hg hgz v hv hgv
    have h1 := hκ g v hv
    rw [hgv] at h1
    have h2 := (hr v).2.injOn (hU.clock_mem _) (hTU g hg).2 h1
    refine hgz (hz g ⟨(κ g v)⁻¹, ?_⟩)
    rw [map_inv, h2, inv_inv]

end Models

/-! ### Groups with a clock are not sofic -/

/-- **A group with a clock is not sofic.** Let `G` be a locally compact group and `c : C → G` an
injective homomorphism from an abelian group into the centre of `G`, with compact open image. Let
`E` be an infinite countable group with property (T), and let `ι : E → G` be a homomorphism which
sends `z ∈ E` to an element of infinite order in the clock `c(C)`, and only the powers of `z` into
the clock. Then `G` is not sofic. -/
theorem not_isSofic_of_clock {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {C : Type*} [CommGroup C]
    (c : C →* G) (hcinj : Function.Injective c) (hc : ∀ a x, c a * x = x * c a)
    (hco : IsOpen (range c)) (hcc : IsCompact (range c)) {E : Type} [Group E] [Infinite E]
    [Countable E] (hT : GroupApproximation.HasKazhdanPropertyT.{0, 0} E) (ι : E →* G) (z : E)
    (ζ : C) (hzζ : ι z = c ζ) (hζ : ∀ j : ℤ, ζ ^ j = 1 → j = 0)
    (hz : ∀ g, ι g ∈ range c → g ∈ Subgroup.zpowers z) : ¬IsSofic G := by
  classical
  rintro ⟨M, U, ε, hne, hU, hmono, hcov, hεpos, hanti, hlim, happ⟩
  refine false_of_cocycleModels hT z ζ⁻¹ (fun j hj ↦ hζ j ?_) fun T ε' hε' ↦ ?_
  · rw [inv_zpow, inv_eq_one] at hj
    exact hj
  -- the union of the cosets of the clock which are needed
  let T' : Finset E := insert 1 (T ∪ T.image fun g ↦ g⁻¹)
  let W : Set G := ⋃ g ∈ T', (fun x ↦ ι g * x) '' range c
  have hWmem : ∀ g ∈ T', ∀ a, ι g * c a ∈ W := fun g hg a ↦
    mem_biUnion (Finset.mem_coe.mpr hg) ⟨_, ⟨a, rfl⟩, rfl⟩
  have hWset : IsClockSet c W := by
    refine ⟨?_, fun a ↦ ?_, ?_⟩
    · exact isOpen_biUnion fun g _ ↦ (isOpenMap_mul_left (ι g)) _ hco
    · have h1 := hWmem 1 (Finset.mem_insert_self _ _) a
      rwa [map_one, one_mul] at h1
    · intro x hx a
      obtain ⟨g, hg, _, ⟨b, rfl⟩, rfl⟩ := mem_iUnion₂.mp hx
      change ι g * c b * c a ∈ W
      rw [mul_assoc, ← map_mul]
      exact hWmem g hg _
  have hWc : IsCompact W :=
    T'.isCompact_biUnion fun g _ ↦ hcc.image (continuous_const.mul continuous_id)
  have hW1 : (1 : G) ∈ W := by
    rw [← map_one c]
    exact hWset.clock_mem 1
  have hTW : ∀ g ∈ T, ι g ∈ W ∧ (ι g)⁻¹ ∈ W := by
    intro g hg
    have h1 := hWmem g (Finset.mem_insert_of_mem (Finset.mem_union_left _ hg)) 1
    have h2 := hWmem g⁻¹ (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg))) 1
    rw [map_one, mul_one] at h1 h2
    rw [map_inv] at h2
    exact ⟨h1, h2⟩
  -- a good member of the sequence
  obtain ⟨i₁, hi₁⟩ := hWc.elim_directed_cover U (fun i ↦ (hU i).1) (by rw [hcov]; exact subset_univ _)
    hmono.directed_le
  have hδ : 0 < min (ε' / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
  obtain ⟨i₂, hi₂⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
  let i := max i₁ i₂
  have hWU : W ⊆ U i := hi₁.trans (hmono (le_max_left _ _))
  have hεi : ε i < min (ε' / 2) (1 / 2) := (hanti (le_max_right _ _)).trans_lt hi₂
  have hε1 : ε i < ε' / 2 := hεi.trans_le (min_le_left _ _)
  have hε2 : ε i < 1 / 2 := hεi.trans_le (min_le_right _ _)
  obtain ⟨vol, hvol, hfin, hcore⟩ := happ i
  -- the space has positive volume
  have hpos : 0 < vol univ := by
    obtain ⟨p⟩ := hne i
    obtain ⟨O, hO, h1O, hpO⟩ := (M i).isHomogeneous p
    have h1 := hvol.image hO h1O hpO Subset.rfl hO
    refine lt_of_lt_of_le ?_ (measure_mono (subset_univ ((M i).α.act p '' O)))
    rw [h1]
    exact hO.measure_pos _ ⟨1, h1O⟩
  refine exists_cocycleModel (M i).α hvol hfin hpos hcinj hc hco hcc ι z ζ⁻¹ ?_ hz hWset T hTW
    (hεpos i).le (by linarith) (by linarith : 2 * ε i ≤ ε') ?_
  · rw [map_inv, inv_inv]
    exact hzζ
  · exact hcore.trans (measure_mono (PartialRightAction.core_anti hWset.isOpen hW1 hWU))

end SoficSectionConjecture
