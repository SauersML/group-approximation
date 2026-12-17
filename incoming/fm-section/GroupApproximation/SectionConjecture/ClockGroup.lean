import GroupApproximation.SectionConjecture.LocalModel
import GroupApproximation.SectionConjecture.FiniteModels
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Metrizable.Urysohn

/-!
# A group with a clock, its action on a profinite group, and the section

The data (`ClockData`): a countable group `E` with a central element `z`, a profinite group `P` with
a central compact subgroup `κ : C → P` (the *clock*), and a homomorphism `j : E → P` which sends `z`
to an element `κ ζ` of infinite order in the clock, and only the powers of `z` into the clock.

* The group (`ClockData.G`): the pairs `(q, x)` in `E/⟨z⟩ × P` such that `x ∈ j(e) κ(C)` for a
  representative `e` of `q`. Here `E/⟨z⟩` is discrete. It is a closed subgroup of `E/⟨z⟩ × P`, so it
  is locally compact, and the clock is a compact open central subgroup of it.
* The action: `(q, x)` acts on `P` as the left translation by `x`. The action is free, and preserves
  the Haar probability measure.
* The section (`ClockData.S`): a continuous map `ρ : P → C` with `ρ(κ(a) x) = a ρ(x)` is part of the
  data. The section is `S = {ρ = 1}`; it meets each orbit of the clock in exactly one point.
* The measure of Bowen and Burton on `S` is computed in `isSectionMeasure`.
* The relation on `S` is sofic (`isSoficRelation`): the finite quotients of `P` are finite models
  of it.
* The discrete group `E/⟨z⟩` acts freely on `S` with the same relation (`orbitRelOn_iff_smul`).
* The group is unimodular (`isMulRightInvariant_haar`).
* The group is not sofic if `E` is infinite and has property (T) (`not_isSofic`).
-/

set_option linter.unusedSectionVars false

namespace SectionConjecture

open MeasureTheory Set Topology Filter
open scoped Pointwise ENNReal

/-! ### Three facts on Haar measures -/

section Haar

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
  [BorelSpace H]

/-- The Haar measure of total mass `1` on a compact group. -/
noncomputable def unitHaar (H : Type*) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] [CompactSpace H] : Measure H :=
  Measure.haarMeasure ⊤

instance [CompactSpace H] : (unitHaar H).IsHaarMeasure :=
  inferInstanceAs
    (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts H)).IsHaarMeasure

instance [CompactSpace H] : IsProbabilityMeasure (unitHaar H) :=
  ⟨Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts H))⟩

/-- Let a compact group `C` act on the group `H` by left translations through a map `c`, and let
`r : H → C` satisfy `r (c a * x) = a * r x`. If `B` is invariant under `C`, then `r` sends a left
invariant measure on `B` to a multiple of the Haar measure of `C`. -/
theorem measure_fiber {C : Type*} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [CompactSpace C] [MeasurableSpace C] [BorelSpace C] (lam : Measure H) [lam.IsMulLeftInvariant]
    (c : C → H) (r : H → C) (hr : Measurable r) (hrc : ∀ a x, r (c a * x) = a * r x) {B : Set H}
    (hB : MeasurableSet B) (hBc : ∀ a x, c a * x ∈ B ↔ x ∈ B) (hBfin : lam B ≠ ∞) {W : Set C}
    (hW : MeasurableSet W) : lam (B ∩ r ⁻¹' W) = lam B * unitHaar C W := by
  set m : Measure C := (lam.restrict B).map r with hm
  have hmW : ∀ W : Set C, MeasurableSet W → m W = lam (B ∩ r ⁻¹' W) := by
    intro W hW
    rw [hm, Measure.map_apply hr hW, Measure.restrict_apply (hr hW), inter_comm]
  haveI : IsFiniteMeasure m := by
    refine ⟨?_⟩
    rw [hmW univ MeasurableSet.univ, preimage_univ, inter_univ]
    exact lt_top_iff_ne_top.mpr hBfin
  haveI : m.IsMulLeftInvariant := by
    refine ⟨fun a ↦ ?_⟩
    have h1 : (fun b ↦ a * b) ∘ r = r ∘ fun x ↦ c a * x := funext fun x ↦ (hrc a x).symm
    have h2 := Measure.restrict_map (μ := lam) (measurable_const_mul (c a)) hB
    have h3 : (fun x ↦ c a * x) ⁻¹' B = B := ext (hBc a)
    rw [map_mul_left_eq_self, h3] at h2
    rw [hm, Measure.map_map (measurable_const_mul a) hr, h1,
      ← Measure.map_map hr (measurable_const_mul (c a)), ← h2]
  have h4 := Measure.isMulInvariant_eq_smul_of_compactSpace m (unitHaar C)
  have h5 : m univ = Measure.haarScalarFactor m (unitHaar C) := by
    conv_lhs => rw [h4]
    rw [Measure.smul_apply, measure_univ]
    simp
  rw [← hmW W hW, h4, Measure.smul_apply, ← inter_univ B, ← preimage_univ (f := r),
    ← hmW univ MeasurableSet.univ, h5]
  rfl

/-- The cosets of an open subgroup of a compact group have the same measure. -/
theorem measure_coset [CompactSpace H] (N : Subgroup H) (hN : IsOpen (N : Set H))
    [Fintype (H ⧸ N)] (v : H ⧸ N) :
    unitHaar H ((QuotientGroup.mk : H → H ⧸ N) ⁻¹' {v}) * Fintype.card (H ⧸ N) = 1 := by
  haveI : DiscreteTopology (H ⧸ N) := QuotientGroup.discreteTopology hN
  have h1 : ∀ v : H ⧸ N, unitHaar H ((QuotientGroup.mk : H → H ⧸ N) ⁻¹' {v}) = unitHaar H N := by
    intro v
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
    have h2 : (QuotientGroup.mk : H → H ⧸ N) ⁻¹' {QuotientGroup.mk g} =
        (fun x ↦ g⁻¹ * x) ⁻¹' (N : Set H) := by
      ext x
      change (QuotientGroup.mk x : H ⧸ N) = QuotientGroup.mk g ↔ g⁻¹ * x ∈ N
      rw [eq_comm]
      exact QuotientGroup.eq
    rw [h2, measure_preimage_mul]
  have h3 : unitHaar H univ = ∑ v : H ⧸ N, unitHaar H ((QuotientGroup.mk : H → H ⧸ N) ⁻¹' {v}) := by
    have h4 : (univ : Set H) = ⋃ v : H ⧸ N, (QuotientGroup.mk : H → H ⧸ N) ⁻¹' {v} := by
      ext x
      simp
    rw [h4, measure_iUnion, tsum_fintype]
    · intro v w hvw
      refine Set.disjoint_left.mpr fun x hx hy ↦ hvw ?_
      have h5 : (QuotientGroup.mk x : H ⧸ N) = v := hx
      have h6 : (QuotientGroup.mk x : H ⧸ N) = w := hy
      exact h5.symm.trans h6
    · exact fun v ↦ ((isOpen_discrete {v}).preimage QuotientGroup.continuous_mk).measurableSet
  rw [measure_univ, Finset.sum_congr rfl fun v _ ↦ h1 v, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h3
  rw [h1 v, mul_comm]
  exact h3.symm

/-- A group with a compact open set of central elements is unimodular: left and right translates of
this set agree. -/
theorem isMulRightInvariant_haar_of_central [LocallyCompactSpace H] [SecondCountableTopology H]
    {K : Set H} (hKo : IsOpen K) (hKc : IsCompact K) (hKn : K.Nonempty)
    (hcen : ∀ k ∈ K, ∀ g, k * g = g * k) : (Measure.haar : Measure H).IsMulRightInvariant := by
  refine ⟨fun g ↦ ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : NNReal,
      Measure.map (· * g) (Measure.haar : Measure H) = c • (Measure.haar : Measure H) :=
    ⟨_, Measure.isMulLeftInvariant_eq_smul _ _⟩
  have h2 : (fun x ↦ x * g) ⁻¹' K = (fun x ↦ g * x) ⁻¹' K := by
    ext x
    constructor
    · intro hx
      have h : x * g = g * x := mul_right_cancel ((hcen _ hx g).trans (mul_assoc g x g).symm)
      have hx' : x * g ∈ K := hx
      rwa [h] at hx'
    · intro hx
      have h : x * g = g * x := mul_left_cancel ((mul_assoc g x g).symm.trans (hcen _ hx g))
      change x * g ∈ K
      rw [h]
      exact hx
  have h3 : Measure.map (· * g) (Measure.haar : Measure H) K = Measure.haar K := by
    rw [Measure.map_apply (measurable_mul_const g) hKo.measurableSet, h2, measure_preimage_mul]
  rw [hc, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at h3
  have h4 : c = 1 := ENNReal.coe_eq_one.mp
    ((ENNReal.mul_eq_right (hKo.measure_pos _ hKn).ne' hKc.measure_lt_top.ne).mp h3)
  rw [hc, h4, one_smul]

end Haar

/-! ### The data -/

/-- The data from which the group with a clock is made. -/
structure ClockData (C E P : Type) [CommGroup C] [TopologicalSpace C] [Group E] [Group P]
    [TopologicalSpace P] where
  /-- The clock. -/
  κ : C →* P
  continuous_κ : Continuous κ
  central : ∀ a x, κ a * x = x * κ a
  /-- The position of a point on its orbit under the clock. -/
  ρ : P → C
  continuous_ρ : Continuous ρ
  ρ_mul : ∀ a x, ρ (κ a * x) = a * ρ x
  ρ_one : ρ 1 = 1
  /-- The homomorphism from the countable group. -/
  j : E →* P
  /-- The central element which runs through the clock. -/
  z : E
  z_central : ∀ g, z * g = g * z
  /-- Its image in the clock. -/
  ζ : C
  j_z : j z = κ ζ
  zpow_ζ : ∀ n : ℤ, ζ ^ n = 1 → n = 0
  mem_zpowers : ∀ g a, j g = κ a → g ∈ Subgroup.zpowers z

namespace ClockData

section Algebra

variable {C E P : Type} [CommGroup C] [TopologicalSpace C] [Group E] [Group P] [TopologicalSpace P]
  (D : ClockData C E P)

theorem ρ_κ (a : C) : D.ρ (D.κ a) = a := by
  have h := D.ρ_mul a 1
  rwa [mul_one, D.ρ_one, mul_one] at h

theorem κ_injective : Function.Injective D.κ := by
  intro a b h
  rw [← D.ρ_κ a, h, D.ρ_κ]

instance normal_zpowers : (Subgroup.zpowers D.z).Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
  have h : Commute g D.z := (D.z_central g).symm
  rw [(h.zpow_right k).eq, mul_inv_cancel_right]
  exact hn

instance normal_range : D.κ.range.Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp hn
  rw [← D.central, mul_inv_cancel_right]
  exact hn

/-- The discrete quotient `E/⟨z⟩`. -/
abbrev Q : Type := E ⧸ Subgroup.zpowers D.z

/-- The group with a clock. -/
def G : Subgroup (D.Q × P) where
  carrier := {p | ∃ (e : E) (a : C), p = ((e : D.Q), D.j e * D.κ a)}
  mul_mem' := by
    rintro _ _ ⟨e, a, rfl⟩ ⟨e', a', rfl⟩
    refine ⟨e * e', a * a', Prod.ext rfl ?_⟩
    change D.j e * D.κ a * (D.j e' * D.κ a') = D.j (e * e') * D.κ (a * a')
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc (D.κ a), D.central, mul_assoc, mul_assoc]
  one_mem' := by
    refine ⟨1, 1, Prod.ext rfl ?_⟩
    change (1 : P) = D.j 1 * D.κ 1
    rw [map_one, map_one, mul_one]
  inv_mem' := by
    rintro _ ⟨e, a, rfl⟩
    refine ⟨e⁻¹, a⁻¹, Prod.ext rfl ?_⟩
    change (D.j e * D.κ a)⁻¹ = D.j e⁻¹ * D.κ a⁻¹
    rw [mul_inv_rev, map_inv D.j, ← map_inv D.κ]
    exact D.central _ _

theorem exists_rep (g : D.G) : ∃ (e : E) (a : C), (g : D.Q × P) = ((e : D.Q), D.j e * D.κ a) := g.2

/-- The clock in the group. -/
def clock : C →* D.G where
  toFun a := ⟨(1, D.κ a), 1, a, Prod.ext rfl (by
    change D.κ a = D.j 1 * D.κ a
    rw [map_one, one_mul])⟩
  map_one' := Subtype.ext (Prod.ext rfl (map_one D.κ))
  map_mul' a b := Subtype.ext (Prod.ext (mul_one (1 : D.Q)).symm (map_mul D.κ a b))

/-- The homomorphism from the countable group to the group with a clock. -/
def incl : E →* D.G where
  toFun e := ⟨((e : D.Q), D.j e), e, 1, Prod.ext rfl (by
    change D.j e = D.j e * D.κ 1
    rw [map_one, mul_one])⟩
  map_one' := Subtype.ext (Prod.ext rfl (map_one D.j))
  map_mul' e e' := Subtype.ext (Prod.ext rfl (map_mul D.j e e'))

theorem clock_injective : Function.Injective D.clock := fun _ _ h ↦
  D.κ_injective (congrArg (fun g : D.G ↦ (g : D.Q × P).2) h)

theorem clock_central (a : C) (g : D.G) : D.clock a * g = g * D.clock a := by
  refine Subtype.ext (Prod.ext ?_ (D.central a (g : D.Q × P).2))
  change 1 * (g : D.Q × P).1 = (g : D.Q × P).1 * 1
  rw [one_mul, mul_one]

theorem mem_range_clock (g : D.G) : g ∈ range D.clock ↔ (g : D.Q × P).1 = 1 := by
  constructor
  · rintro ⟨a, rfl⟩
    rfl
  · intro h1
    obtain ⟨e, a, h⟩ := D.exists_rep g
    rw [h] at h1
    have h2 : e ∈ Subgroup.zpowers D.z := (QuotientGroup.eq_one_iff e).mp h1
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp h2
    refine ⟨D.ζ ^ n * a, Subtype.ext ?_⟩
    rw [h]
    refine Prod.ext h1.symm ?_
    change D.κ (D.ζ ^ n * a) = D.j (D.z ^ n) * D.κ a
    rw [map_mul, map_zpow, map_zpow, D.j_z]

theorem incl_z : D.incl D.z = D.clock D.ζ := by
  refine Subtype.ext (Prod.ext ?_ D.j_z)
  exact (QuotientGroup.eq_one_iff D.z).mpr (Subgroup.mem_zpowers D.z)

theorem mem_zpowers_of_incl (g : E) (h : D.incl g ∈ range D.clock) :
    g ∈ Subgroup.zpowers D.z :=
  (QuotientGroup.eq_one_iff g).mp ((D.mem_range_clock _).mp h)

/-- The group acts on `P` by left translations. -/
instance : MulAction D.G P :=
  MulAction.compHom P ((MonoidHom.snd D.Q P).comp D.G.subtype)

theorem smul_def (g : D.G) (x : P) : g • x = (g : D.Q × P).2 * x := rfl

/-- The action is free. -/
theorem eq_one_of_smul_eq (g : D.G) (x : P) (h : g • x = x) : g = 1 := by
  rw [smul_def, mul_eq_right] at h
  obtain ⟨e, a, he⟩ := D.exists_rep g
  have h1 : D.j e * D.κ a = 1 := by rw [he] at h; exact h
  have h2 : e ∈ Subgroup.zpowers D.z := by
    refine D.mem_zpowers e a⁻¹ ?_
    rw [map_inv]
    exact eq_inv_of_mul_eq_one_left h1
  refine Subtype.ext (Prod.ext ?_ h)
  rw [he]
  exact (QuotientGroup.eq_one_iff e).mpr h2

/-- An element of the group is determined by its action on `P`. -/
theorem snd_injective : Function.Injective ((MonoidHom.snd D.Q P).comp D.G.subtype) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  refine D.eq_one_of_smul_eq g 1 ?_
  rw [smul_def, mul_one]
  exact hg

/-- The section. -/
def S : Set P := {x | D.ρ x = 1}

/-- The point of the section on the clock orbit of `x`. -/
def toS (x : P) : D.S :=
  ⟨(D.κ (D.ρ x))⁻¹ * x, by
    change D.ρ _ = 1
    rw [← map_inv, D.ρ_mul, inv_mul_cancel]⟩

theorem toS_coe (s : D.S) : D.toS s = s := by
  refine Subtype.ext ?_
  change (D.κ (D.ρ s))⁻¹ * (s : P) = s
  rw [show D.ρ s = 1 from s.2, map_one, inv_one, one_mul]

theorem toS_κ_mul (a : C) (x : P) : D.toS (D.κ a * x) = D.toS x := by
  refine Subtype.ext ?_
  change (D.κ (D.ρ (D.κ a * x)))⁻¹ * (D.κ a * x) = (D.κ (D.ρ x))⁻¹ * x
  rw [D.ρ_mul, map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem κ_ρ_mul_toS (x : P) : D.κ (D.ρ x) * (D.toS x : P) = x := mul_inv_cancel_left _ _

theorem toS_j_toS (y x : P) : D.toS (y * (D.toS x : P)) = D.toS (y * x) := by
  change D.toS (y * ((D.κ (D.ρ x))⁻¹ * x)) = D.toS (y * x)
  rw [← map_inv, ← mul_assoc, ← D.central, mul_assoc, D.toS_κ_mul]

/-- Two points of the section are related if and only if an element of `E` moves one to the other,
up to the clock. -/
theorem orbitRelOn_iff (x y : D.S) :
    orbitRelOn D.G D.S x y ↔ ∃ e, D.toS (D.j e * (x : P)) = y := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨e, a, he⟩ := D.exists_rep g
    refine ⟨e, ?_⟩
    rw [smul_def, he] at hg
    change D.j e * D.κ a * (x : P) = y at hg
    rw [← D.central, mul_assoc] at hg
    rw [← D.toS_κ_mul a, hg, D.toS_coe]
  · rintro ⟨e, rfl⟩
    refine ⟨D.clock (D.ρ (D.j e * (x : P)))⁻¹ * D.incl e, ?_⟩
    rw [smul_def]
    change D.κ (D.ρ (D.j e * (x : P)))⁻¹ * D.j e * (x : P) =
      (D.κ (D.ρ (D.j e * (x : P))))⁻¹ * (D.j e * (x : P))
    rw [map_inv, mul_assoc]

/-- The action of the countable group on the section, up to the clock. -/
def transHom : E →* Equiv.Perm D.S where
  toFun e :=
    { toFun := fun s ↦ D.toS (D.j e * (s : P))
      invFun := fun s ↦ D.toS (D.j e⁻¹ * (s : P))
      left_inv := fun s ↦ by
        change D.toS (D.j e⁻¹ * (D.toS (D.j e * (s : P)) : P)) = s
        rw [D.toS_j_toS, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul, D.toS_coe]
      right_inv := fun s ↦ by
        change D.toS (D.j e * (D.toS (D.j e⁻¹ * (s : P)) : P)) = s
        rw [D.toS_j_toS, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul, D.toS_coe] }
  map_one' := by
    refine Equiv.ext fun s ↦ ?_
    change D.toS (D.j 1 * (s : P)) = s
    rw [map_one, one_mul, D.toS_coe]
  map_mul' e e' := by
    refine Equiv.ext fun s ↦ ?_
    change D.toS (D.j (e * e') * (s : P)) = D.toS (D.j e * (D.toS (D.j e' * (s : P)) : P))
    rw [D.toS_j_toS, map_mul, mul_assoc]

/-- The central element acts trivially on the section, so that the quotient `E/⟨z⟩` acts. -/
def quotHom : D.Q →* Equiv.Perm D.S :=
  QuotientGroup.lift (Subgroup.zpowers D.z) D.transHom fun e he ↦ by
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp he
    refine MonoidHom.mem_ker.mpr (Equiv.ext fun s ↦ ?_)
    change D.toS (D.j (D.z ^ n) * (s : P)) = s
    rw [map_zpow, D.j_z, ← map_zpow, D.toS_κ_mul, D.toS_coe]

instance : MulAction D.Q D.S := MulAction.compHom D.S D.quotHom

theorem mk_smul (e : E) (s : D.S) : (e : D.Q) • s = D.toS (D.j e * (s : P)) := rfl

/-- The action of the discrete quotient on the section is free. -/
theorem eq_one_of_mk_smul_eq (q : D.Q) (s : D.S) (h : q • s = s) : q = 1 := by
  obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective q
  have h1 : D.toS (D.j e * (s : P)) = s := h
  have h2 := D.κ_ρ_mul_toS (D.j e * (s : P))
  rw [h1] at h2
  exact (QuotientGroup.eq_one_iff e).mpr (D.mem_zpowers e _ (mul_right_cancel h2).symm)

/-- The orbits of the discrete quotient are the classes of the relation on the section. -/
theorem orbitRelOn_iff_smul (x y : D.S) : orbitRelOn D.G D.S x y ↔ ∃ q : D.Q, q • x = y := by
  rw [D.orbitRelOn_iff]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨(e : D.Q), he⟩
  · rintro ⟨q, hq⟩
    obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨e, hq⟩

end Algebra

/-! ### The topology -/

section Topology

variable {C E P : Type} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
  [Group E] [TopologicalSpace E] [DiscreteTopology E] [Countable E]
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
  [SecondCountableTopology P] (D : ClockData C E P)

instance : DiscreteTopology D.Q := QuotientGroup.discreteTopology (isOpen_discrete _)

theorem isClosed_G : IsClosed (D.G : Set (D.Q × P)) := by
  have h : (D.G : Set (D.Q × P)) =
      {p | D.κ (D.ρ ((D.j p.1.out)⁻¹ * p.2)) = (D.j p.1.out)⁻¹ * p.2} := by
    ext ⟨q, x⟩
    constructor
    · rintro ⟨e, a, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      obtain ⟨⟨w, hw⟩, hout⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.zpowers D.z) e
      change (e : D.Q).out = e * w at hout
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
      have h1 : (D.j ((e : D.Q).out))⁻¹ * (D.j e * D.κ a) = D.κ ((D.ζ ^ n)⁻¹ * a) := by
        rw [hout, map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left, map_mul, map_inv, map_zpow,
          map_zpow, D.j_z]
      change D.κ (D.ρ ((D.j ((e : D.Q).out))⁻¹ * (D.j e * D.κ a))) =
        (D.j ((e : D.Q).out))⁻¹ * (D.j e * D.κ a)
      rw [h1, D.ρ_κ]
    · intro h
      change D.κ (D.ρ ((D.j q.out)⁻¹ * x)) = (D.j q.out)⁻¹ * x at h
      refine ⟨q.out, D.ρ ((D.j q.out)⁻¹ * x), Prod.ext (QuotientGroup.out_eq' q).symm ?_⟩
      change x = D.j q.out * D.κ (D.ρ ((D.j q.out)⁻¹ * x))
      rw [h, mul_inv_cancel_left]
  have h1 : Continuous fun p : D.Q × P ↦ (D.j p.1.out)⁻¹ * p.2 :=
    ((continuous_of_discreteTopology (f := fun q : D.Q ↦ (D.j q.out)⁻¹)).comp
      continuous_fst).mul continuous_snd
  rw [h]
  exact isClosed_eq (D.continuous_κ.comp (D.continuous_ρ.comp h1)) h1

instance : LocallyCompactSpace D.Q :=
  ⟨fun x _ hn ↦ ⟨{x}, (isOpen_discrete {x}).mem_nhds rfl,
    singleton_subset_iff.mpr (mem_of_mem_nhds hn), isCompact_singleton⟩⟩

instance : LocallyCompactSpace D.G :=
  D.isClosed_G.isClosedEmbedding_subtypeVal.locallyCompactSpace

instance : SecondCountableTopology D.G := by
  haveI : Countable D.Q :=
    (QuotientGroup.mk_surjective (s := Subgroup.zpowers D.z)).countable
  haveI : SecondCountableTopology D.Q := inferInstance
  exact (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : D.G → D.Q × P)).secondCountableTopology

theorem continuous_clock : Continuous D.clock := by
  have h : Continuous fun a ↦ ((1 : D.Q), D.κ a) := continuous_const.prodMk D.continuous_κ
  exact h.subtype_mk fun a ↦ (D.clock a).2

theorem isOpen_range_clock : IsOpen (range D.clock) := by
  have h : range D.clock = (fun g : D.G ↦ (g : D.Q × P).1) ⁻¹' {1} := ext D.mem_range_clock
  rw [h]
  exact (isOpen_discrete {1}).preimage (continuous_fst.comp continuous_subtype_val)

theorem isCompact_range_clock : IsCompact (range D.clock) := isCompact_range D.continuous_clock

instance : ContinuousSMul D.G P := by
  refine ⟨?_⟩
  change Continuous fun q : D.G × P ↦ (q.1 : D.Q × P).2 * q.2
  exact (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).mul continuous_snd

theorem isClosed_S [T2Space C] : IsClosed D.S := isClosed_singleton.preimage D.continuous_ρ

theorem continuous_toS : Continuous D.toS := by
  have h : Continuous fun x ↦ (D.κ (D.ρ x))⁻¹ * x :=
    (D.continuous_κ.comp D.continuous_ρ).inv.mul continuous_id
  exact h.subtype_mk fun x ↦ (D.toS x).2

/-- The map which an element of `E` induces on the section. -/
def trans (e : E) : D.S ≃ₜ D.S where
  toFun s := D.toS (D.j e * (s : P))
  invFun s := D.toS (D.j e⁻¹ * (s : P))
  left_inv s := by
    change D.toS (D.j e⁻¹ * (D.toS (D.j e * (s : P)) : P)) = s
    rw [D.toS_j_toS, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul, D.toS_coe]
  right_inv s := by
    change D.toS (D.j e * (D.toS (D.j e⁻¹ * (s : P)) : P)) = s
    rw [D.toS_j_toS, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul, D.toS_coe]
  continuous_toFun := D.continuous_toS.comp (continuous_const.mul continuous_subtype_val)
  continuous_invFun := D.continuous_toS.comp (continuous_const.mul continuous_subtype_val)

theorem trans_apply (e : E) (s : D.S) : D.trans e s = D.toS (D.j e * (s : P)) := rfl

/-- The group with a clock is unimodular. -/
theorem isMulRightInvariant_haar [MeasurableSpace D.G] [BorelSpace D.G] :
    (Measure.haar : Measure D.G).IsMulRightInvariant :=
  isMulRightInvariant_haar_of_central D.isOpen_range_clock D.isCompact_range_clock
    ⟨1, 1, map_one _⟩ (by
      rintro _ ⟨a, rfl⟩ g
      exact D.clock_central a g)

/-- **The group with a clock is not sofic** if `E` is infinite and has property (T). -/
theorem not_isSofic [Infinite E] (hT : GroupApproximation.HasKazhdanPropertyT.{0, 0} E)
    [MeasurableSpace D.G] [BorelSpace D.G] : ¬IsSofic D.G :=
  not_isSofic_of_clock D.clock D.clock_injective D.clock_central D.isOpen_range_clock
    D.isCompact_range_clock hT D.incl D.z D.ζ D.incl_z D.zpow_ζ D.mem_zpowers_of_incl

end Topology

/-! ### The section and its measure -/

section Measure

variable {C E P : Type} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
  [T2Space C] [MeasurableSpace C] [BorelSpace C]
  [Group E] [TopologicalSpace E] [DiscreteTopology E] [Countable E]
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
  [SecondCountableTopology P] [MeasurableSpace P] [BorelSpace P] (D : ClockData C E P)

instance : SMulInvariantMeasure D.G P (unitHaar P) :=
  ⟨fun g A _ ↦ measure_preimage_mul (unitHaar P) (g : D.Q × P).2 A⟩

theorem isCompleteLacunarySection :
    IsCompleteLacunarySection (unitHaar P) (range D.clock) D.S where
  measurableSet := D.isClosed_S.measurableSet
  conull := Eventually.of_forall fun x ↦
    ⟨D.clock (D.ρ x), D.toS x, (D.toS x).2, D.κ_ρ_mul_toS x⟩
  isOpen := D.isOpen_range_clock
  one_mem := ⟨1, map_one _⟩
  lacunary := by
    intro x hx
    ext y
    constructor
    · rintro ⟨⟨_, ⟨a, rfl⟩, rfl⟩, hy⟩
      have h1 : D.ρ (D.κ a * x) = 1 := hy
      rw [D.ρ_mul, show D.ρ x = 1 from hx, mul_one] at h1
      rw [h1, map_one, one_smul]
      exact mem_singleton x
    · rintro rfl
      exact ⟨⟨1, ⟨1, map_one _⟩, one_smul _ _⟩, hx⟩

variable [MeasurableSpace D.G] [BorelSpace D.G]

/-- The measure of Bowen and Burton on the section. -/
noncomputable def sectionMeasure : Measure D.S :=
  (Measure.haar (range D.clock))⁻¹ • (unitHaar P).map D.toS

theorem haar_clock_ne_zero : Measure.haar (range D.clock) ≠ 0 :=
  (D.isOpen_range_clock.measure_pos _ ⟨1, 1, map_one _⟩).ne'

theorem haar_clock_ne_top : Measure.haar (range D.clock) ≠ ∞ :=
  D.isCompact_range_clock.measure_lt_top.ne

theorem sectionMeasure_apply {A : Set D.S} (hA : MeasurableSet A) :
    D.sectionMeasure A = (Measure.haar (range D.clock))⁻¹ * unitHaar P (D.toS ⁻¹' A) := by
  rw [sectionMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply D.continuous_toS.measurable hA]

theorem sectionMeasure_univ : D.sectionMeasure univ = (Measure.haar (range D.clock))⁻¹ := by
  rw [D.sectionMeasure_apply MeasurableSet.univ, preimage_univ, measure_univ, mul_one]

instance : IsFiniteMeasure D.sectionMeasure := by
  refine ⟨?_⟩
  rw [D.sectionMeasure_univ]
  exact ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr D.haar_clock_ne_zero)

/-- **The measure on the section.** The equation of Bowen and Burton holds for every admissible
neighborhood. -/
theorem isSectionMeasure :
    IsSectionMeasure (unitHaar P) (range D.clock) D.S D.sectionMeasure := by
  intro V hV h1 _ hVU A hA
  have hVsub : V ⊆ range D.clock := fun v hv ↦ hVU ⟨v, hv, 1, h1, mul_one v⟩
  have hW : IsOpen (D.clock ⁻¹' V) := hV.preimage D.continuous_clock
  have hB : MeasurableSet (D.toS ⁻¹' A) := D.continuous_toS.measurable hA
  have key1 := measure_fiber (unitHaar P) D.κ D.ρ D.continuous_ρ.measurable D.ρ_mul hB
    (fun a x ↦ by
      change D.toS (D.κ a * x) ∈ A ↔ D.toS x ∈ A
      rw [D.toS_κ_mul]) (measure_ne_top _ _) hW.measurableSet
  have key2 := measure_fiber (Measure.haar : Measure D.G) D.clock
    (fun g ↦ D.ρ (g : D.Q × P).2)
    (D.continuous_ρ.comp (continuous_snd.comp continuous_subtype_val)).measurable
    (fun a g ↦ D.ρ_mul a (g : D.Q × P).2) D.isOpen_range_clock.measurableSet
    (fun a g ↦ by
      rw [D.mem_range_clock, D.mem_range_clock]
      change 1 * (g : D.Q × P).1 = 1 ↔ _
      rw [one_mul]) D.haar_clock_ne_top hW.measurableSet
  have hV' : range D.clock ∩ (fun g : D.G ↦ D.ρ (g : D.Q × P).2) ⁻¹' (D.clock ⁻¹' V) = V := by
    ext g
    constructor
    · rintro ⟨⟨a, rfl⟩, ha⟩
      have h2 : D.clock (D.ρ (D.κ a)) ∈ V := ha
      rwa [D.ρ_κ] at h2
    · intro hg
      obtain ⟨a, rfl⟩ := hVsub hg
      refine ⟨⟨a, rfl⟩, ?_⟩
      change D.clock (D.ρ (D.κ a)) ∈ V
      rwa [D.ρ_κ]
  have hVA : V • ((↑) '' A : Set P) = D.toS ⁻¹' A ∩ D.ρ ⁻¹' (D.clock ⁻¹' V) := by
    ext x
    constructor
    · rintro ⟨g, hg, _, ⟨s, hs, rfl⟩, rfl⟩
      obtain ⟨a, rfl⟩ := hVsub hg
      refine ⟨?_, ?_⟩
      · change D.toS (D.κ a * (s : P)) ∈ A
        rwa [D.toS_κ_mul, D.toS_coe]
      · change D.clock (D.ρ (D.κ a * (s : P))) ∈ V
        rwa [D.ρ_mul, show D.ρ s = 1 from s.2, mul_one]
    · rintro ⟨hx1, hx2⟩
      exact ⟨D.clock (D.ρ x), hx2, (D.toS x : P), ⟨_, hx1, rfl⟩, D.κ_ρ_mul_toS x⟩
  have h3 : Measure.haar V = Measure.haar (range D.clock) * unitHaar C (D.clock ⁻¹' V) :=
    (congrArg Measure.haar hV').symm.trans key2
  have h4 : unitHaar C (D.clock ⁻¹' V) ≠ 0 :=
    (hW.measure_pos _ ⟨1, by change D.clock 1 ∈ V; rwa [map_one]⟩).ne'
  rw [hVA, key1, h3, ENNReal.mul_div_mul_right _ _ h4 (measure_ne_top _ _),
    D.sectionMeasure_apply hA, div_eq_mul_inv, mul_comm]

/-! ### The relation on the section is sofic -/

theorem measurePreserving_trans (e : E) :
    MeasurePreserving (D.trans e) D.sectionMeasure D.sectionMeasure := by
  refine ⟨(D.trans e).continuous.measurable, ?_⟩
  have h1 : (D.trans e) ∘ D.toS = D.toS ∘ fun x ↦ D.j e * x :=
    funext fun x ↦ D.toS_j_toS (D.j e) x
  rw [sectionMeasure, Measure.map_smul,
    Measure.map_map (D.trans e).continuous.measurable D.continuous_toS.measurable, h1,
    ← Measure.map_map D.continuous_toS.measurable (measurable_const_mul _), map_mul_left_eq_self]

/-- If `E/⟨z⟩` is residually finite, then the relation on the section is the orbit relation of a
free action of a residually finite group: the section forgets the central extension. -/
theorem isFreeOrbitRelation (hQ : Group.ResiduallyFinite D.Q) :
    IsFreeOrbitRelationOfResiduallyFinite D.sectionMeasure (orbitRelOn D.G D.S) := by
  refine ⟨D.Q, inferInstance, (QuotientGroup.mk_surjective (s := Subgroup.zpowers D.z)).countable,
    hQ, inferInstance, D.eq_one_of_mk_smul_eq, fun q ↦ ?_, D.orbitRelOn_iff_smul⟩
  obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective q
  exact D.measurePreserving_trans e

theorem isOpen_model (N : OpenNormalSubgroup P) :
    IsOpen ((N.toSubgroup ⊔ D.κ.range : Subgroup P) : Set P) :=
  Subgroup.isOpen_mono le_sup_left N.toOpenSubgroup.isOpen

/-- The finite quotients of `P` are finite models of the relation on the section. -/
noncomputable def model (e : ℕ → E) (N : OpenNormalSubgroup P) :
    FiniteModel D.sectionMeasure fun n ↦ D.trans (e n) :=
  haveI : Finite (P ⧸ (N.toSubgroup ⊔ D.κ.range)) :=
    Subgroup.quotient_finite_of_isOpen _ (D.isOpen_model N)
  haveI : DiscreteTopology (P ⧸ (N.toSubgroup ⊔ D.κ.range)) :=
    QuotientGroup.discreteTopology (D.isOpen_model N)
  letI : Fintype (P ⧸ (N.toSubgroup ⊔ D.κ.range)) := Fintype.ofFinite _
  have hmk : ∀ x : P, (QuotientGroup.mk (D.toS x : P) : P ⧸ (N.toSubgroup ⊔ D.κ.range)) =
      QuotientGroup.mk x := by
    intro x
    refine QuotientGroup.eq.mpr (Subgroup.mem_sup_right ⟨D.ρ x, ?_⟩)
    refine (inv_mul_eq_iff_eq_mul.mpr ?_).symm
    rw [← D.central]
    exact (D.κ_ρ_mul_toS x).symm
  have hmeas : ∀ v : P ⧸ (N.toSubgroup ⊔ D.κ.range), MeasurableSet
      ((fun s : D.S ↦ (QuotientGroup.mk (s : P) : P ⧸ (N.toSubgroup ⊔ D.κ.range))) ⁻¹' {v}) :=
    fun v ↦ ((isOpen_discrete {v}).preimage
      (QuotientGroup.continuous_mk.comp continuous_subtype_val)).measurableSet
  { V := P ⧸ (N.toSubgroup ⊔ D.κ.range)
    p := fun s ↦ QuotientGroup.mk (s : P)
    σ := fun n v ↦ QuotientGroup.mk (D.j (e n)) * v
    measurable := hmeas
    measure := by
      intro v
      rw [D.sectionMeasure_apply (hmeas v), D.sectionMeasure_univ]
      have h1 : D.toS ⁻¹' ((fun s : D.S ↦
          (QuotientGroup.mk (s : P) : P ⧸ (N.toSubgroup ⊔ D.κ.range))) ⁻¹' {v}) =
          (QuotientGroup.mk : P → P ⧸ (N.toSubgroup ⊔ D.κ.range)) ⁻¹' {v} := by
        ext x
        change (QuotientGroup.mk (D.toS x : P) : P ⧸ (N.toSubgroup ⊔ D.κ.range)) = v ↔
          (QuotientGroup.mk x : P ⧸ (N.toSubgroup ⊔ D.κ.range)) = v
        rw [hmk]
      rw [h1, mul_assoc, measure_coset _ (D.isOpen_model N), mul_one]
    semiconj := by
      intro n s
      change (QuotientGroup.mk (D.toS (D.j (e n) * (s : P)) : P) :
        P ⧸ (N.toSubgroup ⊔ D.κ.range)) = QuotientGroup.mk (D.j (e n)) * QuotientGroup.mk (s : P)
      rw [hmk, QuotientGroup.mk_mul]
    injective := fun n ↦ mul_right_injective _ }

theorem model_p_eq_iff (e : ℕ → E) (N : OpenNormalSubgroup P) (s t : D.S) :
    (D.model e N).p s = (D.model e N).p t ↔
      (s : P)⁻¹ * (t : P) ∈ (N.toSubgroup ⊔ D.κ.range : Subgroup P) :=
  QuotientGroup.eq

variable [TotallyDisconnectedSpace P]

/-- Small open normal subgroups separate the points of a compact set off the diagonal. -/
theorem model_separates (e : ℕ → E) (L : Set (D.S × D.S)) (hL : IsCompact L)
    (hne : ∀ z ∈ L, z.1 ≠ z.2) :
    ∀ᶠ N : OpenNormalSubgroup P in atBot, ∀ z ∈ L, (D.model e N).p z.1 ≠ (D.model e N).p z.2 := by
  let f : (D.S × D.S) × C → P := fun w ↦ (w.1.1 : P)⁻¹ * (w.1.2 : P) * D.κ w.2
  have hf : Continuous f :=
    (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).inv).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).mul
      (D.continuous_κ.comp continuous_snd)
  have hK : IsCompact (f '' L ×ˢ (univ : Set C)) := (hL.prod isCompact_univ).image hf
  have h1 : (1 : P) ∈ (f '' L ×ˢ (univ : Set C))ᶜ := by
    rintro ⟨⟨⟨x, y⟩, a⟩, ⟨hxy, -⟩, h⟩
    refine hne (x, y) hxy (Subtype.ext ?_)
    change (x : P) = y
    change (x : P)⁻¹ * (y : P) * D.κ a = 1 at h
    rw [mul_assoc, inv_mul_eq_one, ← D.central] at h
    have h2 := D.ρ_mul a y
    rw [← h, show D.ρ x = 1 from x.2, show D.ρ y = 1 from y.2, mul_one] at h2
    rw [h, ← h2, map_one, one_mul]
  obtain ⟨N₀, hN₀⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    hK.isClosed.isOpen_compl h1
  filter_upwards [eventually_le_atBot N₀] with N hN
  rintro ⟨x, y⟩ hxy h
  obtain ⟨n, hn, _, ⟨a, rfl⟩, h3⟩ :=
    Subgroup.mem_sup_of_normal_left.mp ((D.model_p_eq_iff e N x y).mp h)
  refine hN₀ (hN hn) ⟨((x, y), a⁻¹), ⟨hxy, mem_univ _⟩, ?_⟩
  change (x : P)⁻¹ * (y : P) * D.κ a⁻¹ = n
  rw [← h3, map_inv, mul_inv_cancel_right]

/-- **The relation on the section is sofic.** -/
theorem isSoficRelation : IsSoficRelation D.sectionMeasure (orbitRelOn D.G D.S) := by
  obtain ⟨e, he⟩ := exists_surjective_nat E
  haveI : CompactSpace D.S := isCompact_iff_compactSpace.mp D.isClosed_S.isCompact
  obtain ⟨N₁, -⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_univ (X := P)) (mem_univ 1)
  haveI : Nonempty (OpenNormalSubgroup P) := ⟨N₁⟩
  refine isSoficRelation_of_finiteModels ?_ (fun n ↦ D.trans (e n))
    (fun n ↦ D.measurePreserving_trans (e n)) ?_ ?_ (l := atBot) (D.model e) (D.model_separates e)
  · rw [D.sectionMeasure_univ]
    exact ENNReal.inv_ne_zero.mpr D.haar_clock_ne_top
  · rintro x y w ⟨g, hg⟩ ⟨h, hh⟩
    exact ⟨h * g, by rw [mul_smul, hg, hh]⟩
  · intro x y hxy
    obtain ⟨e', he'⟩ := (D.orbitRelOn_iff x y).mp hxy
    obtain ⟨n, rfl⟩ := he e'
    exact ⟨n, he'⟩

end Measure

end ClockData

end SectionConjecture
