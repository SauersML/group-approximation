/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Pullback.Instance
public import RankOneMERigidity.Pullback.Density
public import RankOneMERigidity.Pullback.Post
public import RankOneMERigidity.Whitney.Mean
public import RankOneMERigidity.Density.Setup
public import RankOneMERigidity.Chains.Lattice
public import RankOneMERigidity.Dimension.Vertex
public import RankOneMERigidity.Reduction.Degree

/-!
# Discrete density for the natural maps of a coupling

The two factors of `Γ × Γ` act on the coupling; the natural maps are equivariant. This file feeds
them to the discrete density theorem.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

namespace RankOneMERigidity.Lib.Pull

open Finset Finsupp MeasureTheory Filter Lib.Chains Lib.Whitney Lib.Taut Lib.Forms
open scoped ContDiff ENNReal NNReal Pointwise Topology

/-- The group `Γ` acting on the coupling through the factor `i`. -/
def Side (Γ : Type) (_ : Bool) : Type := Γ

section Side

variable {Γ : Type} {i : Bool}

instance [Group Γ] : Group (Side Γ i) := inferInstanceAs (Group Γ)

instance [Countable Γ] : Countable (Side Γ i) := inferInstanceAs (Countable Γ)

instance [Group Γ] {X : Type*} [MulAction Γ X] : MulAction (Side Γ i) X :=
  inferInstanceAs (MulAction Γ X)

end Side

/-- The action on the coupling. -/
instance sideAction {Γ : Type} [Group Γ] {Ω : Type*} [MulAction (Γ × Γ) Ω] (i : Bool) :
    MulAction (Side Γ i) Ω :=
  MulAction.compHom Ω (show Side Γ i →* Γ × Γ from inSide i)

theorem side_smul_def {Γ : Type} [Group Γ] {Ω : Type*} [MulAction (Γ × Γ) Ω] {i : Bool}
    (g : Side Γ i) (om : Ω) : g • om = (inSide i g : Γ × Γ) • om := rfl

instance sideComm {Γ : Type} [Group Γ] {Ω : Type*} [MulAction (Γ × Γ) Ω] (i : Bool) :
    SMulCommClass (Side Γ i) (Side Γ (!i)) Ω := by
  refine ⟨fun g h om => ?_⟩
  rw [side_smul_def, side_smul_def, side_smul_def, side_smul_def, ← mul_smul, ← mul_smul]
  congr 1
  cases i <;> refine Prod.ext ?_ ?_ <;>
    first
      | exact (one_mul _).trans (mul_one _).symm
      | exact (mul_one _).trans (one_mul _).symm

/-- A cover, seen by `Side Γ i`. -/
def sideCover {Γ : Type} [Group Γ] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MulAction Γ V] (c : Cover Γ V) (i : Bool) : Cover (Side Γ i) V where
  smooth g := c.smooth g
  proper A B hA hB := c.proper A B hA hB
  χ := c.χ
  χ_smooth := c.χ_smooth
  χ_nonneg := c.χ_nonneg
  χ_compact := c.χ_compact
  covers y := c.covers y

open Deform
open scoped ChartAction

variable {K : Type} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
  [IsHypScalar K] [MeasurableSpace K] [BorelSpace K] {n : ℕ}

/-- The data of `PullbackDensity`. -/
structure Setting (Ω : Type) [MeasurableSpace Ω] where
  𝓗 : Space (V K n) (Bdry K n)
  h𝓗 : IsHypSpace 𝓗
  𝓑 : Barycentre 𝓗
  Γ : Subgroup (hypGroup K n)
  hΓ : IsUniformLattice Γ
  c : Cover Γ (V K n)
  [act : MulAction (Γ × Γ) Ω]
  m : Measure Ω
  hc : IsCoupling Γ Γ m
  X : Bool → Set Ω
  hX : ∀ i, IsSideDomain (Γ := Γ) m i (X i)
  Φ : Bool → Ω × Bdry K n → Bdry K n
  hΦm : ∀ i, Measurable (Φ i)
  ha : ∀ i w₀, Admissible 𝓗 fun b => Φ i (w₀, b)
  hΦ : ∀ i, ∀ γ : Γ × Γ, ∀ᵐ w₀ ∂m, ∀ᵐ b ∂𝓗.ν 0,
    Φ i (γ • w₀, side i γ • b) = side (!i) γ • Φ i (w₀, b)
  hact : IsometricAction 𝓗 𝓑 Γ
  i : Bool
  k : ℕ
  hk : 2 ≤ k
  hdim : (k + 1) + (k + 1) = Module.finrank ℝ (V K n)

attribute [instance] Setting.act

namespace Setting

variable {Ω : Type} [MeasurableSpace Ω] (S : Setting (K := K) (n := n) Ω)

instance countable : Countable S.Γ := Quotient.countable_of_isUniformLattice S.hΓ

instance : MeasurableConstSMul (Side S.Γ S.i) Ω :=
  ⟨fun g => S.hc.measurable_smul _⟩

instance : MeasurableConstSMul (Side S.Γ (!S.i)) Ω :=
  ⟨fun g => S.hc.measurable_smul _⟩

theorem mp (γ : S.Γ × S.Γ) : MeasurePreserving (fun om : Ω => γ • om) S.m S.m :=
  ⟨S.hc.measurable_smul γ, S.hc.invariant γ⟩

instance : SMulInvariantMeasure (Side S.Γ S.i) Ω S.m :=
  ⟨fun g _ hs => (S.mp (inSide S.i g)).measure_preimage hs.nullMeasurableSet⟩

instance : SMulInvariantMeasure (Side S.Γ (!S.i)) Ω S.m :=
  ⟨fun g _ hs => (S.mp (inSide (!S.i) g)).measure_preimage hs.nullMeasurableSet⟩

/-- The cover of the source. -/
abbrev c₁ : Cover (Side S.Γ S.i) (V K n) := sideCover S.c S.i

/-- The cover of the target. -/
abbrev c₂ : Cover (Side S.Γ (!S.i)) (V K n) := sideCover S.c (!S.i)

/-- The frame. -/
def Fr : Frame S.c₁ where
  L := S.𝓗.L
  cont := S.𝓗.L_cont
  cont_symm := continuous_symm S.𝓗.L_cont
  isometry g y := (latticeFrame S.h𝓗 S.c).isometry g y

/-- The frame, for the target. -/
def Fr₂ : Frame S.c₂ where
  L := S.𝓗.L
  cont := S.𝓗.L_cont
  cont_symm := continuous_symm S.𝓗.L_cont
  isometry g y := (latticeFrame S.h𝓗 S.c).isometry g y

/-- The natural maps. -/
def F (om : Ω) : V K n → V K n := natural S.𝓑 fun b => S.Φ S.i (om, b)

theorem F_smooth (om : Ω) : ContDiff ℝ ∞ (S.F om) :=
  S.𝓑.smooth_top _ (S.ha S.i om).measurable (S.ha S.i om).noAtoms

theorem F_meas : Measurable fun p : Ω × V K n => S.F p.1 p.2 :=
  Deform.measurable_natural S.𝓑 (S.hΦm S.i) (S.ha S.i)

theorem F_meas' (z : V K n) : Measurable fun om => S.F om z :=
  S.F_meas.comp (measurable_id.prodMk measurable_const)

/-- The equivariance at `om`. -/
def Eq0 (om : Ω) : Prop :=
  ∀ γ : S.Γ × S.Γ, ∀ y, S.F (γ • om) (side S.i γ • y) = side (!S.i) γ • S.F om y

theorem ae_eq0 : ∀ᵐ om ∂S.m, S.Eq0 om := by
  refine ae_all_iff.2 fun γ => ?_
  have h := equivariant_natural (m := S.m) S.hact (i := !S.i) (j := S.i) (Φ := S.Φ S.i)
    (S.ha S.i) (S.hΦ S.i) γ
  exact h

theorem measurableSet_eq0 : MeasurableSet {om | S.Eq0 om} := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (V K n)
  have hcont : ∀ g : S.Γ, Continuous fun y : V K n => g • y :=
    fun g => (S.c.smooth g).continuous
  have e : {om | S.Eq0 om} = ⋂ γ : S.Γ × S.Γ, ⋂ j : ℕ,
      {om | S.F (γ • om) (side S.i γ • d j) = side (!S.i) γ • S.F om (d j)} := by
    ext om
    simp only [Set.mem_iInter, Set.mem_setOf_eq, Eq0]
    refine ⟨fun h γ j => h γ _, fun h γ y => ?_⟩
    have := Continuous.ext_on hd
      ((S.F_smooth (γ • om)).continuous.comp (hcont (side S.i γ)))
      ((hcont (side (!S.i) γ)).comp (S.F_smooth om).continuous)
      (by
        rintro _ ⟨j, rfl⟩
        exact h γ j)
    exact congrFun this y
  rw [e]
  refine MeasurableSet.iInter fun γ => MeasurableSet.iInter fun j => ?_
  exact measurableSet_eq_fun ((S.F_meas' _).comp (S.hc.measurable_smul γ))
    ((hcont _).measurable.comp (S.F_meas' _))

/-- The good points: equivariance everywhere, a vertex map, finite fibres. -/
def good : Set Ω :=
  {om | (∀ γ : S.Γ × S.Γ, S.Eq0 (γ • om)) ∧
    (∀ γ : S.Γ × S.Γ, Dim.Good (Side S.Γ S.i) (H := Side S.Γ (!S.i)) (S.X (!S.i)) (γ • om)) ∧
    ∀ g : Side S.Γ S.i, {h : Side S.Γ (!S.i) | g⁻¹ • h⁻¹ • om ∈ S.X (!S.i)}.Finite}

theorem measurableSet_fin :
    MeasurableSet {om : Ω | ∀ g : Side S.Γ S.i,
      {h : Side S.Γ (!S.i) | g⁻¹ • h⁻¹ • om ∈ S.X (!S.i)}.Finite} := by
  have e : {om : Ω | ∀ g : Side S.Γ S.i,
      {h : Side S.Γ (!S.i) | g⁻¹ • h⁻¹ • om ∈ S.X (!S.i)}.Finite} =
      ⋂ g : Side S.Γ S.i, ⋃ s : Finset (Side S.Γ (!S.i)), ⋂ h : Side S.Γ (!S.i),
        {om | g⁻¹ • h⁻¹ • om ∈ S.X (!S.i) → h ∈ s} := by
    ext om
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion]
    refine forall_congr' fun g => ⟨fun h => ⟨h.toFinset, fun x hx => ?_⟩, fun ⟨s, hs⟩ => ?_⟩
    · exact h.mem_toFinset.2 hx
    · exact s.finite_toSet.subset fun x hx => hs x hx
  rw [e]
  refine MeasurableSet.iInter fun g => MeasurableSet.iUnion fun s =>
    MeasurableSet.iInter fun h => ?_
  refine MeasurableSet.imp ?_ (MeasurableSet.const _)
  exact (S.hX (!S.i)).measurableSet.preimage
    ((measurable_const_smul g⁻¹).comp (measurable_const_smul h⁻¹))

theorem measurableSet_good : MeasurableSet S.good := by
  have h1 : MeasurableSet {om | ∀ γ : S.Γ × S.Γ, S.Eq0 (γ • om)} := by
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun γ => S.measurableSet_eq0.preimage (S.hc.measurable_smul γ)
  have h2 : MeasurableSet {om | ∀ γ : S.Γ × S.Γ,
      Dim.Good (Side S.Γ S.i) (H := Side S.Γ (!S.i)) (S.X (!S.i)) (γ • om)} := by
    have h : MeasurableSet {om : Ω |
        Dim.Good (Side S.Γ S.i) (H := Side S.Γ (!S.i)) (S.X (!S.i)) om} := by
      unfold Dim.Good
      rw [Set.setOf_forall]
      refine MeasurableSet.iInter fun h => ?_
      have hm : ∀ g : Side S.Γ S.i, MeasurableSet {om : Ω | g⁻¹ • h⁻¹ • om ∈ S.X (!S.i)} :=
        fun g => (S.hX (!S.i)).measurableSet.preimage
          ((measurable_const_smul g⁻¹).comp (measurable_const_smul h⁻¹))
      have e : {om : Ω | ∃! g : Side S.Γ S.i, g⁻¹ • h⁻¹ • om ∈ S.X (!S.i)} =
          ⋃ g : Side S.Γ S.i, {om | g⁻¹ • h⁻¹ • om ∈ S.X (!S.i)} ∩
            ⋂ g' : Side S.Γ S.i, {om | g'⁻¹ • h⁻¹ • om ∈ S.X (!S.i) → g' = g} := by
        ext om
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
        rfl
      rw [e]
      exact MeasurableSet.iUnion fun g => (hm g).inter (MeasurableSet.iInter fun g' =>
        MeasurableSet.imp (hm g') (MeasurableSet.const _))
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun γ => h.preimage (S.hc.measurable_smul γ)
  exact h1.inter (h2.inter S.measurableSet_fin)

theorem good_smul (γ : S.Γ × S.Γ) {om : Ω} (hω : om ∈ S.good)
    (hfin : ∀ g : Side S.Γ S.i,
      {h : Side S.Γ (!S.i) | g⁻¹ • h⁻¹ • (γ • om) ∈ S.X (!S.i)}.Finite) : γ • om ∈ S.good := by
  refine ⟨fun δ => ?_, fun δ => ?_, hfin⟩
  · rw [← mul_smul]
    exact hω.1 _
  · rw [← mul_smul]
    exact hω.2.1 _

theorem good_g (g : Side S.Γ S.i) (om : Ω) : g • om ∈ S.good ↔ om ∈ S.good := by
  have key : ∀ (g : Side S.Γ S.i) (om : Ω), om ∈ S.good → g • om ∈ S.good := by
    intro g om hω
    refine S.good_smul (inSide S.i g) hω fun g' => ?_
    refine (hω.2.2 (g⁻¹ * g')).subset fun h hh => ?_
    change (g⁻¹ * g')⁻¹ • h⁻¹ • om ∈ S.X (!S.i)
    rw [mul_inv_rev, inv_inv, mul_smul, smul_comm g h⁻¹ om]
    exact hh
  refine ⟨fun h => ?_, key g om⟩
  have := key g⁻¹ _ h
  rwa [inv_smul_smul] at this

theorem good_h (t : Side S.Γ (!S.i)) (om : Ω) : t • om ∈ S.good ↔ om ∈ S.good := by
  have key : ∀ (t : Side S.Γ (!S.i)) (om : Ω), om ∈ S.good → t • om ∈ S.good := by
    intro t om hω
    refine S.good_smul (inSide (!S.i) t) hω fun g => ?_
    refine ((hω.2.2 g).image (t * ·)).subset fun h hh => ?_
    refine ⟨t⁻¹ * h, ?_, mul_inv_cancel_left _ _⟩
    change g⁻¹ • (t⁻¹ * h)⁻¹ • om ∈ S.X (!S.i)
    rw [mul_inv_rev, inv_inv, mul_smul]
    exact hh
  refine ⟨fun h => ?_, key t om⟩
  have := key t⁻¹ _ h
  rwa [inv_smul_smul] at this

/-- Fundamental domain of the source group on the coupling. -/
theorem ae_X : ∀ᵐ om ∂S.m, ∃! g : Side S.Γ S.i, g • om ∈ S.X (!S.i) := by
  filter_upwards [(S.hX (!S.i)).existsUnique] with om hω
  obtain ⟨γ, ⟨h1, h2⟩, hu⟩ := hω
  have e : γ = inSide S.i (side S.i γ) := inSide_of_side S.i h1
  refine ⟨side S.i γ, ?_, fun g hg => ?_⟩
  · change (inSide S.i (side S.i γ) : S.Γ × S.Γ) • om ∈ S.X (!S.i)
    rwa [← e]
  · have h := hu (inSide S.i g) ⟨side_not_inSide S.i g, hg⟩
    rw [← h]
    exact (side_inSide S.i g).symm

theorem ae_Y : ∀ᵐ om ∂S.m, ∃! h : Side S.Γ (!S.i), h • om ∈ S.X S.i := by
  filter_upwards [(S.hX S.i).existsUnique] with om hω
  obtain ⟨γ, ⟨h1, h2⟩, hu⟩ := hω
  have h1' : side (!(!S.i)) γ = 1 := by rwa [Bool.not_not]
  have e : γ = inSide (!S.i) (side (!S.i) γ) := inSide_of_side (!S.i) h1'
  refine ⟨side (!S.i) γ, ?_, fun g hg => ?_⟩
  · change (inSide (!S.i) (side (!S.i) γ) : S.Γ × S.Γ) • om ∈ S.X S.i
    rwa [← e]
  · have h := hu (inSide (!S.i) g) ⟨side_inSide_not S.i g, hg⟩
    rw [← h]
    exact (side_not_inSide_not S.i g).symm

theorem fdX : IsFundamentalDomain (Side S.Γ S.i) (S.X (!S.i)) S.m :=
  Dim.isFundamentalDomain_of_ae S.m (S.hX _).measurableSet S.ae_X

theorem fdY : IsFundamentalDomain (Side S.Γ (!S.i)) (S.X S.i) S.m :=
  Dim.isFundamentalDomain_of_ae S.m (S.hX _).measurableSet S.ae_Y

theorem ae_fin : ∀ᵐ om ∂S.m, ∀ g : Side S.Γ S.i,
    {h : Side S.Γ (!S.i) | g⁻¹ • h⁻¹ • om ∈ S.X (!S.i)}.Finite := by
  set s : Set Ω := {om | ∀ g : Side S.Γ S.i,
    {h : Side S.Γ (!S.i) | g⁻¹ • h⁻¹ • om ∈ S.X (!S.i)}.Finite} with hs
  have h1 : ∀ᵐ om ∂S.m.restrict (S.X S.i), om ∈ s := by
    refine ae_all_iff.2 fun g => ?_
    have hsum := Dim.tsum_measure_vertex (G := Side S.Γ S.i) (H := Side S.Γ (!S.i)) S.m
      (fun g => S.mp (inSide S.i g)) (fun h => S.mp (inSide (!S.i) h))
      (S.hX (!S.i)).measurableSet (S.hX S.i).measurableSet S.ae_Y g
    have h := ae_finite_setOf_mem (μ := S.m.restrict (S.X S.i))
      (s := fun h : Side S.Γ (!S.i) => (fun w : Ω => g⁻¹ • h⁻¹ • w) ⁻¹' S.X (!S.i)) (by
        have e : ∑' h : Side S.Γ (!S.i), S.m.restrict (S.X S.i)
            ((fun w : Ω => g⁻¹ • h⁻¹ • w) ⁻¹' S.X (!S.i)) = S.m (S.X (!S.i)) := by
          rw [← hsum]
          refine tsum_congr fun h => ?_
          rw [Measure.restrict_apply' (S.hX S.i).measurableSet, Set.inter_comm]
        rw [e]
        exact (S.hX _).measure_ne_top)
    exact h
  have h2 : ∀ t : Side S.Γ (!S.i), (fun om : Ω => t • om) ⁻¹' s = s := by
    intro t
    have key : ∀ (t : Side S.Γ (!S.i)) (om : Ω), om ∈ s → t • om ∈ s := by
      intro t om hω g
      refine ((hω g).image (t * ·)).subset fun h hh => ?_
      refine ⟨t⁻¹ * h, ?_, mul_inv_cancel_left _ _⟩
      change g⁻¹ • (t⁻¹ * h)⁻¹ • om ∈ S.X (!S.i)
      rw [mul_inv_rev, inv_inv, mul_smul]
      exact hh
    ext om
    refine ⟨fun h => ?_, key t om⟩
    have := key t⁻¹ _ h
    rwa [inv_smul_smul] at this
  have h3 : S.m sᶜ = 0 := by
    refine S.fdY.measure_zero_of_invariant _ (fun t => ?_) ?_
    · change (fun om : Ω => t • om) '' sᶜ = sᶜ
      have e : (fun om : Ω => t • om) '' sᶜ = (fun om : Ω => t⁻¹ • om) ⁻¹' sᶜ := by
        refine congrFun (Set.image_eq_preimage_of_inverse (fun om => ?_) fun om => ?_) _
        · exact inv_smul_smul t om
        · exact smul_inv_smul t om
      rw [e, Set.preimage_compl, h2]
    · have h := ae_iff.1 h1
      rwa [Measure.restrict_apply' (S.hX S.i).measurableSet] at h
  exact ae_iff.2 h3

theorem ae_good : ∀ᵐ om ∂S.m, om ∈ S.good := by
  have h1 : ∀ᵐ om ∂S.m, ∀ γ : S.Γ × S.Γ, S.Eq0 (γ • om) :=
    ae_all_iff.2 fun γ => (S.mp γ).quasiMeasurePreserving.ae S.ae_eq0
  have h2 : ∀ᵐ om ∂S.m, ∀ γ : S.Γ × S.Γ,
      Dim.Good (Side S.Γ S.i) (H := Side S.Γ (!S.i)) (S.X (!S.i)) (γ • om) := by
    have h := Dim.ae_good (G := Side S.Γ S.i) (H := Side S.Γ (!S.i)) S.m
      (fun h => S.mp (inSide (!S.i) h)) S.ae_X
    exact ae_all_iff.2 fun γ => (S.mp γ).quasiMeasurePreserving.ae h
  filter_upwards [h1, h2, S.ae_fin] with om a b c
  exact ⟨a, b, c⟩

open Classical in
/-- The vertex map. -/
def v (om : Ω) (h : Side S.Γ (!S.i)) : Side S.Γ S.i :=
  if om ∈ S.good then Dim.vmap (S.X (!S.i)) om h else 1

theorem good_dim {om : Ω} (hω : om ∈ S.good) :
    Dim.Good (Side S.Γ S.i) (H := Side S.Γ (!S.i)) (S.X (!S.i)) om := by
  have h := hω.2.1 1
  rwa [one_smul] at h

theorem eq0_good {om : Ω} (hω : om ∈ S.good) : S.Eq0 om := by
  have h := hω.1 1
  rwa [one_smul] at h

/-- The family fed to the chain maps. -/
def family : Family (G := Side S.Γ S.i) (H := Side S.Γ (!S.i)) (E := V K n) (Ω := Ω) S.m where
  good := S.good
  good_meas := S.measurableSet_good
  good_g := S.good_g
  good_h := S.good_h
  good_ae := S.ae_good
  v := S.v
  v_meas h g := by
    classical
    have e : {om | S.v om h = g} = (S.good ∩ {om | g⁻¹ • h⁻¹ • om ∈ S.X (!S.i)}) ∪
        (S.goodᶜ ∩ {_ω : Ω | (1 : Side S.Γ S.i) = g}) := by
      ext om
      by_cases hω : om ∈ S.good
      · simp only [Set.mem_setOf_eq, v, if_pos hω, Set.mem_union, Set.mem_inter_iff, hω,
          true_and, Set.mem_compl_iff, not_true_eq_false, false_and, or_false]
        refine ⟨fun e => ?_, fun hm => Dim.vmap_eq (S.good_dim hω) hm⟩
        rw [← e]
        exact Dim.vmap_spec (S.good_dim hω) h
      · simp only [Set.mem_setOf_eq, v, if_neg hω, Set.mem_union, Set.mem_inter_iff, hω,
          false_and, false_or, Set.mem_compl_iff, not_false_eq_true, true_and, if_false]
        exact Iff.rfl
    rw [e]
    refine (S.measurableSet_good.inter ?_).union
      (S.measurableSet_good.compl.inter (MeasurableSet.const _))
    exact (S.hX _).measurableSet.preimage
      ((measurable_const_smul g⁻¹).comp (measurable_const_smul h⁻¹))
  v_g g om hω h := by
    rw [v, v, if_pos hω, if_pos ((S.good_g g om).2 hω)]
    exact Dim.vmap_smul_left (S.good_dim hω) g h
  v_h t om hω h := by
    rw [v, v, if_pos hω, if_pos ((S.good_h t om).2 hω)]
    exact Dim.vmap_smul_right (S.good_dim hω) t h
  fib om hω g := by
    refine (hω.2.2 g).subset fun h hh => ?_
    have hv : Dim.vmap (S.X (!S.i)) om h = g := by
      change S.v om h = g at hh
      rwa [v, if_pos hω] at hh
    change g⁻¹ • h⁻¹ • om ∈ S.X (!S.i)
    rw [← hv]
    exact Dim.vmap_spec (S.good_dim hω) h
  f := S.F
  f_smooth := S.F_smooth
  f_meas := S.F_meas'
  f_g g om hω z := by
    have h := S.eq0_good hω (inSide S.i g) (g⁻¹ • z)
    erw [side_inSide, side_not_inSide, one_smul] at h
    change S.F ((inSide S.i g : S.Γ × S.Γ) • om) z = S.F om (g⁻¹ • z)
    rw [← h]
    exact congrArg _ (smul_inv_smul (show S.Γ from g) z).symm
  f_h t om hω z := by
    have h := S.eq0_good hω (inSide (!S.i) t) z
    erw [side_inSide_not, side_not_inSide_not, one_smul] at h
    exact h

/-! ### The Rips complex -/

theorem exists_hyp : ∃ c : ℝ, 0 ≤ c ∧ IsHyperbolicSet (orbitDist S.Γ) 2 c := by
  obtain ⟨ξ⟩ : Nonempty (Bdry K n) := by
    have : Nontrivial (V K n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by
      have := S.hdim
      omega)
    obtain ⟨ξ, hξ⟩ := (NormedSpace.sphere_nonempty (x := (0 : V K n)) (r := 1)).2 zero_le_one
    exact ⟨Bdry.mk ξ (mem_sphere_zero_iff_norm.1 hξ)⟩
  exact isHyperbolicSet_orbit S.hΓ ξ

def hypC : ℝ := S.exists_hyp.choose

/-- The scale. -/
def scale : ℝ := 4 * 2 + 2 * S.hypC + 2 +
  ∑ h ∈ (nerve S.c₁).finite.toFinset,
    |orbitDist S.Γ (show S.Γ from 1) (show S.Γ from h)|

theorem scale_ge : 4 * 2 + 2 * S.hypC + 2 ≤ S.scale :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- The Rips complex of the source. -/
def R : Sc (Side S.Γ S.i) where
  near a b := orbitDist S.Γ a b ≤ S.scale
  mul s a b := by
    change orbitDist S.Γ (show S.Γ from s * a) (show S.Γ from s * b) ≤ S.scale ↔ _
    rw [show orbitDist S.Γ (show S.Γ from s * a) (show S.Γ from s * b) =
      orbitDist S.Γ a b from orbitDist_mul S.Γ s a b]
  finite := S.exists_hyp.choose_spec.2.finite (show S.Γ from 1) S.scale

theorem R_one : S.R.near 1 1 := by
  change orbitDist S.Γ (show S.Γ from 1) (show S.Γ from 1) ≤ S.scale
  have h := S.exists_hyp.choose_spec
  rw [h.2.self]
  refine le_trans ?_ S.scale_ge
  unfold hypC
  linarith [h.1]

theorem R_fills : Fills S.R := by
  intro j z hz hbd
  have h := S.exists_hyp.choose_spec
  exact exists_filling (R := S.scale) h.2 zero_le_two h.1 S.scale_ge (show S.Γ from 1) z hz hbd

/-- The nerve of the source cover lies in the Rips complex. -/
theorem nerve_le {a b : Side S.Γ S.i} (h : (nerve S.c₁).near a b) : S.R.near a b := by
  have h1 : (nerve S.c₁).near 1 (a⁻¹ * b) := by
    rw [← (nerve S.c₁).mul a, mul_one, mul_inv_cancel_left]
    exact h
  have h2 : orbitDist S.Γ a b = orbitDist S.Γ (show S.Γ from 1) (show S.Γ from a⁻¹ * b) := by
    have e := orbitDist_mul S.Γ (show S.Γ from a) (show S.Γ from 1) (show S.Γ from a⁻¹ * b)
    rw [mul_one, show (show S.Γ from a) * (show S.Γ from a⁻¹ * b) = (show S.Γ from b) from
      mul_inv_cancel_left (show S.Γ from a) b] at e
    exact e
  change orbitDist S.Γ a b ≤ S.scale
  rw [h2]
  have h3 : |orbitDist S.Γ (show S.Γ from 1) (show S.Γ from a⁻¹ * b)| ≤
      ∑ h ∈ (nerve S.c₁).finite.toFinset,
        |orbitDist S.Γ (show S.Γ from 1) (show S.Γ from h)| :=
    Finset.single_le_sum (f := fun h : Side S.Γ S.i =>
      |orbitDist S.Γ (show S.Γ from 1) (show S.Γ from h)|) (fun _ _ => abs_nonneg _)
      ((nerve S.c₁).finite.mem_toFinset.2 h1)
  have h4 := S.exists_hyp.choose_spec.1
  refine (le_abs_self _).trans (h3.trans (le_add_of_nonneg_left ?_))
  unfold hypC
  linarith

theorem rips_nerve {n : ℕ} {x : Fin n → Side S.Γ S.i} (h : Rips (nerve S.c₁) x) :
    Rips S.R x := fun i j => S.nerve_le (h i j)

/-- The geometric data. -/
def geo : Geo S.R (nerve S.c₂) S.k S.m :=
  by
  classical
  exact S.family.geo S.Fr S.R S.R_fills S.R_one (fun g => measurable_const_smul g) S.k

/-! ### The cochain map on square summable cochains -/

/-- The pullback of a cochain of the target. -/
def Θ (om : Ω) (z : (Fin (S.k + 2) → Side S.Γ (!S.i)) → ℂ)
    (x : Fin (S.k + 2) → Side S.Γ S.i) : ℂ :=
  tmap S.c₁ S.c₂ (S.F om) (S.k + 1) z x

theorem pulled_eq (om : Ω) (z : L2 (Tup (nerve S.c₂) (S.k + 2))) (x : Tup S.R (S.k + 2)) :
    S.geo.pulled om z x = S.Θ om (ext0 (nerve S.c₂) z) x.1 := by
  classical
  have hf := S.F_smooth om
  set y := S.geo.θ om (S.k + 2) (single x.1 1) with hy
  have hcoef : ∀ w, y w = coef S.c₁ S.c₂ (S.F om) (S.k + 1) x.1 w := fun w =>
    Family.coef_θ S.Fr S.family om (S.k + 1) x.1 w
  have hreal : ∀ w, ((y w : ℝ) : ℂ) =
      tmap S.c₁ S.c₂ (S.F om) (S.k + 1) (Pi.single w 1) x.1 := by
    intro w
    rw [hcoef, coef]
    refine tmap_im S.c₁ S.c₂ hf _ _ (fun u => ?_) _
    rw [Pi.single_apply]
    split <;> simp
  set T := tset S.c₁ S.c₂ S.Fr hf (S.k + 1) x.1 with hT
  have hsupp : y.support ⊆ T := by
    intro w hw
    by_contra h
    refine mem_support_iff.1 hw ?_
    have h0 : tmap S.c₁ S.c₂ (S.F om) (S.k + 1) (Pi.single w 1) x.1 = 0 :=
      (tmap_local S.c₁ S.c₂ hf S.Fr (S.k + 1) x.1).choose_spec _ fun u hu =>
        Pi.single_eq_of_ne (fun e => h (by rw [← e]; exact hu)) _
    exact Complex.ofReal_eq_zero.1 ((hreal w).trans h0)
  -- expand the cochain map in the simplices near `x`
  have hexp : S.Θ om (ext0 (nerve S.c₂) z) x.1 = ∑ w ∈ T,
      (y w : ℂ) * ext0 (nerve S.c₂) z w := by
    set a := ext0 (nerve S.c₂) z with ha
    have h1 := tmap_expand S.c₁ S.c₂ S.Fr hf (S.k + 1) x.1 fun u => (a u).re
    have h2 := tmap_expand S.c₁ S.c₂ S.Fr hf (S.k + 1) x.1 fun u => (a u).im
    have e : a = fun u => ((a u).re : ℂ) + Complex.I * ((a u).im : ℂ) := by
      funext u
      rw [mul_comm]
      exact (Complex.re_add_im _).symm
    have hadd : ∀ p q : (Fin (S.k + 2) → Side S.Γ (!S.i)) → ℂ,
        tmap S.c₁ S.c₂ (S.F om) (S.k + 1) (fun u => p u + q u) x.1 =
          tmap S.c₁ S.c₂ (S.F om) (S.k + 1) p x.1 +
            tmap S.c₁ S.c₂ (S.F om) (S.k + 1) q x.1 := by
      intro p q
      have h := tmap_sum S.c₁ S.c₂ hf (S.k + 1) (univ : Finset Bool) (fun _ => 1)
        (fun b => cond b p q) (fun u => p u + q u) (fun u => by simp) x.1
      rw [h, Fintype.sum_bool]
      simp
    change tmap S.c₁ S.c₂ (S.F om) (S.k + 1) a x.1 = _
    conv_lhs => rw [e]
    rw [hadd, tmap_cmul S.c₁ S.c₂ hf, h1, h2, Finset.mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    rw [← hT] at *
    rw [hreal]
    conv_rhs => rw [congrFun e w]
    ring
  rw [hexp, Geo.pulled, ← hy, ev, linearCombination_apply, Finsupp.sum,
    ← sum_subset hsupp fun w _ hw => by rw [notMem_support_iff.1 hw, Complex.ofReal_zero, zero_mul]]
  exact sum_congr rfl fun w _ => Complex.real_smul

end Setting

end RankOneMERigidity.Lib.Pull
