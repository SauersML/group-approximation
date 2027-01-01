/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Deform.Measurable
public import QuaternionicCayleyMERigidity.Taut.Lattice.Statement
public import QuaternionicCayleyMERigidity.Taut.Minors.LemmaTwo
public import QuaternionicCayleyMERigidity.Taut.Plane.Frame
public import QuaternionicCayleyMERigidity.Taut.Simplex.Estimate
public import QuaternionicCayleyMERigidity.Taut.Simplex.Return

/-!
# An equivariant map with integrable minors for an integrable coupling

Let `Γ` act on a hyperbolic space by motions, freely, properly and with compact quotient, and let
`Ω` be an integrable coupling of `Γ` with itself. The points `ζ γ = b⁻¹ o`, where `b` takes `γ⁻¹ ω`
back to the fundamental domain, form an equivariant family, and the distances between them are
integrable functions of `ω`. So their centre of mass is an equivariant family of smooth maps of the
space whose minors of every order are integrable (`exists_integrable_family_of_motions`).

The space is the unit ball with a `Pairing` and its `Motions`, read in the chart
`pt y = y / √(1 + ‖y‖²)`. The frame at `y` is the derivative of a motion that takes `pt y` to the
centre. The hyperbolic spaces over the real numbers, the complex numbers and the quaternions are the
case `Simplex.Hyp`, the Cayley hyperbolic plane is the case `Simplex.Plane`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Simplex

open Deform WordMetric
open Plane (pt ofPt norm_pt_lt ofPt_pt pt_ofPt contDiff_pt contDiffOn_ofPt contDiffAt_ofPt)

/-- A map that is continuous on `s` stays measurable after a measurable map into `s`. -/
theorem measurable_comp_of_continuousOn {Ω E F : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [TopologicalSpace F] [MeasurableSpace F]
    [BorelSpace F] {f : E → F} {s : Set E} (hf : ContinuousOn f s) {g : Ω → E}
    (hg : Measurable g) (hgs : ∀ ω, g ω ∈ s) : Measurable fun ω => f (g ω) := by
  refine measurable_of_isOpen fun t ht => ?_
  obtain ⟨u, hu, h⟩ := continuousOn_iff'.1 hf t ht
  have h1 : (fun ω => f (g ω)) ⁻¹' t = g ⁻¹' u := by
    ext ω
    have h2 : g ω ∈ f ⁻¹' t ∩ s ↔ g ω ∈ u ∩ s := by rw [h]
    exact ⟨fun h3 => (h2.1 ⟨h3, hgs ω⟩).1, fun h3 => (h2.2 ⟨h3, hgs ω⟩).1⟩
  rw [h1]
  exact hg hu.measurableSet

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : Pairing V}
  {G Γ : Type*} [Group G] [Group Γ] {A : Motions P G} {j : Γ →* G} {N : ℕ}

theorem pt_mem_ball (y : V) : pt y ∈ ball (0 : V) 1 := mem_ball_zero_iff.2 (norm_pt_lt y)

/-! ### The centre of mass in the chart -/

/-- The centre of mass, read in the chart. -/
noncomputable def chartS (c : CentreMap A j N) (ζ : Γ → V) (y : V) : V := ofPt (c.S ζ (pt y))

section Centre

variable (c : CentreMap A j N) {ζ : Γ → V} (hζ : ∀ γ, ζ γ ∈ ball (0 : V) 1)

include hζ

theorem pt_chartS (y : V) : pt (chartS c ζ y) = c.S ζ (pt y) :=
  pt_ofPt (mem_ball_zero_iff.1 (c.mapsTo ζ hζ (pt_mem_ball y)))

theorem contDiff_chartS : ContDiff ℝ 1 (chartS c ζ) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  have h1 : ContDiffAt ℝ 1 (c.S ζ) (pt y) :=
    ((c.smooth ζ hζ).contDiffAt (isOpen_ball.mem_nhds (pt_mem_ball y))).of_le
      (mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have h2 : ContDiffAt ℝ 1 (fun z : V => c.S ζ (pt z)) y :=
    ContDiffAt.comp (g := c.S ζ) (f := (pt : V → V)) y h1 contDiff_pt.contDiffAt
  exact ContDiffAt.comp (g := (ofPt : V → V)) (f := fun z : V => c.S ζ (pt z)) y
    (contDiffAt_ofPt (mem_ball_zero_iff.1 (c.mapsTo ζ hζ (pt_mem_ball y)))) h2

theorem chartS_smul [MulAction Γ V] (hact : ∀ (g : Γ) (y : V), pt (g • y) = A.act (j g) (pt y))
    (g h : Γ) (y : V) :
    chartS c (fun γ => A.act (j h) (ζ (g⁻¹ * γ))) (g • y) = h • chartS c ζ y := by
  have h1 : pt (h • chartS c ζ y) =
      c.S (fun γ => A.act (j h) (ζ (g⁻¹ * γ))) (pt (g • y)) := by
    rw [hact, hact, pt_chartS c hζ, c.equivariant ζ hζ g (j h) _ (pt_mem_ball y)]
  rw [chartS, ← h1, ofPt_pt]

omit hζ in
theorem differentiableAt_act_pt (A : Motions P G) (g : G) (y : V) :
    DifferentiableAt ℝ (fun z : V => A.act g (pt z)) y :=
  DifferentiableAt.comp (g := A.act g) (f := (pt : V → V)) y
    ((A.contDiffAt_act g (pt_mem_ball y)).differentiableAt (by simp))
    ((contDiff_pt (E := V) (n := 1)).differentiable one_ne_zero y)

open scoped ContDiff in
/-- In the chart the derivative in the frames is the derivative after two motions. -/
theorem frameDeriv_chartS {L : V → V ≃L[ℝ] V} {y : V} {g k : G} (hg : A.act g (pt y) = 0)
    (hLg : (L y : V →L[ℝ] V) = fderiv ℝ (fun z => A.act g (pt z)) y)
    (hLk : (L (chartS c ζ y) : V →L[ℝ] V) =
      fderiv ℝ (fun z => A.act k (pt z)) (chartS c ζ y)) :
    frameDeriv L (chartS c ζ) y = centredDeriv A (c.S ζ) g k := by
  set T := A.act k ∘ c.S ζ ∘ A.act g⁻¹ with hT
  have hTd : DifferentiableAt ℝ T (A.act g (pt y)) := by
    rw [hg]
    have hb : A.act g⁻¹ 0 ∈ ball (0 : V) 1 := A.act_mem _ zero_mem_ball'
    have h1 : ContDiffAt ℝ ∞ (A.act g⁻¹) 0 := A.contDiffAt_act _ zero_mem_ball'
    have h2 : ContDiffAt ℝ ∞ (c.S ζ) (A.act g⁻¹ 0) :=
      (c.smooth ζ hζ).contDiffAt (isOpen_ball.mem_nhds hb)
    have h3 : ContDiffAt ℝ ∞ (A.act k) ((c.S ζ ∘ A.act g⁻¹) 0) :=
      A.contDiffAt_act k (c.mapsTo ζ hζ hb)
    exact (h3.comp (0 : V) (h2.comp (0 : V) h1)).differentiableAt (by simp)
  have hcomp : (fun z : V => A.act k (pt z)) ∘ chartS c ζ = T ∘ fun z : V => A.act g (pt z) := by
    funext z
    change A.act k (pt (chartS c ζ z)) = A.act k (c.S ζ (A.act g⁻¹ (A.act g (pt z))))
    rw [A.act_inv_act g (pt_mem_ball z), pt_chartS c hζ]
  have h1 : (L (chartS c ζ y) : V →L[ℝ] V).comp (fderiv ℝ (chartS c ζ) y) =
      (fderiv ℝ T 0).comp (L y : V →L[ℝ] V) := by
    rw [hLk, hLg, ← fderiv_comp y (differentiableAt_act_pt A k _)
      ((contDiff_chartS c hζ).differentiable one_ne_zero y), hcomp,
      fderiv_comp y hTd (differentiableAt_act_pt A g y), hg]
  rw [frameDeriv, h1, ContinuousLinearMap.comp_assoc, ContinuousLinearEquiv.coe_comp_coe_symm,
    ContinuousLinearMap.comp_id, centredDeriv]

end Centre

section Measurable

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Countable Γ] {Ω : Type*}
  [MeasurableSpace Ω]

/-- The centre of mass depends measurably on the points and the weights. -/
theorem measurable_centre (c : CentreMap A j N) {ζ : Ω → Γ → V} {y : Ω → V}
    (hζ : ∀ γ, Measurable fun ω => ζ ω γ) (hy : Measurable y)
    (hζb : ∀ ω γ, ζ ω γ ∈ ball (0 : V) 1) (hyb : ∀ ω, y ω ∈ ball (0 : V) 1) :
    Measurable fun ω => c.S (ζ ω) (y ω) := by
  haveI : ProperSpace V := FiniteDimensional.proper ℝ V
  haveI : SecondCountableTopology V := inferInstance
  have h1 : Measurable fun ω => (ζ ω, y ω) := (measurable_pi_iff.2 hζ).prodMk hy
  have h2 := measurable_comp_of_continuousOn c.continuous h1
    fun ω => mk_mem_prod (hζb ω) (hyb ω)
  exact h2

theorem measurable_chartS (c : CentreMap A j N) {ζ : Ω → Γ → V}
    (hζ : ∀ γ, Measurable fun ω => ζ ω γ) (hζb : ∀ ω γ, ζ ω γ ∈ ball (0 : V) 1) :
    Measurable fun p : Ω × V => chartS c (ζ p.1) p.2 := by
  have h1 : Measurable fun p : Ω × V => c.S (ζ p.1) (pt p.2) :=
    measurable_centre c (ζ := fun p : Ω × V => ζ p.1) (y := fun p : Ω × V => pt p.2)
      (fun γ => (hζ γ).comp measurable_fst)
      ((contDiff_pt (E := V) (n := 0)).continuous.measurable.comp measurable_snd) (fun p => hζb p.1)
      fun p => pt_mem_ball p.2
  have h2 := measurable_comp_of_continuousOn (contDiffOn_ofPt (E := V) (n := 0)).continuousOn h1
    fun p => c.mapsTo (ζ p.1) (hζb p.1) (pt_mem_ball p.2)
  exact h2

end Measurable

/-! ### The lattice and the volume -/

/-- A free, proper and cocompact action through motions is an `IsCocompactLattice`. -/
theorem isCocompactLattice_of_isUniformAction [FiniteDimensional ℝ V] [MulAction Γ V]
    (hact : ∀ (g : Γ) (y : V), pt (g • y) = A.act (j g) (pt y)) (hΓ : IsUniformAction Γ V) :
    IsCocompactLattice A j := by
  haveI : ProperSpace V := FiniteDimensional.proper ℝ V
  constructor
  · intro r hr
    have hK : IsCompact ((ofPt : V → V) '' closedBall 0 r) :=
      (isCompact_closedBall (0 : V) r).image_of_continuousOn
        ((contDiffOn_ofPt (E := V) (n := 0)).continuousOn.mono (closedBall_subset_ball hr))
    refine (hΓ.finite_inter _ _ hK hK).subset ?_
    rintro γ ⟨x, hx, hγ⟩
    refine ⟨ofPt x, mem_image_of_mem _ (mem_closedBall_zero_iff.2 hx),
      A.act (j γ) x, mem_closedBall_zero_iff.2 hγ, ?_⟩
    rw [← ofPt_pt (γ • ofPt x), hact, pt_ofPt (hx.trans_lt hr)]
  · obtain ⟨K, hK, h⟩ := hΓ.cocompact
    obtain ⟨γ₀, hγ₀⟩ := h 0
    obtain ⟨y₀, -, hy₀⟩ := hK.exists_isMaxOn ⟨_, hγ₀⟩ (f := fun y : V => ‖pt y‖)
      (contDiff_pt (E := V) (n := 0)).continuous.norm.continuousOn
    refine ⟨‖pt y₀‖, norm_pt_lt y₀, fun x hx => ?_⟩
    obtain ⟨γ, hγ⟩ := h (ofPt x)
    refine ⟨γ, ?_⟩
    have h1 : ‖pt (γ • ofPt x)‖ ≤ ‖pt y₀‖ := isMaxOn_iff.1 hy₀ _ hγ
    rwa [hact, pt_ofPt (mem_ball_zero_iff.1 hx)] at h1

theorem vol_ne_top_of_isCompact {B : Type*} [MeasurableSpace V] [MeasurableSpace B]
    [FiniteDimensional ℝ V] [BorelSpace V] (𝓗 : Space V B) {D : Set V}
    (hD : IsCompact (closure D)) : 𝓗.vol D ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono subset_closure)
  have h1 : Continuous fun y => ((𝓗.L y : Lin V).det).toNNReal :=
    continuous_real_toNNReal.comp (ContinuousLinearMap.continuous_det.comp 𝓗.L_cont)
  have h2 := setLIntegral_lt_top_of_isCompact (μ := volume) hD.measure_lt_top.ne hD h1
  rw [Space.vol, withDensity_apply _ isClosed_closure.measurableSet]
  exact h2.ne

/-! ### The family of points -/

section Family

variable {Ω : Type*} [MulAction (Γ × Γ) Ω]

variable (A j) in
/-- The points `b⁻¹ o`, where `b` takes `γ⁻¹ ω` back to `X`. -/
noncomputable def family (i : Bool) (X : Set Ω) (ω : Ω) (γ : Γ) : V :=
  A.act (j (ret (Γ := Γ) i X (onSides i γ⁻¹ 1 • ω))⁻¹) 0

theorem family_mem_ball (i : Bool) (X : Set Ω) (ω : Ω) (γ : Γ) :
    family A j i X ω γ ∈ ball (0 : V) 1 := A.act_mem _ zero_mem_ball'

variable (A j) in
/-- An element of word length `k` moves the centre by at most a constant times `k`. -/
theorem exists_logCosh_act_le {S : Finset Γ} (hS : IsSymmetricGeneratingSet (S : Set Γ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Γ, P.logCosh (A.act (j g) 0) 0 ≤ C * wordNorm (S : Set Γ) g := by
  have h0 : (0 : V) ∈ ball (0 : V) 1 := zero_mem_ball'
  refine exists_le_wordNorm hS (f := fun g => P.logCosh (A.act (j g) 0) 0) (c := 1) ?_
    fun g h => ?_
  · simp only [map_one]
    rw [A.one_act 0 h0, Pairing.logCosh, P.coshSq_zero_left]
    simp
  · have h1 := A.logCosh_le (A.act_mem (j g) (A.act_mem (j h) h0)) (A.act_mem (j g) h0) h0
    rw [A.logCosh_act (j g) (A.act_mem (j h) h0) h0] at h1
    simp only [map_mul]
    rw [A.mul_act _ _ 0 h0]
    linarith

variable (A j) in
/-- The distances of the points are bounded by word lengths. -/
theorem exists_logCosh_family_le {S : Finset Γ} (hS : IsSymmetricGeneratingSet (S : Set Γ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Bool) (X : Set Ω) (ω : Ω) (γ γ' : Γ),
      P.logCosh (family A j i X ω γ) (family A j i X ω γ') ≤
        C * (wordNorm (S : Set Γ) (ret i X (onSides i γ⁻¹ 1 • ω)) +
          wordNorm (S : Set Γ) (ret i X (onSides i γ'⁻¹ 1 • ω)) + 1) := by
  obtain ⟨C, hC, h⟩ := exists_logCosh_act_le A j hS
  refine ⟨C + 1, by linarith, fun i X ω γ γ' => ?_⟩
  have h0 : (0 : V) ∈ ball (0 : V) 1 := zero_mem_ball'
  have h1 : P.logCosh (family A j i X ω γ) 0 ≤
      C * wordNorm (S : Set Γ) (ret i X (onSides i γ⁻¹ 1 • ω)) := by
    have h1 := h (ret (Γ := Γ) i X (onSides i γ⁻¹ 1 • ω))⁻¹
    rw [wordNorm_inv hS] at h1
    exact h1
  have h2 : P.logCosh (family A j i X ω γ') 0 ≤
      C * wordNorm (S : Set Γ) (ret i X (onSides i γ'⁻¹ 1 • ω)) := by
    have h2 := h (ret (Γ := Γ) i X (onSides i γ'⁻¹ 1 • ω))⁻¹
    rw [wordNorm_inv hS] at h2
    exact h2
  have h3 : P.logCosh (family A j i X ω γ) (family A j i X ω γ') ≤
      P.logCosh (family A j i X ω γ) 0 + P.logCosh (family A j i X ω γ') 0 + 1 := by
    rw [A.logCosh_comm (family_mem_ball i X ω γ') h0]
    exact A.logCosh_le (family_mem_ball i X ω γ) h0 (family_mem_ball i X ω γ')
  have h4 : (0 : ℝ) ≤ wordNorm (S : Set Γ) (ret (Γ := Γ) i X (onSides i γ⁻¹ 1 • ω)) :=
    Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ wordNorm (S : Set Γ) (ret (Γ := Γ) i X (onSides i γ'⁻¹ 1 • ω)) :=
    Nat.cast_nonneg _
  nlinarith [h1, h2, h3, h4, h5]

variable [MeasurableSpace Ω] {m : Measure Ω} {i : Bool} {X : Set Ω}

theorem measurable_family [MeasurableSpace V] [Countable Γ] (hc : IsCoupling Γ Γ m)
    (hX : MeasurableSet X) (γ : Γ) : Measurable fun ω => family A j i X ω γ := by
  letI : MeasurableSpace Γ := ⊤
  have h1 : Measurable fun b : Γ => A.act (j b⁻¹) 0 := measurable_from_top
  have h2 : Measurable (ret (Γ := Γ) i X) := measurable_ret hc.measurable_smul hX
  have h3 : Measurable fun ω : Ω => onSides i γ⁻¹ 1 • ω := hc.measurable_smul _
  exact h1.comp (h2.comp h3)

theorem ae_family_smul [Countable Γ] (hc : IsCoupling Γ Γ m) (hX : IsSideDomain (Γ := Γ) m i X)
    (γ : Γ × Γ) : ∀ᵐ ω ∂m, family A j i X (γ • ω) =
      fun δ => A.act (j (side (!i) γ)) (family A j i X ω ((side i γ)⁻¹ * δ)) := by
  filter_upwards [ae_ret_smul hc hX γ] with ω hω
  funext δ
  change A.act (j (ret (Γ := Γ) i X (onSides i δ⁻¹ 1 • γ • ω))⁻¹) 0 = A.act (j (side (!i) γ))
    (A.act (j (ret (Γ := Γ) i X (onSides i ((side i γ)⁻¹ * δ)⁻¹ 1 • ω))⁻¹) 0)
  rw [hω δ, mul_inv_rev, inv_inv, map_mul j, A.mul_act _ _ 0 zero_mem_ball']

end Family

/-! ### The theorem -/

/-- **Lemma 5, for any space with motions.** Let `Γ` act on the space of the chart freely, properly
and with compact quotient, by motions, and let the frame at each `y` be the derivative of a motion
that takes `pt y` to the centre. For each side `i` of an integrable coupling of `Γ` with itself, and
each measurable `D` with compact closure, there are a fundamental domain `X` in `Ω` and a measurable
family of continuously differentiable maps `S ω`, equivariant from side `i` to the other side, whose
minors of every order are integrable over `X × D`. -/
theorem exists_integrable_family_of_motions [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] {B : Type*} [MeasurableSpace B] (𝓗 : Space V B) [MulAction Γ V]
    (hact : ∀ (g : Γ) (y : V), pt (g • y) = A.act (j g) (pt y))
    (hL : ∀ y, ∃ g, A.act g (pt y) = 0 ∧
      (𝓗.L y : V →L[ℝ] V) = fderiv ℝ (fun z => A.act g (pt z)) y)
    (hΓ : IsUniformAction Γ V) {Ω : Type*} [MeasurableSpace Ω] [MulAction (Γ × Γ) Ω]
    {m : Measure Ω} (hc : IsCoupling Γ Γ m) (hint : IsIntegrable Γ Γ m) (i : Bool)
    {D : Set V} (hDm : MeasurableSet D) (hDc : IsCompact (closure D)) :
    ∃ X : Set Ω, IsSideDomain (Γ := Γ) m i X ∧ ∃ S : Ω → V → V,
      (Measurable fun p : Ω × V => S p.1 p.2) ∧ (∀ ω, ContDiff ℝ 1 (S ω)) ∧
      Equivariant (Γ := Γ) m i (!i) S ∧
      ∀ k ≤ Module.finrank ℝ V,
        Integrable (fun p : Ω × V => minorNorm k (frameDeriv 𝓗.L (S p.1) p.2))
          ((m.prod 𝓗.vol).restrict (X ×ˢ D)) := by
  obtain ⟨S₀, X, hS₀, hX, hfin⟩ := exists_domain hint i
  haveI : Countable Γ := countable_of_generating hS₀
  haveI : SigmaFinite m := hc.sigmaFinite
  obtain ⟨c⟩ := nonempty_centreMap (lemmaTwoForDerivatives V V)
    (isCocompactLattice_of_isUniformAction hact hΓ) (Module.finrank ℝ V)
  have hζ : ∀ ω γ, family A j i X ω γ ∈ ball (0 : V) 1 := family_mem_ball i X
  have hmeas : Measurable fun p : Ω × V => chartS c (family A j i X p.1) p.2 :=
    measurable_chartS c (fun γ => measurable_family hc hX.measurableSet γ) hζ
  have hsmooth : ∀ ω, ContDiff ℝ 1 (chartS c (family A j i X ω)) := fun ω =>
    contDiff_chartS c (hζ ω)
  refine ⟨X, hX, fun ω => chartS c (family A j i X ω), hmeas, hsmooth, ?_, fun k hk => ?_⟩
  · intro γ
    filter_upwards [ae_family_smul (A := A) (j := j) hc hX γ] with ω hω y
    rw [hω]
    exact chartS_smul c (hζ ω) hact _ _ y
  -- the points of `D` stay away from the boundary of the ball
  obtain ⟨r, hr, hDr⟩ : ∃ r < 1, ∀ y ∈ D, ‖pt y‖ ≤ r := by
    rcases (closure D).eq_empty_or_nonempty with h | h
    · exact ⟨0, one_pos, fun y hy => absurd (subset_closure hy) (h ▸ notMem_empty y)⟩
    · obtain ⟨y₀, -, hy₀⟩ := hDc.exists_isMaxOn h (f := fun y : V => ‖pt y‖)
        (contDiff_pt (E := V) (n := 0)).continuous.norm.continuousOn
      exact ⟨_, norm_pt_lt y₀, fun y hy => isMaxOn_iff.1 hy₀ y (subset_closure hy)⟩
  obtain ⟨E, C, hC, hE⟩ := c.minors r hr
  obtain ⟨C₁, hC₁, hw⟩ := exists_logCosh_family_le (Ω := Ω) A j hS₀
  -- the function of `ω` that bounds the minors
  set w : Γ → Ω → ℝ := fun γ ω =>
    (wordNorm (S₀ : Set Γ) (ret i X (onSides i γ⁻¹ 1 • ω)) : ℝ) with hwdef
  set b : Ω → ℝ := fun ω => 1 + C * (1 + ∑ γ ∈ E, ∑ γ' ∈ E, C₁ * (w γ ω + w γ' ω + 1)) with hb
  haveI : IsFiniteMeasure (m.restrict X) := isFiniteMeasure_restrict.2 hX.measure_ne_top
  haveI : IsFiniteMeasure (𝓗.vol.restrict D) :=
    isFiniteMeasure_restrict.2 (vol_ne_top_of_isCompact 𝓗 hDc)
  haveI : SFinite 𝓗.vol := by
    rw [Space.vol]
    infer_instance
  have hwi : ∀ γ, Integrable (w γ) (m.restrict X) := fun γ => integrable_ret hc hX (hfin γ⁻¹)
  have hs : Integrable (fun ω => ∑ γ ∈ E, ∑ γ' ∈ E, C₁ * (w γ ω + w γ' ω + 1)) (m.restrict X) :=
    integrable_finsetSum E fun γ _ => integrable_finsetSum E fun γ' _ =>
      (((hwi γ).add (hwi γ')).add (integrable_const (1 : ℝ))).const_mul C₁
  have hbi : Integrable b (m.restrict X) :=
    (integrable_const (1 : ℝ)).add (((integrable_const (1 : ℝ)).add hs).const_mul C)
  have hbi' : Integrable (fun p : Ω × V => b p.1) ((m.prod 𝓗.vol).restrict (X ×ˢ D)) := by
    rw [← Measure.prod_restrict]
    exact hbi.comp_fst _
  have hw0 : ∀ γ ω, 0 ≤ w γ ω := fun γ ω => Nat.cast_nonneg _
  refine hbi'.mono' ?_ ?_
  · exact ((continuous_minorNorm k).measurable.comp (measurable_frameDeriv 𝓗.L_cont hmeas
      fun ω => (hsmooth ω).differentiable one_ne_zero)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (hX.measurableSet.prod hDm)] with p hp
    rw [Real.norm_of_nonneg (minorNorm_nonneg _ _)]
    have hsum : 0 ≤ ∑ γ ∈ E, ∑ γ' ∈ E, C₁ * (w γ p.1 + w γ' p.1 + 1) :=
      Finset.sum_nonneg fun γ _ => Finset.sum_nonneg fun γ' _ =>
        mul_nonneg hC₁ (add_nonneg (add_nonneg (hw0 γ _) (hw0 γ' _)) zero_le_one)
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [minorNorm_zero_left]
      exact le_add_of_nonneg_right (mul_nonneg hC (by linarith))
    · obtain ⟨g, hg, hLg⟩ := hL p.2
      obtain ⟨g', hg', hLg'⟩ := hL (chartS c (family A j i X p.1) p.2)
      rw [pt_chartS c (hζ p.1)] at hg'
      rw [frameDeriv_chartS c (hζ p.1) hg hLg hLg']
      have h1 := hE (family A j i X p.1) (hζ p.1) (pt p.2) (hDr _ hp.2) g g' hg hg' k hk0 hk
      refine h1.trans ?_
      have h2 : ∑ γ ∈ E, ∑ γ' ∈ E,
          P.logCosh (family A j i X p.1 γ) (family A j i X p.1 γ') ≤
          ∑ γ ∈ E, ∑ γ' ∈ E, C₁ * (w γ p.1 + w γ' p.1 + 1) :=
        Finset.sum_le_sum fun γ _ => Finset.sum_le_sum fun γ' _ => hw i X p.1 γ γ'
      have h3 := mul_le_mul_of_nonneg_left h2 hC
      simp only [hb]
      linarith

end QuaternionicCayleyMERigidity.Lib.Taut.Simplex
