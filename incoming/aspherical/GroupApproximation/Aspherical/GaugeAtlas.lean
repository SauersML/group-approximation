import GroupApproximation.Aspherical.WallAspherical

/-!
# Coverings from functions to a group

A `GaugeAtlas` on a space `X` with values in a group `G` is an open cover `U i` with functions
`k i : X → G`, not continuous, such that `k i * (k j)⁻¹` is locally constant on `U i ∩ U j`.  It
gives two things, both by formulas:

* a transport (`transport`): a path in `U i` from `x` to `y` gets `(k i x)⁻¹ * k i y`;
* a covering space with group `G` (`Total`): the set `X × G`, with the topology in which
  `k i x * g` is locally constant over `U i`.

If the transport is full and faithful, the covering space is simply connected
(`simplyConnectedSpace`).  If moreover `X` is aspherical, it has no homology in positive degrees
(`isZero_homology_total`).  The space `X` need not be locally connected.

`IsPotential` is the tool for all computations: a map `γ : Z → X` lifts to the covering as soon as
one knows a function on `Z` that agrees with some `k i`, up to a constant, near every point.
-/

namespace GroupApproximation.Aspherical

open Topology Filter
open scoped unitInterval

noncomputable section

/-- An open cover with functions to a group whose quotients are locally constant. -/
structure GaugeAtlas (X G ι : Type*) [TopologicalSpace X] [Group G] where
  U : ι → Set X
  k : ι → X → G
  isOpen : ∀ i, IsOpen (U i)
  covers : ∀ x, ∃ i, x ∈ U i
  compat : ∀ i j x, x ∈ U i → x ∈ U j →
    ∀ᶠ y in 𝓝 x, k i y * (k j y)⁻¹ = k i x * (k j x)⁻¹

namespace GaugeAtlas

variable {X Y Z G H ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [Group G] [Group H]

/-- The pulled back functions. -/
def comap (A : GaugeAtlas X G ι) (f : C(Y, X)) : GaugeAtlas Y G ι where
  U i := f ⁻¹' A.U i
  k i y := A.k i (f y)
  isOpen i := (A.isOpen i).preimage f.continuous
  covers y := A.covers (f y)
  compat i j y hi hj := (f.continuous.tendsto y).eventually (A.compat i j (f y) hi hj)

/-- The same functions, seen in another group. -/
def push (A : GaugeAtlas X G ι) (φ : G →* H) : GaugeAtlas X H ι where
  U := A.U
  k i x := φ (A.k i x)
  isOpen := A.isOpen
  covers := A.covers
  compat i j x hi hj := by
    filter_upwards [A.compat i j x hi hj] with y hy
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, hy]

/-! ## The transport -/

section Transport

variable (A : GaugeAtlas X G ι)

/-- The transport on one set of the cover. -/
def onSet (i : ι) : Transport (A.U i) G where
  hol {x y} _ := (A.k i x.1)⁻¹ * A.k i y.1
  hol_trans {x y z} _ _ := by
    change (A.k i x.1)⁻¹ * A.k i z.1 =
      (A.k i x.1)⁻¹ * A.k i y.1 * ((A.k i y.1)⁻¹ * A.k i z.1)
    group
  hol_congr _ := rfl

theorem exists_transport : ∃! T : Transport X G,
    ∀ i, T.comap ⟨Subtype.val, continuous_subtype_val⟩ = A.onSet i := by
  refine gluesOverCover X G ι A.U A.isOpen A.covers A.onSet ?_
  intro i j x y p hi hj
  change (A.k i x)⁻¹ * A.k i y = (A.k j x)⁻¹ * A.k j y
  have h : IsLocallyConstant fun t ↦ A.k i (p t) * (A.k j (p t))⁻¹ :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t ↦
      (p.continuous.tendsto t).eventually (A.compat i j (p t) (hi t) (hj t))
  have e : A.k i (p 0) * (A.k j (p 0))⁻¹ = A.k i (p 1) * (A.k j (p 1))⁻¹ :=
    h.apply_eq_of_preconnectedSpace 0 1
  rw [p.source, p.target] at e
  have e' : A.k i y = A.k i x * (A.k j x)⁻¹ * A.k j y := by
    rw [e]
    group
  rw [e']
  group

/-- **The transport of an atlas.** -/
noncomputable def transport : Transport X G := A.exists_transport.choose

theorem ev_transport {i : ι} {γ : C(I, X)} (h : ∀ t, γ t ∈ A.U i) :
    A.transport.ev γ = (A.k i (γ 0))⁻¹ * A.k i (γ 1) := by
  have e : (A.transport.comap ⟨Subtype.val, continuous_subtype_val⟩).ev (into γ h) =
      (A.onSet i).ev (into γ h) :=
    congrArg (fun T : Transport (A.U i) G ↦ T.ev (into γ h)) (A.exists_transport.choose_spec.1 i)
  rw [Transport.ev_comap] at e
  exact e

theorem eq_transport {T : Transport X G} (h : ∀ i (γ : C(I, X)), (∀ t, γ t ∈ A.U i) →
    T.ev γ = (A.k i (γ 0))⁻¹ * A.k i (γ 1)) : T = A.transport :=
  Transport.ext_of_cover A.isOpen A.covers T A.transport fun i γ hγ ↦
    (h i γ hγ).trans (A.ev_transport hγ).symm

theorem transport_comap (f : C(Y, X)) : A.transport.comap f = (A.comap f).transport :=
  (A.comap f).eq_transport fun i γ hγ ↦
    (A.transport.ev_comap f γ).trans (A.ev_transport (i := i) (γ := f.comp γ) hγ)

theorem transport_push (φ : G →* H) : A.transport.push φ = (A.push φ).transport :=
  (A.push φ).eq_transport fun i γ hγ ↦ by
    change φ (A.transport.ev γ) = (φ (A.k i (γ 0)))⁻¹ * φ (A.k i (γ 1))
    rw [A.ev_transport hγ, map_mul, map_inv]

theorem ev_seg_self (T : Transport X G) (γ : C(I, X)) (a : I) : T.ev (seg γ a a) = 1 :=
  mul_left_cancel ((T.ev_seg_mul γ a a a).trans (mul_one _).symm)

/-- Near a parameter, the transport along `γ` changes as `k i` does. -/
theorem eventually_ev_seg (γ : C(I, X)) (t₀ : I) {i : ι} (h : γ t₀ ∈ A.U i) :
    ∀ᶠ t in 𝓝 t₀, A.transport.ev (seg γ 0 t) =
      A.transport.ev (seg γ 0 t₀) * (A.k i (γ t₀))⁻¹ * A.k i (γ t) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ((A.isOpen i).preimage γ.continuous) t₀ h
  refine Filter.mem_of_superset (Metric.ball_mem_nhds t₀ hε) fun t ht ↦ ?_
  have ht' : |(t : ℝ) - (t₀ : ℝ)| < ε := by
    change dist (t : ℝ) (t₀ : ℝ) < ε at ht
    rwa [Real.dist_eq] at ht
  have hs : ∀ s, seg γ t₀ t s ∈ A.U i := by
    intro s
    have e : ((Set.Icc.convexComb t₀ t s : I) : ℝ) - (t₀ : ℝ) = (s : ℝ) * ((t : ℝ) - (t₀ : ℝ)) := by
      rw [Set.Icc.coe_convexComb]
      ring
    have hb : Set.Icc.convexComb t₀ t s ∈ Metric.ball t₀ ε := by
      change dist ((Set.Icc.convexComb t₀ t s : I) : ℝ) (t₀ : ℝ) < ε
      rw [Real.dist_eq, e, abs_mul, abs_of_nonneg s.2.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) s.2.2) ht'
    exact hball hb
  change A.transport.ev (seg γ 0 t) = _
  rw [← A.transport.ev_seg_mul γ 0 t₀ t, A.ev_transport hs, seg_apply, seg_apply,
    Set.Icc.convexComb_zero, Set.Icc.convexComb_one, mul_assoc]

/-! ## Potentials -/

/-- Near every point, `h` agrees with one of the functions of the atlas, up to a constant. -/
def IsPotential (γ : Z → X) (h : Z → G) : Prop :=
  ∀ z₀, ∃ i, γ z₀ ∈ A.U i ∧ ∃ c, ∀ᶠ z in 𝓝 z₀, h z = c * A.k i (γ z)

theorem isPotential_ev (γ : C(I, X)) : A.IsPotential γ fun t ↦ A.transport.ev (seg γ 0 t) :=
  fun t₀ ↦ by
    obtain ⟨i, hi⟩ := A.covers (γ t₀)
    exact ⟨i, hi, _, A.eventually_ev_seg γ t₀ hi⟩

/-- **The transport is the change of any potential.** -/
theorem ev_of_isPotential {γ : C(I, X)} {h : I → G} (H : A.IsPotential γ h) :
    A.transport.ev γ = (h 0)⁻¹ * h 1 := by
  have hd : IsLocallyConstant fun t ↦ h t * (A.transport.ev (seg γ 0 t))⁻¹ := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ ↦ ?_
    obtain ⟨i, hi, c, hc⟩ := H t₀
    have h0 : h t₀ = c * A.k i (γ t₀) := hc.self_of_nhds
    filter_upwards [hc, A.eventually_ev_seg γ t₀ hi] with t h1 h2
    change h t * (A.transport.ev (seg γ 0 t))⁻¹ = h t₀ * (A.transport.ev (seg γ 0 t₀))⁻¹
    rw [h1, h2, h0]
    group
  have e : h 0 * (A.transport.ev (seg γ 0 0))⁻¹ = h 1 * (A.transport.ev (seg γ 0 1))⁻¹ :=
    hd.apply_eq_of_preconnectedSpace 0 1
  rw [ev_seg_self, seg_zero_one, inv_one, mul_one] at e
  rw [e]
  group

end Transport

/-! ## The covering space -/

/-- The covering space, as a set: a point of `X` and an element of `G`. -/
@[ext]
structure Total (A : GaugeAtlas X G ι) where
  pt : X
  val : G

section Total

variable (A : GaugeAtlas X G ι)

/-- A set is open if with a point it contains the points over a neighbourhood that have the same
value of `k i x * g`. -/
instance : TopologicalSpace A.Total where
  IsOpen S := ∀ e ∈ S, ∀ i, e.pt ∈ A.U i →
    ∀ᶠ y in 𝓝 e.pt, (⟨y, (A.k i y)⁻¹ * A.k i e.pt * e.val⟩ : A.Total) ∈ S
  isOpen_univ := fun _ _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _
  isOpen_inter S S' hS hS' e he i hi := (hS e he.1 i hi).and (hS' e he.2 i hi)
  isOpen_sUnion 𝒮 h e he i hi := by
    obtain ⟨S, hS, heS⟩ := he
    exact (h S hS e heS i hi).mono fun y hy ↦ ⟨S, hS, hy⟩

theorem isOpen_iff {S : Set A.Total} : IsOpen S ↔ ∀ e ∈ S, ∀ i, e.pt ∈ A.U i →
    ∀ᶠ y in 𝓝 e.pt, (⟨y, (A.k i y)⁻¹ * A.k i e.pt * e.val⟩ : A.Total) ∈ S := Iff.rfl

/-- The group acts on the second coordinate. -/
instance : MulAction G A.Total where
  smul c e := ⟨e.pt, e.val * c⁻¹⟩
  one_smul e := congrArg (Total.mk e.pt) (show e.val * (1 : G)⁻¹ = e.val by rw [inv_one, mul_one])
  mul_smul c d e := congrArg (Total.mk e.pt)
    (show e.val * (c * d)⁻¹ = e.val * d⁻¹ * c⁻¹ by rw [mul_inv_rev, mul_assoc])

theorem smul_def (c : G) (e : A.Total) : c • e = ⟨e.pt, e.val * c⁻¹⟩ := rfl

/-- The covering map. -/
def proj (e : A.Total) : X := e.pt

theorem continuous_proj : Continuous A.proj :=
  continuous_def.2 fun _ hV ↦ A.isOpen_iff.2 fun _ he _ _ ↦ hV.mem_nhds he

theorem isOpenMap_proj : IsOpenMap A.proj := by
  intro S hS
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨i, hi⟩ := A.covers e.pt
  exact (A.isOpen_iff.1 hS e he i hi).mono fun y hy ↦ ⟨_, hy, rfl⟩

/-- The points over `U i` with a fixed value of `k i x * g`. -/
def sheet (i : ι) (c : G) : Set A.Total := {e | e.pt ∈ A.U i ∧ A.k i e.pt * e.val = c}

theorem isOpen_sheet (i : ι) (c : G) : IsOpen (A.sheet i c) := by
  refine A.isOpen_iff.2 ?_
  rintro e ⟨he, hc⟩ j hj
  filter_upwards [(A.isOpen i).mem_nhds he, A.compat i j e.pt he hj] with y h1 h2
  refine ⟨h1, ?_⟩
  change A.k i y * ((A.k j y)⁻¹ * A.k j e.pt * e.val) = c
  have e1 : A.k i y * ((A.k j y)⁻¹ * A.k j e.pt * e.val) =
      A.k i y * (A.k j y)⁻¹ * (A.k j e.pt * e.val) := by group
  rw [e1, h2, ← hc]
  group

/-- **The projection is a covering with group `G`.** -/
theorem isQuotientCoveringMap : IsQuotientCoveringMap A.proj G where
  __ := A.isOpenMap_proj.isQuotientMap A.continuous_proj fun x ↦ ⟨⟨x, 1⟩, rfl⟩
  continuous_const_smul c := by
    refine continuous_def.2 fun S hS ↦ A.isOpen_iff.2 fun e he i hi ↦ ?_
    filter_upwards [A.isOpen_iff.1 hS (c • e) he i hi] with y hy
    change (⟨y, (A.k i y)⁻¹ * A.k i e.pt * e.val * c⁻¹⟩ : A.Total) ∈ S
    rw [mul_assoc _ e.val]
    exact hy
  apply_eq_iff_mem_orbit {e₁ e₂} := by
    constructor
    · intro h
      refine ⟨e₁.val⁻¹ * e₂.val, Total.ext h.symm ?_⟩
      change e₂.val * (e₁.val⁻¹ * e₂.val)⁻¹ = e₁.val
      group
    · rintro ⟨c, rfl⟩
      rfl
  disjoint e := by
    obtain ⟨i, hi⟩ := A.covers e.pt
    refine ⟨A.sheet i (A.k i e.pt * e.val), (A.isOpen_sheet i _).mem_nhds ⟨hi, rfl⟩, ?_⟩
    rintro c ⟨_, ⟨e', ⟨_, h1⟩, rfl⟩, ⟨_, h2⟩⟩
    change A.k i e'.pt * (e'.val * c⁻¹) = A.k i e.pt * e.val at h2
    have h3 : e'.val * c⁻¹ = e'.val * 1 :=
      (mul_left_cancel (h2.trans h1.symm)).trans (mul_one _).symm
    exact inv_eq_one.1 (mul_left_cancel h3)

/-- **Lifting by a potential.** -/
theorem continuous_lift {γ : Z → X} (hγ : Continuous γ) {h : Z → G} (H : A.IsPotential γ h)
    (g : G) : Continuous fun z ↦ (⟨γ z, (h z)⁻¹ * g⟩ : A.Total) := by
  refine continuous_def.2 fun S hS ↦ isOpen_iff_mem_nhds.2 fun z₀ hz ↦ ?_
  obtain ⟨i, hi, c, hc⟩ := H z₀
  have h0 : h z₀ = c * A.k i (γ z₀) := hc.self_of_nhds
  have h1 := (hγ.tendsto z₀).eventually (A.isOpen_iff.1 hS _ hz i hi)
  filter_upwards [h1, hc] with z h2 h3
  change (⟨γ z, (h z)⁻¹ * g⟩ : A.Total) ∈ S
  have e : (h z)⁻¹ * g = (A.k i (γ z))⁻¹ * A.k i (γ z₀) * ((h z₀)⁻¹ * g) := by
    rw [h3, h0]
    group
  rw [e]
  exact h2

/-- The lift of a map of the interval that begins at `(γ 0, g)`. -/
noncomputable def liftOf (γ : C(I, X)) (g : G) : C(I, A.Total) :=
  ⟨fun t ↦ ⟨γ t, (A.transport.ev (seg γ 0 t))⁻¹ * g⟩,
    A.continuous_lift γ.continuous (A.isPotential_ev γ) g⟩

theorem liftOf_zero (γ : C(I, X)) (g : G) : A.liftOf γ g 0 = ⟨γ 0, g⟩ :=
  congrArg (Total.mk (γ 0)) (show (A.transport.ev (seg γ 0 0))⁻¹ * g = g by
    rw [ev_seg_self, inv_one, one_mul])

theorem liftOf_one (γ : C(I, X)) (g : G) : A.liftOf γ g 1 = ⟨γ 1, (A.transport.ev γ)⁻¹ * g⟩ :=
  congrArg (Total.mk (γ 1)) (show (A.transport.ev (seg γ 0 1))⁻¹ * g = (A.transport.ev γ)⁻¹ * g by
    rw [seg_zero_one])

/-- If the transport is full, the covering space is connected by paths. -/
theorem pathConnectedSpace [Nonempty X] (h : A.transport.Full) : PathConnectedSpace A.Total where
  nonempty := ⟨⟨Classical.arbitrary X, 1⟩⟩
  joined e e' := by
    obtain ⟨p, hp⟩ := h e.pt e'.pt (e.val * e'.val⁻¹)
    refine ⟨⟨A.liftOf p.toContinuousMap e.val, ?_, ?_⟩⟩
    · exact (A.liftOf_zero p.toContinuousMap e.val).trans (Total.ext p.source rfl)
    · refine (A.liftOf_one p.toContinuousMap e.val).trans (Total.ext p.target ?_)
      change (A.transport.ev p.toContinuousMap)⁻¹ * e.val = e'.val
      rw [← Transport.hol_eq_ev, hp]
      group

/-- If the transport is faithful, all loops in the covering space contract. -/
theorem loopsContract (h : A.transport.Faithful) : LoopsContract A.Total := by
  intro e l
  have hc : IsCoveringMap A.proj := A.isQuotientCoveringMap.isCoveringMap
  have h0 : l 0 = A.liftOf (l.map hc.continuous).toContinuousMap e.val 0 :=
    l.source.trans ((A.liftOf_zero (l.map hc.continuous).toContinuousMap e.val).trans
      (Total.ext (l.map hc.continuous).source rfl)).symm
  have h1 : (⇑l : I → A.Total) = ⇑(A.liftOf (l.map hc.continuous).toContinuousMap e.val) :=
    hc.eq_of_comp_eq l.continuous (A.liftOf _ _).continuous (funext fun t ↦ rfl) 0 h0
  have h2 : e = ⟨(l.map hc.continuous).toContinuousMap 1,
      (A.transport.ev (l.map hc.continuous).toContinuousMap)⁻¹ * e.val⟩ :=
    l.target.symm.trans ((congrFun h1 1).trans (A.liftOf_one _ _))
  have h3 : 1 * e.val = (A.transport.ev (l.map hc.continuous).toContinuousMap)⁻¹ * e.val :=
    (one_mul _).trans (congrArg Total.val h2)
  have h4 : A.transport.hol (l.map hc.continuous) = 1 := by
    rw [Transport.hol_eq_ev]
    exact inv_eq_one.1 (mul_right_cancel h3).symm
  exact injectiveOnLoops_of_isCoveringMap hc e l (h _ _ h4)

/-- **The covering space is simply connected** if the transport is full and faithful. -/
theorem simplyConnectedSpace [Nonempty X] (h₁ : A.transport.Full) (h₂ : A.transport.Faithful) :
    SimplyConnectedSpace A.Total :=
  simply_connected_iff_loops_nullhomotopic.2 ⟨A.pathConnectedSpace h₁, A.loopsContract h₂⟩

end Total

/-- **The covering space has no homology** in positive degrees, if `X` is aspherical. -/
theorem isZero_homology_total {X G : Type} {ι : Type*} [TopologicalSpace X] [Group G]
    (A : GaugeAtlas X G ι) (hX : IsAsph X) (h : A.transport.Faithful) (i : ℕ) :
    CategoryTheory.Limits.IsZero (HopfDegreeOne.Homology (i + 1) A.Total) :=
  hX A.Total A.proj A.isQuotientCoveringMap.isCoveringMap (A.loopsContract h) i

end GaugeAtlas

end

end GroupApproximation.Aspherical
