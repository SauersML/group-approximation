import GroupApproximation.LochNess.Surface

/-!
# The surface `w ^ 2 = sin (π z)` is the Loch Ness monster surface

The Loch Ness monster surface is the connected orientable surface without boundary that has one end
and infinite genus. By the classification of surfaces there is only one such surface, up to
homeomorphism. This file proves that `Surface` has all these properties
(`isLochNessMonster_surface`).

Two things are quoted and not proved here, and no theorem uses them: the classification of
surfaces (B. Kerékjártó; I. Richards, "On the classification of noncompact surfaces", Trans. Amer.
Math. Soc. 106 (1963), Theorem 1), and the fact that the genus is the largest number of disjoint
simple closed curves that together do not separate the surface.

That this surface is the Loch Ness monster surface is known: Y. Atarihuana, J. García, R. A.
Hidalgo, S. Quispe, C. Ramírez Maluendas, "Dessins d'enfants and some holomorphic structures on the
Loch Ness monster", arXiv:2005.09804v3, Theorem 6.2 and Example 6.2.

* `HasHolomorphicAtlas X`: every point has a chart to an open part of the plane, and the changes of
  charts are holomorphic. So a Hausdorff space `X` with a countable basis is a surface without
  boundary, and it is orientable, because holomorphic changes of charts keep the orientation.
  Conversely, every orientable surface with a countable basis has such an atlas.
* `OneEnd X`: every compact set lies in a compact set whose complement is connected and not empty.
  So `X` is not compact (`OneEnd.noncompactSpace`), and if a compact set divides `X` into two open
  parts, then one of them lies in a compact set (`OneEnd.subset_isCompact`). The line, which has
  two ends, does not have this property (`not_oneEnd_real`).
* `InfiniteGenus X`: for every `n` there are `n` disjoint simple closed curves in `X` whose union
  does not separate `X`. This is the classical definition: the genus of a connected orientable
  surface is the largest number of such curves.

The proofs lift paths of the plane to the surface. A point `(k, 0)`, for an integer `k`, is the only
point of the surface over `k`, so all lifted paths that end over `k` end in the same point.

* `isConnected_exterior`: the part of the surface with `R < |z|` is connected.
* `cutCircle j`: the simple closed curve over the segment `[2 j, 2 j + 1]`.
* `isConnected_compl_cutCircle`: any number of these curves together, even all of them, do not
  separate the surface.
-/

namespace GroupApproximation.LochNess

open Set Filter Topology

/-! ### The properties -/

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

/-- A space with one end is not compact. -/
theorem OneEnd.noncompactSpace {X : Type*} [TopologicalSpace X] (h : OneEnd X) :
    NoncompactSpace X := by
  refine ⟨fun hX => ?_⟩
  obtain ⟨K', -, h1, h2⟩ := h univ hX
  obtain ⟨x, hx⟩ := h2.nonempty
  exact hx (h1 (mem_univ x))

/-- There is no second end: if the complement of a compact set consists of two disjoint open sets,
then one of them lies in a compact set. -/
theorem OneEnd.subset_isCompact {X : Type*} [TopologicalSpace X] (h : OneEnd X) {K U V : Set X}
    (hK : IsCompact K) (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V) (hc : Kᶜ ⊆ U ∪ V) :
    ∃ K' : Set X, IsCompact K' ∧ (U ⊆ K' ∨ V ⊆ K') := by
  obtain ⟨K', h1, h2, h3⟩ := h K hK
  refine ⟨K', h1, ?_⟩
  rcases h3.isPreconnected.subset_or_subset hU hV hUV ((compl_subset_compl.2 h2).trans hc) with
    h4 | h4
  · exact Or.inr fun x hx => by_contra fun hx' => Set.disjoint_left.1 hUV (h4 hx') hx
  · exact Or.inl fun x hx => by_contra fun hx' => Set.disjoint_left.1 hUV hx (h4 hx')

/-- The real line has two ends. -/
theorem not_oneEnd_real : ¬ OneEnd ℝ := by
  intro h
  obtain ⟨K', h1, h2⟩ := h.subset_isCompact (K := {0}) (U := Iio 0) (V := Ioi 0)
    isCompact_singleton isOpen_Iio isOpen_Ioi
    (Set.disjoint_left.2 fun _ hx hx' => lt_asymm (mem_Iio.1 hx) (mem_Ioi.1 hx'))
    fun x hx => (lt_or_gt_of_ne (show x ≠ 0 from hx) : x < 0 ∨ x > 0)
  rcases h2 with h2 | h2
  · obtain ⟨B, hB⟩ := h1.bddBelow
    have h3 : min B 0 - 1 ∈ Iio (0 : ℝ) := mem_Iio.2 (by linarith [min_le_right B 0])
    linarith [hB (h2 h3), min_le_left B 0]
  · obtain ⟨B, hB⟩ := h1.bddAbove
    have h3 : max B 0 + 1 ∈ Ioi (0 : ℝ) := mem_Ioi.2 (by linarith [le_max_right B 0])
    linarith [hB (h2 h3), le_max_left B 0]

/-- For every `n` there are `n` disjoint simple closed curves whose union does not separate `X`. The
genus of a connected orientable surface is the largest number of such curves. -/
def InfiniteGenus (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ n : ℕ, ∃ c : Fin n → Metric.sphere (0 : ℂ) 1 → X,
    (∀ i, Continuous (c i) ∧ Function.Injective (c i)) ∧
      (∀ i j, i ≠ j → Disjoint (range (c i)) (range (c j))) ∧ IsConnected (⋃ i, range (c i))ᶜ

/-- **The properties that characterize the Loch Ness monster surface**: a connected orientable
surface without boundary, with one end and infinite genus. By the classification of surfaces any two
such spaces are homeomorphic; this is not proved here. -/
structure IsLochNessMonster (X : Type*) [TopologicalSpace X] : Prop where
  hausdorff : T2Space X
  countableBasis : SecondCountableTopology X
  connected : ConnectedSpace X
  orientable : HasHolomorphicAtlas X
  oneEnd : OneEnd X
  infiniteGenus : InfiniteGenus X

/-! ### Changes of charts -/

/-- A continuous solution `ω` of `F (ω u) = G u` is differentiable at `v`, if `G` is and `F` has a
derivative different from `0` at `ω v`. -/
theorem differentiableAt_of_comp {F G ω : ℂ → ℂ} {v F' : ℂ} (hF : HasStrictDerivAt F F' (ω v))
    (hF' : F' ≠ 0) (hG : DifferentiableAt ℂ G v) (hω : ContinuousAt ω v)
    (h : ∀ᶠ u in 𝓝 v, F (ω u) = G u) : DifferentiableAt ℂ ω v := by
  obtain ⟨S, hS, hS'⟩ := exists_localHomeo hF hF'
  have h1 : ω =ᶠ[𝓝 v] fun u => S.symm (G u) := by
    filter_upwards [h, hω.preimage_mem_nhds (S.open_source.mem_nhds hS)] with u hu hu'
    have h2 : ω u ∈ S.source := hu'
    have h3 : S (ω u) = G u := (hS' _).trans hu
    change ω u = S.symm (G u)
    rw [← h3, S.left_inv h2]
  have hv : S (ω v) = G v := (hS' _).trans h.self_of_nhds
  have h2 : HasDerivAt S.symm F'⁻¹ (G v) := by
    have h3 : S.symm (G v) = ω v := by rw [← hv, S.left_inv hS]
    have h4 : HasDerivAt S F' (S.symm (G v)) := by
      rw [h3]
      exact hF.hasDerivAt.congr_of_eventuallyEq (Eventually.of_forall hS')
    refine S.hasDerivAt_symm ?_ hF' h4
    rw [← hv]
    exact S.map_source hS
  have h5 : HasDerivAt (fun u => S.symm (G u)) (F'⁻¹ * deriv G v) v := h2.comp v hG.hasDerivAt
  exact h5.differentiableAt.congr_of_eventuallyEq h1

/-- The charts given by `z` where `w ≠ 0`, and by `w` where `cos (π z) ≠ 0`. -/
def goodCharts : Set (OpenPartialHomeomorph Surface ℂ) :=
  {e | ((∀ q, e q = zCoord q) ∧ ∀ q ∈ e.source, wCoord q ≠ 0) ∨
    ((∀ q, e q = wCoord q) ∧ ∀ q ∈ e.source, Complex.cos (Real.pi * zCoord q) ≠ 0)}

theorem exists_goodChart (x : Surface) : ∃ e ∈ goodCharts, x ∈ e.source := by
  by_cases h : wCoord x = 0
  · have hc := cos_ne_zero_of_wCoord h
    obtain ⟨e, he, he'⟩ := exists_wChart hc
    have ho : IsOpen {q : Surface | Complex.cos (Real.pi * zCoord q) ≠ 0} :=
      isOpen_ne.preimage (Complex.continuous_cos.comp (continuous_const.mul continuous_zCoord))
    refine ⟨e.restrOpen _ ho, Or.inr ⟨he', fun q hq => ?_⟩, ?_⟩
    · rw [OpenPartialHomeomorph.restrOpen_source] at hq
      exact hq.2
    · rw [OpenPartialHomeomorph.restrOpen_source]
      exact ⟨he, hc⟩
  · obtain ⟨e, he, he'⟩ := exists_zChart h
    have ho : IsOpen {q : Surface | wCoord q ≠ 0} := isOpen_ne.preimage continuous_wCoord
    refine ⟨e.restrOpen _ ho, Or.inl ⟨he', fun q hq => ?_⟩, ?_⟩
    · rw [OpenPartialHomeomorph.restrOpen_source] at hq
      exact hq.2
    · rw [OpenPartialHomeomorph.restrOpen_source]
      exact ⟨he, h⟩

/-- The changes of charts are holomorphic. -/
theorem differentiableAt_goodCharts {e e' : OpenPartialHomeomorph Surface ℂ} (he : e ∈ goodCharts)
    (he' : e' ∈ goodCharts) {v : ℂ} (hv : v ∈ e.target) (hv' : e.symm v ∈ e'.source) :
    DifferentiableAt ℂ (fun u => e' (e.symm u)) v := by
  have hev : ∀ᶠ u in 𝓝 v, u ∈ e.target := e.open_target.mem_nhds hv
  have hc : ContinuousAt (fun u => e' (e.symm u)) v :=
    (e'.continuousAt hv').comp (e.continuousAt_symm hv)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases he' with ⟨h3, -⟩ | ⟨h3, -⟩
    · refine differentiableAt_id.congr_of_eventuallyEq (hev.mono fun u hu => ?_)
      change e' (e.symm u) = u
      rw [h3, ← h1, e.right_inv hu]
    · have hs : HasStrictDerivAt (fun u : ℂ => u ^ 2) (2 * e' (e.symm v)) (e' (e.symm v)) := by
        simpa using hasStrictDerivAt_pow 2 (e' (e.symm v))
      have h0 : 2 * e' (e.symm v) ≠ 0 := by
        rw [h3]
        exact mul_ne_zero two_ne_zero (h2 _ (e.map_target hv))
      refine differentiableAt_of_comp (ω := fun u => e' (e.symm u)) hs h0
        (hasStrictDerivAt_sine v).hasDerivAt.differentiableAt hc (hev.mono fun u hu => ?_)
      rw [h3, wCoord_sq, ← h1, e.right_inv hu]
  · rcases he' with ⟨h3, -⟩ | ⟨h3, -⟩
    · have h0 : Complex.cos (Real.pi * e' (e.symm v)) * Real.pi ≠ 0 := by
        rw [h3]
        exact mul_ne_zero (h2 _ (e.map_target hv)) hpi
      refine differentiableAt_of_comp (ω := fun u => e' (e.symm u))
        (hasStrictDerivAt_sine (e' (e.symm v))) h0
        (hasStrictDerivAt_pow 2 v).hasDerivAt.differentiableAt hc (hev.mono fun u hu => ?_)
      rw [h3, ← wCoord_sq, ← h1, e.right_inv hu]
    · refine differentiableAt_id.congr_of_eventuallyEq (hev.mono fun u hu => ?_)
      change e' (e.symm u) = u
      rw [h3, ← h1, e.right_inv hu]

/-- **The surface is orientable and has no boundary.** -/
theorem hasHolomorphicAtlas_surface : HasHolomorphicAtlas Surface :=
  ⟨goodCharts, exists_goodChart, fun _ he _ he' _ hv =>
    (differentiableAt_goodCharts he he' hv.1 hv.2).differentiableWithinAt⟩

/-! ### Paths to a point over an integer -/

/-- The point `(k, 0)`. -/
noncomputable def intPoint (k : ℤ) : Surface := ⟨((k : ℂ), 0), by
  change (0 : ℂ) ^ 2 = Complex.sin (Real.pi * (k : ℂ))
  rw [mul_comm, Complex.sin_int_mul_pi, zero_pow two_ne_zero]⟩

/-- A point with `w = 0` is the only point over its `z`. -/
theorem eq_of_zCoord {q b : Surface} (hb : wCoord b = 0) (h : zCoord q = zCoord b) : q = b := by
  have h1 := wCoord_sq q
  rw [h, ← wCoord_sq, hb, zero_pow two_ne_zero] at h1
  exact Subtype.ext (Prod.ext h ((pow_eq_zero_iff two_ne_zero |>.1 h1).trans hb.symm))

/-- A path in the closed upper or in the closed lower half-plane, from `z` of the point `q` to `z`
of a point `b` with `w = 0`, joins `q` and `b` on the surface. The lifted path lies in `F` if all
points over the path do; over the start only `q` itself counts. -/
theorem joinedIn_of_path {F : Set Surface} {q b : Surface} {u : ℝ → ℂ} (hb : wCoord b = 0)
    (hu : Continuous u) (h0 : u 0 = zCoord q) (h1 : u 1 = zCoord b)
    (hi : (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (u t).im) ∨ ∀ t ∈ Icc (0 : ℝ) 1, (u t).im ≤ 0)
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p : Surface, zCoord p = u t → (t = 0 → p = q) → p ∈ F) :
    JoinedIn F q b := by
  obtain ⟨f, hf, hf0, hfu⟩ : ∃ f : ℝ → Surface, ContinuousOn f (Icc 0 1) ∧ f 0 = q ∧
      ∀ t, zCoord (f t) = u t := hi.elim (exists_lift_upper q hu h0) (exists_lift_lower q hu h0)
  refine JoinedIn.ofLine hf hf0 (eq_of_zCoord hb ((hfu 1).trans h1)) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hF t ht (f t) (hfu t) fun h => by rw [h, hf0]

/-! ### One end -/

/-- The part of the surface over a disc is compact. -/
theorem isCompact_disc (R : ℝ) : IsCompact {q : Surface | ‖zCoord q‖ ≤ R} := by
  have hs : Continuous fun u : ℂ => Complex.sin (Real.pi * u) :=
    Complex.continuous_sin.comp (continuous_const.mul continuous_id)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hs.continuousOn
  have hcl : IsClosed {q : ℂ × ℂ | q.2 ^ 2 = Complex.sin (Real.pi * q.1)} :=
    isClosed_eq (continuous_snd.pow 2) (hs.comp continuous_fst)
  have he : IsClosedEmbedding (Subtype.val : Surface → ℂ × ℂ) := hcl.isClosedEmbedding_subtypeVal
  have hK := he.isCompact_preimage
    ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_closedBall (0 : ℂ) (M + 1)))
  refine hK.of_isClosed_subset (isClosed_le continuous_zCoord.norm continuous_const) fun q hq => ?_
  have hz : ‖zCoord q‖ ≤ R := hq
  have h1 : ‖wCoord q‖ ^ 2 ≤ M := by
    rw [← norm_pow, wCoord_sq]
    exact hM _ (mem_closedBall_zero_iff.2 hz)
  have h2 : ‖wCoord q‖ ≤ M + 1 := by nlinarith [sq_nonneg (‖wCoord q‖ - 1 / 2)]
  exact mem_preimage.2 (mem_prod.2 ⟨mem_closedBall_zero_iff.2 hz, mem_closedBall_zero_iff.2 h2⟩)

/-- A path from `z` to `n` that turns around `0`. -/
noncomputable def spiral (z : ℂ) (n t : ℝ) : ℂ :=
  (((1 - t) * ‖z‖ + t * n : ℝ) : ℂ) * Complex.exp (((1 - t) * z.arg : ℝ) * Complex.I)

theorem continuous_spiral (z : ℂ) (n : ℝ) : Continuous (spiral z n) := by
  have h1 : Continuous fun t : ℝ => (1 - t) * ‖z‖ + t * n :=
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have h2 : Continuous fun t : ℝ => (1 - t) * z.arg :=
    (continuous_const.sub continuous_id).mul continuous_const
  exact (Complex.continuous_ofReal.comp h1).mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp h2).mul continuous_const))

theorem spiral_zero (z : ℂ) (n : ℝ) : spiral z n 0 = z := by
  rw [spiral, sub_zero, one_mul, one_mul, zero_mul, add_zero, Complex.norm_mul_exp_arg_mul_I]

theorem spiral_one (z : ℂ) (n : ℝ) : spiral z n 1 = n := by
  rw [spiral, sub_self, zero_mul, zero_mul, one_mul, zero_add, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one]

theorem norm_spiral {z : ℂ} {n t : ℝ} (h : 0 ≤ (1 - t) * ‖z‖ + t * n) :
    ‖spiral z n t‖ = (1 - t) * ‖z‖ + t * n := by
  rw [spiral, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg h]

theorem spiral_im (z : ℂ) (n t : ℝ) :
    (spiral z n t).im = ((1 - t) * ‖z‖ + t * n) * Real.sin ((1 - t) * z.arg) := by
  rw [spiral, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- **The part of the surface outside a disc is connected.** -/
theorem isConnected_exterior (R : ℝ) : IsConnected {q : Surface | R < ‖zCoord q‖} := by
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hb : intPoint n ∈ {q : Surface | R < ‖zCoord q‖} := by
    change R < ‖((n : ℤ) : ℂ)‖
    rw [Int.cast_natCast, Complex.norm_natCast]
    exact hn
  refine IsPathConnected.isConnected ⟨intPoint n, hb, ?_⟩
  intro q hq
  have hq' : R < ‖zCoord q‖ := hq
  have hnn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (1 - t) * ‖zCoord q‖ + t * n := fun t ht =>
    add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (norm_nonneg _))
      (mul_nonneg ht.1 (Nat.cast_nonneg n))
  refine JoinedIn.symm ?_
  refine joinedIn_of_path (u := spiral (zCoord q) n) rfl (continuous_spiral _ _)
    (spiral_zero _ _) ?_ ?_ fun t ht p hp _ => ?_
  · rw [spiral_one, Complex.ofReal_natCast]
    exact (Int.cast_natCast n).symm
  · rcases le_total 0 (zCoord q).arg with ha | ha
    · refine Or.inl fun t ht => ?_
      rw [spiral_im]
      refine mul_nonneg (hnn t ht) (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg (sub_nonneg.2 ht.2) ha) ?_)
      exact (mul_le_of_le_one_left ha (by linarith [ht.1])).trans (Complex.arg_le_pi _)
    · refine Or.inr fun t ht => ?_
      have ha' : 0 ≤ -(zCoord q).arg := neg_nonneg.2 ha
      have h1 : 0 ≤ Real.sin ((1 - t) * -(zCoord q).arg) := by
        refine Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (sub_nonneg.2 ht.2) ha') ?_
        refine (mul_le_of_le_one_left ha' (by linarith [ht.1])).trans ?_
        linarith [Complex.neg_pi_lt_arg (zCoord q)]
      rw [mul_neg, Real.sin_neg] at h1
      rw [spiral_im]
      exact mul_nonpos_of_nonneg_of_nonpos (hnn t ht) (neg_nonneg.1 h1)
  · change R < ‖zCoord p‖
    rw [hp, norm_spiral (hnn t ht)]
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, sub_zero, one_mul, zero_mul, add_zero]
      exact hq'
    · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hq'.le), mul_pos h (sub_pos.2 hn)]

/-- **The surface has one end.** -/
theorem oneEnd_surface : OneEnd Surface := by
  intro K hK
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuous_zCoord.continuousOn
  refine ⟨{q | ‖zCoord q‖ ≤ R}, isCompact_disc R, fun q hq => hR q hq, ?_⟩
  have h : {q : Surface | ‖zCoord q‖ ≤ R}ᶜ = {q | R < ‖zCoord q‖} := by
    ext q
    exact (not_le : ¬ ‖zCoord q‖ ≤ R ↔ R < ‖zCoord q‖)
  rw [h]
  exact isConnected_exterior R

/-- **The surface is not compact.** -/
theorem noncompactSpace_surface : NoncompactSpace Surface := oneEnd_surface.noncompactSpace

/-! ### Simple closed curves over segments -/

/-- The square root of `cos (π x / 2)`, with the sign of `y`. -/
noncomputable def cutHeight (x y : ℝ) : ℝ :=
  if 0 ≤ y then √(Real.cos (Real.pi * x / 2)) else -√(Real.cos (Real.pi * x / 2))

theorem unit_eq (y : Metric.sphere (0 : ℂ) 1) : y.1.re * y.1.re + y.1.im * y.1.im = 1 := by
  have h : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
  rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h, one_pow]

theorem cutHeight_sq {x y : ℝ} (h : x * x + y * y = 1) :
    cutHeight x y ^ 2 = Real.cos (Real.pi * x / 2) := by
  have h1 : -1 ≤ x := by nlinarith [mul_self_nonneg y]
  have h2 : x ≤ 1 := by nlinarith [mul_self_nonneg y]
  have h3 : 0 ≤ Real.cos (Real.pi * x / 2) := by
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
    · nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.2 h1)]
    · nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.2 h2)]
  unfold cutHeight
  split_ifs
  · exact Real.sq_sqrt h3
  · rw [neg_sq]
    exact Real.sq_sqrt h3

theorem sqrt_cos_eq_zero {x : ℝ} (h : x * x = 1) : √(Real.cos (Real.pi * x / 2)) = 0 := by
  rcases mul_self_eq_one_iff.1 h with h1 | h1
  · rw [h1, mul_one, Real.cos_pi_div_two, Real.sqrt_zero]
  · rw [h1, mul_neg, mul_one, neg_div, Real.cos_neg, Real.cos_pi_div_two, Real.sqrt_zero]

theorem sqrt_cos_pos {x y : ℝ} (h : x * x + y * y = 1) (hy : y ≠ 0) :
    0 < √(Real.cos (Real.pi * x / 2)) := by
  have h0 : 0 < y * y := mul_self_pos.2 hy
  have h1 : -1 < x := by nlinarith
  have h2 : x < 1 := by nlinarith
  refine Real.sqrt_pos.2 (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · nlinarith [mul_pos Real.pi_pos (sub_pos.2 h1)]
  · nlinarith [mul_pos Real.pi_pos (sub_pos.2 h2)]

theorem cutHeight_inj {x y y' : ℝ} (h : x * x + y * y = 1) (h' : x * x + y' * y' = 1)
    (e : cutHeight x y = cutHeight x y') : y = y' := by
  have h1 : (y - y') * (y + y') = 0 := by linear_combination h - h'
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact sub_eq_zero.1 h2
  by_cases hy : y = 0
  · rw [hy, zero_add] at h2
    rw [hy, h2]
  have hp := sqrt_cos_pos h hy
  unfold cutHeight at e
  rcases le_or_gt 0 y with a | a <;> rcases le_or_gt 0 y' with b | b
  · linarith
  · rw [if_pos a, if_neg (not_le.2 b)] at e
    linarith
  · rw [if_neg (not_le.2 a), if_pos b] at e
    linarith
  · linarith

/-- **A simple closed curve** over the segment `[2 j, 2 j + 1]`. -/
noncomputable def cutCircle (j : ℕ) (y : Metric.sphere (0 : ℂ) 1) : Surface :=
  ⟨(((2 * j + 1 / 2 + y.1.re / 2 : ℝ) : ℂ), ((cutHeight y.1.re y.1.im : ℝ) : ℂ)), by
    have h1 : cutHeight y.1.re y.1.im ^ 2 =
        Real.sin (Real.pi * (2 * j + 1 / 2 + y.1.re / 2)) := by
      have h2 : Real.pi * (2 * j + 1 / 2 + y.1.re / 2) =
          Real.pi * y.1.re / 2 + Real.pi / 2 + j * (2 * Real.pi) := by ring
      rw [h2, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi_div_two, cutHeight_sq (unit_eq y)]
    change ((cutHeight y.1.re y.1.im : ℝ) : ℂ) ^ 2 =
      Complex.sin (Real.pi * ((2 * j + 1 / 2 + y.1.re / 2 : ℝ) : ℂ))
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, ← Complex.ofReal_pow, h1]⟩

theorem continuous_cutCircle (j : ℕ) : Continuous (cutCircle j) := by
  have hre : Continuous fun y : Metric.sphere (0 : ℂ) 1 => y.1.re :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous fun y : Metric.sphere (0 : ℂ) 1 => y.1.im :=
    Complex.continuous_im.comp continuous_subtype_val
  have hz : Continuous fun y : Metric.sphere (0 : ℂ) 1 => 2 * (j : ℝ) + 1 / 2 + y.1.re / 2 :=
    continuous_const.add (hre.div_const 2)
  have hc : Continuous fun y : Metric.sphere (0 : ℂ) 1 => √(Real.cos (Real.pi * y.1.re / 2)) :=
    (Real.continuous_cos.comp ((continuous_const.mul hre).div_const 2)).sqrt
  have hw : Continuous fun y : Metric.sphere (0 : ℂ) 1 => cutHeight y.1.re y.1.im := by
    unfold cutHeight
    refine Continuous.if_le hc hc.neg continuous_const him fun y hy => ?_
    have h0 : 0 = y.1.im := hy
    have h1 := unit_eq y
    rw [← h0, mul_zero, add_zero] at h1
    change √(Real.cos (Real.pi * y.1.re / 2)) = -√(Real.cos (Real.pi * y.1.re / 2))
    rw [sqrt_cos_eq_zero h1, neg_zero]
  exact Continuous.subtype_mk
    ((Complex.continuous_ofReal.comp hz).prodMk (Complex.continuous_ofReal.comp hw)) _

theorem cutCircle_injective (j : ℕ) : Function.Injective (cutCircle j) := by
  intro y y' h
  have hz : 2 * (j : ℝ) + 1 / 2 + y.1.re / 2 = 2 * (j : ℝ) + 1 / 2 + y'.1.re / 2 :=
    Complex.ofReal_injective (congrArg zCoord h)
  have hw : cutHeight y.1.re y.1.im = cutHeight y'.1.re y'.1.im :=
    Complex.ofReal_injective (congrArg wCoord h)
  have hre : y.1.re = y'.1.re := by linarith
  have h1 := unit_eq y
  rw [hre] at h1 hw
  exact Subtype.ext (Complex.ext hre (cutHeight_inj h1 (unit_eq y') hw))

theorem cutCircle_mem {j : ℕ} {p : Surface} (h : p ∈ range (cutCircle j)) :
    (zCoord p).im = 0 ∧ 2 * (j : ℝ) ≤ (zCoord p).re ∧ (zCoord p).re ≤ 2 * j + 1 := by
  obtain ⟨y, rfl⟩ := h
  have h := unit_eq y
  have h1 : -1 ≤ y.1.re := by nlinarith [mul_self_nonneg y.1.im]
  have h2 : y.1.re ≤ 1 := by nlinarith [mul_self_nonneg y.1.im]
  have e : zCoord (cutCircle j y) = ((2 * j + 1 / 2 + y.1.re / 2 : ℝ) : ℂ) := rfl
  rw [e, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, by linarith, by linarith⟩

theorem disjoint_cutCircle {i j : ℕ} (h : i ≠ j) :
    Disjoint (range (cutCircle i)) (range (cutCircle j)) := by
  refine Set.disjoint_left.2 fun p hi hj => ?_
  obtain ⟨-, h1, h2⟩ := cutCircle_mem hi
  obtain ⟨-, h3, h4⟩ := cutCircle_mem hj
  rcases Nat.lt_or_gt_of_ne h with h5 | h5
  · have h6 : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h5
    linarith
  · have h6 : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h5
    linarith

/-! ### The curves together do not separate the surface -/

/-- A path from `z` to `-1` through the upper half-plane, for `σ = 1`, or the lower one, for
`σ = -1`. -/
noncomputable def detour (z : ℂ) (σ t : ℝ) : ℂ :=
  ((1 - t : ℝ) : ℂ) * z + ((-t : ℝ) : ℂ) + ((σ * (t * (1 - t)) : ℝ) : ℂ) * Complex.I

theorem continuous_detour (z : ℂ) (σ : ℝ) : Continuous (detour z σ) := by
  have h1 : Continuous fun t : ℝ => 1 - t := continuous_const.sub continuous_id
  have h2 : Continuous fun t : ℝ => -t := continuous_neg
  have h3 : Continuous fun t : ℝ => σ * (t * (1 - t)) := continuous_const.mul (continuous_id.mul h1)
  exact (((Complex.continuous_ofReal.comp h1).mul continuous_const).add
    (Complex.continuous_ofReal.comp h2)).add
      ((Complex.continuous_ofReal.comp h3).mul continuous_const)

theorem detour_zero (z : ℂ) (σ : ℝ) : detour z σ 0 = z := by
  unfold detour
  push_cast
  ring

theorem detour_one (z : ℂ) (σ : ℝ) : detour z σ 1 = zCoord (intPoint (-1)) := by
  change detour z σ 1 = ((-1 : ℤ) : ℂ)
  unfold detour
  push_cast
  ring

theorem detour_im (z : ℂ) (σ t : ℝ) :
    (detour z σ t).im = (1 - t) * z.im + σ * (t * (1 - t)) := by
  rw [detour, Complex.add_im, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im,
    Complex.im_ofReal_mul, Complex.I_im, mul_one, add_zero]

/-- **The curves together do not separate the surface**, not even all of them. -/
theorem isConnected_compl_cutCircle {ι : Type*} (f : ι → ℕ) :
    IsConnected (⋃ i, range (cutCircle (f i)))ᶜ := by
  have hF : ∀ p : Surface, (zCoord p).im ≠ 0 ∨ (zCoord p).re < 0 →
      p ∈ (⋃ i, range (cutCircle (f i)))ᶜ := by
    intro p hp h
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    obtain ⟨h1, h2, -⟩ := cutCircle_mem hi
    have h3 : (0 : ℝ) ≤ f i := Nat.cast_nonneg _
    rcases hp with hp | hp
    · exact hp h1
    · linarith
  have hb : (zCoord (intPoint (-1))).re < 0 := by
    change ((-1 : ℤ) : ℂ).re < 0
    rw [Complex.intCast_re]
    norm_num
  refine IsPathConnected.isConnected ⟨intPoint (-1), hF _ (Or.inr hb), ?_⟩
  intro q hq
  have key : ∀ σ : ℝ, (σ = 1 ∧ 0 ≤ (zCoord q).im) ∨ (σ = -1 ∧ (zCoord q).im ≤ 0) →
      JoinedIn (⋃ i, range (cutCircle (f i)))ᶜ q (intPoint (-1)) := by
    intro σ hσ
    refine joinedIn_of_path (u := detour (zCoord q) σ) rfl (continuous_detour _ _)
      (detour_zero _ _) (detour_one _ _) ?_ fun t ht p hp hp0 => ?_
    · rcases hσ with ⟨h, hz⟩ | ⟨h, hz⟩
      · refine Or.inl fun t ht => ?_
        rw [detour_im, h]
        nlinarith [mul_nonneg (sub_nonneg.2 ht.2) hz, mul_nonneg ht.1 (sub_nonneg.2 ht.2)]
      · refine Or.inr fun t ht => ?_
        rw [detour_im, h]
        nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (neg_nonneg.2 hz),
          mul_nonneg ht.1 (sub_nonneg.2 ht.2)]
    · rcases ht.1.eq_or_lt with h | h
      · rw [hp0 h.symm]
        exact hq
      rcases ht.2.eq_or_lt with h' | h'
      · refine hF p (Or.inr ?_)
        rw [hp, h', detour_one]
        exact hb
      · refine hF p (Or.inl ?_)
        rw [hp, detour_im]
        have h5 : 0 < t * (1 - t) := mul_pos h (sub_pos.2 h')
        rcases hσ with ⟨h6, hz⟩ | ⟨h6, hz⟩
        · have h7 : 0 < (1 - t) * (zCoord q).im + σ * (t * (1 - t)) := by
            rw [h6]
            nlinarith [mul_nonneg (sub_pos.2 h').le hz]
          exact h7.ne'
        · have h7 : (1 - t) * (zCoord q).im + σ * (t * (1 - t)) < 0 := by
            rw [h6]
            nlinarith [mul_nonneg (sub_pos.2 h').le (neg_nonneg.2 hz)]
          exact h7.ne
  rcases le_total 0 (zCoord q).im with h | h
  · exact (key 1 (Or.inl ⟨rfl, h⟩)).symm
  · exact (key (-1) (Or.inr ⟨rfl, h⟩)).symm

/-- **The surface has infinite genus.** -/
theorem infiniteGenus_surface : InfiniteGenus Surface := fun n =>
  ⟨fun i => cutCircle i, fun i => ⟨continuous_cutCircle i, cutCircle_injective i⟩,
    fun _ _ h => disjoint_cutCircle fun h' => h (Fin.ext h'),
    isConnected_compl_cutCircle fun i : Fin n => (i : ℕ)⟩

/-- **The surface `w ^ 2 = sin (π z)` has all properties of the Loch Ness monster surface.** -/
theorem isLochNessMonster_surface : IsLochNessMonster Surface where
  hausdorff := inferInstance
  countableBasis := inferInstance
  connected := inferInstance
  orientable := hasHolomorphicAtlas_surface
  oneEnd := oneEnd_surface
  infiniteGenus := infiniteGenus_surface

end GroupApproximation.LochNess
