import GroupApproximation.Aspherical.CliqueRetract
import GroupApproximation.Aspherical.GaugeAtlas
import GroupApproximation.Aspherical.Theta
import GroupApproximation.Aspherical.Bridge
import GroupApproximation.HopfDegreeOne.SubspaceHomology

/-!
# The infinite cyclic covering of a complex of cliques

Let `G` be a finite graph with group elements on its edges, such that the complex of cliques of `G`
is aspherical with the group `Γ`.  Let `c : Γ → ℤ` be onto, and let the kernel of `c` have no
homology in positive degrees.

* `Voltage.windMap`: a map from the complex to the circle that induces `c`.  On the star of a vertex
  `i` it is `exp (2 π ∑ v, x v * c (g i v))`; another vertex changes the sum by an integer.  That it
  induces `c` is seen in the universal covering: there the map lifts to a height (`exp_windHeight`),
  and `Γ` changes the height by `c` (`windHeight_smul`).
* `Voltage.unroll_acyclic`: **the infinite cyclic covering of the complex is path connected and has
  no homology in positive degrees.**

The proof.  The universal covering `E` of the complex is the space `GaugeAtlas.Total`.  The map to
the circle lifts to a height `E → ℝ`, by a formula, and `Γ` changes the height by `c`.  So `E` is a
covering of the infinite cyclic covering with the kernel of `c` as its group (`unr_covering`), and
the theorem on quotients of acyclic spaces applies (`Bridge.lean`).
-/

namespace GroupApproximation.Aspherical

open Set Topology CategoryTheory.Limits
open GroupApproximation.HopfDegreeOne

noncomputable section

/-! ## 1. Infinite cyclic coverings -/

section Unrolled

variable {X E C P : Type} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace P] [Group C]
  [MulAction C E] {p : E → X} {h : X → Circle} {k : E → ℝ} {χ : C →* Multiplicative ℤ}

/-- Two real numbers over the same point of the circle are equal if they are close. -/
theorem eq_of_circleExp_eq {s t : ℝ} (h1 : Circle.exp s = Circle.exp t) (h2 : |s - t| < 2) :
    s = t := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  have h3 := Real.pi_gt_three
  have h4 : m = 0 := by
    by_contra h5
    have h6 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs h5
    have h7 : s - t = m * (2 * Real.pi) := by linarith
    have h8 : (0 : ℝ) < 2 * Real.pi := by linarith
    rw [h7, abs_mul, abs_of_pos h8] at h2
    have h9 := mul_le_mul_of_nonneg_right h6 h8.le
    linarith
  rw [hm, h4, Int.cast_zero, zero_mul, add_zero]

/-- The infinite cyclic covering of `X` that belongs to the map `h` to the circle. -/
abbrev Unr (h : X → Circle) : Type := {z : ℝ × X // Circle.exp z.1 = h z.2}

/-- A covering with a height maps to the infinite cyclic covering. -/
def unrMap (hkh : ∀ e, Circle.exp (k e) = h (p e)) (e : E) : Unr h := ⟨(k e, p e), hkh e⟩

/-- **A covering of the infinite cyclic covering.**  Let `p : E → X` be a covering with the group `C`,
and let `k` be a height on `E` over `h`, which `C` changes by the homomorphism `χ` onto `ℤ`.  Then `E`
is a covering of the infinite cyclic covering of `X`, with the group `χ.ker`. -/
theorem unr_covering (hp : IsQuotientCoveringMap p C) (hk : Continuous k)
    (hkh : ∀ e, Circle.exp (k e) = h (p e))
    (hχ : ∀ c e, k (c • e) = k e + (Multiplicative.toAdd (χ c) : ℤ) * (2 * Real.pi))
    (h1 : ∃ t, χ t = Multiplicative.ofAdd 1) : IsQuotientCoveringMap (unrMap hkh) χ.ker := by
  haveI := hp.toContinuousConstSMul
  have hker : ∀ (n : χ.ker) e, k ((n : C) • e) = k e := fun n e ↦ by
    rw [hχ, MonoidHom.mem_ker.1 n.2, toAdd_one, Int.cast_zero, zero_mul, add_zero]
  have hcont : Continuous (unrMap hkh) := (hk.prodMk hp.continuous).subtype_mk _
  have hopen : IsOpenMap (unrMap hkh) := by
    intro U hU
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨e, he, rfl⟩
    have h2 : IsOpen (p '' (U ∩ {e' | |k e' - k e| < 1})) :=
      hp.isCoveringMap.isOpenMap _
        (hU.inter (isOpen_lt (hk.sub continuous_const).abs continuous_const))
    have h3 : IsOpen {z : Unr h | |z.1.1 - k e| < 1 ∧ z.1.2 ∈ p '' (U ∩ {e' | |k e' - k e| < 1})} :=
      (isOpen_lt ((continuous_fst.comp continuous_subtype_val).sub continuous_const).abs
        continuous_const).inter (h2.preimage (continuous_snd.comp continuous_subtype_val))
    have h4 : |k e - k e| < 1 := by
      rw [sub_self, abs_zero]
      exact one_pos
    refine Filter.mem_of_superset (h3.mem_nhds ⟨h4, e, ⟨he, h4⟩, rfl⟩) ?_
    rintro ⟨⟨t, x⟩, hz⟩ ⟨h5, e', ⟨he', h6⟩, h7⟩
    have h5' : |t - k e| < 1 := h5
    have h6' : |k e' - k e| < 1 := h6
    have h7' : p e' = x := h7
    have hz' : Circle.exp t = h x := hz
    have h8 : |t - k e'| < 2 := by
      rw [abs_lt] at h5' h6' ⊢
      constructor <;> linarith [h5'.1, h5'.2, h6'.1, h6'.2]
    have h9 : t = k e' := eq_of_circleExp_eq (by rw [hz', hkh, h7']) h8
    exact ⟨e', he', Subtype.ext (Prod.ext h9.symm h7')⟩
  have hsurj : Function.Surjective (unrMap hkh) := by
    rintro ⟨⟨t, x⟩, hz⟩
    have hz' : Circle.exp t = h x := hz
    obtain ⟨e, he⟩ := hp.surjective x
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (show Circle.exp t = Circle.exp (k e) by rw [hz', hkh, he])
    obtain ⟨s, hs⟩ := h1
    refine ⟨s ^ m • e, Subtype.ext (Prod.ext ?_ ((hp.map_smul _).trans he))⟩
    change k (s ^ m • e) = t
    rw [hχ, map_zpow, hs, ← ofAdd_zsmul, toAdd_ofAdd, smul_eq_mul, mul_one, hm]
  refine { hopen.isQuotientMap hcont hsurj with
    continuous_const_smul := fun n ↦ continuous_const_smul (n : C)
    apply_eq_iff_mem_orbit := fun {e₁ e₂} ↦ ⟨fun he ↦ ?_, ?_⟩
    disjoint := fun e ↦ ?_ }
  · have h2 : k e₁ = k e₂ := congrArg (fun z : Unr h ↦ z.1.1) he
    have h3 : p e₁ = p e₂ := congrArg (fun z : Unr h ↦ z.1.2) he
    obtain ⟨c, hc⟩ := hp.apply_eq_iff_mem_orbit.1 h3
    have hc' : c • e₂ = e₁ := hc
    have h4 := hχ c e₂
    rw [hc', h2] at h4
    have h5 : ((Multiplicative.toAdd (χ c) : ℤ) : ℝ) * (2 * Real.pi) = 0 := by linarith
    have h6 : ((Multiplicative.toAdd (χ c) : ℤ) : ℝ) = 0 :=
      (mul_eq_zero.1 h5).resolve_right (mul_pos two_pos Real.pi_pos).ne'
    have h7 : Multiplicative.toAdd (χ c) = 0 := by exact_mod_cast h6
    exact ⟨⟨c, MonoidHom.mem_ker.2 (toAdd_eq_zero.1 h7)⟩, hc⟩
  · rintro ⟨n, rfl⟩
    exact Subtype.ext (Prod.ext (hker n e₂) (hp.map_smul (n : C)))
  · obtain ⟨U, hU, hd⟩ := hp.disjoint e
    exact ⟨U, hU, fun g hg ↦ Subtype.ext (hd (g : C) hg)⟩

/-- **The infinite cyclic covering is acyclic**, if the universal covering of `X` is acyclic and the
kernel of `χ` is an acyclic group. -/
theorem unr_acyclic (hp : IsQuotientCoveringMap p C) (hk : Continuous k)
    (hkh : ∀ e, Circle.exp (k e) = h (p e))
    (hχ : ∀ c e, k (c • e) = k e + (Multiplicative.toAdd (χ c) : ℤ) * (2 * Real.pi))
    (h1 : ∃ t, χ t = Multiplicative.ofAdd 1) (hE : IsWeakPoint E)
    (hker : IsAcyclicRep (Rep.trivial ℤ χ.ker ℤ)) :
    PathConnectedSpace (Unr h) ∧ ∀ i : ℕ, 0 < i → IsZero (Homology i (Unr h)) := by
  haveI := hE.simplyConnected
  have hc := unr_covering hp hk hkh hχ h1
  exact ⟨hc.surjective.pathConnectedSpace hc.continuous,
    isZero_homology_quotient hc inferInstance hE.acyclic hker⟩

theorem isEmbedding_unr (h : X → Circle) {j : X → P} (hj : IsEmbedding j) :
    IsEmbedding fun z : Unr h ↦ (z.1.1, j z.1.2) :=
  (IsEmbedding.id.prodMap hj).comp
    (IsEmbedding.subtypeVal (p := fun z : ℝ × X ↦ Circle.exp z.1 = h z.2))

omit [TopologicalSpace X] [TopologicalSpace P] in
theorem range_unr (h : X → Circle) (j : X → P) :
    range (fun z : Unr h ↦ (z.1.1, j z.1.2)) =
      {z : ℝ × P | (Circle.exp z.1, z.2) ∈ range fun x ↦ (h x, j x)} := by
  ext z
  constructor
  · rintro ⟨⟨⟨t, x⟩, hx⟩, rfl⟩
    exact ⟨x, Prod.ext (Eq.symm hx) rfl⟩
  · rintro ⟨x, hx⟩
    have h1 : h x = Circle.exp z.1 := congrArg Prod.fst hx
    have h2 : j x = z.2 := congrArg Prod.snd hx
    exact ⟨⟨(z.1, x), h1.symm⟩, Prod.ext rfl h2⟩

/-- The infinite cyclic covering, as a subset of `ℝ × P`, if `X` is embedded in `P`. -/
def unrHomeo (h : X → Circle) {j : X → P} (hj : IsEmbedding j) :
    Unr h ≃ₜ {z : ℝ × P | (Circle.exp z.1, z.2) ∈ range fun x ↦ (h x, j x)} :=
  (isEmbedding_unr h hj).toHomeomorph.trans (Homeomorph.setCongr (range_unr h j))

theorem isZero_homology_along {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) {i : ℕ} (hY : IsZero (Homology i Y)) : IsZero (Homology i Z) :=
  haveI := isIso_homologyMap_of_homeomorph i e
  hY.of_iso (CategoryTheory.asIso (homologyMap i (⟨e, e.continuous⟩ : C(Y, Z)))).symm

end Unrolled

/-! ## 2. The covering of the complex of cliques -/

namespace Voltage

variable {V : Type} {G : SimpleGraph V} {Γ : Type} [Group Γ] (γ : Voltage G Γ)

/-- The covering of the complex, by functions on the stars of the vertices. -/
def cliqueAtlas : GaugeAtlas (Realization G) Γ V where
  U := openStar G
  k i x := γ.g i (base x)
  isOpen := isOpen_star
  covers := exists_mem_star
  compat i j x hi hj := by
    have key : ∀ z : Realization G, z ∈ openStar G i → z ∈ openStar G j →
        γ.g i (base z) * (γ.g j (base z))⁻¹ = γ.g i j := fun z h1 h2 ↦ by
      rw [← γ.g_symm (close_base h2).symm]
      exact γ.g_tri (close_base h1).symm (close_base h2)
        (close_of_ne_zero z.2.1 (ne_of_gt h1) (ne_of_gt h2))
    filter_upwards [(isOpen_star i).mem_nhds hi, (isOpen_star j).mem_nhds hj] with y h1 h2
    exact (key y h1 h2).trans (key x hi hj).symm

theorem transport_cliqueAtlas : γ.transport = γ.cliqueAtlas.transport :=
  γ.cliqueAtlas.eq_transport fun i c hc ↦ by
    have h0 : c 0 ∈ openStar G i := hc 0
    rw [γ.ev_star c hc]
    change γ.g (base (c 0)) i * γ.g i (base (c 1)) =
      (γ.g i (base (c 0)))⁻¹ * γ.g i (base (c 1))
    rw [γ.g_symm (close_base h0).symm]

/-- The universal covering of an aspherical complex. -/
theorem isWeakPoint_total [Fintype V] [Nonempty V] (h₁ : γ.transport.Full)
    (h₂ : γ.transport.Faithful) (h₃ : IsAsph (Realization G)) :
    IsWeakPoint γ.cliqueAtlas.Total := by
  rw [γ.transport_cliqueAtlas] at h₁ h₂
  haveI := nonempty_realization G
  exact
    { simplyConnected := γ.cliqueAtlas.simplyConnectedSpace h₁ h₂
      acyclic := fun i hi ↦ by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
        exact γ.cliqueAtlas.isZero_homology_total h₃ h₂ j }

/-! ## 3. The map to the circle -/

variable (c : Γ →* Multiplicative ℤ)

/-- The value of `c` on an edge. -/
def num (v w : V) : ℤ := Multiplicative.toAdd (c (γ.g v w))

theorem num_tri {x y z : V} (h₁ : Close G x y) (h₂ : Close G y z) (h₃ : Close G x z) :
    γ.num c x y + γ.num c y z = γ.num c x z := by
  unfold num
  rw [← γ.g_tri h₁ h₂ h₃, map_mul, toAdd_mul]

theorem num_symm {v w : V} (h : Close G v w) : γ.num c w v = -γ.num c v w := by
  unfold num
  rw [γ.g_symm h, map_inv, toAdd_inv]

variable [Fintype V]

/-- The sum of the values of `c` on the edges from `i`, with the coordinates as weights. -/
def windSum (i : V) (x : V → ℝ) : ℝ := ∑ v, x v * (γ.num c i v : ℝ)

theorem continuous_windSum (i : V) : Continuous (γ.windSum c i) :=
  continuous_finsetSum _ fun v _ ↦ (continuous_apply v).mul continuous_const

theorem windSum_change (x : Realization G) {i j : V} (hi : x ∈ openStar G i)
    (hj : x ∈ openStar G j) : γ.windSum c i x.1 = γ.num c i j + γ.windSum c j x.1 := by
  have h1 : ∑ v, x.1 v = 1 := (finsum_eq_sum_of_fintype _).symm.trans x.2.2.2
  have h2 : ∀ v, x.1 v * (γ.num c i v : ℝ) =
      x.1 v * (γ.num c i j : ℝ) + x.1 v * (γ.num c j v : ℝ) := by
    intro v
    by_cases hv : x.1 v = 0
    · rw [hv, zero_mul, zero_mul, zero_mul, add_zero]
    · rw [← γ.num_tri c (close_of_ne_zero x.2.1 (ne_of_gt hi) (ne_of_gt hj))
        (close_of_ne_zero x.2.1 (ne_of_gt hj) hv) (close_of_ne_zero x.2.1 (ne_of_gt hi) hv),
        Int.cast_add, mul_add]
  unfold windSum
  rw [Finset.sum_congr rfl fun v _ ↦ h2 v, Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul]

/-- **The map to the circle** that belongs to `c`. -/
def windMap (x : Realization G) : Circle :=
  Circle.exp (γ.windSum c (base x) x.1 * (2 * Real.pi))

theorem windMap_eq (x : Realization G) {i : V} (hi : x ∈ openStar G i) :
    γ.windMap c x = Circle.exp (γ.windSum c i x.1 * (2 * Real.pi)) := by
  unfold windMap
  rw [γ.windSum_change c x (mem_star (base_spec x)) hi, add_mul, Circle.exp_add,
    Circle.exp_int_mul_two_pi, one_mul]

theorem continuous_windMap : Continuous (γ.windMap c) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  obtain ⟨i, hi⟩ := exists_mem_star x
  have h1 : Continuous fun y : Realization G ↦ Circle.exp (γ.windSum c i y.1 * (2 * Real.pi)) :=
    Circle.exp.continuous.comp
      (((γ.continuous_windSum c i).comp continuous_subtype_val).mul continuous_const)
  exact h1.continuousAt.congr (Filter.eventually_of_mem ((isOpen_star i).mem_nhds hi)
    fun y hy ↦ (γ.windMap_eq c y hy).symm)

/-- The height on the universal covering. -/
def windHeight (e : γ.cliqueAtlas.Total) : ℝ :=
  γ.windSum c (base e.pt) e.pt.1 * (2 * Real.pi) +
    ((-Multiplicative.toAdd (c e.val) : ℤ) : ℝ) * (2 * Real.pi)

theorem exp_windHeight (e : γ.cliqueAtlas.Total) :
    Circle.exp (γ.windHeight c e) = γ.windMap c (γ.cliqueAtlas.proj e) := by
  unfold windHeight
  rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  rfl

theorem windHeight_smul (a : Γ) (e : γ.cliqueAtlas.Total) :
    γ.windHeight c (a • e) =
      γ.windHeight c e + (Multiplicative.toAdd (c a) : ℤ) * (2 * Real.pi) := by
  have h : Multiplicative.toAdd (c (e.val * a⁻¹)) =
      Multiplicative.toAdd (c e.val) - Multiplicative.toAdd (c a) := by
    rw [map_mul, map_inv, toAdd_mul, toAdd_inv, sub_eq_add_neg]
  change γ.windSum c (base e.pt) e.pt.1 * (2 * Real.pi) +
    ((-Multiplicative.toAdd (c (e.val * a⁻¹)) : ℤ) : ℝ) * (2 * Real.pi) = _
  unfold windHeight
  rw [h]
  push_cast
  ring

theorem continuous_windHeight : Continuous (γ.windHeight c) := by
  refine continuous_iff_continuousAt.2 fun e ↦ ?_
  obtain ⟨i, hi⟩ := exists_mem_star e.pt
  obtain ⟨s, hs⟩ : ∃ s, γ.g i (base e.pt) * e.val = s := ⟨_, rfl⟩
  have h1 : Continuous fun e' : γ.cliqueAtlas.Total ↦
      (γ.windSum c i e'.pt.1 + ((-Multiplicative.toAdd (c s) : ℤ) : ℝ)) * (2 * Real.pi) :=
    (((γ.continuous_windSum c i).comp (continuous_subtype_val.comp
      γ.cliqueAtlas.continuous_proj)).add continuous_const).mul continuous_const
  refine h1.continuousAt.congr
    (Filter.eventually_of_mem ((γ.cliqueAtlas.isOpen_sheet i s).mem_nhds ⟨hi, hs⟩) ?_)
  rintro e' ⟨h2, h3⟩
  have h2' : e'.pt ∈ openStar G i := h2
  have h3' : γ.g i (base e'.pt) * e'.val = s := h3
  have h4 := γ.windSum_change c e'.pt (mem_star (base_spec e'.pt)) h2'
  have h5 : γ.num c i (base e'.pt) + Multiplicative.toAdd (c e'.val) =
      Multiplicative.toAdd (c s) := by
    rw [← h3', map_mul, toAdd_mul]
    rfl
  have h6 : γ.num c (base e'.pt) i = -γ.num c i (base e'.pt) :=
    γ.num_symm c (close_base h2').symm
  change (γ.windSum c i e'.pt.1 + ((-Multiplicative.toAdd (c s) : ℤ) : ℝ)) * (2 * Real.pi) =
    γ.windHeight c e'
  unfold windHeight
  rw [h4, h6, ← h5]
  push_cast
  ring

/-! ## 4. The theorem -/

variable {P : Type} [TopologicalSpace P] {j : Realization G → P}

/-- The complex over the circle: the graph of the map to the circle. -/
def overCircle (j : Realization G → P) : Set (Circle × P) := range fun x ↦ (γ.windMap c x, j x)

theorem isEmbedding_overCircle (hj : IsEmbedding j) :
    IsEmbedding fun x ↦ (γ.windMap c x, j x) :=
  IsEmbedding.of_comp ((γ.continuous_windMap c).prodMk hj.continuous) continuous_snd hj

theorem isCompact_overCircle (hj : IsEmbedding j) : IsCompact (γ.overCircle c j) :=
  haveI := isCompact_iff_compactSpace.1 (isCompact_realization G)
  isCompact_range (γ.isEmbedding_overCircle c hj).continuous

/-- The complex over the circle is a neighbourhood retract. -/
theorem isEuclideanRetract_overCircle [Nonempty V] (hj : IsEmbedding j) :
    IsEuclideanRetract (γ.overCircle c j) :=
  (isEuclideanRetract_realization G).of_homeomorph (γ.isEmbedding_overCircle c hj).toHomeomorph

/-- **The infinite cyclic covering of the complex** is path connected and has no homology in positive
degrees, if the complex is aspherical with the group `Γ` and the kernel of `c` is acyclic. -/
theorem unroll_acyclic [Nonempty V] (h₁ : γ.transport.Full) (h₂ : γ.transport.Faithful)
    (h₃ : IsAsph (Realization G)) (hc : Function.Surjective c)
    (hker : IsAcyclicRep (Rep.trivial ℤ c.ker ℤ)) (hj : IsEmbedding j) :
    IsPathConnected {z : ℝ × P | (Circle.exp z.1, z.2) ∈ γ.overCircle c j} ∧
      ∀ i : ℕ, 0 < i →
        IsZero (Homology i {z : ℝ × P | (Circle.exp z.1, z.2) ∈ γ.overCircle c j}) := by
  obtain ⟨h4, h5⟩ := unr_acyclic γ.cliqueAtlas.isQuotientCoveringMap (γ.continuous_windHeight c)
    (γ.exp_windHeight c) (γ.windHeight_smul c) (hc _) (γ.isWeakPoint_total h₁ h₂ h₃) hker
  let e := unrHomeo (γ.windMap c) hj
  exact ⟨isPathConnected_iff_pathConnectedSpace.2 (e.surjective.pathConnectedSpace e.continuous),
    fun i hi ↦ isZero_homology_along e (h5 i hi)⟩

end Voltage

end

end GroupApproximation.Aspherical
