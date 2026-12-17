import GroupApproximation.Aspherical.FanCone

/-!
# The conical neighbourhood is an open piece of a sphere, and its core is a complex

Let `S` be a complete fan with a pair of rays for every vertex of the graph `G`, `V₁` a set of
vertices, and `φ` a linear function with opposite values on the two rays of each pair in `V₁`.

* `Sphere.isOpenEmbedding_toSphere`: the radial projection maps the conical space `S.CoreNbhd V₁ φ`
  homeomorphically to an open subset of the unit sphere in the kernel of `φ`.
* `Sphere.isEmbedding_coreMap`, `Sphere.range_coreMap`: the core of this conical space is the complex
  of cliques of the graph on `V₁`.
* `Sphere.coreProj_coreMap`: the conical space retracts to its core.
-/

namespace GroupApproximation.Aspherical

open Set Topology
open scoped NNReal

noncomputable section

/-- The unit sphere in the kernel of a linear function. -/
abbrev KernelSphere {I : Type} [Fintype I] (φ : (I → ℝ) →ₗ[ℝ] ℝ) : Set (I → ℝ) :=
  {z | ‖z‖ = 1 ∧ φ z = 0}

namespace Sphere

variable {V I : Type} {G : SimpleGraph V} (S : Sphere G I) (V₁ : Set V)

/-! ## 1. The coordinates of a point of the space of the fan -/

/-- The fan, as a homeomorphism. -/
def fanHomeo : CliqueCone S.H ≃ₜ (I → ℝ) :=
  IsHomeomorph.homeomorph (fun x : CliqueCone S.H ↦ S.toFan x.1) S.fan

/-- The coordinates of a point with respect to the rays. -/
def coords (z : I → ℝ) : S.U → ℝ := (S.fanHomeo.symm z).1

theorem coords_mem (z : I → ℝ) : S.coords z ∈ CliqueCone S.H := (S.fanHomeo.symm z).2

theorem toFan_coords (z : I → ℝ) : S.toFan (S.coords z) = z := S.fanHomeo.apply_symm_apply z

theorem coords_toFan {x : S.U → ℝ} (hx : x ∈ CliqueCone S.H) : S.coords (S.toFan x) = x :=
  congrArg Subtype.val (S.fanHomeo.symm_apply_apply ⟨x, hx⟩)

theorem continuous_coords : Continuous S.coords :=
  continuous_subtype_val.comp S.fanHomeo.symm.continuous

theorem fan_smul (t : ℝ) (x : S.U → ℝ) : S.toFan (t • x) = t • S.toFan x := by
  unfold toFan
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ mul_smul _ _ _

theorem cone_smul_mem {x : S.U → ℝ} (hx : x ∈ CliqueCone S.H) {t : ℝ} (ht : 0 ≤ t) :
    t • x ∈ CliqueCone S.H := by
  have h1 : ∀ v, x v = 0 → (t • x) v = 0 := fun v h ↦ by rw [Pi.smul_apply, h, smul_zero]
  exact ⟨fun v ↦ mul_nonneg ht (hx.1 v), fun v w hne hadj ↦ (hx.2 v w hne hadj).imp (h1 v) (h1 w)⟩

theorem coords_smul {t : ℝ} (ht : 0 ≤ t) (z : I → ℝ) : S.coords (t • z) = t • S.coords z := by
  have h := S.coords_toFan (S.cone_smul_mem (S.coords_mem z) ht)
  rwa [S.fan_smul, S.toFan_coords] at h

theorem sum_corePart_smul {t : ℝ} (ht : 0 ≤ t) (x : S.U → ℝ) :
    ∑ u, S.corePart V₁ (t • x) u = t * ∑ u, S.corePart V₁ x u := by
  have h1 : ∀ u, S.corePart V₁ (t • x) u = t * S.corePart V₁ x u := fun u ↦ by
    rw [S.corePart_smul V₁ ht, Pi.smul_apply, smul_eq_mul]
  exact (Finset.sum_congr rfl fun u _ ↦ h1 u).trans (Finset.mul_sum _ _ _).symm

/-- The part of a point of the space of the fan in the core, measured by the sum of coordinates. -/
def coreSum (z : I → ℝ) : ℝ := ∑ u, S.corePart V₁ (S.coords z) u

theorem continuous_coreSum : Continuous (S.coreSum V₁) :=
  continuous_finsetSum _ fun u _ ↦
    (continuous_apply u).comp ((S.continuous_corePart V₁).comp S.continuous_coords)

theorem coreSum_smul {t : ℝ} (ht : 0 ≤ t) (z : I → ℝ) :
    S.coreSum V₁ (t • z) = t * S.coreSum V₁ z := by
  unfold coreSum
  rw [S.coords_smul ht, S.sum_corePart_smul V₁ ht]

/-! ## 2. The radial projection -/

variable (φ : (I → ℝ) →ₗ[ℝ] ℝ)

theorem coreSum_toFan (x : S.CoreNbhd V₁ φ) : S.coreSum V₁ (S.toFan x.1) = 1 := by
  unfold coreSum
  rw [S.coords_toFan x.2.1]
  exact x.2.2.2.2

theorem toFan_ne_zero (x : S.CoreNbhd V₁ φ) : S.toFan x.1 ≠ 0 := by
  intro h
  have h1 := S.coreSum_toFan V₁ φ x
  have h2 := S.coreSum_smul V₁ (le_refl (0 : ℝ)) (0 : I → ℝ)
  rw [zero_mul, smul_zero] at h2
  rw [h, h2] at h1
  exact zero_ne_one h1

variable [Fintype I]

theorem norm_toFan_ne_zero (x : S.CoreNbhd V₁ φ) : ‖S.toFan x.1‖ ≠ 0 :=
  norm_ne_zero_iff.2 (S.toFan_ne_zero V₁ φ x)

theorem toSphere_mem (x : S.CoreNbhd V₁ φ) :
    ‖‖S.toFan x.1‖⁻¹ • S.toFan x.1‖ = 1 ∧ φ (‖S.toFan x.1‖⁻¹ • S.toFan x.1) = 0 := by
  constructor
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (S.norm_toFan_ne_zero V₁ φ x)]
  · rw [map_smul, x.2.2.1, smul_zero]

/-- The radial projection of the conical space to the sphere. -/
def toSphere (x : S.CoreNbhd V₁ φ) : KernelSphere φ :=
  ⟨‖S.toFan x.1‖⁻¹ • S.toFan x.1, S.toSphere_mem V₁ φ x⟩

theorem coreSum_toSphere (x : S.CoreNbhd V₁ φ) :
    S.coreSum V₁ (‖S.toFan x.1‖⁻¹ • S.toFan x.1) = ‖S.toFan x.1‖⁻¹ := by
  rw [S.coreSum_smul V₁ (inv_nonneg.2 (norm_nonneg _)), S.coreSum_toFan V₁ φ x, mul_one]

variable {V₁ φ} [Fintype V]

theorem ofSphere_mem (hφ : ∀ y ∈ V₁, φ (S.w (S.ι (y, true))) + φ (S.w (S.ι (y, false))) = 0)
    (z : {z : KernelSphere φ // 0 < S.coreSum V₁ z.1}) :
    (S.coreSum V₁ z.1.1)⁻¹ • S.coords z.1.1 ∈ CliqueCone S.H ∧
      φ (S.toFan ((S.coreSum V₁ z.1.1)⁻¹ • S.coords z.1.1)) = 0 ∧
        φ (S.toFan (S.corePart V₁ ((S.coreSum V₁ z.1.1)⁻¹ • S.coords z.1.1))) = 0 ∧
          ∑ u, S.corePart V₁ ((S.coreSum V₁ z.1.1)⁻¹ • S.coords z.1.1) u = 1 := by
  have h1 : 0 ≤ (S.coreSum V₁ z.1.1)⁻¹ := inv_nonneg.2 z.2.le
  have h2 : φ z.1.1 = 0 := z.1.2.2
  refine ⟨S.cone_smul_mem (S.coords_mem _) h1, ?_, S.apply_toFan_corePart hφ _, ?_⟩
  · rw [S.fan_smul, S.toFan_coords, map_smul, h2, smul_zero]
  · rw [S.sum_corePart_smul V₁ h1]
    exact inv_mul_cancel₀ z.2.ne'

/-- **The conical space is the part of the sphere where the core part is not zero.** -/
def chartHomeo (hφ : ∀ y ∈ V₁, φ (S.w (S.ι (y, true))) + φ (S.w (S.ι (y, false))) = 0) :
    S.CoreNbhd V₁ φ ≃ₜ {z : KernelSphere φ // 0 < S.coreSum V₁ z.1} where
  toFun x := ⟨S.toSphere V₁ φ x, by
    change 0 < S.coreSum V₁ (‖S.toFan x.1‖⁻¹ • S.toFan x.1)
    rw [S.coreSum_toSphere V₁ φ x]
    exact inv_pos.2 (norm_pos_iff.2 (S.toFan_ne_zero V₁ φ x))⟩
  invFun z := ⟨(S.coreSum V₁ z.1.1)⁻¹ • S.coords z.1.1, S.ofSphere_mem hφ z⟩
  left_inv x := Subtype.ext (by
    change (S.coreSum V₁ (‖S.toFan x.1‖⁻¹ • S.toFan x.1))⁻¹ •
      S.coords (‖S.toFan x.1‖⁻¹ • S.toFan x.1) = x.1
    rw [S.coreSum_toSphere V₁ φ x, S.coords_smul (inv_nonneg.2 (norm_nonneg _)),
      S.coords_toFan x.2.1, smul_smul, inv_inv, mul_inv_cancel₀ (S.norm_toFan_ne_zero V₁ φ x),
      one_smul])
  right_inv z := Subtype.ext (Subtype.ext (by
    have h1 : S.toFan ((S.coreSum V₁ z.1.1)⁻¹ • S.coords z.1.1) =
        (S.coreSum V₁ z.1.1)⁻¹ • z.1.1 := by
      rw [S.fan_smul, S.toFan_coords]
    have h2 : ‖z.1.1‖ = 1 := z.1.2.1
    change ‖S.toFan ((S.coreSum V₁ z.1.1)⁻¹ • S.coords z.1.1)‖⁻¹ •
      S.toFan ((S.coreSum V₁ z.1.1)⁻¹ • S.coords z.1.1) = z.1.1
    rw [h1, norm_smul, h2, mul_one, norm_inv, Real.norm_of_nonneg z.2.le, inv_inv, smul_smul,
      mul_inv_cancel₀ z.2.ne', one_smul]))
  continuous_toFun := by
    have h1 : Continuous fun x : S.CoreNbhd V₁ φ ↦ S.toFan x.1 :=
      S.continuous_fan.comp continuous_subtype_val
    exact Continuous.subtype_mk
      (Continuous.subtype_mk ((h1.norm.inv₀ (S.norm_toFan_ne_zero V₁ φ)).smul h1) _) _
  continuous_invFun := by
    have h1 : Continuous fun z : {z : KernelSphere φ // 0 < S.coreSum V₁ z.1} ↦ z.1.1 :=
      continuous_subtype_val.comp continuous_subtype_val
    exact Continuous.subtype_mk ((((S.continuous_coreSum V₁).comp h1).inv₀ fun z ↦ z.2.ne').smul
      (S.continuous_coords.comp h1)) _

omit [Fintype V] in
theorem isOpen_coreSum_pos : IsOpen {z : KernelSphere φ | 0 < S.coreSum V₁ z.1} :=
  isOpen_lt continuous_const ((S.continuous_coreSum V₁).comp continuous_subtype_val)

/-- **The conical space is an open subset of the sphere.** -/
theorem isOpenEmbedding_toSphere
    (hφ : ∀ y ∈ V₁, φ (S.w (S.ι (y, true))) + φ (S.w (S.ι (y, false))) = 0) :
    IsOpenEmbedding (S.toSphere V₁ φ) :=
  (S.isOpen_coreSum_pos (V₁ := V₁) (φ := φ)).isOpenEmbedding_subtypeVal.comp
    (S.chartHomeo hφ).isOpenEmbedding

/-! ## 3. The core -/

omit [Fintype I]

variable (V₁)

open scoped Classical in
/-- A function on `V₁`, half of it on each ray of the pairs. -/
def doubled (ξ : V₁ → ℝ) : S.U → ℝ :=
  Function.extend S.ι (fun e ↦ if h : e.1 ∈ V₁ then ξ ⟨e.1, h⟩ / 2 else 0) 0

omit [Fintype V] in
theorem doubled_in (ξ : V₁ → ℝ) {y : V} (hy : y ∈ V₁) (b : Bool) :
    S.doubled V₁ ξ (S.ι (y, b)) = ξ ⟨y, hy⟩ / 2 :=
  (S.ι.injective.extend_apply _ _ (y, b)).trans (dif_pos hy)

omit [Fintype V] in
/-- A ray belongs to a pair in `V₁`, or all functions of the core are zero there. -/
theorem core_cases (u : S.U) : (∃ y ∈ V₁, ∃ b, S.ι (y, b) = u) ∨
    (∀ x, S.corePart V₁ x u = 0) ∧ ∀ ξ, S.doubled V₁ ξ u = 0 := by
  by_cases h : ∃ e, S.ι e = u
  · obtain ⟨⟨y, b⟩, rfl⟩ := h
    by_cases hy : y ∈ V₁
    · exact Or.inl ⟨y, hy, b, rfl⟩
    · exact Or.inr ⟨fun x ↦ S.corePart_out x hy b, fun ξ ↦
        (S.ι.injective.extend_apply _ _ (y, b)).trans (dif_neg hy)⟩
  · exact Or.inr ⟨fun x ↦ S.corePart_else V₁ x fun e he ↦ h ⟨e, he⟩, fun ξ ↦
      Function.extend_apply' _ _ _ h⟩

omit [Fintype V] in
theorem pairMin_doubled (ξ : V₁ → ℝ) {y : V} (hy : y ∈ V₁) :
    S.pairMin (S.doubled V₁ ξ) y = ξ ⟨y, hy⟩ / 2 := by
  unfold pairMin
  rw [S.doubled_in V₁ ξ hy, S.doubled_in V₁ ξ hy, min_self]

omit [Fintype V] in
theorem corePart_doubled (ξ : V₁ → ℝ) : S.corePart V₁ (S.doubled V₁ ξ) = S.doubled V₁ ξ := by
  funext u
  rcases S.core_cases V₁ u with ⟨y, hy, b, rfl⟩ | ⟨h1, h2⟩
  · rw [S.corePart_in _ hy, S.pairMin_doubled V₁ ξ hy, S.doubled_in V₁ ξ hy]
  · rw [h1, h2]

omit [Fintype V] in
theorem doubled_mem {ξ : V₁ → ℝ} (hξ : ξ ∈ CliqueCone (G.induce V₁)) :
    S.doubled V₁ ξ ∈ CliqueCone S.H := by
  refine ⟨fun u ↦ ?_, fun u u' hne hadj ↦ ?_⟩
  · rcases S.core_cases V₁ u with ⟨y, hy, b, rfl⟩ | ⟨-, h⟩
    · rw [S.doubled_in V₁ ξ hy]
      exact div_nonneg (hξ.1 _) zero_le_two
    · exact (h ξ).ge
  · rcases S.core_cases V₁ u with ⟨y, hy, b, rfl⟩ | ⟨-, h⟩
    · rcases S.core_cases V₁ u' with ⟨y', hy', b', rfl⟩ | ⟨-, h⟩
      · have h1 : ((y, b) : V × Bool) ≠ (y', b') := fun h ↦ hne (congrArg S.ι h)
        have h2 : (⟨y, hy⟩ : V₁) ≠ ⟨y', hy'⟩ := fun h ↦
          hadj ((S.full _ _).2 ⟨h1, Or.inl (congrArg Subtype.val h)⟩)
        have h3 : ¬ (G.induce V₁).Adj ⟨y, hy⟩ ⟨y', hy'⟩ := fun h ↦
          hadj ((S.full _ _).2 ⟨h1, Or.inr h⟩)
        exact (hξ.2 _ _ h2 h3).imp (fun h ↦ by rw [S.doubled_in V₁ ξ hy, h, zero_div])
          fun h ↦ by rw [S.doubled_in V₁ ξ hy', h, zero_div]
      · exact Or.inr (h ξ)
    · exact Or.inl (h ξ)

theorem sum_corePart (x : S.U → ℝ) :
    ∑ u, S.corePart V₁ x u = ∑ᶠ y : V₁, 2 * S.pairMin x y := by
  have h0 : ∀ u ∉ range S.ι, S.corePart V₁ x u = 0 := fun u hu ↦
    S.corePart_else V₁ x fun e he ↦ hu ⟨e, he⟩
  have h1 : ∑ e : V × Bool, S.corePart V₁ x (S.ι e) = ∑ u, S.corePart V₁ x u :=
    Fintype.sum_of_injective S.ι S.ι.injective _ _ h0 fun _ ↦ rfl
  have h2 : ∑ᶠ y : V₁, 2 * S.pairMin x y = ∑ᶠ y ∈ V₁, 2 * S.pairMin x y :=
    finsum_set_coe_eq_finsum_mem V₁
  rw [← h1, Fintype.sum_prod_type, h2, finsum_mem_def, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Fintype.sum_bool]
  by_cases hy : y ∈ V₁
  · rw [S.corePart_in x hy, S.corePart_in x hy, indicator_of_mem hy, two_mul]
  · rw [S.corePart_out x hy, S.corePart_out x hy, indicator_of_notMem hy, add_zero]

omit [Fintype V] in
theorem pairMin_eq_zero {x : S.U → ℝ} (hx : ∀ u, 0 ≤ x u) {y : V} {b : Bool}
    (h : x (S.ι (y, b)) = 0) : S.pairMin x y = 0 :=
  le_antisymm ((S.pairMin_le x y b).trans h.le) (le_min (hx _) (hx _))

theorem coreProj_mem (x : S.CoreNbhd V₁ φ) :
    (fun y : V₁ ↦ 2 * S.pairMin x.1 y) ∈ Realization (G.induce V₁) := by
  refine ⟨⟨fun y ↦ mul_nonneg zero_le_two (le_min (x.2.1.1 _) (x.2.1.1 _)), fun y y' hne hadj ↦ ?_⟩,
    Set.toFinite _, (S.sum_corePart V₁ x.1).symm.trans x.2.2.2.2⟩
  change 2 * S.pairMin x.1 y = 0 ∨ 2 * S.pairMin x.1 y' = 0
  have h1 : S.ι (y.1, true) ≠ S.ι (y'.1, true) := fun h ↦
    hne (Subtype.ext (congrArg Prod.fst (S.ι.injective h)))
  have h2 : ¬ S.H.Adj (S.ι (y.1, true)) (S.ι (y'.1, true)) := fun h ↦
    ((S.full _ _).1 h).2.elim (fun e ↦ hne (Subtype.ext e)) fun e ↦ hadj e
  exact (x.2.1.2 _ _ h1 h2).imp
    (fun h ↦ by rw [S.pairMin_eq_zero x.2.1.1 h, mul_zero])
    fun h ↦ by rw [S.pairMin_eq_zero x.2.1.1 h, mul_zero]

/-- The retraction of the conical space to the complex. -/
def coreProj (x : S.CoreNbhd V₁ φ) : Realization (G.induce V₁) :=
  ⟨fun y ↦ 2 * S.pairMin x.1 y, S.coreProj_mem V₁ x⟩

theorem continuous_coreProj : Continuous (S.coreProj V₁ (φ := φ)) := by
  have h1 : ∀ y : V₁, Continuous fun x : S.CoreNbhd V₁ φ ↦
      2 * min (x.1 (S.ι (y.1, true))) (x.1 (S.ι (y.1, false))) := fun y ↦
    continuous_const.mul (((continuous_apply _).comp continuous_subtype_val).min
      ((continuous_apply _).comp continuous_subtype_val))
  exact (continuous_pi h1).subtype_mk _

variable {V₁}

theorem coreMap_mem (hφ : ∀ y ∈ V₁, φ (S.w (S.ι (y, true))) + φ (S.w (S.ι (y, false))) = 0)
    (ξ : Realization (G.induce V₁)) : S.doubled V₁ ξ.1 ∈ CliqueCone S.H ∧
      φ (S.toFan (S.doubled V₁ ξ.1)) = 0 ∧
        φ (S.toFan (S.corePart V₁ (S.doubled V₁ ξ.1))) = 0 ∧
          ∑ u, S.corePart V₁ (S.doubled V₁ ξ.1) u = 1 := by
  have h1 := S.apply_toFan_corePart hφ (S.doubled V₁ ξ.1)
  have h2 := h1
  rw [S.corePart_doubled V₁] at h2
  refine ⟨S.doubled_mem V₁ ξ.2.1, h2, h1, ?_⟩
  rw [S.sum_corePart V₁]
  refine (finsum_congr fun y ↦ ?_).trans ξ.2.2.2
  rw [S.pairMin_doubled V₁ ξ.1 y.2]
  ring

/-- **The core**: the complex of the cliques in `V₁`, in the conical space. -/
def coreMap (hφ : ∀ y ∈ V₁, φ (S.w (S.ι (y, true))) + φ (S.w (S.ι (y, false))) = 0)
    (ξ : Realization (G.induce V₁)) : S.CoreNbhd V₁ φ :=
  ⟨S.doubled V₁ ξ.1, S.coreMap_mem hφ ξ⟩

theorem coreProj_coreMap
    (hφ : ∀ y ∈ V₁, φ (S.w (S.ι (y, true))) + φ (S.w (S.ι (y, false))) = 0)
    (ξ : Realization (G.induce V₁)) : S.coreProj V₁ (S.coreMap hφ ξ) = ξ := by
  refine Subtype.ext (funext fun y ↦ ?_)
  change 2 * S.pairMin (S.doubled V₁ ξ.1) y = ξ.1 y
  rw [S.pairMin_doubled V₁ ξ.1 y.2]
  ring

theorem coreMap_coreProj
    (hφ : ∀ y ∈ V₁, φ (S.w (S.ι (y, true))) + φ (S.w (S.ι (y, false))) = 0)
    {x : S.CoreNbhd V₁ φ} (h : S.corePart V₁ x.1 = x.1) :
    S.coreMap hφ (S.coreProj V₁ x) = x := by
  refine Subtype.ext (funext fun u ↦ ?_)
  change S.doubled V₁ (fun y : V₁ ↦ 2 * S.pairMin x.1 y) u = x.1 u
  refine Eq.trans ?_ (congrFun h u)
  rcases S.core_cases V₁ u with ⟨y, hy, b, rfl⟩ | ⟨h1, h2⟩
  · rw [S.doubled_in V₁ _ hy, S.corePart_in _ hy]
    exact mul_div_cancel_left₀ _ two_ne_zero
  · rw [h1, h2]

theorem continuous_coreMap
    (hφ : ∀ y ∈ V₁, φ (S.w (S.ι (y, true))) + φ (S.w (S.ι (y, false))) = 0) :
    Continuous (S.coreMap hφ) := by
  have h1 : Continuous fun ξ : Realization (G.induce V₁) ↦ S.doubled V₁ ξ.1 := by
    refine continuous_pi fun u ↦ ?_
    rcases S.core_cases V₁ u with ⟨y, hy, b, rfl⟩ | ⟨-, h⟩
    · have h2 : Continuous fun ξ : Realization (G.induce V₁) ↦ ξ.1 ⟨y, hy⟩ / 2 :=
        ((continuous_apply _).comp continuous_subtype_val).div_const 2
      exact h2.congr fun ξ ↦ (S.doubled_in V₁ ξ.1 hy b).symm
    · have h2 : Continuous fun _ : Realization (G.induce V₁) ↦ (0 : ℝ) := continuous_const
      exact h2.congr fun ξ ↦ (h ξ.1).symm
  exact h1.subtype_mk _

theorem isEmbedding_coreMap
    (hφ : ∀ y ∈ V₁, φ (S.w (S.ι (y, true))) + φ (S.w (S.ι (y, false))) = 0) :
    IsEmbedding (S.coreMap hφ) :=
  Function.LeftInverse.isEmbedding (S.coreProj_coreMap hφ) (S.continuous_coreProj V₁)
    (S.continuous_coreMap hφ)

/-- **The complex is exactly the core** of the conical space. -/
theorem range_coreMap
    (hφ : ∀ y ∈ V₁, φ (S.w (S.ι (y, true))) + φ (S.w (S.ι (y, false))) = 0) :
    range (S.coreMap hφ) = {x | S.radius V₁ φ x = 0} := by
  refine Subset.antisymm ?_ fun x hx ↦
    ⟨S.coreProj V₁ x, S.coreMap_coreProj hφ (S.corePart_eq_of_radius V₁ φ hx)⟩
  rintro _ ⟨ξ, rfl⟩
  refine NNReal.eq (Eq.trans ?_ NNReal.coe_zero.symm)
  rw [S.coe_radius]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  change S.doubled V₁ ξ.1 u - S.corePart V₁ (S.doubled V₁ ξ.1) u = 0
  rw [S.corePart_doubled V₁, sub_self]

end Sphere

end

end GroupApproximation.Aspherical
