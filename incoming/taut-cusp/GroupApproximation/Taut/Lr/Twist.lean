import GroupApproximation.Taut.Lr.HasFixed
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Actions on `L ^ p` that are twisted by a cocycle

Let a group `K` act on a space `S` with a measure `ν` that it preserves, and let `σ k d` be a
cocycle of this action with values in a countable group `Γ` (`Turn`). A linear action `π` of `Γ` by
isometries of a Banach space `E` gives a linear action of `K` by isometries of `L ^ p` of `S` with
values in `E` (`Turn.twist`), by

  `(k f) (d) = π (σ k⁻¹ d)⁻¹ (f (k⁻¹ d))`.

Suppose that `Γ` acts on a space `X` and preserves a measure `m`. Then `K` acts on `S × X` by
`k (d, x) = (k d, σ k d x)` and preserves the product measure (`Turn.Skew`). If `E` is `L ^ p`
of `X` with values in `H`, the space `L ^ p` of `S` with values in `E` is `L ^ p` of `S × X`
with values in `H`. If `π` moves the norms of the values by the action on `X`, then `twist`
moves them by the action on `S × X` (`Turn.norm_skewRep`). So fixed points for all actions of
`K` that preserve a measure give fixed points for the twisted actions
(`Turn.exists_fixed_twist`).
-/

open MeasureTheory Filter

noncomputable section

namespace GroupApproximation.Taut.Lr

/-! ### Two lemmas on measurable functions -/

/-- Two functions on a product are equal almost everywhere if they are so on almost every fibre. -/
theorem ae_eq_of_ae_ae {S X : Type*} [MeasurableSpace S] [MeasurableSpace X] {ν : Measure S}
    {m : Measure X} [SFinite m] {u v : S × X → ℝ} (hu : AEStronglyMeasurable u (ν.prod m))
    (hv : AEStronglyMeasurable v (ν.prod m)) (h : ∀ᵐ d ∂ν, ∀ᵐ x ∂m, u (d, x) = v (d, x)) :
    ∀ᵐ y ∂ν.prod m, u y = v y := by
  have h1 := Measure.ae_ae_of_ae_prod hu.ae_eq_mk
  have h2 := Measure.ae_ae_of_ae_prod hv.ae_eq_mk
  have h3 : MeasurableSet {y | hu.mk u y = hv.mk v y} :=
    measurableSet_eq_fun hu.stronglyMeasurable_mk.measurable hv.stronglyMeasurable_mk.measurable
  have h4 : ∀ᵐ y ∂ν.prod m, hu.mk u y = hv.mk v y := by
    refine (Measure.ae_prod_iff_ae_ae h3).2 ?_
    filter_upwards [h1, h2, h] with d a1 a2 a3
    filter_upwards [a1, a2, a3] with x b1 b2 b3
    exact b1.symm.trans (b3.trans b2)
  filter_upwards [hu.ae_eq_mk, hv.ae_eq_mk, h4] with y c1 c2 c3
  rw [c1, c2, c3]

section Pieces

variable {S Γ E : Type*} [MeasurableSpace S] {ν : Measure S} [Group Γ] [Countable Γ]
  [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (π : Γ →* (E ≃ₗᵢ[ℝ] E))

theorem aestronglyMeasurable_pieces {s : S → Γ} (hs : Measurable s) {f : S → E}
    (hf : AEStronglyMeasurable f ν) : AEStronglyMeasurable (fun d => π (s d) (f d)) ν := by
  have h1 : ⋃ γ, s ⁻¹' {γ} = Set.univ := Set.eq_univ_of_forall fun d => Set.mem_iUnion.2 ⟨s d, rfl⟩
  have h2 : AEStronglyMeasurable (fun d => π (s d) (f d)) (ν.restrict (⋃ γ, s ⁻¹' {γ})) := by
    refine aestronglyMeasurable_iUnion_iff.2 fun γ => ?_
    have h3 : AEStronglyMeasurable (fun d => π γ (f d)) (ν.restrict (s ⁻¹' {γ})) :=
      (π γ).continuous.comp_aestronglyMeasurable hf.restrict
    refine h3.congr ((ae_restrict_iff' (hs (measurableSet_singleton γ))).2
      (ae_of_all _ fun d hd => ?_))
    have h4 : s d = γ := hd
    change π γ (f d) = π (s d) (f d)
    rw [h4]
  rwa [h1, Measure.restrict_univ] at h2

theorem rep_inv_apply (γ : Γ) (v : E) : π γ⁻¹ (π γ v) = v := by
  rw [map_inv]
  exact (π γ).symm_apply_apply v

end Pieces

/-! ### Cocycles with values in a countable group -/

/-- A cocycle of the action of `K` on `S` with values in `Γ`. -/
structure Turn (K S Γ : Type*) [Group K] [MulAction K S] [MeasurableSpace S] [Group Γ]
    [MeasurableSpace Γ] where
  /-- The function. -/
  fn : K → S → Γ
  measurable : ∀ k, Measurable (fn k)
  fn_mul : ∀ k l d, fn (k * l) d = fn k (l • d) * fn l d

namespace Turn

section Act

variable {K S Γ : Type*} [Group K] [MulAction K S] [MeasurableSpace S] [Group Γ]
  [MeasurableSpace Γ] (σ : Turn K S Γ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (π : Γ →* (E ≃ₗᵢ[ℝ] E))

theorem fn_one (d : S) : σ.fn 1 d = 1 := by
  have h := σ.fn_mul 1 1 d
  rw [mul_one, one_smul] at h
  exact mul_eq_left.1 h.symm

/-- The twisted action, on functions. -/
def act (k : K) (f : S → E) (d : S) : E := π (σ.fn k⁻¹ d)⁻¹ (f (k⁻¹ • d))

theorem act_one (f : S → E) (d : S) : σ.act π 1 f d = f d := by
  rw [act, inv_one, σ.fn_one, inv_one, map_one, one_smul]
  rfl

theorem act_mul (k l : K) (f : S → E) (d : S) :
    σ.act π (k * l) f d = σ.act π k (σ.act π l f) d := by
  change π (σ.fn (k * l)⁻¹ d)⁻¹ (f ((k * l)⁻¹ • d)) =
    π (σ.fn k⁻¹ d)⁻¹ (π (σ.fn l⁻¹ (k⁻¹ • d))⁻¹ (f (l⁻¹ • k⁻¹ • d)))
  rw [mul_inv_rev k l, σ.fn_mul, mul_inv_rev, map_mul, mul_smul]
  rfl

theorem norm_act (k : K) (f : S → E) (d : S) : ‖σ.act π k f d‖ = ‖f (k⁻¹ • d)‖ :=
  LinearIsometryEquiv.norm_map _ _

variable {ν : Measure S} [MeasurableConstSMul K S] [SMulInvariantMeasure K S ν]

theorem act_congr {f f' : S → E} (h : f =ᵐ[ν] f') (k : K) : σ.act π k f =ᵐ[ν] σ.act π k f' := by
  filter_upwards [(measurePreserving_smul k⁻¹ ν).quasiMeasurePreserving.ae h] with d hd
  exact congrArg (fun v => π (σ.fn k⁻¹ d)⁻¹ v) hd

variable [Countable Γ] [DiscreteMeasurableSpace Γ]

theorem aestronglyMeasurable_act (k : K) {f : S → E} (hf : AEStronglyMeasurable f ν) :
    AEStronglyMeasurable (σ.act π k f) ν := by
  have hs : Measurable fun d => (σ.fn k⁻¹ d)⁻¹ :=
    (Measurable.of_discrete (f := fun γ : Γ => γ⁻¹)).comp (σ.measurable k⁻¹)
  exact aestronglyMeasurable_pieces π hs
    (hf.comp_quasiMeasurePreserving (measurePreserving_smul k⁻¹ ν).quasiMeasurePreserving)

variable {p : ENNReal}

theorem memLp_act (k : K) {f : S → E} (hf : MemLp f p ν) : MemLp (σ.act π k f) p ν :=
  (hf.comp_measurePreserving (measurePreserving_smul k⁻¹ ν)).congr_norm
    (σ.aestronglyMeasurable_act π k hf.1) (ae_of_all _ fun d => (σ.norm_act π k f d).symm)

theorem eLpNorm_act (k : K) {f : S → E} (hf : AEStronglyMeasurable f ν) :
    eLpNorm (σ.act π k f) p ν = eLpNorm f p ν :=
  (eLpNorm_congr_norm_ae (ae_of_all _ fun d => σ.norm_act π k f d)).trans
    (eLpNorm_comp_measurePreserving hf (measurePreserving_smul k⁻¹ ν))

/-- The twisted action, on `L ^ p`. -/
def opLp (k : K) (f : Lp E p ν) : Lp E p ν := (σ.memLp_act π k (Lp.memLp f)).toLp _

theorem opLp_ae (k : K) (f : Lp E p ν) : σ.opLp π k f =ᵐ[ν] σ.act π k f := MemLp.coeFn_toLp _

theorem opLp_add (k : K) (f g : Lp E p ν) :
    σ.opLp π k (f + g) = σ.opLp π k f + σ.opLp π k g := by
  refine Lp.ext ?_
  filter_upwards [σ.opLp_ae π k (f + g), σ.opLp_ae π k f, σ.opLp_ae π k g,
    σ.act_congr π (Lp.coeFn_add f g) k, Lp.coeFn_add (σ.opLp π k f) (σ.opLp π k g)]
    with d h1 h2 h3 h4 h5
  rw [h1, h4, h5, Pi.add_apply, h2, h3]
  exact map_add (π (σ.fn k⁻¹ d)⁻¹) (f (k⁻¹ • d)) (g (k⁻¹ • d))

theorem opLp_smul (k : K) (c : ℝ) (f : Lp E p ν) : σ.opLp π k (c • f) = c • σ.opLp π k f := by
  refine Lp.ext ?_
  filter_upwards [σ.opLp_ae π k (c • f), σ.opLp_ae π k f, σ.act_congr π (Lp.coeFn_smul c f) k,
    Lp.coeFn_smul c (σ.opLp π k f)] with d h1 h2 h3 h4
  rw [h1, h3, h4, Pi.smul_apply, h2]
  exact map_smul (π (σ.fn k⁻¹ d)⁻¹) c (f (k⁻¹ • d))

theorem opLp_one (f : Lp E p ν) : σ.opLp π 1 f = f :=
  Lp.ext ((σ.opLp_ae π 1 f).trans (ae_of_all _ fun d => σ.act_one π f d))

theorem opLp_mul (k l : K) (f : Lp E p ν) :
    σ.opLp π (k * l) f = σ.opLp π k (σ.opLp π l f) := by
  refine Lp.ext ?_
  filter_upwards [σ.opLp_ae π (k * l) f, σ.opLp_ae π k (σ.opLp π l f),
    σ.act_congr π (σ.opLp_ae π l f) k] with d h1 h2 h3
  rw [h1, h2, h3, σ.act_mul]

variable [Fact (1 ≤ p)]

theorem norm_opLp (k : K) (f : Lp E p ν) : ‖σ.opLp π k f‖ = ‖f‖ := by
  rw [opLp, Lp.norm_toLp, σ.eLpNorm_act π k (Lp.aestronglyMeasurable f), ← Lp.norm_def]

variable (ν p) in
/-- The twisted action of `K` by isometries of `L ^ p`. -/
def twist : K →* (Lp E p ν ≃ₗᵢ[ℝ] Lp E p ν) where
  toFun k :=
    { toFun := fun f => σ.opLp π k f
      map_add' := σ.opLp_add π k
      map_smul' := σ.opLp_smul π k
      invFun := fun f => σ.opLp π k⁻¹ f
      left_inv := fun f => by
        change σ.opLp π k⁻¹ (σ.opLp π k f) = f
        rw [← σ.opLp_mul, inv_mul_cancel, σ.opLp_one]
      right_inv := fun f => by
        change σ.opLp π k (σ.opLp π k⁻¹ f) = f
        rw [← σ.opLp_mul, mul_inv_cancel, σ.opLp_one]
      norm_map' := σ.norm_opLp π k }
  map_one' := LinearIsometryEquiv.ext (σ.opLp_one π)
  map_mul' k l := LinearIsometryEquiv.ext (σ.opLp_mul π k l)

theorem twist_apply (k : K) (f : Lp E p ν) : σ.twist π ν p k f = σ.opLp π k f := rfl

end Act

/-! ### The action on the product -/

section Skew

variable {K S Γ : Type*} [Group K] [MulAction K S] [MeasurableSpace S] [Group Γ]
  [MeasurableSpace Γ]

/-- The product `S × X`, with the action of `K` that is twisted by a cocycle. -/
def Skew (_σ : Turn K S Γ) (X : Type*) : Type _ := S × X

variable (σ : Turn K S Γ) {X : Type*} [MeasurableSpace X]

instance : MeasurableSpace (σ.Skew X) := inferInstanceAs (MeasurableSpace (S × X))

variable [MulAction Γ X]

instance : MulAction K (σ.Skew X) where
  smul k y := (k • y.1, σ.fn k y.1 • y.2)
  one_smul y := Prod.ext (one_smul K y.1) (by
    change σ.fn 1 y.1 • y.2 = y.2
    rw [σ.fn_one, one_smul])
  mul_smul k l y := Prod.ext (mul_smul k l y.1) (by
    change σ.fn (k * l) y.1 • y.2 = σ.fn k (l • y.1) • σ.fn l y.1 • y.2
    rw [σ.fn_mul, mul_smul])

/-- The product measure. -/
def skewMeasure (ν : Measure S) (m : Measure X) : Measure (σ.Skew X) := ν.prod m

instance (ν : Measure S) (m : Measure X) [SigmaFinite ν] [SigmaFinite m] :
    SigmaFinite (σ.skewMeasure ν m) := inferInstanceAs (SigmaFinite (ν.prod m))

variable [Countable Γ] [DiscreteMeasurableSpace Γ] [MeasurableConstSMul Γ X]

theorem measurable_fn_smul (k : K) : Measurable fun y : S × X => σ.fn k y.1 • y.2 := by
  have h : Measurable fun q : Γ × X => q.1 • q.2 :=
    measurable_from_prod_countable_right fun γ => measurable_const_smul γ
  exact h.comp (((σ.measurable k).comp measurable_fst).prodMk measurable_snd)

variable [MeasurableConstSMul K S]

instance : MeasurableConstSMul K (σ.Skew X) :=
  ⟨fun k => ((measurable_const_smul k).comp measurable_fst).prodMk (σ.measurable_fn_smul k)⟩

instance (ν : Measure S) (m : Measure X) [SigmaFinite ν] [SigmaFinite m]
    [SMulInvariantMeasure K S ν] [SMulInvariantMeasure Γ X m] :
    SMulInvariantMeasure K (σ.Skew X) (σ.skewMeasure ν m) := by
  refine ⟨fun k s hs => ?_⟩
  have h : MeasurePreserving (fun y : S × X => (k • y.1, σ.fn k y.1 • y.2)) (ν.prod m)
      (ν.prod m) :=
    (measurePreserving_smul k ν).skew_product (g := fun d x => σ.fn k d • x)
      (σ.measurable_fn_smul k)
      (ae_of_all _ fun d => (measurePreserving_smul (σ.fn k d) m).map_eq)
  exact h.measure_preimage hs.nullMeasurableSet

end Skew

/-! ### Fixed points -/

section Fixed

variable {K S Γ : Type*} [Group K] [MulAction K S] [MeasurableSpace S] [Group Γ]
  [MeasurableSpace Γ] (σ : Turn K S Γ) [Countable Γ] [DiscreteMeasurableSpace Γ]
  [MeasurableConstSMul K S] {ν : Measure S} [SigmaFinite ν] [SMulInvariantMeasure K S ν]
  {X : Type*} [MeasurableSpace X] {m : Measure X} [SigmaFinite m] [MulAction Γ X]
  [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X m] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {p : ENNReal} [Fact (1 ≤ p)]
  (π : Γ →* (Lp H p m ≃ₗᵢ[ℝ] Lp H p m))
  (Φ : Lp (Lp H p m) p ν ≃ₗᵢ[ℝ] Lp H p (σ.skewMeasure ν m))

/-- The twisted action, on `L ^ p` of the product. -/
def skewRep : K →* (Lp H p (σ.skewMeasure ν m) ≃ₗᵢ[ℝ] Lp H p (σ.skewMeasure ν m)) where
  toFun k := Φ.symm.trans ((σ.twist π ν p k).trans Φ)
  map_one' := LinearIsometryEquiv.ext fun f => by
    change Φ (σ.twist π ν p 1 (Φ.symm f)) = f
    rw [map_one]
    exact Φ.apply_symm_apply f
  map_mul' k l := LinearIsometryEquiv.ext fun f => by
    change Φ (σ.twist π ν p (k * l) (Φ.symm f)) =
      Φ (σ.twist π ν p k (Φ.symm (Φ (σ.twist π ν p l (Φ.symm f)))))
    rw [Φ.symm_apply_apply, map_mul]
    rfl

variable {π Φ}

/-- The twisted action moves the norms of the values by the action on the product. -/
theorem norm_skewRep (hπ : ∀ γ f, ∀ᵐ x ∂m, ‖π γ f x‖ = ‖f (γ⁻¹ • x)‖)
    (hΦ : ∀ f, ∀ᵐ d ∂ν, ∀ᵐ x ∂m, Φ f (d, x) = f d x) (k : K)
    (f : Lp H p (σ.skewMeasure ν m)) :
    ∀ᵐ y ∂σ.skewMeasure ν m, ‖σ.skewRep π Φ k f y‖ = ‖f (k⁻¹ • y)‖ := by
  obtain ⟨F, rfl⟩ := Φ.surjective f
  have e : σ.skewRep π Φ k (Φ F) = Φ (σ.opLp π k F) :=
    congrArg (fun F' => Φ (σ.opLp π k F')) (Φ.symm_apply_apply F)
  rw [e]
  have hq := (measurePreserving_smul k⁻¹ (σ.skewMeasure ν m)).quasiMeasurePreserving
  have h2 := (measurePreserving_smul k⁻¹ ν).quasiMeasurePreserving.ae (hΦ F)
  refine ae_eq_of_ae_ae (ν := ν) (m := m) (Lp.aestronglyMeasurable (Φ (σ.opLp π k F))).norm
    ((Lp.aestronglyMeasurable (Φ F)).comp_quasiMeasurePreserving hq).norm ?_
  filter_upwards [hΦ (σ.opLp π k F), h2, σ.opLp_ae π k F] with d a1 a2 a3
  have a4 := (measurePreserving_smul (σ.fn k⁻¹ d) m).quasiMeasurePreserving.ae a2
  filter_upwards [a1, a4, hπ (σ.fn k⁻¹ d)⁻¹ (F (k⁻¹ • d))] with x b1 b2 b3
  have c1 : ‖(σ.opLp π k F d) x‖ = ‖F (k⁻¹ • d) (σ.fn k⁻¹ d • x)‖ := by
    rw [a3]
    rw [inv_inv] at b3
    exact b3
  exact (congrArg norm b1).trans (c1.trans (congrArg norm b2).symm)

end Fixed

/-- **Fixed points for twisted actions.** If all actions of `K` on `L ^ p` that come from an action
that preserves a measure have fixed points, so do the actions of `K` on `L ^ p` of `S` with values
in `L ^ p` of `X` that are twisted by a cocycle. -/
theorem exists_fixed_twist {K Γ : Type*} {S X H : Type} [Group K] [MulAction K S]
    [MeasurableSpace S] [Group Γ] [MeasurableSpace Γ] (σ : Turn K S Γ) [Countable Γ]
    [DiscreteMeasurableSpace Γ] [MeasurableConstSMul K S] {ν : Measure S} [SigmaFinite ν]
    [SMulInvariantMeasure K S ν] [MeasurableSpace X] {m : Measure X} [SigmaFinite m]
    [MulAction Γ X] [MeasurableConstSMul Γ X] [SMulInvariantMeasure Γ X m]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {p : ENNReal} [Fact (1 ≤ p)]
    {π : Γ →* (Lp H p m ≃ₗᵢ[ℝ] Lp H p m)} (hπ : ∀ γ f, ∀ᵐ x ∂m, ‖π γ f x‖ = ‖f (γ⁻¹ • x)‖)
    (Φ : Lp (Lp H p m) p ν ≃ₗᵢ[ℝ] Lp H p (σ.skewMeasure ν m))
    (hΦ : ∀ f, ∀ᵐ d ∂ν, ∀ᵐ x ∂m, Φ f (d, x) = f d x) (hfix : HasFixedLp K H p)
    {c : K → Lp (Lp H p m) p ν} (hc : ∀ k l, c (k * l) = σ.twist π ν p k (c l) + c k) :
    ∃ V, ∀ k, σ.twist π ν p k V + c k = V := by
  obtain ⟨f, hf⟩ := hfix (σ.Skew X) (σ.skewMeasure ν m) (σ.skewRep π Φ) (fun k => Φ (c k))
    (σ.norm_skewRep hπ hΦ) fun k l => by
      change Φ (c (k * l)) = Φ (σ.twist π ν p k (Φ.symm (Φ (c l)))) + Φ (c k)
      rw [Φ.symm_apply_apply, hc, map_add]
  refine ⟨Φ.symm f, fun k => Φ.injective ?_⟩
  rw [map_add, Φ.apply_symm_apply]
  exact hf k

end Turn

end GroupApproximation.Taut.Lr
