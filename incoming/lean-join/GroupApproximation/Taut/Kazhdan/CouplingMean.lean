import GroupApproximation.Taut.Kazhdan.CouplingRep
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false

/-!
# Fixed vectors on both sides of a coupling

Let `(Z, m)` be a coupling of `L` and `Q` with exact domains `Y` for `L` and `D` for `Q`, let `π` be
a representation of `Q` on a Hilbert space `E`, and let `v` be a unit vector.

* If `π` moves `v` little on a large finite set, then the induced representation of `L` on
  `L²(D, E)` moves the constant function `v` little (`norm_lpRep_constLp_sub_sq_le`).
* A vector of `L²(D, E)` that `L` fixes gives a bounded map `g : Z → E` that is equivariant under
  `Q` and invariant under `L` (`exists_invariant_map`).
* The integral of `g` over `Y` is fixed by `Q` (`apply_setIntegral_eq`).
* If `g` is close to `v` on `D`, then it is close to `v` on `Y` as well (`setIntegral_sq_le`), so
  that the integral is not zero.

What is not controlled is the part of a domain from which one gets to `D` only by elements of `Q`
outside of the given finite set. It is as small as one likes (`exists_tail`, `exists_tail_onDom`),
and its size does not depend on the representation.
-/

open MeasureTheory Set Filter
open GroupApproximation.Taut.Couplings
open scoped ENNReal Topology

namespace GroupApproximation.Taut.Kazhdan.Coupling

/-! ### Tails -/

section Tail

variable {α Q : Type*} [MeasurableSpace α] {t : α → Q}

theorem measurableSet_notMem (ht : ∀ q, MeasurableSet {x | t x = q}) (F : Finset Q) :
    MeasurableSet {x | t x ∉ F} := by
  have e : {x | t x ∉ F} = (⋃ q ∈ F, {x | t x = q})ᶜ := by
    ext x
    simp
  rw [e]
  exact (F.measurableSet_biUnion fun q _ => ht q).compl

/-- A map to a countable set has its values in a finite set, up to small measure. -/
theorem exists_finset_tail [Countable Q] {μ : Measure α} {S : Set α} (hS : MeasurableSet S)
    (hfin : μ S ≠ ∞) (ht : ∀ q, MeasurableSet {x | t x = q}) {η : ℝ} (hη : 0 < η) :
    ∃ F : Finset Q, μ.real (S ∩ {x | t x ∉ F}) ≤ η := by
  have h1 : Tendsto (μ ∘ fun F : Finset Q => S ∩ {x | t x ∉ F}) atTop
      (𝓝 (μ (⋂ F : Finset Q, S ∩ {x | t x ∉ F}))) :=
    tendsto_measure_iInter_atTop
      (fun F => (hS.inter (measurableSet_notMem ht F)).nullMeasurableSet)
      (fun F F' hF => inter_subset_inter_right S
        fun x (hx : t x ∉ F') (hxF : t x ∈ F) => hx (hF hxF))
      ⟨∅, ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)⟩
  have h2 : (⋂ F : Finset Q, S ∩ {x | t x ∉ F}) = ∅ :=
    eq_empty_of_forall_notMem fun x hx =>
      (mem_iInter.1 hx {t x}).2 (Finset.mem_singleton_self (t x))
  rw [h2, measure_empty] at h1
  obtain ⟨F, hF⟩ := (h1.eventually_lt_const (ENNReal.ofReal_pos.2 hη)).exists
  exact ⟨F, ENNReal.toReal_le_of_le_ofReal hη.le hF.le⟩

end Tail

/-! ### Representations and L² norms -/

theorem norm_inv_apply_sub {Q E : Type*} [Group Q] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (π : Q →* (E ≃ₗᵢ[ℝ] E)) (q : Q) (v : E) : ‖π q⁻¹ v - v‖ = ‖π q v - v‖ := by
  have h1 : π q (π q⁻¹ v) = v := by
    change (π q * π q⁻¹) v = v
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [← (π q).norm_map (π q⁻¹ v - v), map_sub, h1, norm_sub_rev]

theorem norm_sq_lp {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν : Measure α} (φ : Lp E 2 ν) : ‖φ‖ ^ 2 = ∫ x, ‖φ x‖ ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x => real_inner_self_eq_norm_sq (φ x))

variable {L Q Z : Type*} [Group L] [Group Q] [MulAction (L × Q) Z] {Y D : Set Z}
  [MeasurableSpace Z] {m : Measure Z}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An element of the group acts by an automorphism of the measurable space. -/
def smulEquiv (hm : ∀ g : L × Q, Measurable fun z : Z => g • z) (g : L × Q) : Z ≃ᵐ Z where
  toEquiv := MulAction.toPerm g
  measurable_toFun := hm g
  measurable_invFun := hm g⁻¹

theorem measurableEmbedding_smul (hm : ∀ g : L × Q, Measurable fun z : Z => g • z) (g : L × Q) :
    MeasurableEmbedding fun z : Z => g • z :=
  (smulEquiv hm g).measurableEmbedding

/-! ### The points that are far from the domain -/

section Far

variable (h : StrictCoupling L Q m Y D)

theorem measurableSet_toDom_eq (q : Q) : MeasurableSet {z | toDom h.domX z = q} := by
  have e : {z | toDom h.domX z = q} = (fun z : Z => ((1 : L), q) • z) ⁻¹' D := by
    ext z
    constructor
    · intro hz
      have h1 : toDom h.domX z = q := hz
      rw [← h1]
      exact toDom_mem h.domX z
    · exact fun hz => toDom_eq h.domX hz
  rw [e]
  exact h.measurable_smul _ h.measX

/-- The points that no element of the finite set `F` maps into the domain `D`. -/
def farSet (F : Finset Q) : Set Z := {z | toDom h.domX z ∉ F}

theorem measurableSet_farSet (F : Finset Q) : MeasurableSet (farSet h F) :=
  measurableSet_notMem (measurableSet_toDom_eq h) F

theorem exists_tail [Countable Q] {η : ℝ} (hη : 0 < η) :
    ∃ F : Finset Q, m.real (Y ∩ farSet h F) ≤ η :=
  exists_finset_tail h.measY h.finY (measurableSet_toDom_eq h) hη

/-- The points of `D` that `l⁻¹` maps to points far from `D`. -/
def farDom (F : Finset Q) (l : L) : Set D :=
  (fun d : D => (l⁻¹, (1 : Q)) • (d : Z)) ⁻¹' farSet h F

theorem measurableSet_farDom (F : Finset Q) (l : L) : MeasurableSet (farDom h F l) :=
  ((h.measurable_smul (l⁻¹, 1)).comp measurable_subtype_coe) (measurableSet_farSet h F)

theorem exists_tail_onDom [Countable Q] (l : L) {η : ℝ} (hη : 0 < η) :
    ∃ F : Finset Q, (onDom m D).real (farDom h F l) ≤ η := by
  haveI := isFiniteMeasure_onDom h
  obtain ⟨F, hF⟩ := exists_finset_tail (μ := onDom m D) MeasurableSet.univ (measure_ne_top _ _)
    (t := fun d : D => toDom h.domX ((l⁻¹, (1 : Q)) • (d : Z)))
    (fun q => ((h.measurable_smul (l⁻¹, 1)).comp measurable_subtype_coe)
      (measurableSet_toDom_eq h q)) hη
  rw [univ_inter] at hF
  exact ⟨F, hF⟩

end Far

/-! ### The constant function -/

section Const

variable (h : StrictCoupling L Q m Y D)

omit [InnerProductSpace ℝ E] in
include h in
theorem memLp_const_onDom (v : E) : MemLp (fun _ : D => v) 2 (onDom m D) :=
  haveI := isFiniteMeasure_onDom h
  memLp_const v

/-- The constant function on the domain `D`. -/
noncomputable def constLp (v : E) : Lp E 2 (onDom m D) := (memLp_const_onDom h v).toLp _

omit [InnerProductSpace ℝ E] in
theorem constLp_ae (v : E) : ⇑(constLp h v) =ᵐ[onDom m D] fun _ => v :=
  MemLp.coeFn_toLp (memLp_const_onDom h v)

theorem norm_sub_constLp_sq (φ : Lp E 2 (onDom m D)) (v : E) :
    ‖φ - constLp h v‖ ^ 2 = ∫ d : D, ‖φ d - v‖ ^ 2 ∂onDom m D := by
  rw [norm_sq_lp]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub φ (constLp h v), constLp_ae h v] with d h1 h2
  exact congrArg (fun x : E => ‖x‖ ^ 2) (h1.trans (congrArg (fun x : E => φ d - x) h2))

/-- If `π` moves the unit vector `v` by at most `ε` on the finite set `F`, then `l` moves the
constant function `v` only a little. -/
theorem norm_lpRep_constLp_sub_sq_le [Countable Q] (π : Q →* (E ≃ₗᵢ[ℝ] E)) {v : E} (hv : ‖v‖ = 1)
    (F : Finset Q) {ε : ℝ} (hF : ∀ q ∈ F, ‖π q v - v‖ ≤ ε) (l : L) :
    ‖lpRep h π l (constLp h v) - constLp h v‖ ^ 2 ≤
      4 * (onDom m D).real (farDom h F l) + ε ^ 2 * (onDom m D).real univ := by
  haveI := isFiniteMeasure_onDom h
  have hA : ∀ q ∈ F, ‖π q v - v‖ ^ 2 ≤ ε ^ 2 := fun q hq =>
    pow_le_pow_left₀ (norm_nonneg _) (hF q hq) 2
  have hB : ∀ q : Q, ‖π q v - v‖ ^ 2 ≤ 4 := fun q => by
    have h1 : ‖π q v - v‖ ≤ 1 + 1 := by
      have h2 := norm_sub_le (π q v) v
      rwa [(π q).norm_map, hv] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by norm_num)
  have hm := measurableSet_farDom h F l
  have i1 : Integrable ((farDom h F l).indicator fun _ => (4 : ℝ)) (onDom m D) :=
    (integrable_const (4 : ℝ)).indicator hm
  have i2 : Integrable (fun _ : D => ε ^ 2) (onDom m D) := integrable_const _
  have hpt : ∀ᵐ d : D ∂onDom m D, ‖(lpRep h π l (constLp h v) : D → E) d - v‖ ^ 2 ≤
      (farDom h F l).indicator (fun _ => (4 : ℝ)) d + ε ^ 2 := by
    filter_upwards [(moveLp_ae h π l (constLp h v)).trans
      (move_congr h π (constLp_ae h v) l)] with d hd
    have h1 : (lpRep h π l (constLp h v) : D → E) d =
      π (toDom h.domX ((l⁻¹, (1 : Q)) • (d : Z)))⁻¹ v := hd
    rw [h1, norm_inv_apply_sub]
    by_cases hq : toDom h.domX ((l⁻¹, (1 : Q)) • (d : Z)) ∈ F
    · have h2 : 0 ≤ (farDom h F l).indicator (fun _ => (4 : ℝ)) d :=
        indicator_nonneg (fun _ _ => by norm_num) d
      exact (hA _ hq).trans (le_add_of_nonneg_left h2)
    · have h2 : d ∈ farDom h F l := hq
      rw [indicator_of_mem h2]
      exact (hB _).trans (le_add_of_nonneg_right (sq_nonneg ε))
  rw [norm_sub_constLp_sq]
  calc ∫ d : D, ‖(lpRep h π l (constLp h v) : D → E) d - v‖ ^ 2 ∂onDom m D
      ≤ ∫ d : D, ((farDom h F l).indicator (fun _ => (4 : ℝ)) d + ε ^ 2) ∂onDom m D :=
        integral_mono_of_nonneg (ae_of_all _ fun d => sq_nonneg _) (i1.add i2) hpt
    _ = 4 * (onDom m D).real (farDom h F l) + ε ^ 2 * (onDom m D).real univ := by
        rw [integral_add i1 i2, integral_indicator_const _ hm, integral_const, smul_eq_mul,
          smul_eq_mul]
        ring

end Const

/-! ### Maps that are equivariant under `Q` and invariant under `L` -/

/-- An equivariant map can be cut off, so that it becomes bounded and invariant under `L`, and does
not get farther from any unit vector at the points where it was invariant before. -/
theorem exists_invariant_truncation [Countable L] (hm : ∀ g : L × Q, Measurable fun z : Z => g • z)
    (π : Q →* (E ≃ₗᵢ[ℝ] E)) {f : Z → E} (hfm : StronglyMeasurable f)
    (hf : ∀ (q : Q) (z : Z), f (((1 : L), q) • z) = π q (f z)) :
    ∃ g : Z → E, StronglyMeasurable g ∧ (∀ (q : Q) (z : Z), g (((1 : L), q) • z) = π q (g z)) ∧
      (∀ (l : L) (z : Z), g ((l, (1 : Q)) • z) = g z) ∧ (∀ z, ‖g z‖ ≤ 2) ∧
      ∀ z, (∀ l : L, f ((l, (1 : Q)) • z) = f z) → ∀ v : E, ‖v‖ = 1 → ‖g z - v‖ ≤ ‖f z - v‖ := by
  obtain ⟨T, hT⟩ : ∃ T : Set Z, ∀ z, z ∈ T ↔
      (∀ l : L, f ((l, (1 : Q)) • z) = f z) ∧ ‖f z‖ ≤ 2 :=
    ⟨{z | (∀ l : L, f ((l, (1 : Q)) • z) = f z) ∧ ‖f z‖ ≤ 2}, fun z => Iff.rfl⟩
  have hTm : MeasurableSet T := by
    have e : T = (⋂ l : L, {z | f ((l, (1 : Q)) • z) = f z}) ∩ {z | ‖f z‖ ≤ 2} := by
      ext z
      rw [hT]
      simp only [mem_inter_iff, mem_iInter, mem_setOf_eq]
    rw [e]
    exact (MeasurableSet.iInter fun l =>
      (hfm.comp_measurable (hm (l, 1))).measurableSet_eq_fun hfm).inter
        (measurableSet_le hfm.norm.measurable measurable_const)
  have hTq : ∀ (q : Q) (z : Z), ((1 : L), q) • z ∈ T ↔ z ∈ T := fun q z => by
    rw [hT, hT, hf, (π q).norm_map]
    exact and_congr_left' (forall_congr' fun l => by
      rw [smul_comm_prod, hf, (π q).injective.eq_iff])
  have hTl : ∀ (l : L) (z : Z), z ∈ T → (l, (1 : Q)) • z ∈ T := fun l z hz => by
    have h1 := (hT z).1 hz
    refine (hT _).2 ⟨fun l' => ?_, ?_⟩
    · rw [smul_smul, Prod.mk_mul_mk, one_mul, h1.1, h1.1]
    · rw [h1.1]
      exact h1.2
  refine ⟨T.indicator f, hfm.indicator hTm, fun q z => ?_, fun l z => ?_, fun z => ?_,
    fun z hz v hv => ?_⟩
  · by_cases hz : z ∈ T
    · rw [indicator_of_mem ((hTq q z).2 hz), indicator_of_mem hz, hf]
    · rw [indicator_of_notMem (mt (hTq q z).1 hz), indicator_of_notMem hz, map_zero]
  · by_cases hz : z ∈ T
    · rw [indicator_of_mem (hTl l z hz), indicator_of_mem hz, ((hT z).1 hz).1]
    · have h1 : (l, (1 : Q)) • z ∉ T := fun h2 => hz (by
        have h3 := hTl l⁻¹ _ h2
        rwa [smul_smul, Prod.mk_mul_mk, inv_mul_cancel, one_mul, Prod.mk_one_one, one_smul] at h3)
      rw [indicator_of_notMem h1, indicator_of_notMem hz]
  · by_cases hz : z ∈ T
    · rw [indicator_of_mem hz]
      exact ((hT z).1 hz).2
    · rw [indicator_of_notMem hz, norm_zero]
      norm_num
  · by_cases h2 : ‖f z‖ ≤ 2
    · rw [indicator_of_mem ((hT z).2 ⟨hz, h2⟩)]
    · have h3 : z ∉ T := fun h3 => h2 ((hT z).1 h3).2
      rw [indicator_of_notMem h3, zero_sub, norm_neg, hv]
      have h4 := norm_sub_norm_le (f z) v
      rw [hv] at h4
      linarith [not_le.1 h2]

/-- A vector of `L²(D, E)` that is fixed by `L` gives a bounded map on `Z` that is equivariant under
`Q` and invariant under `L`, and at almost every point of `D` it is not farther from `v` than `φ`
is. -/
theorem exists_invariant_map [Countable L] [Countable Q] (h : StrictCoupling L Q m Y D)
    (π : Q →* (E ≃ₗᵢ[ℝ] E)) {φ : Lp E 2 (onDom m D)} (hφ : ∀ l, lpRep h π l φ = φ) {v : E}
    (hv : ‖v‖ = 1) :
    ∃ g : Z → E, StronglyMeasurable g ∧ (∀ (q : Q) (z : Z), g (((1 : L), q) • z) = π q (g z)) ∧
      (∀ (l : L) (z : Z), g ((l, (1 : Q)) • z) = g z) ∧ (∀ z, ‖g z‖ ≤ 2) ∧
      ∀ᵐ d : D ∂onDom m D, ‖g d - v‖ ≤ ‖φ d - v‖ := by
  obtain ⟨g, hgm, hgq, hgl, hgb, hg⟩ := exists_invariant_truncation h.measurable_smul π
    (stronglyMeasurable_spread h.domX π h.measurable_smul h.measX (Lp.stronglyMeasurable φ))
    (spread_smul h.domX π φ)
  refine ⟨g, hgm, hgq, hgl, hgb, ?_⟩
  have h1 : ∀ᵐ d : D ∂onDom m D, ∀ l : L,
      spread h.domX π φ ((l, (1 : Q)) • (d : Z)) = φ d := by
    rw [ae_all_iff]
    intro l
    have h2 := (moveLp_ae h π l⁻¹ φ).symm
    rw [show moveLp h π l⁻¹ φ = φ from hφ l⁻¹] at h2
    filter_upwards [h2] with d hd
    have h3 : spread h.domX π φ ((l⁻¹⁻¹, (1 : Q)) • (d : Z)) = φ d := hd
    rwa [inv_inv] at h3
  filter_upwards [h1] with d hd
  have h4 := hg d (fun l => (hd l).trans (spread_coe h.domX π φ d).symm) v hv
  rwa [spread_coe] at h4

/-- The integral of such a map over a domain for `L` is fixed by `Q`. -/
theorem apply_setIntegral_eq [Countable L] (h : StrictCoupling L Q m Y D) (π : Q →* (E ≃ₗᵢ[ℝ] E))
    {g : Z → E} (hgq : ∀ (q : Q) (z : Z), g (((1 : L), q) • z) = π q (g z))
    (hgl : ∀ (l : L) (z : Z), g ((l, (1 : Q)) • z) = g z) (q : Q) :
    π q (∫ z in Y, g z ∂m) = ∫ z in Y, g z ∂m := by
  obtain ⟨Y', hY'⟩ : ∃ Y' : Set Z, Y' = (fun z : Z => ((1 : L), q⁻¹) • z) ⁻¹' Y := ⟨_, rfl⟩
  have hpre : (fun z : Z => ((1 : L), q) • z) ⁻¹' Y' = Y := by
    ext z
    rw [hY']
    change ((1 : L), q⁻¹) • ((1 : L), q) • z ∈ Y ↔ z ∈ Y
    rw [smul_smul, Prod.mk_mul_mk, one_mul, inv_mul_cancel, Prod.mk_one_one, one_smul]
  letI : MulAction L Z := MulAction.compHom Z (MonoidHom.inl L Q)
  haveI : MeasurableConstSMul L Z := ⟨fun l => h.measurable_smul (l, 1)⟩
  haveI : SMulInvariantMeasure L Z m :=
    ⟨fun l s hs => (h.mp (l, 1)).measure_preimage hs.nullMeasurableSet⟩
  have h1 : IsFundamentalDomain L Y m := IsFundamentalDomain.mk' h.measY.nullMeasurableSet h.domY
  have h2 : IsFundamentalDomain L Y' m := by
    refine IsFundamentalDomain.mk' ?_ fun z => ?_
    · rw [hY']
      exact (h.measurable_smul _ h.measY).nullMeasurableSet
    · obtain ⟨l, hl, hu⟩ := h.domY (((1 : L), q⁻¹) • z)
      refine ⟨l, ?_, fun l' hl' => hu l' ?_⟩
      · change (l, (1 : Q)) • z ∈ Y'
        rw [hY']
        change ((1 : L), q⁻¹) • (l, (1 : Q)) • z ∈ Y
        rw [← smul_comm_prod]
        exact hl
      · have h3 : (l', (1 : Q)) • z ∈ Y' := hl'
        rw [hY'] at h3
        have h4 : ((1 : L), q⁻¹) • (l', (1 : Q)) • z ∈ Y := h3
        rwa [← smul_comm_prod] at h4
  calc π q (∫ z in Y, g z ∂m) = ∫ z in Y, π q (g z) ∂m :=
        ((π q).toContinuousLinearEquiv.integral_comp_comm g).symm
    _ = ∫ z in Y, g (((1 : L), q) • z) ∂m :=
        integral_congr_ae (ae_of_all _ fun z => (hgq q z).symm)
    _ = ∫ z in (fun z : Z => ((1 : L), q) • z) ⁻¹' Y', g (((1 : L), q) • z) ∂m := by rw [hpre]
    _ = ∫ z in Y', g z ∂m :=
        (h.mp ((1 : L), q)).setIntegral_preimage_emb
          (measurableEmbedding_smul h.measurable_smul ((1 : L), q)) g Y'
    _ = ∫ z in Y, g z ∂m := h2.setIntegral_eq h1 hgl

/-! ### From one domain to the other -/

/-- Let `k` be a function with values in `[0, 9]` that is controlled at `z` by its value at the
point `(1, q) • z` of `D`, for the elements `q` of a finite set. Then its integral over `Y` is
controlled by its integral over `D`. -/
theorem setIntegral_le_of_forall (h : StrictCoupling L Q m Y D) (F : Finset Q) {k : Z → ℝ}
    (hkm : StronglyMeasurable k) (hk0 : ∀ z, 0 ≤ k z) (hk9 : ∀ z, k z ≤ 9) {c : ℝ} (hc : 0 ≤ c)
    (hk : ∀ q ∈ F, ∀ z, ((1 : L), q) • z ∈ D → k z ≤ c + 2 * k (((1 : L), q) • z)) :
    ∫ z in Y, k z ∂m ≤
      9 * m.real (Y ∩ farSet h F) + c * m.real Y + 2 * F.card * ∫ z in D, k z ∂m := by
  haveI : IsFiniteMeasure (m.restrict Y) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact h.finY.lt_top⟩
  haveI : IsFiniteMeasure (m.restrict D) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact h.finX.lt_top⟩
  have hB := measurableSet_farSet h F
  have hkD : IntegrableOn k D m :=
    Integrable.of_bound hkm.aestronglyMeasurable 9 (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (hk0 z)]
      exact hk9 z)
  have hkI : Integrable (D.indicator k) m := (integrable_indicator_iff h.measX).2 hkD
  have hind : ∀ z, 0 ≤ D.indicator k z := fun z => indicator_nonneg (fun z _ => hk0 z) z
  have i1 : Integrable ((farSet h F).indicator fun _ => (9 : ℝ)) (m.restrict Y) :=
    (integrable_const (9 : ℝ)).indicator hB
  have i2 : Integrable (fun _ : Z => c) (m.restrict Y) := integrable_const c
  have i3 : ∀ q : Q, Integrable (fun z => D.indicator k (((1 : L), q) • z)) m := fun q =>
    (h.mp ((1 : L), q)).integrable_comp_of_integrable hkI
  have i4 : ∀ q ∈ F, Integrable (fun z => 2 * D.indicator k (((1 : L), q) • z)) (m.restrict Y) :=
    fun q _ => ((i3 q).mono_measure Measure.restrict_le_self).const_mul 2
  have i5 : Integrable (fun z => ∑ q ∈ F, 2 * D.indicator k (((1 : L), q) • z)) (m.restrict Y) :=
    integrable_finsetSum F i4
  have i6 : Integrable (fun z => (farSet h F).indicator (fun _ => (9 : ℝ)) z + c)
      (m.restrict Y) := i1.add i2
  have hpt : ∀ z, k z ≤ (farSet h F).indicator (fun _ => (9 : ℝ)) z + c +
      ∑ q ∈ F, 2 * D.indicator k (((1 : L), q) • z) := fun z => by
    have hs0 : ∀ q ∈ F, 0 ≤ 2 * D.indicator k (((1 : L), q) • z) := fun q _ =>
      mul_nonneg zero_le_two (hind _)
    by_cases hz : toDom h.domX z ∈ F
    · obtain ⟨q, hq, hqD⟩ : ∃ q ∈ F, ((1 : L), q) • z ∈ D := ⟨_, hz, toDom_mem h.domX z⟩
      have h1 : 2 * D.indicator k (((1 : L), q) • z) ≤
        ∑ q ∈ F, 2 * D.indicator k (((1 : L), q) • z) :=
        Finset.single_le_sum (f := fun q => 2 * D.indicator k (((1 : L), q) • z)) hs0 hq
      rw [indicator_of_mem hqD] at h1
      have h2 : 0 ≤ (farSet h F).indicator (fun _ => (9 : ℝ)) z :=
        indicator_nonneg (fun _ _ => by norm_num) z
      have h3 := hk q hq z hqD
      linarith
    · have h1 : z ∈ farSet h F := hz
      have h2 := Finset.sum_nonneg hs0
      rw [indicator_of_mem h1]
      linarith [hk9 z]
  have j3 : ∀ q : Q, ∫ z in Y, 2 * D.indicator k (((1 : L), q) • z) ∂m ≤
      2 * ∫ z in D, k z ∂m := fun q =>
    calc ∫ z in Y, 2 * D.indicator k (((1 : L), q) • z) ∂m
        = 2 * ∫ z in Y, D.indicator k (((1 : L), q) • z) ∂m := integral_const_mul _ _
      _ ≤ 2 * ∫ z, D.indicator k (((1 : L), q) • z) ∂m :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral (i3 q) (ae_of_all _ fun z => hind _))
          zero_le_two
      _ = 2 * ∫ z, D.indicator k z ∂m :=
        congrArg (fun x : ℝ => 2 * x) ((h.mp ((1 : L), q)).integral_comp
          (measurableEmbedding_smul h.measurable_smul ((1 : L), q)) (D.indicator k))
      _ = 2 * ∫ z in D, k z ∂m :=
        congrArg (fun x : ℝ => 2 * x) (integral_indicator h.measX)
  calc ∫ z in Y, k z ∂m
      ≤ ∫ z in Y, ((farSet h F).indicator (fun _ => (9 : ℝ)) z + c +
          ∑ q ∈ F, 2 * D.indicator k (((1 : L), q) • z)) ∂m :=
        integral_mono_of_nonneg (ae_of_all _ hk0) (i6.add i5) (ae_of_all _ hpt)
    _ = 9 * m.real (Y ∩ farSet h F) + c * m.real Y +
          ∑ q ∈ F, ∫ z in Y, 2 * D.indicator k (((1 : L), q) • z) ∂m := by
        rw [integral_add i6 i5, integral_add i1 i2, integral_finsetSum F i4,
          integral_indicator_const _ hB, measureReal_restrict_apply hB, setIntegral_const,
          smul_eq_mul, smul_eq_mul, inter_comm]
        ring
    _ ≤ 9 * m.real (Y ∩ farSet h F) + c * m.real Y + ∑ _q ∈ F, 2 * ∫ z in D, k z ∂m :=
        add_le_add le_rfl (Finset.sum_le_sum fun q _ => j3 q)
    _ = 9 * m.real (Y ∩ farSet h F) + c * m.real Y + 2 * F.card * ∫ z in D, k z ∂m := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- An equivariant bounded map that is close to `v` on `D` is close to `v` on `Y`, if `π` moves `v`
little on a large finite set. -/
theorem setIntegral_sq_le (h : StrictCoupling L Q m Y D) (π : Q →* (E ≃ₗᵢ[ℝ] E)) {g : Z → E}
    (hgm : StronglyMeasurable g) (hgq : ∀ (q : Q) (z : Z), g (((1 : L), q) • z) = π q (g z))
    (hgb : ∀ z, ‖g z‖ ≤ 2) {v : E} (hv : ‖v‖ = 1) (F : Finset Q) {ε : ℝ}
    (hF : ∀ q ∈ F, ‖π q v - v‖ ≤ ε) :
    ∫ z in Y, ‖g z - v‖ ^ 2 ∂m ≤ 9 * m.real (Y ∩ farSet h F) + 2 * ε ^ 2 * m.real Y +
      2 * F.card * ∫ z in D, ‖g z - v‖ ^ 2 ∂m := by
  refine setIntegral_le_of_forall h F (k := fun z => ‖g z - v‖ ^ 2)
    ((hgm.sub stronglyMeasurable_const).norm.pow 2) (fun z => sq_nonneg _) (fun z => ?_)
    (mul_nonneg zero_le_two (sq_nonneg ε)) (fun q hq z _ => ?_)
  · have h1 : ‖g z - v‖ ≤ 3 := by
      have h2 := norm_sub_le (g z) v
      rw [hv] at h2
      linarith [hgb z]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by norm_num)
  · have h1 : ‖g z - v‖ ≤ ‖g (((1 : L), q) • z) - v‖ + ε := by
      have h2 := norm_sub_le_norm_sub_add_norm_sub (π q (g z)) v (π q v)
      rw [← map_sub (π q), (π q).norm_map, norm_sub_rev v] at h2
      rw [hgq]
      exact h2.trans (add_le_add le_rfl (hF q hq))
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖g (((1 : L), q) • z) - v‖ - ε)]

end GroupApproximation.Taut.Kazhdan.Coupling
