import GroupApproximation.Taut.Couplings.Strict
import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false

/-!
# The representation induced through a coupling

Let `(Z, m)` be a coupling of the groups `L` and `Q`, and let `D` be a domain that meets every orbit
of `Q` once. Let `π` be a representation of `Q` by isometries of a Hilbert space `E`.

A function `φ : D → E` has exactly one extension to `Z` that is equivariant under `Q`
(`spread`, `eq_spread`). The group `L` commutes with `Q`, so it acts on the equivariant functions by
translation, and hence on the functions on `D` (`move`). This is an action by isometries of the
Hilbert space `L²(D, E)` (`lpRep`). The domain meets every orbit exactly once, so all formulas hold
at every point, and null sets come in only when functions are identified.
-/

open MeasureTheory Set TopologicalSpace
open GroupApproximation.Taut.Couplings
open scoped ENNReal

namespace GroupApproximation.Taut.Kazhdan.Coupling

variable {L Q Z : Type*} [Group L] [Group Q] [MulAction (L × Q) Z] {D : Set Z}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The two groups commute. -/
theorem smul_comm_prod (l : L) (q : Q) (z : Z) :
    (l, (1 : Q)) • ((1 : L), q) • z = ((1 : L), q) • (l, (1 : Q)) • z := by
  rw [smul_smul, smul_smul, Prod.mk_mul_mk, Prod.mk_mul_mk, one_mul, mul_one, one_mul, mul_one]

/-! ### Equivariant extension -/

section Spread

variable (hD : ∀ z : Z, ∃! q : Q, ((1 : L), q) • z ∈ D) (π : Q →* (E ≃ₗᵢ[ℝ] E))

/-- The extension of a function on the domain `D` that is equivariant under `Q`. -/
noncomputable def spread (φ : D → E) (z : Z) : E := π (toDom hD z)⁻¹ (φ (rep hD z))

theorem spread_smul (φ : D → E) (q : Q) (z : Z) :
    spread hD π φ (((1 : L), q) • z) = π q (spread hD π φ z) := by
  rw [spread, spread, toDom_smul_right, rep_smul_right, mul_inv_rev, inv_inv, map_mul]
  rfl

theorem spread_coe (φ : D → E) (d : D) : spread hD π φ (d : Z) = φ d := by
  rw [spread, toDom_coe, rep_coe, inv_one, map_one]
  rfl

theorem norm_spread (φ : D → E) (z : Z) : ‖spread hD π φ z‖ = ‖φ (rep hD z)‖ :=
  (π (toDom hD z)⁻¹).norm_map _

/-- An equivariant function is the extension of its restriction to `D`. -/
theorem eq_spread {f : Z → E} (hf : ∀ (q : Q) (z : Z), f (((1 : L), q) • z) = π q (f z)) (z : Z) :
    f z = spread hD π (fun d => f d) z := by
  change f z = π (toDom hD z)⁻¹ (f (rep hD z : Z))
  rw [coe_rep, hf]
  change f z = (π (toDom hD z)⁻¹ * π (toDom hD z)) (f z)
  rw [← map_mul, inv_mul_cancel, map_one]
  rfl

/-- The action of `L` on the functions on `D`, by translation of their extensions. -/
noncomputable def move (l : L) (φ : D → E) (d : D) : E :=
  spread hD π φ ((l⁻¹, (1 : Q)) • (d : Z))

theorem spread_move (l : L) (φ : D → E) (z : Z) :
    spread hD π (move hD π l φ) z = spread hD π φ ((l⁻¹, (1 : Q)) • z) :=
  (eq_spread hD π (f := fun z => spread hD π φ ((l⁻¹, (1 : Q)) • z)) (fun q z => by
    change spread hD π φ ((l⁻¹, (1 : Q)) • ((1 : L), q) • z) =
      π q (spread hD π φ ((l⁻¹, (1 : Q)) • z))
    rw [smul_comm_prod, spread_smul]) z).symm

theorem move_mul (l l' : L) (φ : D → E) :
    move hD π (l * l') φ = move hD π l (move hD π l' φ) := by
  funext d
  change spread hD π φ (((l * l')⁻¹, (1 : Q)) • (d : Z)) =
    spread hD π (move hD π l' φ) ((l⁻¹, (1 : Q)) • (d : Z))
  rw [spread_move, smul_smul, Prod.mk_mul_mk, mul_inv_rev, one_mul]

theorem move_one (φ : D → E) : move hD π (1 : L) φ = φ := by
  funext d
  change spread hD π φ (((1 : L)⁻¹, (1 : Q)) • (d : Z)) = φ d
  rw [inv_one, Prod.mk_one_one, one_smul, spread_coe]

theorem move_add (l : L) (φ ψ : D → E) :
    move hD π l (φ + ψ) = move hD π l φ + move hD π l ψ :=
  funext fun d => map_add (π (toDom hD ((l⁻¹, (1 : Q)) • (d : Z)))⁻¹)
    (φ (rep hD ((l⁻¹, (1 : Q)) • (d : Z)))) (ψ (rep hD ((l⁻¹, (1 : Q)) • (d : Z))))

theorem move_smul (l : L) (c : ℝ) (φ : D → E) : move hD π l (c • φ) = c • move hD π l φ :=
  funext fun d => map_smul (π (toDom hD ((l⁻¹, (1 : Q)) • (d : Z)))⁻¹) c
    (φ (rep hD ((l⁻¹, (1 : Q)) • (d : Z))))

theorem norm_move (l : L) (φ : D → E) (d : D) :
    ‖move hD π l φ d‖ = ‖φ (rep hD ((l⁻¹, (1 : Q)) • (d : Z)))‖ :=
  norm_spread hD π φ _

variable [MeasurableSpace Z] [Countable Q]

theorem stronglyMeasurable_spread (hm : ∀ g : L × Q, Measurable fun z : Z => g • z)
    (hDm : MeasurableSet D) {φ : D → E} (hφ : StronglyMeasurable φ) :
    StronglyMeasurable (spread hD π φ) := by
  borelize E
  have h1 : ∀ q : Q, StronglyMeasurable fun z => π q⁻¹ (φ (rep hD z)) := fun q =>
    (π q⁻¹).continuous.comp_stronglyMeasurable (hφ.comp_measurable (measurable_rep hD hm hDm))
  refine stronglyMeasurable_iff_measurable_separable.2 ⟨?_, ?_⟩
  · exact measurable_comp_toDom hD hm hDm (F := fun q z => π q⁻¹ (φ (rep hD z)))
      fun q => (h1 q).measurable
  · refine (IsSeparable.iUnion fun q => (h1 q).isSeparable_range).mono ?_
    rintro _ ⟨z, rfl⟩
    exact mem_iUnion.2 ⟨toDom hD z, z, rfl⟩

end Spread

/-! ### The action on square integrable functions -/

section Lp

variable [MeasurableSpace Z] [Countable Q] {m : Measure Z} {Y : Set Z}

/-- The measure of the coupling, on the domain `D`. -/
noncomputable abbrev onDom (m : Measure Z) (D : Set Z) : Measure D := m.comap ((↑) : D → Z)

variable (h : StrictCoupling L Q m Y D) (π : Q →* (E ≃ₗᵢ[ℝ] E))

include h

omit [Countable Q] in
theorem isFiniteMeasure_onDom : IsFiniteMeasure (onDom m D) := by
  refine ⟨?_⟩
  change m.comap ((↑) : D → Z) univ < ∞
  rw [comap_subtype_coe_apply h.measX, image_univ, Subtype.range_coe]
  exact h.finX.lt_top

/-- `L` acts on the domain, as on the quotient by `Q`, and preserves the measure. -/
theorem measurePreserving_quot (l : L) :
    MeasurePreserving (fun d : D => rep h.domX ((l, (1 : Q)) • (d : Z))) (onDom m D) (onDom m D) :=
  ⟨measurable_quotAct h.domX h.measurable_smul h.measX l, map_quotAct h.domX h.mp h.measX l⟩

theorem move_congr {φ ψ : D → E} (hφ : φ =ᵐ[onDom m D] ψ) (l : L) :
    move h.domX π l φ =ᵐ[onDom m D] move h.domX π l ψ := by
  filter_upwards [(measurePreserving_quot h l⁻¹).quasiMeasurePreserving.ae hφ] with d hd
  exact congrArg (π (toDom h.domX ((l⁻¹, (1 : Q)) • (d : Z)))⁻¹) hd

theorem aestronglyMeasurable_move {φ : D → E} (hφ : AEStronglyMeasurable φ (onDom m D)) (l : L) :
    AEStronglyMeasurable (move h.domX π l φ) (onDom m D) :=
  ⟨move h.domX π l (hφ.mk φ),
    (stronglyMeasurable_spread h.domX π h.measurable_smul h.measX
      hφ.stronglyMeasurable_mk).comp_measurable
        ((h.measurable_smul (l⁻¹, 1)).comp measurable_subtype_coe),
    move_congr h π hφ.ae_eq_mk l⟩

theorem memLp_move {φ : D → E} (hφ : MemLp φ 2 (onDom m D)) (l : L) :
    MemLp (move h.domX π l φ) 2 (onDom m D) :=
  (hφ.comp_measurePreserving (measurePreserving_quot h l⁻¹)).of_le
    (aestronglyMeasurable_move h π hφ.1 l)
    (ae_of_all _ fun d => (norm_move h.domX π l φ d).le)

theorem eLpNorm_move {φ : D → E} (hφ : AEStronglyMeasurable φ (onDom m D)) (l : L) :
    eLpNorm (move h.domX π l φ) 2 (onDom m D) = eLpNorm φ 2 (onDom m D) :=
  (eLpNorm_congr_norm_ae (g := φ ∘ fun d : D => rep h.domX ((l⁻¹, (1 : Q)) • (d : Z)))
    (ae_of_all _ fun d => norm_move h.domX π l φ d)).trans
      (eLpNorm_comp_measurePreserving hφ (measurePreserving_quot h l⁻¹))

/-- The action of one element of `L` on `L²(D, E)`. -/
noncomputable def moveLp (l : L) : Lp E 2 (onDom m D) →ₗᵢ[ℝ] Lp E 2 (onDom m D) where
  toFun φ := (memLp_move h π (Lp.memLp φ) l).toLp (move h.domX π l φ)
  map_add' φ ψ :=
    (MemLp.toLp_congr (memLp_move h π (Lp.memLp (φ + ψ)) l)
      ((memLp_move h π (Lp.memLp φ) l).add (memLp_move h π (Lp.memLp ψ) l))
      ((move_congr h π (Lp.coeFn_add φ ψ) l).trans
        (Filter.EventuallyEq.of_eq (move_add h.domX π l φ ψ)))).trans
      (MemLp.toLp_add _ _)
  map_smul' c φ :=
    (MemLp.toLp_congr (memLp_move h π (Lp.memLp (c • φ)) l)
      ((memLp_move h π (Lp.memLp φ) l).const_smul c)
      ((move_congr h π (Lp.coeFn_smul c φ) l).trans
        (Filter.EventuallyEq.of_eq (move_smul h.domX π l c φ)))).trans
      (MemLp.toLp_const_smul c _)
  norm_map' φ := by
    change ‖(memLp_move h π (Lp.memLp φ) l).toLp (move h.domX π l φ)‖ = ‖φ‖
    rw [Lp.norm_toLp, eLpNorm_move h π (Lp.aestronglyMeasurable φ) l, Lp.norm_def]

theorem moveLp_ae (l : L) (φ : Lp E 2 (onDom m D)) :
    ⇑(moveLp h π l φ) =ᵐ[onDom m D] move h.domX π l φ :=
  MemLp.coeFn_toLp (memLp_move h π (Lp.memLp φ) l)

theorem moveLp_mul (l l' : L) (φ : Lp E 2 (onDom m D)) :
    moveLp h π (l * l') φ = moveLp h π l (moveLp h π l' φ) := by
  refine Lp.ext ((moveLp_ae h π (l * l') φ).trans ?_)
  rw [move_mul]
  exact (move_congr h π (moveLp_ae h π l' φ).symm l).trans (moveLp_ae h π l _).symm

theorem moveLp_one (φ : Lp E 2 (onDom m D)) : moveLp h π 1 φ = φ := by
  refine Lp.ext ((moveLp_ae h π 1 φ).trans ?_)
  rw [move_one]

/-- **The representation of `L` on `L²(D, E)`** that is induced from the representation `π` of `Q`
through the coupling. -/
noncomputable def lpRep : L →* (Lp E 2 (onDom m D) ≃ₗᵢ[ℝ] Lp E 2 (onDom m D)) where
  toFun l := LinearIsometryEquiv.ofSurjective (moveLp h π l) fun φ =>
    ⟨moveLp h π l⁻¹ φ, by rw [← moveLp_mul, mul_inv_cancel, moveLp_one]⟩
  map_one' := LinearIsometryEquiv.ext fun φ => moveLp_one h π φ
  map_mul' l l' := LinearIsometryEquiv.ext fun φ => moveLp_mul h π l l' φ

theorem lpRep_apply (l : L) (φ : Lp E 2 (onDom m D)) : lpRep h π l φ = moveLp h π l φ := rfl

end Lp

end GroupApproximation.Taut.Kazhdan.Coupling
