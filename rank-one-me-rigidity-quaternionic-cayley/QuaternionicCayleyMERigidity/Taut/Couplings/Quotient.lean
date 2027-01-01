/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Couplings.Domain
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# The quotient by one factor, on a fundamental domain

`L × Q` acts on `Z`, and the set `D` meets every orbit of `Q` in exactly one point. Then `D` is a
model of the quotient `Q \ Z`: `rep hD z` is the point of `D` in the orbit of `z`, and `L` acts on
`D` by `quotAct hD`. If `L × Q` preserves a measure on `Z`, then `L` preserves its restriction to
`D`. If `W` is a fundamental domain for `A × Q`, where `A` is a group that acts through `L`, then
`A` has a fundamental domain in `D` that is not larger than `W`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Couplings

variable {L Q Z : Type*} [Group L] [Group Q] [MulAction (L × Q) Z] {D : Set Z}

/-- The element of `Q` that maps `z` into the domain `D`. -/
noncomputable def toDom (hD : ∀ z : Z, ∃! q : Q, ((1 : L), q) • z ∈ D) (z : Z) : Q :=
  (hD z).choose

theorem toDom_mem (hD : ∀ z : Z, ∃! q : Q, ((1 : L), q) • z ∈ D) (z : Z) :
    ((1 : L), toDom hD z) • z ∈ D := (hD z).choose_spec.1

theorem toDom_eq (hD : ∀ z : Z, ∃! q : Q, ((1 : L), q) • z ∈ D) {z : Z} {q : Q}
    (h : ((1 : L), q) • z ∈ D) : toDom hD z = q := ((hD z).choose_spec.2 q h).symm

/-- The point of the domain `D` in the orbit of `z` under `Q`. -/
noncomputable def rep (hD : ∀ z : Z, ∃! q : Q, ((1 : L), q) • z ∈ D) (z : Z) : D :=
  ⟨((1 : L), toDom hD z) • z, toDom_mem hD z⟩

variable (hD : ∀ z : Z, ∃! q : Q, ((1 : L), q) • z ∈ D)

theorem coe_rep (z : Z) : (rep hD z : Z) = ((1 : L), toDom hD z) • z := rfl

theorem toDom_smul_right (q : Q) (z : Z) :
    toDom hD (((1 : L), q) • z) = toDom hD z * q⁻¹ :=
  toDom_eq hD (by
    rw [smul_smul, Prod.mk_mul_mk, mul_one, inv_mul_cancel_right]
    exact toDom_mem hD z)

theorem rep_smul_right (q : Q) (z : Z) : rep hD (((1 : L), q) • z) = rep hD z := by
  apply Subtype.ext
  rw [coe_rep, coe_rep, toDom_smul_right, smul_smul, Prod.mk_mul_mk, mul_one,
    inv_mul_cancel_right]

theorem toDom_coe (d : D) : toDom hD (d : Z) = 1 :=
  toDom_eq hD (by
    rw [Prod.mk_one_one, one_smul]
    exact d.2)

theorem rep_coe (d : D) : rep hD (d : Z) = d := by
  apply Subtype.ext
  rw [coe_rep, toDom_coe, Prod.mk_one_one, one_smul]

theorem rep_smul_rep (g : L × Q) (z : Z) : rep hD (g • (rep hD z : Z)) = rep hD (g • z) := by
  have h : g • (rep hD z : Z) = ((1 : L), g.2 * toDom hD z * g.2⁻¹) • g • z := by
    rw [coe_rep, smul_smul, smul_smul]
    exact congrArg (· • z) (Prod.ext (by simp) (by simp))
  rw [h, rep_smul_right]

theorem rep_smul (l : L) (q : Q) (z : Z) :
    rep hD ((l, q) • z) = rep hD ((l, (1 : Q)) • (rep hD z : Z)) := by
  have h : (l, q) • z = ((1 : L), q) • (l, (1 : Q)) • z := by
    rw [smul_smul, Prod.mk_mul_mk, one_mul, mul_one]
  rw [rep_smul_rep, h, rep_smul_right]

/-- The action of `L` on the domain `D`, as on the quotient of `Z` by `Q`. -/
@[reducible]
noncomputable def quotAct : MulAction L D where
  smul l d := rep hD ((l, (1 : Q)) • (d : Z))
  one_smul d := by
    change rep hD (((1 : L), (1 : Q)) • (d : Z)) = d
    rw [rep_smul_right, rep_coe]
  mul_smul a b d := by
    change rep hD ((a * b, (1 : Q)) • (d : Z)) =
      rep hD ((a, (1 : Q)) • (rep hD ((b, (1 : Q)) • (d : Z)) : Z))
    rw [rep_smul_rep, smul_smul, Prod.mk_mul_mk, mul_one]

theorem image_coe_eq (E : Set D) : ((↑) : D → Z) '' E = rep hD ⁻¹' E ∩ D := by
  ext z
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨?_, d.2⟩
    rwa [mem_preimage, rep_coe]
  · rintro ⟨hz, hzD⟩
    refine ⟨⟨z, hzD⟩, ?_, rfl⟩
    have h := rep_coe hD ⟨z, hzD⟩
    rw [← h]
    exact hz

/-! ### Measurability -/

section Measurable

variable [MeasurableSpace Z] [Countable Q]

theorem measurable_comp_toDom {β : Type*} [MeasurableSpace β]
    (hm : ∀ g : L × Q, Measurable fun z : Z => g • z) (hDm : MeasurableSet D) {F : Q → Z → β}
    (hF : ∀ q, Measurable (F q)) : Measurable fun z => F (toDom hD z) z := by
  intro E hE
  have h : (fun z => F (toDom hD z) z) ⁻¹' E =
      ⋃ q : Q, (fun z => ((1 : L), q) • z) ⁻¹' D ∩ F q ⁻¹' E := by
    ext z
    simp only [mem_preimage, mem_iUnion, mem_inter_iff]
    constructor
    · intro hz
      exact ⟨toDom hD z, toDom_mem hD z, hz⟩
    · rintro ⟨q, hq, hz⟩
      rwa [toDom_eq hD hq]
  rw [h]
  exact MeasurableSet.iUnion fun q => (hm _ hDm).inter (hF q hE)

theorem measurable_rep (hm : ∀ g : L × Q, Measurable fun z : Z => g • z)
    (hDm : MeasurableSet D) : Measurable (rep hD) :=
  (measurable_comp_toDom hD hm hDm (F := fun q z => ((1 : L), q) • z) fun _ => hm _).subtype_mk

theorem measurable_quotAct (hm : ∀ g : L × Q, Measurable fun z : Z => g • z)
    (hDm : MeasurableSet D) (l : L) :
    Measurable fun d : D => rep hD ((l, (1 : Q)) • (d : Z)) :=
  (measurable_rep hD hm hDm).comp ((hm _).comp measurable_subtypeVal)

/-! ### The measure on the quotient -/

variable {M : Measure Z}

/-- `L` preserves the measure on the quotient. -/
theorem map_quotAct (hM : ∀ g : L × Q, MeasurePreserving (fun z : Z => g • z) M M)
    (hDm : MeasurableSet D) (l : L) :
    (M.comap ((↑) : D → Z)).map (fun d : D => rep hD ((l, (1 : Q)) • (d : Z))) =
      M.comap ((↑) : D → Z) := by
  have hm : ∀ g : L × Q, Measurable fun z : Z => g • z := fun g => (hM g).measurable
  refine Measure.ext fun E hE => ?_
  rw [Measure.map_apply (measurable_quotAct hD hm hDm l) hE, comap_subtypeVal_apply hDm,
    comap_subtypeVal_apply hDm]
  have hR : MeasurableSet (rep hD ⁻¹' E) := measurable_rep hD hm hDm hE
  have h1 : ((↑) : D → Z) '' ((fun d : D => rep hD ((l, (1 : Q)) • (d : Z))) ⁻¹' E) =
      (fun z => (l, (1 : Q)) • z) ⁻¹' (rep hD ⁻¹' E) ∩ D := by
    ext z
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨hd, d.2⟩
    · rintro ⟨hz, hzD⟩
      exact ⟨⟨z, hzD⟩, hz, rfl⟩
  rw [h1, image_coe_eq hD E]
  letI : MulAction Q Z := MulAction.compHom Z (MonoidHom.inr L Q)
  have hcomm : ∀ (q : Q) (z : Z),
      (l, (1 : Q)) • ((1 : L), q) • z = ((1 : L), q) • (l, (1 : Q)) • z := fun q z => by
    rw [smul_smul, smul_smul, Prod.mk_mul_mk, Prod.mk_mul_mk, one_mul, mul_one, one_mul, mul_one]
  calc M ((fun z => (l, (1 : Q)) • z) ⁻¹' (rep hD ⁻¹' E) ∩ D)
      = M ((fun z => (l, (1 : Q)) • z) ⁻¹' (rep hD ⁻¹' E) ∩ (fun z => (l, (1 : Q)) • z) ⁻¹' D) := by
        refine measure_inter_domain_eq (K := Q) (fun q => hM (1, q)) hDm (hm _ hDm)
          (Filter.Eventually.of_forall hD) (Filter.Eventually.of_forall fun z => ?_) (hm _ hR)
          fun q => Filter.Eventually.of_forall fun z => ?_
        · obtain ⟨q, hq, hu⟩ := hD ((l, (1 : Q)) • z)
          refine ⟨q, ?_, fun q' hq' => hu q' ?_⟩
          · change (l, (1 : Q)) • ((1 : L), q) • z ∈ D
            rw [hcomm]
            exact hq
          · change (l, (1 : Q)) • ((1 : L), q') • z ∈ D at hq'
            rw [hcomm] at hq'
            exact hq'
        · change rep hD ((l, (1 : Q)) • ((1 : L), q) • z) ∈ E ↔ rep hD ((l, (1 : Q)) • z) ∈ E
          rw [hcomm, rep_smul_right]
    _ = M ((fun z => (l, (1 : Q)) • z) ⁻¹' (rep hD ⁻¹' E ∩ D)) := rfl
    _ = M (rep hD ⁻¹' E ∩ D) := (hM _).measure_preimage (hR.inter hDm).nullMeasurableSet

/-- A set of full measure in the quotient has a preimage of full measure. -/
theorem quasiMeasurePreserving_rep (hM : ∀ g : L × Q, MeasurePreserving (fun z : Z => g • z) M M)
    (hDm : MeasurableSet D) :
    QuasiMeasurePreserving (rep hD) M (M.comap ((↑) : D → Z)) := by
  have hm : ∀ g : L × Q, Measurable fun z : Z => g • z := fun g => (hM g).measurable
  refine ⟨(measurable_rep hD hm hDm).aemeasurable, Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_⟩
  rw [comap_subtypeVal_apply hDm] at h0
  rw [Measure.map_apply (measurable_rep hD hm hDm) hN]
  refine measure_mono_null (t := ⋃ q : Q, (fun z => ((1 : L), q) • z) ⁻¹' (((↑) : D → Z) '' N))
    (fun z hz => mem_iUnion.2 ⟨toDom hD z, rep hD z, hz, rfl⟩) (measure_iUnion_null fun q => ?_)
  rw [(hM _).measure_preimage (hDm.subtype_image hN).nullMeasurableSet, h0]

/-- A fundamental domain for `A × Q` in `Z` gives one for `A` in the quotient by `Q`. -/
theorem exists_domain_quot {A : Type*} [Group A] (i : A →* L)
    (hM : ∀ g : L × Q, MeasurePreserving (fun z : Z => g • z) M M) (hDm : MeasurableSet D)
    {W : Set Z} (hW : MeasurableSet W) (hWfin : M W ≠ ∞)
    (hWd : ∀ z : Z, ∃! p : A × Q, (i p.1, p.2) • z ∈ W) :
    ∃ Y : Set D, MeasurableSet Y ∧ M.comap ((↑) : D → Z) Y ≠ ∞ ∧
      ∀ d : D, ∃! a : A, rep hD ((i a, (1 : Q)) • (d : Z)) ∈ Y := by
  have hm : ∀ g : L × Q, Measurable fun z : Z => g • z := fun g => (hM g).measurable
  have key : ∀ (a : A) (d : D), (∃ q : Q, ((1 : L), q) • (rep hD ((i a, (1 : Q)) • (d : Z)) : Z) ∈ W)
      ↔ ∃ q : Q, (i a, q) • (d : Z) ∈ W := by
    intro a d
    have h : ∀ q : Q, ((1 : L), q) • (rep hD ((i a, (1 : Q)) • (d : Z)) : Z) =
        (i a, q * toDom hD ((i a, (1 : Q)) • (d : Z))) • (d : Z) := fun q => by
      rw [coe_rep, smul_smul, smul_smul, Prod.mk_mul_mk, Prod.mk_mul_mk, one_mul, one_mul, mul_one]
    constructor
    · rintro ⟨q, hq⟩
      rw [h] at hq
      exact ⟨_, hq⟩
    · rintro ⟨q, hq⟩
      refine ⟨q * (toDom hD ((i a, (1 : Q)) • (d : Z)))⁻¹, ?_⟩
      rwa [h, inv_mul_cancel_right]
  refine ⟨{d : D | ∃ q : Q, ((1 : L), q) • (d : Z) ∈ W}, ?_, ?_, fun d => ?_⟩
  · have h : {d : D | ∃ q : Q, ((1 : L), q) • (d : Z) ∈ W} =
        ⋃ q : Q, (fun d : D => ((1 : L), q) • (d : Z)) ⁻¹' W := by
      ext d
      simp only [mem_ofPred_eq, mem_iUnion, mem_preimage]
    rw [h]
    exact MeasurableSet.iUnion fun q => (hm _).comp measurable_subtypeVal hW
  · letI : MulAction Q Z := MulAction.compHom Z (MonoidHom.inr L Q)
    have h2 := measure_eq_tsum_domain (K := Q) (fun q => hM (1, q)) hW hDm
      (Filter.Eventually.of_forall hD)
    refine ne_top_of_le_ne_top hWfin ?_
    rw [comap_subtypeVal_apply hDm, h2]
    refine le_trans (measure_mono ?_) (measure_iUnion_le _)
    rintro _ ⟨d, ⟨q, hq⟩, rfl⟩
    exact mem_iUnion.2 ⟨q, hq, d.2⟩
  · obtain ⟨⟨a, q⟩, h, hu⟩ := hWd d
    refine ⟨a, (key a d).2 ⟨q, h⟩, fun a' h' => ?_⟩
    obtain ⟨q', hq'⟩ := (key a' d).1 h'
    exact congrArg Prod.fst (hu (a', q') hq')

end Measurable

end QuaternionicCayleyMERigidity.Lib.Taut.Couplings
