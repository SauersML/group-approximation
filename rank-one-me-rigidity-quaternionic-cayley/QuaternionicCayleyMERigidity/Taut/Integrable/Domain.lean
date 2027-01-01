/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Frame.Coupling
public import QuaternionicCayleyMERigidity.Taut.Integrable.Sections
public import Mathlib.MeasureTheory.Measure.Restrict

/-!
# The action on a fundamental domain

Let `A × B` act on `(Ω, m)`, and let `X` be a fundamental domain of finite measure for `B`. Then `A`
acts on `X`: the point `x` goes to `(a, b) • x`, where `b = ret a x` is the element of `B` that
brings `(a, 1) • x` back to `X`. To have an action everywhere we remove a null set that is invariant
under `A × B`; what remains of `X` is the type `Dom A B X`.

The action preserves the measure (`smulInvariantMeasure_dom`), it is ergodic if the action of `A ×
B` is (`ergodicSMul_dom`), and `ret` is a cocycle (`ret_mul`). These facts are well known; see
A. Furman, *Gromov's measure equivalence and rigidity of higher rank lattices*, Ann. of Math. 150
(1999), Section 3.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Integrable

section Action

variable (A B : Type*) [Group A] [Group B] {Ω : Type*} [MulAction (A × B) Ω]

/-- The points all of whose translates are brought to `X` by exactly one element of `B`. -/
def regularSet (X : Set Ω) : Set Ω := {ω | ∀ g : A × B, ∃! b : B, ((1 : A), b) • g • ω ∈ X}

/-- The regular points of `X`. -/
def Dom (X : Set Ω) : Type _ := ↥(X ∩ regularSet A B X)

variable {A B} {X : Set Ω}

/-- The point of `Ω`. -/
def pt (x : Dom A B X) : Ω := Subtype.val (show ↥(X ∩ regularSet A B X) from x)

/-- A regular point of `X` as a member of the type. -/
def ofMem (ω : Ω) (h : ω ∈ X ∩ regularSet A B X) : Dom A B X :=
  (Subtype.mk ω h : ↥(X ∩ regularSet A B X))

theorem pt_ofMem (ω : Ω) (h : ω ∈ X ∩ regularSet A B X) : pt (ofMem ω h) = ω := rfl

theorem pt_mem (x : Dom A B X) : pt x ∈ X ∩ regularSet A B X :=
  Subtype.property (show ↥(X ∩ regularSet A B X) from x)

theorem pt_injective : Function.Injective (pt : Dom A B X → Ω) := fun _ _ h => Subtype.ext h

theorem range_pt : Set.range (pt : Dom A B X → Ω) = X ∩ regularSet A B X := by
  ext ω
  exact ⟨fun ⟨x, hx⟩ => hx ▸ pt_mem x, fun h => ⟨ofMem ω h, rfl⟩⟩

theorem smul_mem_regularSet (g : A × B) {ω : Ω} (h : ω ∈ regularSet A B X) :
    g • ω ∈ regularSet A B X := fun k => by
  have h1 := h (k * g)
  rw [mul_smul] at h1
  exact h1

theorem existsUnique_ret (a : A) (x : Dom A B X) : ∃! b : B, (a, b) • pt x ∈ X := by
  have h1 := (pt_mem x).2 (a, 1)
  simpa only [smul_smul, Prod.mk_mul_mk, one_mul, mul_one] using h1

/-- The element of `B` that brings `(a, 1) • x` back to `X`. -/
noncomputable def ret (a : A) (x : Dom A B X) : B := (existsUnique_ret a x).exists.choose

theorem ret_mem (a : A) (x : Dom A B X) : (a, ret a x) • pt x ∈ X :=
  (existsUnique_ret a x).exists.choose_spec

theorem eq_ret {a : A} {x : Dom A B X} {b : B} (h : (a, b) • pt x ∈ X) : b = ret a x :=
  (existsUnique_ret a x).unique h (ret_mem a x)

noncomputable instance : SMul A (Dom A B X) :=
  ⟨fun a x => ofMem ((a, ret a x) • pt x) ⟨ret_mem a x, smul_mem_regularSet _ (pt_mem x).2⟩⟩

theorem pt_smul (a : A) (x : Dom A B X) : pt (a • x) = (a, ret a x) • pt x := rfl

theorem mk_one_smul (ω : Ω) : ((1 : A), (1 : B)) • ω = ω := by
  rw [← Prod.one_eq_mk, one_smul]

theorem ret_one (x : Dom A B X) : ret 1 x = 1 := by
  refine (eq_ret ?_).symm
  rw [mk_one_smul]
  exact (pt_mem x).1

/-- The equation of the cocycle. -/
theorem ret_mul (a a' : A) (x : Dom A B X) : ret (a * a') x = ret a (a' • x) * ret a' x := by
  refine (eq_ret ?_).symm
  have h1 := (pt_mem (a • a' • x)).1
  rw [pt_smul, pt_smul, smul_smul, Prod.mk_mul_mk] at h1
  exact h1

noncomputable instance : MulAction A (Dom A B X) where
  one_smul x := pt_injective (by rw [pt_smul, ret_one, mk_one_smul])
  mul_smul a a' x := pt_injective (by
    rw [pt_smul, pt_smul, pt_smul, ret_mul, smul_smul, Prod.mk_mul_mk])

end Action

section Measurable

variable {A B : Type*} [Group A] [Group B] {Ω : Type*} [MeasurableSpace Ω] [MulAction (A × B) Ω]
  {X : Set Ω}

instance : MeasurableSpace (Dom A B X) :=
  inferInstanceAs (MeasurableSpace ↥(X ∩ regularSet A B X))

variable [MeasurableConstSMul (A × B) Ω]

theorem measurableSet_regularSet [Countable A] [Countable B] (hX : MeasurableSet X) :
    MeasurableSet (regularSet A B X) := by
  have h1 : regularSet A B X = {ω | ∀ g : A × B, ∃ b : B, ((1 : A), b) • g • ω ∈ X ∧
      ∀ b' : B, ((1 : A), b') • g • ω ∈ X → b' = b} := rfl
  have h2 : ∀ (g : A × B) (b : B), Measurable fun ω : Ω => ((1 : A), b) • g • ω ∈ X := fun g b =>
    measurableSet_setOf.1 (((measurable_const_smul ((1 : A), b)).comp (measurable_const_smul g)) hX)
  rw [h1]
  exact measurableSet_setOf.2 (Measurable.forall fun g => Measurable.exists fun b =>
    (h2 g b).and (Measurable.forall fun b' => (h2 g b').imp measurable_const))

variable [Countable A] [Countable B]

theorem measurableEmbedding_pt (hX : MeasurableSet X) :
    MeasurableEmbedding (pt : Dom A B X → Ω) :=
  MeasurableEmbedding.subtype_coe (hX.inter (measurableSet_regularSet hX))

theorem hasLevels_ret (hX : MeasurableSet X) (a : A) : HasLevels (ret a : Dom A B X → B) := by
  intro b
  have h1 : {x : Dom A B X | ret a x = b} = pt ⁻¹' ((fun ω : Ω => (a, b) • ω) ⁻¹' X) := by
    ext x
    refine ⟨fun h => ?_, fun h => (eq_ret h).symm⟩
    have h2 : ret a x = b := h
    rw [← h2]
    exact ret_mem a x
  rw [h1]
  exact (measurableEmbedding_pt hX).measurable (measurable_const_smul (a, b) hX)

theorem measurable_move (hX : MeasurableSet X) (a : A) {β : Dom A B X → B} (hβ : HasLevels β) :
    Measurable fun x => (a, β x) • pt x := by
  intro E hE
  have h1 : (fun x => (a, β x) • pt x) ⁻¹' E =
      ⋃ b : B, {x | β x = b} ∩ pt ⁻¹' ((fun ω : Ω => (a, b) • ω) ⁻¹' E) := by
    ext x
    rw [Set.mem_iUnion]
    refine ⟨fun h => ⟨β x, rfl, h⟩, fun ⟨b, hb, h⟩ => ?_⟩
    have h2 : β x = b := hb
    have h3 : (a, b) • pt x ∈ E := h
    rw [← h2] at h3
    exact h3
  rw [h1]
  exact MeasurableSet.iUnion fun b => (hβ b).inter
    ((measurableEmbedding_pt hX).measurable (measurable_const_smul (a, b) hE))

theorem measurableConstSMul_dom (hX : MeasurableSet X) : MeasurableConstSMul A (Dom A B X) :=
  ⟨fun a => (measurableEmbedding_pt hX).measurable_comp_iff.1
    (measurable_move hX a (hasLevels_ret hX a))⟩

/-- The measure of `Ω` on the fundamental domain. -/
noncomputable def domMeasure (A B : Type*) [Group A] [Group B] [MulAction (A × B) Ω] (X : Set Ω)
    (m : Measure Ω) : Measure (Dom A B X) := m.comap pt

theorem domMeasure_apply (hX : MeasurableSet X) (m : Measure Ω) (s : Set (Dom A B X)) :
    domMeasure A B X m s = m (pt '' s) :=
  (measurableEmbedding_pt hX).comap_apply m s

variable {m : Measure Ω} [SMulInvariantMeasure (A × B) Ω m]

/-- If the points of the domain are moved by group elements and stay different, then the measure of
the domain is mapped to the measure of the image. -/
theorem map_move (hX : MeasurableSet X) (a : A) {β : Dom A B X → B} (hβ : HasLevels β)
    (hinj : Function.Injective fun x => (a, β x) • pt x) :
    MeasurableSet (Set.range fun x => (a, β x) • pt x) ∧
      (domMeasure A B X m).map (fun x => (a, β x) • pt x) =
        m.restrict (Set.range fun x => (a, β x) • pt x) := by
  have hpt := measurableEmbedding_pt (A := A) (B := B) hX
  have hΦ := measurable_move hX a hβ
  let F : B → Set Ω := fun b => (fun ω : Ω => (a, b)⁻¹ • ω) ⁻¹' (pt '' {x | β x = b})
  have hF : ∀ b, MeasurableSet (F b) := fun b =>
    measurable_const_smul (a, b)⁻¹ (hpt.measurableSet_image.2 (hβ b))
  have hFx : ∀ {b : B} {y : Ω}, y ∈ F b → ∃ x, β x = b ∧ (a, β x) • pt x = y ∧
      pt x = (a, b)⁻¹ • y := fun {b y} hy => by
    obtain ⟨x, hx, hxy⟩ := hy
    have h1 : β x = b := hx
    have h2 : pt x = (a, b)⁻¹ • y := hxy
    refine ⟨x, h1, ?_, h2⟩
    rw [h1, h2, smul_inv_smul]
  have hxF : ∀ x, (a, β x) • pt x ∈ F (β x) := fun x => by
    have h1 : (a, β x)⁻¹ • (a, β x) • pt x ∈ pt '' {y | β y = β x} :=
      ⟨x, rfl, (inv_smul_smul (a, β x) (pt x)).symm⟩
    exact h1
  have hr : (Set.range fun x => (a, β x) • pt x) = ⋃ b, F b := by
    ext y
    rw [Set.mem_range, Set.mem_iUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      exact ⟨β x, hxF x⟩
    · rintro ⟨b, hy⟩
      obtain ⟨x, _, h1, _⟩ := hFx hy
      exact ⟨x, h1⟩
  have hd : Pairwise (Function.onFun Disjoint F) := by
    intro b b' hbb
    refine Set.disjoint_left.2 fun y hy hy' => hbb ?_
    obtain ⟨x, h1, h2, _⟩ := hFx hy
    obtain ⟨x', h1', h2', _⟩ := hFx hy'
    have h3 : x = x' := hinj (h2.trans h2'.symm)
    rw [← h1, ← h1', h3]
  refine ⟨?_, ?_⟩
  · rw [hr]
    exact MeasurableSet.iUnion hF
  refine Measure.ext fun V hV => ?_
  have h1 : (fun x => (a, β x) • pt x) ⁻¹' V =
      ⋃ b, {x | β x = b} ∩ (fun x => (a, β x) • pt x) ⁻¹' V := by
    ext x
    rw [Set.mem_iUnion]
    exact ⟨fun h => ⟨β x, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
  rw [Measure.map_apply hΦ hV, Measure.restrict_apply hV, hr, Set.inter_iUnion,
    measure_iUnion (fun b b' h => (hd h).mono Set.inter_subset_right Set.inter_subset_right)
      fun b => hV.inter (hF b), h1, measure_iUnion ?_ fun b => (hβ b).inter (hΦ hV)]
  · refine tsum_congr fun b => ?_
    have h2 : V ∩ F b = (fun ω : Ω => (a, b)⁻¹ • ω) ⁻¹'
        (pt '' ({x | β x = b} ∩ (fun x => (a, β x) • pt x) ⁻¹' V)) := by
      ext y
      refine ⟨fun ⟨hy, hyF⟩ => ?_, fun hy => ?_⟩
      · obtain ⟨x, e1, e2, e3⟩ := hFx hyF
        have h3 : (a, β x) • pt x ∈ V := by rw [e2]; exact hy
        exact ⟨x, ⟨e1, h3⟩, e3⟩
      · obtain ⟨x, ⟨e1, e2⟩, e3⟩ := hy
        have h3 : β x = b := e1
        have h4 : pt x = (a, b)⁻¹ • y := e3
        have h5 : (a, β x) • pt x = y := by rw [h3, h4, smul_inv_smul]
        have h6 : (a, β x) • pt x ∈ V := e2
        have h7 := hxF x
        rw [h5] at h6 h7
        rw [h3] at h7
        exact ⟨h6, h7⟩
    rw [domMeasure_apply hX, h2, measure_preimage_smul]
  · intro b b' hbb
    refine Set.disjoint_left.2 fun x hx hx' => hbb ?_
    have h2 : β x = b := hx.1
    have h3 : β x = b' := hx'.1
    exact h2.symm.trans h3

theorem smulInvariantMeasure_dom (hX : MeasurableSet X) :
    SMulInvariantMeasure A (Dom A B X) (domMeasure A B X m) := by
  have hpt := measurableEmbedding_pt (A := A) (B := B) hX
  refine ⟨fun a s hs => ?_⟩
  have hinj : Function.Injective fun x : Dom A B X => (a, ret a x) • pt x := fun x y h =>
    MulAction.injective a (pt_injective h)
  have hrange : (Set.range fun x : Dom A B X => (a, ret a x) • pt x) =
      Set.range (pt : Dom A B X → Ω) := (MulAction.surjective a).range_comp pt
  have h1 := (map_move (m := m) hX a (hasLevels_ret hX a) hinj).2
  have h2 : (domMeasure A B X m).map pt = m.restrict (Set.range (pt : Dom A B X → Ω)) :=
    hpt.map_comap m
  rw [hrange, ← h2] at h1
  have hs' : MeasurableSet (pt '' s) := hpt.measurableSet_image.2 hs
  have h3 := congrArg (fun ν => ν (pt '' s)) h1
  rw [Measure.map_apply (measurable_move hX a (hasLevels_ret hX a)) hs',
    Measure.map_apply hpt.measurable hs', Set.preimage_image_eq s pt_injective] at h3
  rw [← h3]
  congr 1
  ext x
  refine ⟨fun h => ⟨a • x, h, rfl⟩, fun ⟨y, hy, hyx⟩ => ?_⟩
  have h4 : y = a • x := pt_injective hyx
  have h5 : a • x ∈ s := by
    rw [← h4]
    exact hy
  exact h5

/-- The action on the domain is ergodic. -/
theorem ergodicSMul_dom (hX : MeasurableSet X) (he : IsErgodic A B m) :
    ErgodicSMul A (Dom A B X) (domMeasure A B X m) := by
  have hpt := measurableEmbedding_pt (A := A) (B := B) hX
  have := measurableConstSMul_dom (A := A) (B := B) hX
  refine { toSMulInvariantMeasure := smulInvariantMeasure_dom hX
           aeconst_of_forall_preimage_smul_ae_eq := fun {s} hs hinv => ?_ }
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Set (Dom A B X), s₀ = ⋂ a : A, (fun x => a • x) ⁻¹' s := ⟨_, rfl⟩
  have hsm : MeasurableSet s₀ := by
    rw [hs₀]
    exact MeasurableSet.iInter fun a => measurable_const_smul a hs
  have hss : s₀ =ᵐ[domMeasure A B X m] s := by
    have h1 : (⋂ a : A, (fun x : Dom A B X => a • x) ⁻¹' s) =ᵐ[domMeasure A B X m] ⋂ _ : A, s :=
      Filter.EventuallyEq.countable_iInter hinv
    rw [Set.iInter_const] at h1
    rw [hs₀]
    exact h1
  have hsi : ∀ (a : A) (x : Dom A B X), x ∈ s₀ → a • x ∈ s₀ := fun a x hx => by
    rw [hs₀, Set.mem_iInter] at hx ⊢
    intro a'
    have h1 : (a' * a) • x ∈ s := hx (a' * a)
    rw [mul_smul] at h1
    exact h1
  -- the invariant set of `Ω`
  obtain ⟨E, hE⟩ : ∃ E : Set Ω, E = ⋃ b : B, (fun ω : Ω => ((1 : A), b) • ω) ⁻¹' (pt '' s₀) :=
    ⟨_, rfl⟩
  have hmem : ∀ {ω : Ω}, ω ∈ E ↔ ∃ b : B, ∃ x ∈ s₀, pt x = ((1 : A), b) • ω := fun {ω} => by
    rw [hE, Set.mem_iUnion]
    rfl
  have hEm : MeasurableSet E := by
    rw [hE]
    exact MeasurableSet.iUnion fun b => measurable_const_smul ((1 : A), b)
      (hpt.measurableSet_image.2 hsm)
  have hEi : ∀ (g : A × B) (ω : Ω), ω ∈ E → g • ω ∈ E := by
    rintro ⟨a, b'⟩ ω hω
    obtain ⟨b, x, hx, hxω⟩ := hmem.1 hω
    refine hmem.2 ⟨ret a x * b * b'⁻¹, a • x, hsi a x hx, ?_⟩
    rw [pt_smul, hxω, smul_smul, smul_smul, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, one_mul,
      inv_mul_cancel_right]
  have hEi' : ∀ g : A × B, (fun ω : Ω => g • ω) ⁻¹' E = E := fun g => by
    ext ω
    refine ⟨fun h => ?_, hEi g ω⟩
    have h1 := hEi g⁻¹ _ h
    rw [inv_smul_smul] at h1
    exact h1
  rw [Filter.eventuallyEmptyOrUniv_iff]
  rcases he E hEm hEi' with h0 | h0
  · refine Or.inr ?_
    have h1 : domMeasure A B X m s = 0 := by
      rw [← measure_congr hss, domMeasure_apply hX]
      refine measure_mono_null ?_ h0
      rintro _ ⟨x, hx, rfl⟩
      exact hmem.2 ⟨1, x, hx, (mk_one_smul _).symm⟩
    exact measure_eq_zero_iff_ae_notMem.1 h1
  · refine Or.inl ?_
    have h1 : domMeasure A B X m s₀ᶜ = 0 := by
      rw [domMeasure_apply hX]
      refine measure_mono_null ?_ h0
      rintro _ ⟨x, hx, rfl⟩ hxE
      obtain ⟨b, y, hy, hyx⟩ := hmem.1 hxE
      have h2 : b = 1 := by
        rw [← ret_one x]
        refine eq_ret ?_
        rw [← hyx]
        exact (pt_mem y).1
      rw [h2, mk_one_smul] at hyx
      have h3 : y = x := pt_injective hyx
      rw [h3] at hy
      exact hx hy
    have h2 : ∀ᵐ x ∂domMeasure A B X m, x ∈ s₀ := mem_ae_iff.2 h1
    filter_upwards [h2, hss.mem_iff] with x h3 h4
    exact h4.1 h3

theorem ae_mem_regularSet (hX : IsRightDomain A B m X) : ∀ᵐ ω ∂m, ω ∈ regularSet A B X :=
  ae_all_iff.2 fun g => (measurePreserving_smul g m).quasiMeasurePreserving.ae hX.existsUnique

omit [SMulInvariantMeasure (A × B) Ω m] in
theorem domMeasure_univ_ne_top (hX : IsRightDomain A B m X) :
    domMeasure A B X m Set.univ ≠ ∞ := by
  rw [domMeasure_apply hX.measurableSet, Set.image_univ, range_pt]
  exact ne_top_of_le_ne_top hX.measure_ne_top (measure_mono Set.inter_subset_left)

theorem domMeasure_univ_ne_zero (hX : IsRightDomain A B m X) (hm : m ≠ 0) :
    domMeasure A B X m Set.univ ≠ 0 := by
  intro h
  rw [domMeasure_apply hX.measurableSet, Set.image_univ, range_pt] at h
  have h1 : m (⋃ b : B, (fun ω : Ω => ((1 : A), b) • ω) ⁻¹' (X ∩ regularSet A B X)) = 0 :=
    measure_iUnion_null_iff.2 fun b => by rw [measure_preimage_smul, h]
  have h2 : ∀ᵐ ω ∂m, ω ∉ ⋃ b : B, (fun ω : Ω => ((1 : A), b) • ω) ⁻¹' (X ∩ regularSet A B X) :=
    measure_eq_zero_iff_ae_notMem.1 h1
  have h3 : ∀ᵐ _ω ∂m, False := by
    filter_upwards [h2, ae_mem_regularSet hX] with ω h4 h5
    obtain ⟨b, hb, _⟩ := h5 1
    simp only [one_smul] at hb
    exact h4 (Set.mem_iUnion.2 ⟨b, hb, smul_mem_regularSet _ h5⟩)
  rw [ae_iff] at h3
  simp only [not_false_eq_true, Set.setOf_true] at h3
  exact hm (Measure.measure_univ_eq_zero.1 h3)

end Measurable

end QuaternionicCayleyMERigidity.Lib.Taut.Integrable
