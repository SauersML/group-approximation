/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Mix

/-!
# A Poisson process cut into unit squares

The contents of the unit squares, moved to the square at the origin, are independent and have the
same law. Gluing independent contents of this law therefore gives a Poisson process.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric ProbabilityTheory

namespace ProximityRoutesKPZ
namespace Law

universe u

/-- The square of a point. -/
noncomputable def tileOf (v : ℂ) : ℤ × ℤ := (⌊v.re⌋, ⌊v.im⌋)

/-- The corner of a square. -/
def corner (q : ℤ × ℤ) : ℂ := ⟨q.1, q.2⟩

/-- A unit square. -/
def tile (q : ℤ × ℤ) : Set ℂ := {v | tileOf v = q}

lemma tileOf_sub_corner (v : ℂ) (q : ℤ × ℤ) : tileOf (v - corner q) = tileOf v - q := by
  simp [tileOf, corner, Prod.ext_iff, Int.floor_sub_intCast]

lemma sub_corner_mem (v : ℂ) (q : ℤ × ℤ) : v - corner q ∈ tile 0 ↔ v ∈ tile q := by
  change tileOf (v - corner q) = 0 ↔ tileOf v = q
  rw [tileOf_sub_corner, sub_eq_zero]

lemma measurableSet_tile (q : ℤ × ℤ) : MeasurableSet (tile q) := by
  have m : Measurable tileOf := (Int.measurable_floor.comp Complex.measurable_re).prodMk
    (Int.measurable_floor.comp Complex.measurable_im)
  exact m (measurableSet_singleton q)

/-- The contents of the squares, put together. -/
def glue (c : ℤ × ℤ → Config) : Set ℂ := {v | v - corner (tileOf v) ∈ (c (tileOf v)).1}

/-- The content of a square of the set `V`, moved to the origin. -/
def content (V : Set ℂ) (q : ℤ × ℤ) : Set ℂ := {w | w + corner q ∈ V ∧ w ∈ tile 0}

lemma glue_content {c : ℤ × ℤ → Config} {V : Set ℂ} (h : ∀ q, (c q).1 = content V q) :
    glue c = V := by
  ext v
  change v - corner (tileOf v) ∈ (c (tileOf v)).1 ↔ v ∈ V
  rw [h]
  change v - corner (tileOf v) + corner (tileOf v) ∈ V ∧ _ ↔ _
  rw [sub_add_cancel]
  exact and_iff_left ((sub_corner_mem v _).2 rfl)

lemma ncard_content (V : Set ℂ) (q : ℤ × ℤ) (A : Set ℂ) :
    (content V q ∩ A).ncard = (V ∩ (tile q ∩ (fun v => v - corner q) ⁻¹' A)).ncard := by
  have e : content V q ∩ A = (fun v => v - corner q) '' (V ∩ (tile q ∩
      (fun v => v - corner q) ⁻¹' A)) := by
    ext w
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨w + corner q, ⟨h1, ?_, ?_⟩, add_sub_cancel_right _ _⟩
      · rw [← sub_corner_mem, add_sub_cancel_right]
        exact h2
      · rw [mem_preimage, add_sub_cancel_right]
        exact h3
    · rintro ⟨v, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨⟨?_, (sub_corner_mem v q).2 h2⟩, h3⟩
      rwa [sub_add_cancel]
  rw [e, ncard_image_of_injective _ fun x y e => sub_left_inj.1 e]

lemma bounded_shift {A : Set ℂ} (hA : Bornology.IsBounded A) (q : ℤ × ℤ) :
    Bornology.IsBounded ((fun v => v - corner q) ⁻¹' A) := by
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall 0).1 hA
  refine (isBounded_iff_subset_closedBall (corner q)).2 ⟨R, fun z hz => ?_⟩
  have := hR hz
  rw [mem_closedBall_zero_iff] at this
  rwa [mem_closedBall, dist_eq_norm]

lemma finite_content {V : Set ℂ} (hV : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite) (q : ℤ × ℤ)
    (R : ℝ) : (content V q ∩ closedBall 0 R).Finite := by
  obtain ⟨S, hS⟩ := (isBounded_iff_subset_closedBall 0).1
    (bounded_shift (isBounded_closedBall (x := (0 : ℂ)) (r := R)) q)
  refine Set.Finite.subset ((hV S).image fun v => v - corner q) ?_
  rintro w ⟨⟨h1, -⟩, h3⟩
  refine ⟨w + corner q, ⟨h1, hS ?_⟩, add_sub_cancel_right _ _⟩
  rwa [mem_preimage, add_sub_cancel_right]

/-- The content of a square of a finite-in-discs set, as an element of `Config`. -/
def contentConfig (V : Config) (q : ℤ × ℤ) : Config := ⟨content V.1 q, finite_content V.2 q⟩

lemma measurable_contentConfig (q : ℤ × ℤ) : Measurable fun V => contentConfig V q := by
  refine measurable_comap_iff.2 (Measurable.of_eval fun A => ?_)
  have e : (fun V => counts (contentConfig V q) A)
      = fun V : Config => (V.1 ∩ (tile q ∩ (fun v => v - corner q) ⁻¹' A.1)).ncard := by
    funext V
    exact ncard_content V.1 q A.1
  change Measurable fun V => counts (contentConfig V q) A
  rw [e]
  exact randomPoints.count _ ((measurableSet_tile q).inter
    ((measurable_id.sub_const _) A.2.1)) ((bounded_shift A.2.2.1 q).subset inter_subset_right)

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}
  [IsProbabilityMeasure P]

/-- The law of the content of a square. -/
noncomputable def tileLaw (P : Measure Ω) (h : IsPoissonProcess P ω) : Measure Config :=
  P.map fun a => contentConfig (conf h a) 0

lemma isProbabilityMeasure_tileLaw (h : IsPoissonProcess P ω) :
    IsProbabilityMeasure (tileLaw P h) := by
  have m : Measurable fun a => contentConfig (conf h a) 0 :=
    (measurable_contentConfig 0).comp (measurable_conf h)
  exact ⟨by rw [tileLaw, Measure.map_apply m MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- All squares have the same law. -/
lemma map_content (h : IsPoissonProcess P ω) (q : ℤ × ℤ) :
    P.map (fun a => contentConfig (conf h a) q) = tileLaw P h := by
  have h' := translate h (corner q)
  have e : (fun a => contentConfig (conf h a) q)
      = (fun V => contentConfig V 0) ∘ conf h' := by
    funext a
    refine Subtype.ext ?_
    ext w
    change (w + corner q ∈ ω a ∧ w ∈ tile 0)
      ↔ (w + corner 0 ∈ (fun z => z - corner q) '' ω a ∧ w ∈ tile 0)
    have z : corner 0 = 0 := by
      apply Complex.ext <;> simp [corner]
    rw [z, add_zero]
    refine and_congr_left fun _ => ⟨fun m => ⟨_, m, add_sub_cancel_right _ _⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    rwa [sub_add_cancel]
  have e0 : (fun a => contentConfig (conf h a) 0)
      = (fun V => contentConfig V 0) ∘ conf h := rfl
  unfold tileLaw
  rw [e, e0, ← Measure.map_map (measurable_contentConfig 0) (measurable_conf h'),
    ← Measure.map_map (measurable_contentConfig 0) (measurable_conf h), map_conf_eq h' h]

/-- The contents of the squares are independent. -/
lemma iIndep_content (h : IsPoissonProcess P ω) :
    iIndepFun (fun q a => contentConfig (conf h a) q) P := by
  classical
  have m : ∀ q, Measurable fun a => contentConfig (conf h a) q :=
    fun q => (measurable_contentConfig q).comp (measurable_conf h)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert q₀ s hq ih =>
    intro B hB
    rw [Finset.prod_insert hq, Finset.set_biInter_insert,
      ← ih fun i hi => hB i (Finset.mem_insert_of_mem hi)]
    -- the content of `q₀` is decided inside its square, the others outside
    set X : Ω → (Inside (tile q₀) → ℕ) := fun a A => (ω a ∩ A.1).ncard with hX
    set Y : Ω → (Inside (tile q₀)ᶜ → ℕ) := fun a A => (ω a ∩ A.1).ncard with hY
    have ind : IndepFun X Y P := h.indepFun_counts (tile q₀)
    have inside : MeasurableSet[MeasurableSpace.comap X inferInstance]
        ((fun a => contentConfig (conf h a) q₀) ⁻¹' B q₀) := by
      have : Measurable[MeasurableSpace.comap X inferInstance]
          fun a => contentConfig (conf h a) q₀ := by
        letI : MeasurableSpace Ω := MeasurableSpace.comap X inferInstance
        refine measurable_comap_iff.2 (Measurable.of_eval fun A => ?_)
        have B' : Inside (tile q₀) := ⟨_, (measurableSet_tile q₀).inter
          ((measurable_id.sub_const (corner q₀)) A.2.1),
          (bounded_shift A.2.2.1 q₀).subset inter_subset_right, inter_subset_left⟩
        have e : (fun a => counts (contentConfig (conf h a) q₀) A)
            = fun a => X a ⟨tile q₀ ∩ (fun v => v - corner q₀) ⁻¹' A.1,
              (measurableSet_tile q₀).inter ((measurable_id.sub_const (corner q₀)) A.2.1),
              (bounded_shift A.2.2.1 q₀).subset inter_subset_right, inter_subset_left⟩ := by
          funext a
          exact ncard_content (ω a) q₀ A.1
        change Measurable fun a => counts (contentConfig (conf h a) q₀) A
        rw [e]
        exact (measurable_pi_apply _).comp (comap_measurable X)
      exact this (hB q₀ (Finset.mem_insert_self _ _))
    have outside : MeasurableSet[MeasurableSpace.comap Y inferInstance]
        (⋂ i ∈ s, (fun a => contentConfig (conf h a) i) ⁻¹' B i) := by
      refine Finset.measurableSet_biInter s fun i hi => ?_
      have ne : i ≠ q₀ := fun e => hq (e ▸ hi)
      have : Measurable[MeasurableSpace.comap Y inferInstance]
          fun a => contentConfig (conf h a) i := by
        letI : MeasurableSpace Ω := MeasurableSpace.comap Y inferInstance
        refine measurable_comap_iff.2 (Measurable.of_eval fun A => ?_)
        have sub : tile i ∩ (fun v => v - corner i) ⁻¹' A.1 ⊆ (tile q₀)ᶜ :=
          fun v hv c => ne (hv.1.symm.trans c)
        have e : (fun a => counts (contentConfig (conf h a) i) A)
            = fun a => Y a ⟨tile i ∩ (fun v => v - corner i) ⁻¹' A.1,
              (measurableSet_tile i).inter ((measurable_id.sub_const (corner i)) A.2.1),
              (bounded_shift A.2.2.1 i).subset inter_subset_right, sub⟩ := by
          funext a
          exact ncard_content (ω a) i A.1
        change Measurable fun a => counts (contentConfig (conf h a) i) A
        rw [e]
        exact (measurable_pi_apply _).comp (comap_measurable Y)
      exact this (hB i (Finset.mem_insert_of_mem hi))
    exact (indep_of_indep_of_le_left ((IndepFun_iff_Indep X Y P).1 ind) le_rfl).indepSet_of_measurableSet
      inside outside |>.measure_inter_eq_mul

/-- **Independent contents of the squares give a Poisson process.** -/
theorem isPoisson_glue (h : IsPoissonProcess P ω) :
    IsPoissonProcess (Measure.infinitePi fun _ : ℤ × ℤ => tileLaw P h) glue := by
  have _ := isProbabilityMeasure_tileLaw h
  set X : Ω → ℤ × ℤ → Config := fun a q => contentConfig (conf h a) q with hX
  have Xm : Measurable X := Measurable.of_eval fun q =>
    (measurable_contentConfig q).comp (measurable_conf h)
  have law : P.map X = Measure.infinitePi fun _ : ℤ × ℤ => tileLaw P h := by
    have := (iIndepFun_iff_map_fun_eq_infinitePi_map (P := P)
      (X := fun q a => contentConfig (conf h a) q)
      fun q => (measurable_contentConfig q).comp (measurable_conf h)).1 (iIndep_content h)
    rw [hX, this]
    congr 1
    funext q
    exact map_content h q
  have back : ∀ a, glue (X a) = ω a := fun a => glue_content fun _ => rfl
  -- counts
  have finite : ∀ (c : ℤ × ℤ → Config) (R : ℝ), (glue c ∩ closedBall 0 R).Finite := by
    intro c R
    obtain ⟨N, hN⟩ := exists_nat_ge (R + 1)
    set T : Finset (ℤ × ℤ) := Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N
    have sub : glue c ∩ closedBall 0 R ⊆ ⋃ q ∈ T,
        (fun w => w + corner q) '' ((c q).1 ∩ closedBall 0 (R + ‖corner q‖)) := by
      rintro v ⟨hv, hR⟩
      rw [mem_closedBall_zero_iff] at hR
      have key : ∀ x : ℝ, |x| ≤ R → ⌊x⌋ ∈ Finset.Icc (-(N : ℤ)) N := by
        intro x hx
        rw [abs_le] at hx
        rw [Finset.mem_Icc]
        constructor
        · refine Int.le_floor.2 ?_
          push_cast
          linarith
        · have : (⌊x⌋ : ℝ) ≤ (N : ℝ) := (Int.floor_le x).trans (by linarith)
          exact_mod_cast this
      refine mem_iUnion₂.2 ⟨tileOf v, Finset.mem_product.2
        ⟨key _ ((Complex.abs_re_le_norm v).trans hR), key _ ((Complex.abs_im_le_norm v).trans hR)⟩,
        v - corner (tileOf v), ⟨hv, ?_⟩, sub_add_cancel _ _⟩
      rw [mem_closedBall_zero_iff]
      exact (norm_sub_le _ _).trans (by linarith)
    refine Set.Finite.subset (Set.Finite.biUnion T.finite_toSet fun q _ => ?_) sub
    exact ((c q).2 _).image _
  have count : ∀ A : Set ℂ, MeasurableSet A → Bornology.IsBounded A →
      Measurable fun c => (glue c ∩ A).ncard := by
    intro A hA hAb
    obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall 0).1 hAb
    obtain ⟨N, hN⟩ := exists_nat_ge (R + 1)
    set T : Finset (ℤ × ℤ) := Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N with hT
    have near : ∀ v ∈ A, tileOf v ∈ T := by
      intro v hv
      have nv := mem_closedBall_zero_iff.1 (hR hv)
      have key : ∀ x : ℝ, |x| ≤ R → ⌊x⌋ ∈ Finset.Icc (-(N : ℤ)) N := by
        intro x hx
        rw [abs_le] at hx
        rw [Finset.mem_Icc]
        constructor
        · refine Int.le_floor.2 ?_
          push_cast
          linarith
        · have : (⌊x⌋ : ℝ) ≤ (N : ℝ) := (Int.floor_le x).trans (by linarith)
          exact_mod_cast this
      exact Finset.mem_product.2 ⟨key _ ((Complex.abs_re_le_norm v).trans nv),
        key _ ((Complex.abs_im_le_norm v).trans nv)⟩
    have each : ∀ (c : ℤ × ℤ → Config) (q : ℤ × ℤ),
        ((c q).1 ∩ (tile 0 ∩ (fun w => w + corner q) ⁻¹' A)).ncard
          = (glue c ∩ A ∩ tile q).ncard := by
      intro c q
      rw [← ncard_image_of_injective _ (add_left_injective (corner q))]
      congr 1
      ext v
      constructor
      · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
        have t : tileOf (w + corner q) = q := by
          have := (sub_corner_mem (w + corner q) q).1 (by rwa [add_sub_cancel_right])
          exact this
        refine ⟨⟨?_, h3⟩, t⟩
        change w + corner q - corner (tileOf (w + corner q)) ∈ (c (tileOf (w + corner q))).1
        rw [t, add_sub_cancel_right]
        exact h1
      · rintro ⟨⟨h1, h2⟩, t⟩
        have t' : tileOf v = q := t
        refine ⟨v - corner q, ⟨?_, (sub_corner_mem v q).2 t, ?_⟩, sub_add_cancel _ _⟩
        · rw [← t']
          exact h1
        · rw [mem_preimage, sub_add_cancel]
          exact h2
    have total : (fun c => (glue c ∩ A).ncard)
        = fun c => ∑ q ∈ T, ((c q).1 ∩ (tile 0 ∩ (fun w => w + corner q) ⁻¹' A)).ncard := by
      funext c
      have fin : (glue c ∩ A).Finite :=
        (finite c R).subset (inter_subset_inter_right _ hR)
      have e : glue c ∩ A = ⋃ q ∈ (T : Set (ℤ × ℤ)), glue c ∩ A ∩ tile q := by
        ext v
        simp only [mem_iUnion, exists_prop, SetLike.mem_coe]
        exact ⟨fun hv => ⟨tileOf v, near v hv.2, hv, rfl⟩, fun ⟨_, _, hv, _⟩ => hv⟩
      simp only [each]
      conv_lhs => rw [e]
      rw [Set.Finite.ncard_biUnion T.finite_toSet
        (fun q _ => fin.subset inter_subset_left)
        (fun q _ r _ ne => disjoint_left.2 fun v h1 h2 => ne (h1.2.symm.trans h2.2)),
        finsum_mem_coe_finset]
    rw [total]
    refine Finset.measurable_sum _ fun q _ => ?_
    have bdd : Bornology.IsBounded (tile 0 ∩ (fun w => w + corner q) ⁻¹' A) := by
      refine ((isBounded_iff_subset_closedBall (-corner q)).2 ⟨R, fun z hz => ?_⟩).subset
        inter_subset_right
      have := mem_closedBall_zero_iff.1 (hR hz)
      rwa [mem_closedBall, dist_eq_norm, sub_neg_eq_add]
    exact (randomPoints.count _ ((measurableSet_tile 0).inter
      ((measurable_id.add_const _) hA)) bdd).comp (measurable_pi_apply q)
  refine ⟨finite, count, fun n A hA hAb hd k => ?_⟩
  rw [← h.law n A hA hAb hd k, ← law]
  have Sm : MeasurableSet {c : ℤ × ℤ → Config | ∀ j, (glue c ∩ A j).ncard = k j} := by
    have e : {c : ℤ × ℤ → Config | ∀ j, (glue c ∩ A j).ncard = k j}
        = ⋂ j, (fun c => (glue c ∩ A j).ncard) ⁻¹' {k j} := by
      ext c
      simp
    rw [e]
    exact MeasurableSet.iInter fun j => count _ (hA j) (hAb j) (measurableSet_singleton _)
  rw [Measure.map_apply Xm Sm]
  simp only [preimage_setOf_eq, back]

end Law
end ProximityRoutesKPZ
