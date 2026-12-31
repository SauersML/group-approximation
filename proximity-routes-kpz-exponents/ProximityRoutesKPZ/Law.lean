/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Independence
public import ProximityRoutesKPZ.Measurability

/-!
# The law of a Poisson process

Two Poisson processes of rate `1`, on any two probability spaces, give the same law to every
measurable function of the set of points. In particular expectations do not depend on the space,
and moving the points does not change them.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal

namespace ProximityRoutesKPZ
namespace Law

universe u

/-- The sets of points which are finite in every disc. -/
def Config : Type := {V : Set ℂ // ∀ R : ℝ, (V ∩ closedBall 0 R).Finite}

/-- The numbers of points in all bounded Borel sets. -/
noncomputable def counts (V : Config) (A : Inside univ) : ℕ := (V.1 ∩ A.1).ncard

noncomputable instance : MeasurableSpace Config := MeasurableSpace.comap counts inferInstance

lemma measurable_counts : Measurable counts := comap_measurable _

lemma randomPoints : Meas.RandomPoints fun V : Config => V.1 where
  locFin V R := V.2 R
  count A hA hAb :=
    (measurable_pi_apply (⟨A, hA, hAb, subset_univ _⟩ : Inside univ)).comp measurable_counts

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}

/-- The set of points, as an element of `Config`. -/
def conf (h : IsPoissonProcess P ω) (a : Ω) : Config := ⟨ω a, h.locallyFinite a⟩

lemma measurable_counts_conf (h : IsPoissonProcess P ω) :
    Measurable fun a => counts (conf h a) :=
  Measurable.of_eval fun A => h.measurable_count _ A.2.1 A.2.2.1

lemma measurable_conf (h : IsPoissonProcess P ω) : Measurable (conf h) :=
  measurable_comap_iff.2 (measurable_counts_conf h)

variable {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {ω' : Ω' → Set ℂ}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- The law of finitely many numbers of points is a function of the sets alone. -/
lemma map_fin_eq {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {ω₀ : Ω₀ → Set ℂ} (h₀ : IsPoissonProcess P₀ ω₀) {k : ℕ} (A : Fin k → Set ℂ)
    (hA : ∀ i, MeasurableSet (A i)) (hAb : ∀ i, Bornology.IsBounded (A i)) :
    P₀.map (fun a i => (ω₀ a ∩ A i).ncard)
      = (Measure.pi fun T => poissonMeasure (volume (atom A T)).toReal.toNNReal).map
        fun n i => ∑ T ∈ Finset.univ.filter
          (fun T : {T : Finset (Fin k) // T.Nonempty} => i ∈ T.1), n T := by
  classical
  set g : ({T : Finset (Fin k) // T.Nonempty} → ℕ) → Fin k → ℕ := fun n i =>
    ∑ T ∈ Finset.univ.filter (fun T : {T : Finset (Fin k) // T.Nonempty} => i ∈ T.1), n T with hg
  have hXm : Measurable fun a T => (ω₀ a ∩ atom A T).ncard := Measurable.of_eval fun T =>
    h₀.measurable_count _ (measurableSet_atom A hA T) (isBounded_atom A hAb T)
  have e : (fun a i => (ω₀ a ∩ A i).ncard) = g ∘ fun a T => (ω₀ a ∩ atom A T).ncard := by
    funext a i
    exact ncard_eq_sum_atom A (ω₀ a) i (h₀.finite_inter a (hAb i))
  rw [e, ← Measure.map_map (measurable_of_countable g) hXm,
    h₀.map_counts (atom A) (measurableSet_atom A hA) (isBounded_atom A hAb)
      (pairwise_disjoint_atom A)]

/-- Finitely many numbers of points have the same law for all Poisson processes. -/
lemma map_fin (h : IsPoissonProcess P ω) (h' : IsPoissonProcess P' ω') {k : ℕ} (A : Fin k → Set ℂ)
    (hA : ∀ i, MeasurableSet (A i)) (hAb : ∀ i, Bornology.IsBounded (A i)) :
    P.map (fun a i => (ω a ∩ A i).ncard) = P'.map fun a i => (ω' a ∩ A i).ncard := by
  rw [map_fin_eq h A hA hAb, map_fin_eq h' A hA hAb]

/-- **All Poisson processes of rate `1` have the same law.** -/
theorem map_conf_eq (h : IsPoissonProcess P ω) (h' : IsPoissonProcess P' ω') :
    P.map (conf h) = P'.map (conf h') := by
  have hc : P.map (fun a => counts (conf h a)) = P'.map fun a => counts (conf h' a) := by
    have m := measurable_counts_conf h
    have m' := measurable_counts_conf h'
    have : IsProbabilityMeasure (P.map fun a => counts (conf h a)) :=
      ⟨by rw [Measure.map_apply m MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have : IsProbabilityMeasure (P'.map fun a => counts (conf h' a)) :=
      ⟨by rw [Measure.map_apply m' MeasurableSet.univ, preimage_univ, measure_univ]⟩
    refine IsProjectiveLimit.unique (P := fun I : Finset (Inside (univ : Set ℂ)) =>
      (P.map fun a => counts (conf h a)).map I.restrict) (fun I => rfl) fun I => ?_
    dsimp only
    rw [Measure.map_map (Finset.measurable_restrict I) m',
      Measure.map_map (Finset.measurable_restrict I) m]
    have key := map_fin h' h (fun i => (I.equivFin.symm i).1.1)
      (fun i => (I.equivFin.symm i).1.2.1) (fun i => (I.equivFin.symm i).1.2.2.1)
    set g : (Fin I.card → ℕ) → I → ℕ := fun n A => n (I.equivFin A) with hg
    have hgm : Measurable g := Measurable.of_eval fun A => measurable_pi_apply _
    have e : (fun a (A : I) => (ω a ∩ A.1.1).ncard)
        = g ∘ fun a i => (ω a ∩ (I.equivFin.symm i).1.1).ncard := by
      funext a A
      simp [hg]
    have e' : (fun a (A : I) => (ω' a ∩ A.1.1).ncard)
        = g ∘ fun a i => (ω' a ∩ (I.equivFin.symm i).1.1).ncard := by
      funext a A
      simp [hg]
    have m1 : Measurable fun a i => (ω a ∩ (I.equivFin.symm i).1.1).ncard :=
      Measurable.of_eval fun i =>
        h.measurable_count _ (I.equivFin.symm i).1.2.1 (I.equivFin.symm i).1.2.2.1
    have m1' : Measurable fun a i => (ω' a ∩ (I.equivFin.symm i).1.1).ncard :=
      Measurable.of_eval fun i =>
        h'.measurable_count _ (I.equivFin.symm i).1.2.1 (I.equivFin.symm i).1.2.2.1
    change P'.map (fun a (A : I) => (ω' a ∩ A.1.1).ncard)
      = P.map fun a (A : I) => (ω a ∩ A.1.1).ncard
    rw [e, e', ← Measure.map_map hgm m1', ← Measure.map_map hgm m1, key]
  refine Measure.ext fun s hs => ?_
  obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
  have m : MeasurableSet (counts ⁻¹' t) := measurable_counts ht
  have := congrFun (congrArg DFunLike.coe hc) t
  rw [Measure.map_apply (measurable_counts_conf h) ht,
    Measure.map_apply (measurable_counts_conf h') ht] at this
  rw [Measure.map_apply (measurable_conf h) m, Measure.map_apply (measurable_conf h') m]
  exact this

/-- Expectations of functions of the points do not depend on the process. -/
lemma integral_eq (h : IsPoissonProcess P ω) (h' : IsPoissonProcess P' ω') {F : Config → ℝ}
    (hF : Measurable F) : ∫ a, F (conf h a) ∂P = ∫ a, F (conf h' a) ∂P' := by
  rw [← integral_map (measurable_conf h).aemeasurable hF.aestronglyMeasurable,
    ← integral_map (measurable_conf h').aemeasurable hF.aestronglyMeasurable, map_conf_eq h h']

/-- A moved Poisson process is a Poisson process. -/
lemma translate (h : IsPoissonProcess P ω) (v : ℂ) :
    IsPoissonProcess P fun a => (fun z => z - v) '' ω a := by
  have hcard : ∀ (a : Ω) (A : Set ℂ),
      (((fun z => z - v) '' ω a) ∩ A).ncard = (ω a ∩ (fun z => z - v) ⁻¹' A).ncard := by
    intro a A
    rw [← image_inter_preimage, ncard_image_of_injective _ fun x y e => sub_left_inj.1 e]
  have hm : ∀ A : Set ℂ, MeasurableSet A → MeasurableSet ((fun z => z - v) ⁻¹' A) :=
    fun A hA => (measurable_id.sub_const v) hA
  have hb : ∀ A : Set ℂ, Bornology.IsBounded A →
      Bornology.IsBounded ((fun z => z - v) ⁻¹' A) := by
    intro A hA
    obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall 0).1 hA
    refine (isBounded_iff_subset_closedBall v).2 ⟨R, fun z hz => ?_⟩
    have := hR hz
    rw [mem_closedBall_zero_iff] at this
    rwa [mem_closedBall, dist_eq_norm]
  have hvol : ∀ A : Set ℂ, volume ((fun z => z - v) ⁻¹' A) = volume A := fun A => by
    simp only [sub_eq_add_neg]
    exact measure_preimage_add_right volume (-v) A
  refine ⟨fun a R => ?_, fun A hA hAb => ?_, fun n A hA hAb hd k => ?_⟩
  · have e : ((fun z => z - v) '' ω a) ∩ closedBall 0 R
        = (fun z => z - v) '' (ω a ∩ (fun z => z - v) ⁻¹' closedBall 0 R) :=
      (image_inter_preimage _ _ _).symm
    rw [e]
    refine Set.Finite.image _ ?_
    obtain ⟨S, hS⟩ := (isBounded_iff_subset_closedBall 0).1 (hb _ (isBounded_closedBall
      (x := (0 : ℂ)) (r := R)))
    exact (h.locallyFinite a S).subset (inter_subset_inter_right _ hS)
  · simp only [hcard]
    exact h.measurable_count _ (hm A hA) (hb A hAb)
  · have := h.law n (fun j => (fun z => z - v) ⁻¹' A j) (fun j => hm _ (hA j))
      (fun j => hb _ (hAb j)) (fun i j hij => (hd hij).preimage _) k
    simpa only [hcard, hvol] using this

end Law
end ProximityRoutesKPZ
