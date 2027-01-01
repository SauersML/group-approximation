/-
Copyright (c) 2027 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PercolationDecay.Scale.Arm

/-!
# At a scale where the arm probability is nearly constant

Along a long sequence of vertices at that scale, some vertex is joined to its
assigned quarter face with probability close to one.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped Classical BigOperators
open OAI OAI.CriticalZ3

namespace PercolationDecay

/-- The arm probability at scales near `2 ^ m` is nearly that at `2 ^ m`. -/
def Regular (q : Set.Icc (0 : ℝ) 1) (ε : ℝ) (L m : ℕ) : Prop :=
  L ≤ m ∧ ∀ i ≤ m + L,
    arm_prob q (2 ^ i) ≤ arm_prob q (2 ^ m) * (2 : ℝ) ^ (ε * |(i : ℝ) - m|) ∧
    arm_prob q (2 ^ m) ≤ arm_prob q (2 ^ i) * (2 : ℝ) ^ (ε * |(i : ℝ) - m|)

/-- The decorrelation inequality: what Harris, symmetry and the second moment give. -/
theorem symmetric_bound (q : Set.Icc (0 : ℝ) 1) {ι : Type} [Fintype ι]
    (x : ι → Vertex) (h : ι → ℕ) (Φ : ι → Auto) (hΦ : ∀ i, (Φ i).v 0 = x i)
    {σ : ℝ} (hσ : 0 < σ)
    (hvar : ∑ i, ∑ j, (Pr q (arm (x i) (h i) ∩ arm (x j) (h j))
      - arm_prob q (h i) * arm_prob q (h j)) ≤ σ ^ 2) :
    Pr q (⋂ i, (reach (x i) (h i) ((Φ i).v '' QuarterFace 0 (h i) canonicalFace))ᶜ) ^ 24
      * (∑ i, arm_prob q (h i)) ≤ 24 * σ := by
  set μ := ProductCylinder.law (fun _ : Bond => q) with hμ
  set F : ι → Set Vertex := fun i => (Φ i).v '' QuarterFace 0 (h i) canonicalFace with hF
  set E : ι → Set BondConfig := fun i => (reach (x i) (h i) (F i))ᶜ with hE
  set D := ⋂ i, E i with hD
  set W : ι → Set BondConfig := fun i => arm (x i) (h i) with hW
  set J := univ.biUnion fun i => bonds (x i) (h i) with hJ
  have sub : ∀ i, bonds (x i) (h i) ⊆ J := fun i =>
    subset_biUnion_of_mem (fun i => bonds (x i) (h i)) (mem_univ i)
  have dD : Det J D := Det.iInter fun i => ((det_reach _ _ _).mono (sub i)).compl
  have lD : IsLowerSet D :=
    isLowerSet_iInter fun i => (isUpper_reach _ _ _).compl
  have dW : ∀ i, Det J (W i) := fun i => (det_reach _ _ _).mono (sub i)
  have mW : ∀ i, MeasurableSet (W i) := fun i => measurable_reach _ _ _
  have PW : ∀ i, Pr q (W i) = arm_prob q (h i) := fun i => pr_arm q _ _
  have key : ∀ i, Pr q D ^ 24 * arm_prob q (h i)
      ≤ 24 * (Pr q D * arm_prob q (h i) - Pr q (D ∩ W i)) := by
    intro i
    -- the symmetries that fix `x i` and move the face everywhere
    let g : FaceIndex → Auto := fun k =>
      (Φ i).symm.trans (Auto.ofSigned (faceSymmetry (x i) k))
    have gx : ∀ k, (g k).v (x i) = x i := by
      intro k
      have : (Φ i).symm.v (x i) = 0 := by
        change (Φ i).v.symm (x i) = 0
        rw [← hΦ i, Equiv.symm_apply_apply]
      change (faceSymmetry (x i) k).vertex ((Φ i).symm.v (x i)) = x i
      rw [this, faceSymmetry_zero]
    have gF : ∀ k, (g k).v '' F i = QuarterFace (x i) (h i) k := by
      intro k
      have e : (g k).v '' F i
          = (faceSymmetry (x i) k).vertex '' QuarterFace 0 (h i) canonicalFace := by
        rw [hF, Set.image_image]
        refine Set.image_congr fun y _ => ?_
        change (faceSymmetry (x i) k).vertex ((Φ i).v.symm ((Φ i).v y)) = _
        rw [Equiv.symm_apply_apply]
      rw [e, ← quarterFace_preimage (x i) (h i) k, Set.image_preimage_eq]
      exact (faceSymmetry (x i) k).vertex.surjective
    set G : FaceIndex → Set BondConfig := fun k => (g k).pull ⁻¹' D with hG
    set K := J ∪ univ.biUnion (fun k => J.image (g k).b) with hK
    have dG : ∀ k, Det K (G k) := by
      intro k
      refine ((g k).det_pull dD).mono (Subset.trans ?_ subset_union_right)
      exact subset_biUnion_of_mem (fun k => J.image (g k).b) (mem_univ k)
    have lG : ∀ k, IsLowerSet (G k) := fun k => (g k).lower_pull lD
    have PG : ∀ k, Pr q (G k) = Pr q D := fun k => (g k).pr_pull q dD.measurable
    have dWK : Det K (W i) := (dW i).mono subset_union_left
    have PGW : ∀ k, Pr q (G k ∩ W i) = Pr q (D ∩ W i) := by
      intro k
      have e : G k ∩ W i = (g k).pull ⁻¹' (D ∩ W i) := by
        rw [Set.preimage_inter, hW]
        simp only [Auto.pull_arm, gx, hG]
      rw [e]
      exact (g k).pr_pull q (dD.measurable.inter (mW i))
    set Δ : Set BondConfig → ℝ :=
      fun A => Pr q A * arm_prob q (h i) - Pr q (A ∩ W i) with hΔ
    have Δ0 : ∀ A, Det K A → IsLowerSet A → 0 ≤ Δ A := by
      intro A dA lA
      have := harris_two q K dA dWK.compl lA (isUpper_reach _ _ _).compl
      have c1 : Pr q (W i)ᶜ = 1 - arm_prob q (h i) := by
        unfold Pr
        rw [probReal_compl_eq_one_sub (mW i)]
        exact congrArg _ (PW i)
      have c2 : Pr q (A ∩ (W i)ᶜ) = Pr q A - Pr q (A ∩ W i) := by
        unfold Pr
        rw [← Set.sdiff_eq]
        have := measureReal_inter_add_sdiff (μ := μ) (s := A) (mW i)
        linarith
      rw [c1, c2] at this
      simp only [hΔ]
      nlinarith
    have Δsum : ∀ s : Finset FaceIndex, Δ (⋂ k ∈ s, G k) ≤ ∑ k ∈ s, Δ (G k) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have e : (⋂ k ∈ (∅ : Finset FaceIndex), G k) = Set.univ := by simp
        have u : Pr q Set.univ = 1 := probReal_univ
        rw [e, sum_empty]
        simp only [hΔ, Set.univ_inter, u, one_mul, PW, sub_self, le_refl]
      | insert a s ha ih =>
        rw [sum_insert ha, set_biInter_insert]
        set A := G a
        set B := ⋂ k ∈ s, G k with hB
        have dB : Det K B := fun ω ω' e => by
          simp only [hB, Set.mem_iInter]
          exact forall₂_congr fun k _ => dG k ω ω' e
        have lB : IsLowerSet B := isLowerSet_iInter₂ fun k _ => lG k
        have u := Δ0 (A ∪ B) ((dG a).union dB) ((lG a).union lB)
        have i1 : Pr q (A ∪ B) + Pr q (A ∩ B) = Pr q A + Pr q B :=
          measureReal_union_add_inter dB.measurable
        have i2 : Pr q ((A ∪ B) ∩ W i) + Pr q ((A ∩ B) ∩ W i)
            = Pr q (A ∩ W i) + Pr q (B ∩ W i) := by
          have := measureReal_union_add_inter (μ := μ) (s := A ∩ W i)
            (dB.measurable.inter (mW i))
          rw [← Set.union_inter_distrib_right, ← Set.inter_inter_distrib_right] at this
          exact this
        have : Δ (A ∩ B) ≤ Δ A + Δ B := by
          simp only [hΔ] at u ⊢
          linear_combination u + (arm_prob q (h i)) * i1 - i2
        linarith
    set Dstar := ⋂ k, G k with hDs
    have empty : Dstar ∩ W i = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => ?_
      obtain ⟨y, hy, c⟩ := mem_reach.1 hω.2
      rw [boundary_eq_union_quarterFace, Set.mem_iUnion] at hy
      obtain ⟨k, hk⟩ := hy
      have := Set.mem_iInter.1 hω.1 k
      have : (g k).pull ω ∈ E i := Set.mem_iInter.1 this i
      have e : (g k).pull ⁻¹' E i = (reach (x i) (h i) (QuarterFace (x i) (h i) k))ᶜ := by
        rw [hE, Set.preimage_compl, Auto.pull_reach, gx, gF]
      have : ω ∈ (reach (x i) (h i) (QuarterFace (x i) (h i) k))ᶜ := e ▸ this
      exact this (mem_reach.2 ⟨y, hk, c⟩)
    have har : Pr q D ^ 24 ≤ Pr q Dstar := by
      have := harris_family q K G dG lG
      simp only [PG, prod_const, card_univ] at this
      have c : Fintype.card FaceIndex = 24 := by
        simp [FaceIndex, Fintype.card_prod, Fintype.card_fun]
      rwa [c] at this
    have Ds : Δ Dstar = Pr q Dstar * arm_prob q (h i) := by
      simp only [hΔ, empty]
      have : Pr q ∅ = 0 := measureReal_empty
      rw [this, sub_zero]
    have le := Δsum univ
    have e : (⋂ k ∈ (univ : Finset FaceIndex), G k) = Dstar := by
      rw [hDs]; simp
    rw [e, Ds] at le
    have each : ∀ k, Δ (G k) = Δ D := by
      intro k
      simp only [hΔ, PG, PGW]
    simp only [each, sum_const, card_univ, nsmul_eq_mul] at le
    have c : Fintype.card FaceIndex = 24 := by
      simp [FaceIndex, Fintype.card_prod, Fintype.card_fun]
    rw [c] at le
    have := mul_le_mul_of_nonneg_right har
      (show 0 ≤ arm_prob q (h i) from measureReal_nonneg)
    exact this.trans (le.trans_eq (by norm_num [hΔ]))
  -- the covariance of `D` with the number of arms
  set Y : BondConfig → ℝ := fun ω => ∑ i, (W i).indicator 1 ω with hY
  set m := ∑ i, arm_prob q (h i) with hm
  set d := Pr q D with hd
  have int1 : ∀ A : Set BondConfig, MeasurableSet A →
      Integrable (A.indicator (1 : BondConfig → ℝ)) μ :=
    fun A hA => (integrable_const (1 : ℝ)).indicator hA
  have intA : ∀ A : Set BondConfig, MeasurableSet A →
      ∫ ω, A.indicator (1 : BondConfig → ℝ) ω ∂μ = Pr q A :=
    fun A hA => integral_indicator_one hA
  have iY : Integrable Y μ := integrable_finsetSum _ fun i _ => int1 _ (mW i)
  have EY : ∫ ω, Y ω ∂μ = m := by
    rw [hY, integral_finsetSum _ fun i _ => int1 _ (mW i)]
    exact sum_congr rfl fun i _ => (intA _ (mW i)).trans (PW i)
  have mul_ind : ∀ (A B : Set BondConfig) (ω : BondConfig),
      A.indicator (1 : BondConfig → ℝ) ω * B.indicator 1 ω
        = (A ∩ B).indicator 1 ω := by
    intro A B ω
    rw [Set.inter_indicator_one]
    rfl
  have iDY : Integrable (fun ω => D.indicator 1 ω * Y ω) μ := by
    simp only [hY, mul_sum, mul_ind]
    exact integrable_finsetSum _ fun i _ => int1 _ (dD.measurable.inter (mW i))
  have EDY : ∫ ω, D.indicator 1 ω * Y ω ∂μ = ∑ i, Pr q (D ∩ W i) := by
    simp only [hY, mul_sum, mul_ind]
    rw [integral_finsetSum _ fun i _ => int1 _ (dD.measurable.inter (mW i))]
    exact sum_congr rfl fun i _ => intA _ (dD.measurable.inter (mW i))
  have iYY : Integrable (fun ω => Y ω * Y ω) μ := by
    simp only [hY, sum_mul_sum, mul_ind]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      int1 _ ((mW i).inter (mW j))
  have EYY : ∫ ω, Y ω * Y ω ∂μ = ∑ i, ∑ j, Pr q (W i ∩ W j) := by
    simp only [hY, sum_mul_sum, mul_ind]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      int1 _ ((mW i).inter (mW j))]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => int1 _ ((mW i).inter (mW j))]
    exact sum_congr rfl fun j _ => intA _ ((mW i).inter (mW j))
  have iV : Integrable (fun ω => (Y ω - m) ^ 2) μ := by
    have e : (fun ω => (Y ω - m) ^ 2)
        = fun ω => Y ω * Y ω - (2 * m) * Y ω + m ^ 2 := by
      funext ω; ring
    rw [e]
    exact (iYY.sub (iY.const_mul _)).add (integrable_const _)
  have V : ∫ ω, (Y ω - m) ^ 2 ∂μ ≤ σ ^ 2 := by
    have e : (fun ω => (Y ω - m) ^ 2)
        = fun ω => Y ω * Y ω - (2 * m) * Y ω + m ^ 2 := by
      funext ω; ring
    have s : ∫ ω, (Y ω - m) ^ 2 ∂μ = (∑ i, ∑ j, Pr q (W i ∩ W j)) - m ^ 2 := by
      have a := integral_add (μ := μ) (iYY.sub (iY.const_mul (2 * m)))
        (integrable_const (m ^ 2))
      have b := integral_sub (μ := μ) iYY (iY.const_mul (2 * m))
      simp only [Pi.sub_apply] at a
      rw [e, a, b, integral_const_mul, EY, EYY, integral_const, probReal_univ,
        one_smul]
      ring
    have t : (∑ i, ∑ j, Pr q (W i ∩ W j)) - m ^ 2
        = ∑ i, ∑ j, (Pr q (W i ∩ W j) - arm_prob q (h i) * arm_prob q (h j)) := by
      rw [sq, hm, sum_mul_sum]
      simp only [sum_sub_distrib]
    rw [s, t]
    exact hvar
  have d0 : 0 ≤ d := measureReal_nonneg
  have d1 : d ≤ 1 := measureReal_le_one
  have cov : ∑ i, (d * arm_prob q (h i) - Pr q (D ∩ W i)) ≤ σ := by
    have iD := int1 D dD.measurable
    have e : (fun ω => (d - D.indicator 1 ω) * (Y ω - m))
        = fun ω => d * Y ω - d * m - D.indicator 1 ω * Y ω + m * D.indicator 1 ω := by
      funext ω; ring
    have i1 : Integrable (fun ω => d * Y ω - d * m) μ :=
      (iY.const_mul d).sub (integrable_const _)
    have i2 : Integrable (fun ω => d * Y ω - d * m - D.indicator 1 ω * Y ω) μ :=
      i1.sub iDY
    have iP : Integrable (fun ω => (d - D.indicator 1 ω) * (Y ω - m)) μ := by
      rw [e]
      exact i2.add (iD.const_mul m)
    have val : ∫ ω, (d - D.indicator 1 ω) * (Y ω - m) ∂μ
        = ∑ i, (d * arm_prob q (h i) - Pr q (D ∩ W i)) := by
      rw [e, integral_add i2 (iD.const_mul m), integral_sub i1 iDY,
        integral_sub (iY.const_mul d) (integrable_const _), integral_const_mul,
        integral_const_mul, integral_const, probReal_univ, one_smul, EY, EDY,
        integral_const_mul, intA D dD.measurable, sum_sub_distrib, ← mul_sum, ← hm, ← hd]
      ring
    have pt : ∀ ω, (d - D.indicator 1 ω) * (Y ω - m)
        ≤ σ / 2 + (1 / (2 * σ)) * (Y ω - m) ^ 2 := by
      intro ω
      have b : (d - D.indicator 1 ω) ^ 2 ≤ 1 := by
        by_cases hω : ω ∈ D
        · rw [Set.indicator_of_mem hω, Pi.one_apply]
          nlinarith
        · rw [Set.indicator_of_notMem hω, sub_zero]
          nlinarith
      have : 2 * σ * ((d - D.indicator 1 ω) * (Y ω - m))
          ≤ σ ^ 2 + (Y ω - m) ^ 2 := by
        nlinarith [sq_nonneg (σ * (d - D.indicator 1 ω) - (Y ω - m)),
          mul_le_mul_of_nonneg_left b (sq_nonneg σ)]
      have e2 : σ / 2 + (1 / (2 * σ)) * (Y ω - m) ^ 2
          = (σ ^ 2 + (Y ω - m) ^ 2) / (2 * σ) := by
        field_simp
      rw [e2, le_div_iff₀ (by positivity)]
      linarith
    have mono := integral_mono iP ((integrable_const (σ / 2)).add
      (iV.const_mul (1 / (2 * σ)))) pt
    simp only [Pi.add_apply] at mono
    rw [val, integral_add (integrable_const _) (iV.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul] at mono
    have : 1 / (2 * σ) * ∫ ω, (Y ω - m) ^ 2 ∂μ ≤ σ / 2 := by
      refine (mul_le_mul_of_nonneg_left V (by positivity)).trans_eq ?_
      field_simp
    linarith
  have tot := sum_le_sum fun i (_ : i ∈ univ) => key i
  rw [← mul_sum, ← mul_sum, ← hm] at tot
  exact tot.trans (mul_le_mul_of_nonneg_left cov (by norm_num))

end PercolationDecay
