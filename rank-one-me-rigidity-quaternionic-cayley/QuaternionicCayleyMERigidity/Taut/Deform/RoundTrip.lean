/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Deform.Degree
public import QuaternionicCayleyMERigidity.Taut.Deform.Equivariance
public import QuaternionicCayleyMERigidity.Taut.Minors.Basic
public import QuaternionicCayleyMERigidity.Taut.Minors.Frames
public import QuaternionicCayleyMERigidity.Taut.Minors.LemmaTwo
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The round trip and its deformation: the natural map back has a degree that is not zero

`S` goes from the side `i` to the side `j`, and the natural map `F` of a boundary map `Φ` goes back.
The round trip `F ∘ S` is deformed to the identity by mixing the measures on the boundary. The minors
of order at least 3 of the deformation are bounded by those of `S`, with one constant for all times;
so the degree stays 1, and the degree of `F` is not zero.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Deform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {B : Type*} [MeasurableSpace B] {𝓗 : Space E B}
  {Ω : Type*} [MeasurableSpace Ω]

/-- The deformation of the round trip at the time `s`: it is the identity for `s = 0` and the round
trip for `s = π / 2`. -/
noncomputable def roundTrip (𝓑 : Barycentre 𝓗) (Φ : Ω × B → B) (S : Ω → E → E) (s : ℝ) (ω : Ω)
    (y : E) : E :=
  𝓑.bar (mix 𝓗 (fun b => Φ (ω, b)) (s, y, S ω y))

section Analysis

variable (𝓑 : Barycentre 𝓗) {Φ : Ω × B → B} (S : Ω → E → E)

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace Ω] in
theorem roundTrip_zero (ω : Ω) : roundTrip 𝓑 Φ S 0 ω = fun y => y := by
  funext y
  rw [roundTrip, mix_zero, 𝓑.bar_ν]

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace Ω] in
theorem roundTrip_pi_div_two (ω : Ω) : roundTrip 𝓑 Φ S (Real.pi / 2) ω =
    fun y => natural 𝓑 (fun b => Φ (ω, b)) (S ω y) := by
  funext y
  rw [roundTrip, mix_pi_div_two, natural]

variable {S}

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace Ω] in
theorem contDiff_roundTrip (ha : ∀ ω, Admissible 𝓗 fun b => Φ (ω, b))
    (hS : ∀ ω, ContDiff ℝ 1 (S ω)) (s : ℝ) (ω : Ω) : ContDiff ℝ 1 (roundTrip 𝓑 Φ S s ω) :=
  (𝓑.smooth _ (ha ω).measurable (ha ω).noAtoms).comp
    (contDiff_const.prodMk (contDiff_id.prodMk (hS ω)))

theorem measurable_roundTrip (hΦ : Measurable Φ) (ha : ∀ ω, Admissible 𝓗 fun b => Φ (ω, b))
    (hS : Measurable fun p : Ω × E => S p.1 p.2) (s : ℝ) :
    Measurable fun p : Ω × E => roundTrip 𝓑 Φ S s p.1 p.2 := by
  have h1 : (fun p : Ω × E => roundTrip 𝓑 Φ S s p.1 p.2) =
      (fun x : (ℝ × E × E) × Ω => 𝓑.bar (mix 𝓗 (fun b => Φ (x.2, b)) x.1)) ∘
        fun p : Ω × E => ((s, p.2, S p.1 p.2), p.1) :=
    funext fun _ => rfl
  have h2 : Measurable fun p : Ω × E => ((s, p.2, S p.1 p.2), p.1) :=
    (measurable_const.prodMk (measurable_snd.prodMk hS)).prodMk measurable_fst
  rw [h1]
  exact (measurable_bar_mix 𝓑 hΦ ha).comp h2

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace Ω] in
/-- The Jacobian of the deformation is continuous in the time. -/
theorem continuous_det_roundTrip (ha : ∀ ω, Admissible 𝓗 fun b => Φ (ω, b))
    (hS : ∀ ω, ContDiff ℝ 1 (S ω)) (ω : Ω) (y : E) :
    Continuous fun s => (frameDeriv 𝓗.L (roundTrip 𝓑 Φ S s ω) y).det := by
  have h1 := 𝓑.smooth _ (ha ω).measurable (ha ω).noAtoms
  have h2 : Continuous fun s : ℝ => (s, y, S ω y) := continuous_id.prodMk continuous_const
  have h3 : ∀ s, fderiv ℝ (roundTrip 𝓑 Φ S s ω) y =
      (fderiv ℝ (fun p => 𝓑.bar (mix 𝓗 (fun b => Φ (ω, b)) p)) (s, y, S ω y)).comp
        ((0 : E →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ (S ω) y))) := fun s =>
    fderiv_bar_mix 𝓗 𝓑 (ha ω).measurable (ha ω).noAtoms s (S ω)
      ((hS ω).differentiable one_ne_zero y)
  have h4 : Continuous fun s => fderiv ℝ (roundTrip 𝓑 Φ S s ω) y := by
    simp only [h3]
    exact ((h1.continuous_fderiv one_ne_zero).comp h2).clm_comp continuous_const
  have h5 : Continuous fun s => roundTrip 𝓑 Φ S s ω y := h1.continuous.comp h2
  exact ContinuousLinearMap.continuous_det.comp
    (((𝓗.L_cont.comp h5).clm_comp h4).clm_comp continuous_const)

end Analysis

/-- The bound for the minors of order `k` of the deformation. -/
noncomputable def minorBound (𝓗 : Space E B) (S : Ω → E → E) (k : ℕ) (p : Ω × E) : ℝ :=
  (2 * 𝓗.h) ^ k * 2 ^ (k - 1) *
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * minorNorm j (frameDeriv 𝓗.L (S p.1) p.2)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem integrable_minorBound {ρ : Measure (Ω × E)} {S : Ω → E → E} {k : ℕ}
    (h : ∀ j ≤ k, Integrable (fun p : Ω × E => minorNorm j (frameDeriv 𝓗.L (S p.1) p.2)) ρ) :
    Integrable (minorBound 𝓗 S k) ρ := by
  have h1 : ∀ j ∈ Finset.range (k + 1), Integrable (fun p : Ω × E =>
      (k.choose j : ℝ) * minorNorm j (frameDeriv 𝓗.L (S p.1) p.2)) ρ := fun j hj =>
    (h j (Nat.le_of_lt_succ (Finset.mem_range.1 hj))).const_mul _
  exact (integrable_finsetSum _ h1).const_mul _

/-- A family of differentiable maps with bounded minors has integrable minors. -/
theorem integrable_minorNorm {ρ : Measure (Ω × E)} {Q : Ω → E → E}
    (hQm : Measurable fun p : Ω × E => Q p.1 p.2) (hQ : ∀ ω, ContDiff ℝ 1 (Q ω)) {k : ℕ}
    {g : Ω × E → ℝ} (hg : Integrable g ρ)
    (h : ∀ p : Ω × E, minorNorm k (frameDeriv 𝓗.L (Q p.1) p.2) ≤ g p) :
    Integrable (fun p : Ω × E => minorNorm k (frameDeriv 𝓗.L (Q p.1) p.2)) ρ := by
  refine hg.mono' ((continuous_minorNorm (E := E) (F := E) k).measurable.comp (measurable_frameDeriv 𝓗.L_cont hQm
    fun ω => (hQ ω).differentiable one_ne_zero)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (minorNorm_nonneg _ _)]
  exact h p

omit [MeasurableSpace Ω] in
theorem minorNorm_roundTrip_le (𝓑 : Barycentre 𝓗) {Φ : Ω × B → B} {S : Ω → E → E}
    (ha : ∀ ω, Admissible 𝓗 fun b => Φ (ω, b)) (hS : ∀ ω, ContDiff ℝ 1 (S ω)) (s : ℝ) {k : ℕ}
    (hk : 3 ≤ k) (p : Ω × E) :
    minorNorm k (frameDeriv 𝓗.L (roundTrip 𝓑 Φ S s p.1) p.2) ≤ minorBound 𝓗 S k p :=
  minorNorm_frameDeriv_mix_le 𝓗 𝓑 (deformationBound E E E) (ha p.1).measurable (ha p.1).noAtoms s
    (S p.1) ((hS p.1).differentiable one_ne_zero p.2) hk

/-- The minors of order `k ≥ 3` of a natural map are bounded. -/
theorem minorNorm_natural_le (𝓑 : Barycentre 𝓗) {Ψ : B → B} (hΨ : Admissible 𝓗 Ψ) {k : ℕ}
    (hk : 3 ≤ k) (y : E) : minorNorm k (frameDeriv 𝓗.L (natural 𝓑 Ψ) y) ≤
      (2 * 𝓗.h) ^ k * 2 ^ (k - 1) * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
        minorNorm j (ContinuousLinearMap.id ℝ E) := by
  have h1 : natural 𝓑 Ψ = fun y => 𝓑.bar (mix 𝓗 Ψ (Real.pi / 2, y, y)) :=
    funext fun y => natural_eq 𝓑 Ψ y y
  have h2 : minorNorm k (frameDeriv 𝓗.L (natural 𝓑 Ψ) y) ≤ (2 * 𝓗.h) ^ k * 2 ^ (k - 1) *
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * minorNorm j (frameDeriv 𝓗.L (fun y => y) y) := by
    rw [h1]
    exact minorNorm_frameDeriv_mix_le 𝓗 𝓑 (deformationBound E E E) hΨ.measurable hΨ.noAtoms
      (Real.pi / 2) (fun y => y) differentiableAt_id hk
  rwa [frameDeriv_id] at h2

section Degree

variable {𝓑 : Barycentre 𝓗} {Γ : Type*} [Group Γ] [MulAction Γ E] [MulAction Γ B]
  [MulAction (Γ × Γ) Ω] {m : Measure Ω}

/-- The deformation goes from the side `i` to itself. -/
theorem equivariant_roundTrip (hΓ : IsometricAction 𝓗 𝓑 Γ) {i j : Bool} {Φ : Ω × B → B}
    (ha : ∀ ω, Admissible 𝓗 fun b => Φ (ω, b))
    (hΦ : ∀ γ : Γ × Γ, ∀ᵐ ω ∂m, ∀ᵐ b ∂𝓗.ν 0, Φ (γ • ω, side j γ • b) = side i γ • Φ (ω, b))
    {S : Ω → E → E} (hS : Equivariant (Γ := Γ) m i j S) (s : ℝ) :
    Equivariant (Γ := Γ) m i i (roundTrip 𝓑 Φ S s) := by
  intro γ
  filter_upwards [hΦ γ, hS γ] with ω h1 h2 y
  rw [roundTrip, roundTrip, h2 y]
  exact bar_mix_smul hΓ (ha ω) (ha (γ • ω)).measurable (side i γ) (side j γ) h1 s y (S ω y)

/-- The natural maps of an equivariant family of boundary maps are equivariant. -/
theorem equivariant_natural (hΓ : IsometricAction 𝓗 𝓑 Γ) {i j : Bool} {Φ : Ω × B → B}
    (ha : ∀ ω, Admissible 𝓗 fun b => Φ (ω, b))
    (hΦ : ∀ γ : Γ × Γ, ∀ᵐ ω ∂m, ∀ᵐ b ∂𝓗.ν 0, Φ (γ • ω, side j γ • b) = side i γ • Φ (ω, b)) :
    Equivariant (Γ := Γ) m j i fun ω => natural 𝓑 fun b => Φ (ω, b) := by
  intro γ
  filter_upwards [hΦ γ] with ω h1 y
  exact natural_smul hΓ (ha ω) (ha (γ • ω)).measurable (side i γ) (side j γ) h1 y

/-- The Jacobian of an equivariant family of maps is invariant. -/
theorem invariant_det (hΓ : IsometricAction 𝓗 𝓑 Γ) {i j : Bool} {F : Ω → E → E}
    (hF : ∀ ω, ContDiff ℝ 1 (F ω)) (hFe : Equivariant (Γ := Γ) m j i F) :
    Invariant (Γ := Γ) m j fun p => (frameDeriv 𝓗.L (F p.1) p.2).det := by
  intro γ
  filter_upwards [hFe γ] with ω h1 y
  exact det_frameDeriv_smul hΓ ((hF ω).differentiable one_ne_zero)
    ((hF (γ • ω)).differentiable one_ne_zero) (side i γ) (side j γ) h1 y

/-- **The natural map back has a degree that is not zero.** `S` goes from the side `i` to the side `j`
and has integrable minors, and `Φ` is a boundary map from the side `j` to the side `i`. The
hypotheses `hself` and `hSd` are Lemma 4: the maps have a degree. -/
theorem natural_degree_ne_zero (hN : 4 ≤ Module.finrank ℝ E) (hΓ : IsometricAction 𝓗 𝓑 Γ)
    {i j : Bool} {ρ₁ ρ₂ : Measure (Ω × E)} [IsFiniteMeasure ρ₁] (hρ : ρ₁ ≠ 0) {Φ : Ω × B → B}
    (hΦm : Measurable Φ) (ha : ∀ ω, Admissible 𝓗 fun b => Φ (ω, b))
    (hΦ : ∀ γ : Γ × Γ, ∀ᵐ ω ∂m, ∀ᵐ b ∂𝓗.ν 0, Φ (γ • ω, side j γ • b) = side i γ • Φ (ω, b))
    {S : Ω → E → E} (hSm : Measurable fun p : Ω × E => S p.1 p.2)
    (hSc : ∀ ω, ContDiff ℝ 1 (S ω)) (hS : Equivariant (Γ := Γ) m i j S)
    (hSi : ∀ k ≤ Module.finrank ℝ E,
      Integrable (fun p : Ω × E => minorNorm k (frameDeriv 𝓗.L (S p.1) p.2)) ρ₁)
    (hself : ∀ Q : Ω → E → E, (Measurable fun p : Ω × E => Q p.1 p.2) →
      (∀ ω, ContDiff ℝ 1 (Q ω)) → Equivariant (Γ := Γ) m i i Q →
      (∀ k, k = Module.finrank ℝ E - 1 ∨ k = Module.finrank ℝ E →
        Integrable (fun p : Ω × E => minorNorm k (frameDeriv 𝓗.L (Q p.1) p.2)) ρ₁) →
      ∃ d : ℤ, HasDegree ρ₁ ρ₁ (Invariant (Γ := Γ) m i)
        (fun p => (frameDeriv 𝓗.L (Q p.1) p.2).det) Q d)
    (hSd : ∃ d : ℤ, HasDegree ρ₁ ρ₂ (Invariant (Γ := Γ) m j)
      (fun p => (frameDeriv 𝓗.L (S p.1) p.2).det) S d) {d : ℤ}
    (hd : HasDegree ρ₂ ρ₁ (Invariant (Γ := Γ) m i)
      (fun p => (frameDeriv 𝓗.L (natural 𝓑 fun b => Φ (p.1, b)) p.2).det)
      (fun ω => natural 𝓑 fun b => Φ (ω, b)) d) : d ≠ 0 := by
  obtain ⟨dS, hdS⟩ := hSd
  have hFc : ∀ ω, ContDiff ℝ 1 (natural 𝓑 fun b => Φ (ω, b)) := fun ω => contDiff_natural 𝓑 (ha ω)
  have hFm := measurable_natural 𝓑 hΦm ha
  have hQc := contDiff_roundTrip 𝓑 ha hSc
  have hQm := measurable_roundTrip 𝓑 hΦm ha hSm
  have key : dS * d = 1 := by
    refine degree_mul_eq_one hρ (Inv₁ := Invariant (Γ := Γ) m i) (Inv₂ := Invariant (Γ := Γ) m j)
      (fun _ => ae_of_all _ fun _ _ => rfl)
      (fun s p => (frameDeriv 𝓗.L (roundTrip 𝓑 Φ S s p.1) p.2).det) (roundTrip 𝓑 Φ S)
      (minorBound 𝓗 S (Module.finrank ℝ E)) (integrable_minorBound hSi) (fun s => ?_) ?_
      (fun s => ?_) (fun s => ?_) ?_ hdS hd ?_ ⟨1, fun p => ?_⟩ ?_ (Real.pi / 2) ?_
    · exact (ContinuousLinearMap.continuous_det.measurable.comp (measurable_frameDeriv 𝓗.L_cont
        (hQm s) fun ω => (hQc s ω).differentiable one_ne_zero)).aestronglyMeasurable
    · exact ae_of_all _ fun p => continuous_det_roundTrip 𝓑 ha hSc p.1 p.2
    · refine ae_of_all _ fun p => ?_
      have h1 := minorNorm_roundTrip_le 𝓑 ha hSc s (k := Module.finrank ℝ E) (by omega) p
      exact (topMinor E (frameDeriv 𝓗.L (roundTrip 𝓑 Φ S s p.1) p.2)).ge.trans h1
    · refine hself _ (hQm s) (hQc s) (equivariant_roundTrip hΓ ha hΦ hS s) fun k hk => ?_
      exact integrable_minorNorm (hQm s) (hQc s)
        (integrable_minorBound (k := k) fun j hj => hSi j (by omega))
        fun p => minorNorm_roundTrip_le 𝓑 ha hSc s (by omega) p
    · refine ae_of_all _ fun p => ?_
      rw [roundTrip_zero, frameDeriv_id, det_id]
    · exact ContinuousLinearMap.continuous_det.measurable.comp (measurable_frameDeriv
        (Q := fun ω => natural 𝓑 fun b => Φ (ω, b)) 𝓗.L_cont hFm fun ω =>
          (hFc ω).differentiable one_ne_zero)
    · exact (𝓑.jac _ (ha p.1).measurable (ha p.1).noAtoms p.2).1
    · exact invariant_det (F := fun ω => natural 𝓑 fun b => Φ (ω, b)) hΓ hFc
        (equivariant_natural hΓ ha hΦ)
    · refine ae_of_all _ fun p => ?_
      have h1 : (frameDeriv 𝓗.L (roundTrip 𝓑 Φ S (Real.pi / 2) p.1) p.2).det =
          (frameDeriv 𝓗.L (natural 𝓑 fun b => Φ (p.1, b)) (S p.1 p.2)).det *
            (frameDeriv 𝓗.L (S p.1) p.2).det := by
        rw [roundTrip_pi_div_two, frameDeriv_comp 𝓗.L ((hFc p.1).differentiable one_ne_zero _)
          ((hSc p.1).differentiable one_ne_zero _), det_comp]
      exact h1
  intro h
  rw [h, mul_zero] at key
  exact zero_ne_one key

end Degree

end QuaternionicCayleyMERigidity.Lib.Taut.Deform
