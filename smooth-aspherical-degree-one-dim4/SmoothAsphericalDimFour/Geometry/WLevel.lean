/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.Height
public import SmoothAsphericalDimFour.Geometry.Regular

/-!
# `W = h⁻¹(0)` is a regular level set with transverse mirrors

`exists_velocity`: the velocity of the flow keeps the sum of the `τ` and the mirrors and moves `h`
with speed one.  `exists_direction`: at a point of `Θ ∩ P` the sum of the `τ`, a smooth lift of `h`
and the `g` of the mirrors at the point have independent differentials (Proposition `prop:W` (a)).
-/

@[expose] public section

open Set Metric Filter Topology
open scoped BigOperators ContDiff

noncomputable section

namespace SmoothAsphericalDimFour.Geometry

namespace PlaneData

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fintype X] [DecidableEq X] (D : PlaneData E X)
variable {ε R ν t δ : ℝ}

namespace TubeSystem

variable {D} (T : D.TubeSystem ε R ν t δ) {r : ℝ}

/-- **The velocity of the flow.** -/
theorem exists_velocity (hδ : 0 ≤ δ) (hr0 : 0 < r) (hr : 8 * r ≤ T.ρ) (n : X → X → ℤ) {p : E}
    (hp : p ∈ D.Theta ε R ν t 0 r) :
    ∃ V : E, HasDerivAt (fun s => T.flow r s p) V 0 ∧ fderiv ℝ (D.tauSum r) p V = 0 ∧
      (∀ q : Face (D.P1 ε R ν), D.gfun t q p = 0 → D.dm q V = 0) ∧
      ∀ f : E → ℝ, ContDiffAt ℝ ∞ f p → (∀ᶠ p' in 𝓝 p, p' ∈ D.Theta ε R ν t δ r →
        T.height r n p' = (f p' : AddCircle (1 : ℝ))) → fderiv ℝ f p V = 1 := by
  have hρ := T.ρ_pos
  have hr1 : r ≤ T.ρ := by linarith
  have hr1' : r < T.ρ := by linarith
  have hr2 : 2 * r ≤ T.ρ := by linarith
  have hpT : p ∈ D.Theta ε R ν t δ r :=
    ⟨⟨hp.1.1, fun q => le_trans (by linarith) (hp.1.2 q)⟩, hp.2⟩
  set U := D.supp r p with hUd
  have hv := T.norm_val_supp hr1 p
  obtain ⟨hU, -, -⟩ := T.of_near hpT.1 hv
  have hpU : p ∈ T.U U := (T.image U p hpT.1 (by rwa [D.wS_sub_aS_eq])).2.1
  set F : ℝ → E := fun s => T.flowFormula r U (s, p) with hF
  have hFeq : (fun s => T.flow r s p) = F := funext fun s =>
    T.flow_eq_formula hr0 hr1' hpT.1 U hv Finset.Subset.rfl s
  have hFd : DifferentiableAt ℝ F 0 := by
    have h1 : ContDiffAt ℝ ∞ (T.flowFormula r U) (0, p) :=
      (T.contDiffOn_flowFormula hU).contDiffAt
        ((isOpen_univ.prod (T.isOpen U)).mem_nhds ⟨mem_univ _, hpU⟩)
    have h2 : ContDiffAt ℝ ∞ (fun s : ℝ => (s, p)) 0 := contDiffAt_id.prodMk contDiffAt_const
    exact (h1.comp (0 : ℝ) h2).differentiableAt (by simp)
  set V := deriv F 0 with hV
  have hd : HasDerivAt (fun s => T.flow r s p) V 0 := by
    rw [hFeq]
    exact hFd.hasDerivAt
  have h0 : T.flow r 0 p = p := T.flow_zero hr1 hpT.1
  refine ⟨V, hd, ?_, fun q hq => ?_, fun f hf hfe => ?_⟩
  · have e : (fun s => D.tauSum r (T.flow r s p)) = fun _ => D.tauSum r p := by
      funext s
      exact Finset.sum_congr rfl fun u _ => T.tau_flow hr0 hr1 hpT.1 s u
    have h := D.fderiv_tauSum_eq (r := r) hd (d := 0) (by
      rw [e]
      exact hasDerivAt_const _ _)
    rwa [h0] at h
  · have e : (fun s => D.gfun t q (T.flow r s p)) = fun _ => D.gfun t q p := by
      funext s
      exact T.g_flow hr0 hr1 hpT.1 s q (hq ▸ hρ)
    have d1 : HasDerivAt (fun s => D.gfun t q (T.flow r s p)) 0 0 := by
      rw [e]
      exact hasDerivAt_const _ _
    have d2 : HasDerivAt (fun s => D.gfun t q (T.flow r s p)) (-D.dm q V) 0 := by
      have e3 : (fun s => D.gfun t q (T.flow r s p))
          = fun s => D.gfun t q p - D.dm q (T.flow r s p - p) := by
        funext s
        rw [← D.gfun_add, add_sub_cancel]
      rw [e3]
      exact ((D.dm q).hasFDerivAt.comp_hasDerivAt 0 (hd.sub_const p)).const_sub _
    exact neg_eq_zero.1 (d2.unique d1)
  · have hfd : HasDerivAt (fun s => f (T.flow r s p)) (fderiv ℝ f p V) 0 := by
      have h := (hf.differentiableAt (by simp)).hasFDerivAt
      have h' : HasFDerivAt f (fderiv ℝ f p) (T.flow r 0 p) := by rwa [h0]
      exact h'.comp_hasDerivAt 0 hd
    set φ : ℝ → ℝ := fun s => f (T.flow r s p) - s with hφ
    have hφc : ContinuousAt φ 0 := hfd.continuousAt.sub continuousAt_id
    have htend : Tendsto (fun s => T.flow r s p) (𝓝 0) (𝓝 p) := by
      have := hd.continuousAt.tendsto
      rwa [h0] at this
    have hint : ∀ᶠ s in 𝓝 (0 : ℝ), φ s = φ 0 := by
      have h1 := htend.eventually hfe
      have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), |φ s - φ 0| < 1 := by
        have : ContinuousAt (fun s => |φ s - φ 0|) 0 := (hφc.sub continuousAt_const).abs
        refine this.tendsto.eventually_lt_const ?_
        rw [sub_self, abs_zero]
        exact one_pos
      filter_upwards [h1, h2] with s h1 h2
      have e1 : (f (T.flow r s p) : AddCircle (1 : ℝ))
          = (f p : AddCircle (1 : ℝ)) + (s : AddCircle (1 : ℝ)) := by
        rw [← h1 (T.flow_mem_Theta hr0 hr1 hpT s), T.height_flow hr0 hr2 hpT,
          hfe.self_of_nhds hpT]
      have e2 : ((φ s - φ 0 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        have h3 : φ 0 = f p := by simp only [hφ, h0, sub_zero]
        rw [h3, hφ]
        simp only [AddCircle.coe_sub, e1]
        abel
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).1 e2
      rw [zsmul_eq_mul, mul_one] at hk
      rw [← hk] at h2
      have hk0 : k = 0 := by
        have h4 : |k| < 1 := by exact_mod_cast h2
        exact Int.abs_lt_one_iff.1 h4
      rw [hk0, Int.cast_zero] at hk
      linarith
    have d1 : HasDerivAt φ 0 0 := (hasDerivAt_const (0 : ℝ) (φ 0)).congr_of_eventuallyEq hint
    have d2 : HasDerivAt φ (fderiv ℝ f p V - 1) 0 := hfd.sub (hasDerivAt_id 0)
    exact sub_eq_zero.1 (d2.unique d1)

/-- **`Στ`, `h` and the `g` of the mirrors at a point of `W` have independent differentials.** -/
theorem exists_direction (hδ : 0 < δ) (hr0 : 0 < r) (hr : 8 * r ≤ T.ρ) (n : X → X → ℤ)
    (ht : 0 < t) (ht1 : t ≤ 1) (hδt : δ < t ^ (Module.finrank ℝ E + 1))
    (hc : IsCompact (poly (D.P1 ε R ν)))
    (hpt : ∀ S, D.Simp S → ∀ c, D.P1 ε R ν c (D.pt S) < 1)
    (hch : ∀ S, D.Simp S → ∀ x ∈ poly (D.cons ε R ν S),
      (∀ q : Face (D.P1 ε R ν), 0 ≤ D.gfun t q x) →
      (∀ q : Face (D.P1 ε R ν), D.gfun t q x = 0 → ∀ v ∈ S, D.OnPlane v q.1) ∧
        ∀ q q' : Face (D.P1 ε R ν), D.gfun t q x = 0 → D.gfun t q' x = 0 →
          q.1 ⊆ q'.1 ∨ q'.1 ⊆ q.1)
    {p : E} (hp : p ∈ D.Theta ε R ν t 0 r) {f : E → ℝ} (hf : ContDiffAt ℝ ∞ f p)
    (hfe : ∀ᶠ p' in 𝓝 p, p' ∈ D.Theta ε R ν t δ r →
      T.height r n p' = (f p' : AddCircle (1 : ℝ)))
    (a b : ℝ) (c : Face (D.P1 ε R ν) → ℝ) :
    ∃ u : E, fderiv ℝ (D.tauSum r) p u = a ∧ fderiv ℝ f p u = b ∧
      ∀ q, D.gfun t q p = 0 → D.dm q u = c q := by
  have hρ := T.ρ_pos
  have hr1' : r < T.ρ := by linarith
  obtain ⟨V, -, hV1, hV2, hV3⟩ := T.exists_velocity hδ.le hr0 hr n hp
  obtain ⟨u1, h1g, h1t⟩ := T.exists_direction_tau hδ.le hr0 hr1' hp.1 hp.2
  set u1' : E := (a / fderiv ℝ (D.tauSum r) p u1) • u1 with hu1
  obtain ⟨u2, h2g, h2t⟩ := T.exists_direction_g hδ hr0 hr1' ht ht1 hδt hc hpt hch hp.1 c
  set u3 : E := u1' + u2 with hu3
  refine ⟨u3 + (b - fderiv ℝ f p u3) • V, ?_, ?_, fun q hq => ?_⟩
  · rw [map_add, map_smul, hV1, smul_zero, add_zero, hu3, map_add, h2t, add_zero, hu1, map_smul,
      smul_eq_mul, div_mul_cancel₀ _ h1t]
  · rw [map_add, map_smul, hV3 f hf hfe, smul_eq_mul, mul_one, add_sub_cancel]
  · rw [map_add, map_smul, hV2 q hq, smul_zero, add_zero, hu3, map_add, h2g q hq, hu1, map_smul,
      h1g q hq, smul_zero, zero_add]

end TubeSystem

end PlaneData

end SmoothAsphericalDimFour.Geometry
