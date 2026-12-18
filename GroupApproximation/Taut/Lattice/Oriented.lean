import GroupApproximation.Taut.Lattice.Example
import GroupApproximation.Taut.Lattice.Orientation
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

/-!
# A torsion-free cocompact lattice contains one that preserves the orientation

Over the real numbers an element of the group of the hyperbolic form can reverse the orientation of
hyperbolic space. The Jacobian of a motion has the same sign everywhere, because it has no zero and
the ball is connected, and by the chain rule the signs multiply. So the elements with positive
Jacobian form a subgroup (`orientedGroup`), and the product of two elements outside of it lies in it.

Hence the elements of a torsion-free cocompact lattice `Γ` that preserve the orientation form a
torsion-free cocompact lattice again (`IsUniformLattice.exists_oriented`): if the orbits of `Γ` meet
the compact set `C`, and `s` in `Γ` reverses the orientation, then the orbits of the smaller group
meet `C ∪ s C`. With the arithmetic lattice of `Lattice.Example` this gives a torsion-free
cocompact lattice in `O(n,1)` that preserves the orientation (`exists_orientedUniformLattice_real`).
All of this is standard.
-/

open Topology
open scoped ContDiff

namespace GroupApproximation.Taut

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

/-- The Jacobian of the motion `g` at the point `x` of the ball. -/
noncomputable def ballJac (g : hypGroup K n) (x : V K n) : ℝ :=
  LinearMap.det (dfrac g x : V K n →ₗ[ℝ] V K n)

/-- The chain rule. -/
theorem ballJac_mul (g h : hypGroup K n) {x : V K n} (hx : ‖x‖ < 1) :
    ballJac (g * h) x = ballJac g (frac h x) * ballJac h x := by
  have h1 : HasFDerivAt (fun y : V K n => frac g (frac h y))
      ((dfrac g (frac h x)).comp (dfrac h x)) x :=
    (hasFDerivAt_frac g (norm_frac_lt h hx)).comp x (hasFDerivAt_frac h hx)
  have h2 : (fun y : V K n => frac (g * h) y) =ᶠ[𝓝 x] fun y => frac g (frac h y) := by
    have h3 : ∀ᶠ y : V K n in 𝓝 x, ‖y‖ < 1 := continuous_norm.continuousAt.eventually_lt_const hx
    filter_upwards [h3] with y hy
    exact frac_mul g h hy.le
  have h4 : dfrac (g * h) x = (dfrac g (frac h x)).comp (dfrac h x) :=
    (hasFDerivAt_frac (g * h) hx).unique (h1.congr_of_eventuallyEq h2)
  have h5 : (dfrac (g * h) x : V K n →ₗ[ℝ] V K n) =
      (dfrac g (frac h x) : V K n →ₗ[ℝ] V K n) ∘ₗ (dfrac h x : V K n →ₗ[ℝ] V K n) :=
    LinearMap.ext fun v => congrArg (fun A : V K n →L[ℝ] V K n => A v) h4
  rw [ballJac, h5, LinearMap.det_comp]
  rfl

theorem ballJac_ne_zero (g : hypGroup K n) {x : V K n} (hx : ‖x‖ < 1) : ballJac g x ≠ 0 := by
  intro h
  have h1 : (dfrac g⁻¹ (frac g x) : V K n →ₗ[ℝ] V K n) ∘ₗ (dfrac g x : V K n →ₗ[ℝ] V K n) =
      LinearMap.id :=
    LinearMap.ext fun v => congrArg (fun A : V K n →L[ℝ] V K n => A v) (dfrac_inv_comp g hx)
  have h2 := congrArg LinearMap.det h1
  have h3 : LinearMap.det (dfrac g x : V K n →ₗ[ℝ] V K n) = 0 := h
  rw [LinearMap.det_comp, h3, mul_zero, LinearMap.det_id] at h2
  exact zero_ne_one h2

theorem continuousOn_ballJac (g : hypGroup K n) : ContinuousOn (ballJac g) (Metric.ball 0 1) := by
  have h1 : ContDiffOn ℝ 1 (fun y : V K n => frac g y) (Metric.ball 0 1) :=
    (contDiffOn_frac_ball g).of_le (mod_cast le_top)
  have h2 := ContinuousLinearMap.continuous_det.comp_continuousOn
    (h1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl)
  refine h2.congr fun x hx => ?_
  change ballJac g x = (fderiv ℝ (fun y : V K n => frac g y) x).det
  rw [(hasFDerivAt_frac g (mem_ball_zero_iff.1 hx)).fderiv]
  rfl

/-- A motion preserves the orientation everywhere or reverses it everywhere. -/
theorem ballJac_pos_or_neg (g : hypGroup K n) :
    (∀ x : V K n, ‖x‖ < 1 → 0 < ballJac g x) ∨ ∀ x : V K n, ‖x‖ < 1 → ballJac g x < 0 := by
  by_contra h
  push Not at h
  obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := h
  have h0 : (0 : ℝ) ∈ Set.Icc (ballJac g a) (ballJac g b) := ⟨ha', hb'⟩
  obtain ⟨c, hc, hc'⟩ := (convex_ball (0 : V K n) 1).isPreconnected.intermediate_value
    (mem_ball_zero_iff.2 ha) (mem_ball_zero_iff.2 hb) (continuousOn_ballJac g) h0
  exact ballJac_ne_zero g (mem_ball_zero_iff.1 hc) hc'

theorem ballJac_one_pos {x : V K n} (hx : ‖x‖ < 1) : 0 < ballJac (1 : hypGroup K n) x := by
  rcases ballJac_pos_or_neg (1 : hypGroup K n) with h | h
  · exact h x hx
  · have h1 := ballJac_mul (1 : hypGroup K n) 1 hx
    rw [one_mul (1 : hypGroup K n)] at h1
    have h2 := mul_pos_of_neg_of_neg (h _ (norm_frac_lt 1 hx)) (h x hx)
    rw [← h1] at h2
    exact absurd h2 (h x hx).not_gt

variable (K n) in
/-- The motions that preserve the orientation. -/
def orientedGroup : Subgroup (hypGroup K n) where
  carrier := {g | ∀ x : V K n, ‖x‖ < 1 → 0 < ballJac g x}
  one_mem' := fun _ hx => ballJac_one_pos hx
  mul_mem' := by
    intro g h (hg : ∀ x : V K n, ‖x‖ < 1 → 0 < ballJac g x)
      (hh : ∀ x : V K n, ‖x‖ < 1 → 0 < ballJac h x) x hx
    rw [ballJac_mul g h hx]
    exact mul_pos (hg _ (norm_frac_lt h hx)) (hh x hx)
  inv_mem' := by
    intro g (hg : ∀ x : V K n, ‖x‖ < 1 → 0 < ballJac g x)
    refine (ballJac_pos_or_neg g⁻¹).resolve_right fun h => ?_
    have h0 : ‖(0 : V K n)‖ < 1 := by rw [norm_zero]; exact one_pos
    have h1 := ballJac_mul g⁻¹ g h0
    rw [inv_mul_cancel g] at h1
    have h2 := mul_neg_of_neg_of_pos (h _ (norm_frac_lt g h0)) (hg 0 h0)
    rw [← h1] at h2
    exact h2.not_gt (ballJac_one_pos h0)

theorem mem_orientedGroup {g : hypGroup K n} :
    g ∈ orientedGroup K n ↔ ∀ x : V K n, ‖x‖ < 1 → 0 < ballJac g x := Iff.rfl

/-- The product of two motions that reverse the orientation preserves it. -/
theorem mul_mem_orientedGroup {g h : hypGroup K n} (hg : g ∉ orientedGroup K n)
    (hh : h ∉ orientedGroup K n) : g * h ∈ orientedGroup K n := by
  have hg' := (ballJac_pos_or_neg g).resolve_left hg
  have hh' := (ballJac_pos_or_neg h).resolve_left hh
  refine mem_orientedGroup.2 fun x hx => ?_
  rw [ballJac_mul g h hx]
  exact mul_pos_of_neg_of_neg (hg' _ (norm_frac_lt h hx)) (hh' x hx)

/-- **A torsion-free cocompact lattice contains one that preserves the orientation.** -/
theorem IsUniformLattice.exists_oriented {Γ : Subgroup (hypGroup K n)} (hΓ : IsUniformLattice Γ) :
    ∃ Γ' : Subgroup (hypGroup K n), Γ' ≤ Γ ∧ IsUniformLattice Γ' ∧
      OrientedInChart Γ' (Hyp.val : Hyp K n → V K n) := by
  refine ⟨Γ ⊓ orientedGroup K n, inf_le_left, ⟨?_, ?_, ?_⟩, fun g => ?_⟩
  · haveI := hΓ.discrete
    let f : ↥(Γ ⊓ orientedGroup K n) → Γ := fun g => ⟨g, (Subgroup.mem_inf.1 g.2).1⟩
    have hf : Continuous f := continuous_subtype_val.subtype_mk _
    exact DiscreteTopology.of_continuous_injective hf fun a b h =>
      Subtype.ext (congrArg (fun z : Γ => (z : hypGroup K n)) h)
  · exact fun g hg => hΓ.torsionFree g (Subgroup.mem_inf.1 hg).1
  · obtain ⟨C, hC, hcov⟩ := hΓ.cocompact
    by_cases h : ∀ s ∈ Γ, s ∈ orientedGroup K n
    · refine ⟨C, hC, fun y => ?_⟩
      obtain ⟨g, hg, hgy⟩ := hcov y
      exact ⟨g, Subgroup.mem_inf.2 ⟨hg, h g hg⟩, hgy⟩
    · push Not at h
      obtain ⟨s, hs, hsO⟩ := h
      refine ⟨C ∪ (fun y : Hyp K n => s • y) '' C,
        hC.union (hC.image (continuous_const_smul s)), fun y => ?_⟩
      obtain ⟨g, hg, hgy⟩ := hcov y
      by_cases hgO : g ∈ orientedGroup K n
      · exact ⟨g, Subgroup.mem_inf.2 ⟨hg, hgO⟩, Or.inl hgy⟩
      · exact ⟨s * g, Subgroup.mem_inf.2 ⟨Γ.mul_mem hs hg, mul_mem_orientedGroup hsO hgO⟩,
          Or.inr ⟨g • y, hgy, (mul_smul s g y).symm⟩⟩
  · refine ⟨fun y => frac (g : hypGroup K n) y, ?_,
      fun y => (Hyp.val_smul (g : hypGroup K n) y).symm, fun y => ?_⟩
    · rw [range_hypVal]
      exact contDiffOn_frac_ball _
    · rw [(hasFDerivAt_frac (g : hypGroup K n) y.norm_lt).fderiv]
      exact mem_orientedGroup.1 (Subgroup.mem_inf.1 g.2).2 _ y.norm_lt

/-- There is a torsion-free cocompact lattice in `O(n,1)` that preserves the orientation. -/
theorem exists_orientedUniformLattice_real (n : ℕ) :
    ∃ Γ : Subgroup (hypGroup ℝ n), IsUniformLattice Γ ∧
      OrientedInChart Γ (Hyp.val : Hyp ℝ n → V ℝ n) := by
  obtain ⟨Γ, hΓ⟩ := existsUniformLattice_real n
  obtain ⟨Γ', -, h1, h2⟩ := hΓ.exists_oriented
  exact ⟨Γ', h1, h2⟩

end GroupApproximation.Taut
