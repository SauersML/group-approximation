/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Isometries.Homogeneous
public import HyperbolicLatticeCouplings.Taut.Isometries.Tent
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Group.LIntegral

/-!
# An invariant measure on the families of numbers, from a cocycle

Let a countable group `Γ` act on `L ^ r` of a sigma-finite space by affine isometries
`f ↦ π γ f + a γ`, `r ≠ 2`. Take the family of numbers `k ↦ z + t (a k) x`, `k ∈ Γ`, for a point
`x`, a place `z` on the line and a scale `t` with the measure `|t| ^ (-1 - r) dt`. The image `paths`
of the product measure on the space `Γ → ℝ` is invariant under the shift by `Γ`
(`smulInvariantMeasure_paths`), although the action on `L ^ r` may well rescale the measure of the
space.

The construction is that of theorem 4.3 of A. Marrakchi and M. de la Salle, *Isometric actions on
`L ^ p`-spaces: dependence on the value of `p`* (arXiv:2001.02490). They take the skew product of
the Maharam extension of an action on `X` by a cocycle, and a function `φ (z)` on it. In the
coordinate `t = λ ^ (-1 / r)` their measure `dλ` is `|t| ^ (-1 - r) dt` up to a factor. The families
here are the values of `z` along the orbits of their action. So no action on `X` is needed, and
neither is the theorem of S. Banach and J. Lamperti that gives one: the invariance comes from
`lintegral_homogeneous_map`.

For one generator and `r < 2`, with `a k = π k f` in the place of the cocycle and without the shift
by `z`, such measures on families are the Lévy measures of stationary symmetric stable processes,
and E. Roy has identified them with Maharam extensions (*Maharam extension and stationary stable
processes*, Ann. Probab. 40, 2012, arXiv:1001.0638).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HyperbolicLatticeCouplings.Lib.Taut.Isometries

/-! ### Families of numbers -/

/-- Families of numbers with the group as the set of indices. The group acts by the shift. -/
def Path (Γ : Type*) : Type _ := Γ → ℝ

instance (Γ : Type*) : MeasurableSpace (Path Γ) := inferInstanceAs (MeasurableSpace (Γ → ℝ))

variable {Γ : Type*}

theorem measurable_toPath {Y : Type*} [MeasurableSpace Y] {f : Y → Path Γ}
    (h : ∀ k, Measurable fun y => f y k) : Measurable f := measurable_pi_iff.2 h

theorem measurable_eval (k : Γ) : Measurable fun F : Path Γ => F k := measurable_pi_apply k

variable [Group Γ]

instance : MulAction Γ (Path Γ) where
  smul g F := fun k => F (g⁻¹ * k)
  one_smul F := funext fun k => by
    change F (1⁻¹ * k) = F k
    rw [inv_one, one_mul]
  mul_smul g h F := funext fun k => by
    change F ((g * h)⁻¹ * k) = F (h⁻¹ * (g⁻¹ * k))
    rw [mul_inv_rev, mul_assoc]

theorem path_smul_apply (g : Γ) (F : Path Γ) (k : Γ) : (g • F) k = F (g⁻¹ * k) := rfl

instance : MeasurableConstSMul Γ (Path Γ) :=
  ⟨fun g => measurable_toPath fun k => measurable_eval (g⁻¹ * k)⟩

/-! ### Averages over all places and scales -/

/-- The average of a function of a family over all shifts and all scales of the family. -/
noncomputable def theta (r : ℝ) (G : Path Γ → ℝ≥0∞) (v : Γ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t, (∫⁻ z, G fun k => z + t * v k) ∂scale r

theorem measurable_line {G : Path Γ → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun p : (Γ → ℝ) × ℝ × ℝ => G fun k => p.2.2 + p.2.1 * p.1 k :=
  hG.comp (measurable_toPath fun k => measurable_snd.snd.add
    (measurable_snd.fst.mul ((measurable_pi_apply k).comp measurable_fst)))

theorem theta_eq (r : ℝ) {G : Path Γ → ℝ≥0∞} (hG : Measurable G) (v : Γ → ℝ) :
    theta r G v = ∫⁻ p : ℝ × ℝ, G (fun k => p.2 + p.1 * v k) ∂(scale r).prod volume :=
  (lintegral_prod _ ((measurable_line hG).comp measurable_prodMk_left).aemeasurable).symm

theorem measurable_theta (r : ℝ) {G : Path Γ → ℝ≥0∞} (hG : Measurable G) :
    Measurable (theta r G) := by
  have e : theta r G = fun v => ∫⁻ p : ℝ × ℝ, G (fun k => p.2 + p.1 * v k)
      ∂(scale r).prod volume := funext (theta_eq r hG)
  rw [e]
  exact (measurable_line hG).lintegral_prod_right'

theorem theta_mul {r : ℝ} (hr : 0 < r) {G : Path Γ → ℝ≥0∞} (hG : Measurable G) {s : ℝ}
    (hs : s ≠ 0) (v : Γ → ℝ) : theta r G (fun k => s * v k) = ‖s‖ₑ ^ r * theta r G v := by
  have h1 : Measurable fun t : ℝ => ∫⁻ z, G fun k => z + t * v k :=
    ((measurable_line hG).comp measurable_prodMk_left).lintegral_prod_right'
  refine Eq.trans ?_ (lintegral_scale_mul hr hs h1)
  exact lintegral_congr fun t => lintegral_congr fun z => congrArg G
    (funext fun k => (by ring : z + t * (s * v k) = z + s * t * v k))

theorem theta_add (r : ℝ) (G : Path Γ → ℝ≥0∞) (v : Γ → ℝ) (c : ℝ) :
    theta r G (fun k => v k + c) = theta r G v := by
  refine lintegral_congr fun t => ?_
  refine Eq.trans ?_ (lintegral_add_right_eq_self (fun z => G fun k => z + t * v k) (t * c))
  exact lintegral_congr fun z => congrArg G
    (funext fun k => (by ring : z + t * (v k + c) = z + t * c + t * v k))

/-! ### The measure -/

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {r : ℝ}

/-- The family `k ↦ z + t (a k) x`. -/
noncomputable def place (a : Γ → Lp ℝ (ENNReal.ofReal r) m) (p : X × ℝ × ℝ) : Path Γ :=
  fun k => p.2.2 + p.2.1 * a k p.1

/-- The image of the product of `m`, `|t| ^ (-1 - r) dt` and `dz` on the families of numbers. -/
noncomputable def paths (a : Γ → Lp ℝ (ENNReal.ofReal r) m) : Measure (Path Γ) :=
  (m.prod ((scale r).prod volume)).map (place a)

variable [Fact (1 ≤ ENNReal.ofReal r)]

theorem measurable_place (a : Γ → Lp ℝ (ENNReal.ofReal r) m) : Measurable (place a) :=
  measurable_toPath fun k => measurable_snd.snd.add
    (measurable_snd.fst.mul ((measurable_coe (a k)).comp measurable_fst))

theorem lintegral_paths (a : Γ → Lp ℝ (ENNReal.ofReal r) m) {G : Path Γ → ℝ≥0∞}
    (hG : Measurable G) : ∫⁻ F, G F ∂paths a = ∫⁻ x, theta r G (fun k => a k x) ∂m := by
  have h := hG.comp (measurable_place a)
  have h1 : ∫⁻ F, G F ∂paths a = ∫⁻ p, G (place a p) ∂m.prod ((scale r).prod volume) :=
    lintegral_map hG (measurable_place a)
  have h2 : ∫⁻ p, G (place a p) ∂m.prod ((scale r).prod volume) =
      ∫⁻ x, ∫⁻ y, G (place a (x, y)) ∂(scale r).prod volume ∂m := lintegral_prod _ h.aemeasurable
  rw [h1, h2]
  exact lintegral_congr fun x => (theta_eq r hG fun k => a k x).symm

variable [SigmaFinite m] [Countable Γ]

/-- **Integrals over the families do not change under the shift.** -/
theorem lintegral_paths_smul (hr : 0 < r) (h2 : r ≠ 2)
    (π : Γ →* (Lp ℝ (ENNReal.ofReal r) m ≃ₗᵢ[ℝ] Lp ℝ (ENNReal.ofReal r) m))
    {a : Γ → Lp ℝ (ENNReal.ofReal r) m} (ha : ∀ γ δ, a (γ * δ) = π γ (a δ) + a γ)
    {G : Path Γ → ℝ≥0∞} (hG : Measurable G) (g : Γ) :
    ∫⁻ F, G (g • F) ∂paths a = ∫⁻ F, G F ∂paths a := by
  have h1 : ∫⁻ F, G (g • F) ∂paths a =
      ∫⁻ x, theta r (fun F => G (g • F)) (fun k => a k x) ∂m :=
    lintegral_paths a (hG.comp (measurable_const_smul g))
  have h3 : ∀ᵐ x ∂m, ∀ k, a (g⁻¹ * k) x = π g⁻¹ (a k) x + a g⁻¹ x := ae_all_iff.2 fun k => by
    rw [ha]
    exact Lp.coeFn_add _ _
  have h4 : ∫⁻ x, theta r (fun F => G (g • F)) (fun k => a k x) ∂m =
      ∫⁻ x, theta r G (fun k => π g⁻¹ (a k) x) ∂m := by
    refine lintegral_congr_ae ?_
    filter_upwards [h3] with x hx
    have h5 : theta r (fun F => G (g • F)) (fun k => a k x) =
        theta r G (fun k => a (g⁻¹ * k) x) := rfl
    rw [h5, funext hx]
    exact theta_add r G _ _
  rw [h1, h4, lintegral_paths a hG]
  exact lintegral_homogeneous_map hr h2 (π g⁻¹) (measurable_theta r hG)
    (fun s hs v => theta_mul hr hG hs v)
    (fun v => congrArg (theta r G) (funext fun k => conj_trivial (v k))) a

/-- A measure is invariant if all integrals are. -/
theorem smulInvariantMeasure_of_lintegral {μ : Measure (Path Γ)}
    (h : ∀ G : Path Γ → ℝ≥0∞, Measurable G → ∀ g : Γ, ∫⁻ F, G (g • F) ∂μ = ∫⁻ F, G F ∂μ) :
    SMulInvariantMeasure Γ (Path Γ) μ :=
  ⟨fun g s hs => by
    have h1 : ∫⁻ F, s.indicator 1 (g • F) ∂μ = ∫⁻ F, s.indicator 1 F ∂μ :=
      h _ (measurable_one.indicator hs) g
    have h3 : ∫⁻ F, s.indicator 1 (g • F) ∂μ = μ ((fun F => g • F) ⁻¹' s) :=
      lintegral_indicator_one (measurable_const_smul g hs)
    rw [← h3, h1, lintegral_indicator_one hs]⟩

/-- **The measure on the families is invariant.** -/
theorem smulInvariantMeasure_paths (hr : 0 < r) (h2 : r ≠ 2)
    (π : Γ →* (Lp ℝ (ENNReal.ofReal r) m ≃ₗᵢ[ℝ] Lp ℝ (ENNReal.ofReal r) m))
    {a : Γ → Lp ℝ (ENNReal.ofReal r) m} (ha : ∀ γ δ, a (γ * δ) = π γ (a δ) + a γ) :
    SMulInvariantMeasure Γ (Path Γ) (paths a) :=
  smulInvariantMeasure_of_lintegral fun _ hG g => lintegral_paths_smul hr h2 π ha hG g

end HyperbolicLatticeCouplings.Lib.Taut.Isometries
