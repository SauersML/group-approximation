/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Lr.Average

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Averages over functions of the size commute

Let `N` be a function on a unimodular group `G`, the size of an element. Suppose that for every `l`
there is an element `j` with `N (j k) = N (k⁻¹ l)` and `N ((j k)⁻¹ l) = N k` for all `k`
(`HasSwap`). If `N g` is the distance by which `g` moves a point `o`, this is true if some element
exchanges `o` and `l o`. Then averages over two functions of the size commute (`conv_comm`). This is
the argument of I. Gelfand. The file `Commute` has it for `Sp(n,1)`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace HyperbolicLatticeCouplings.Lib.Taut.Lr.Nine

variable {G : Type*} [Group G]

/-- For every `l` some element exchanges the base point with its image under `l`, in terms of the
size `N`. -/
def HasSwap (N : G → ℝ) : Prop :=
  ∀ l, ∃ j, (∀ k, N (j * k) = N (k⁻¹ * l)) ∧ ∀ k, N ((j * k)⁻¹ * l) = N k

/-- A function that depends only on the size. -/
def IsRadial (N f : G → ℝ) : Prop := ∀ g g', N g = N g' → f g = f g'

variable [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
  {N f q : G → ℝ}

/-- The convolution of two functions of the size does not depend on their order. -/
theorem integral_mul_comm (hN : HasSwap N) (hf : IsRadial N f) (hq : IsRadial N q) (l : G) :
    ∫ k, f k * q (k⁻¹ * l) ∂μ = ∫ k, q k * f (k⁻¹ * l) ∂μ := by
  obtain ⟨j, hj, hj'⟩ := hN l
  rw [← integral_mul_left_eq_self (fun k => f k * q (k⁻¹ * l)) j]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  change f (j * k) * q ((j * k)⁻¹ * l) = q k * f (k⁻¹ * l)
  rw [hf _ _ (hj k), hq _ _ (hj' k), mul_comm]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {u : G → F}

/-- Two averages one after the other are one average. -/
theorem conv_conv (hf : Continuous f) (hfc : HasCompactSupport f) (hq : Continuous q)
    (hqc : HasCompactSupport q) (hu : Continuous u) (g : G) :
    conv μ q (conv μ f u) g = ∫ l, (∫ k, q k * f (k⁻¹ * l) ∂μ) • u (g * l) ∂μ := by
  have h1 : conv μ q (conv μ f u) g = ∫ k, ∫ l, (q k * f (k⁻¹ * l)) • u (g * l) ∂μ ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    change q k • conv μ f u (g * k) = ∫ l, (q k * f (k⁻¹ * l)) • u (g * l) ∂μ
    rw [conv_mul, conv, ← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun l => (mul_smul _ _ _).symm)
  have hc : Continuous (Function.uncurry fun k l : G => (q k * f (k⁻¹ * l)) • u (g * l)) :=
    ((hq.comp continuous_fst).mul (hf.comp (continuous_fst.inv.mul continuous_snd))).smul
      (hu.comp (continuous_const.mul continuous_snd))
  have hs : HasCompactSupport
      (Function.uncurry fun k l : G => (q k * f (k⁻¹ * l)) • u (g * l)) := by
    refine HasCompactSupport.intro
      (hqc.isCompact.prod (hqc.isCompact.mul hfc.isCompact)) fun z hz => ?_
    change (q z.1 * f (z.1⁻¹ * z.2)) • u (g * z.2) = 0
    by_contra h
    have h2 := left_ne_zero_of_smul h
    have h3 := subset_tsupport q (left_ne_zero_of_mul h2)
    have h4 := subset_tsupport f (right_ne_zero_of_mul h2)
    refine hz ⟨h3, ?_⟩
    have h5 := Set.mul_mem_mul h3 h4
    rwa [mul_inv_cancel_left] at h5
  rw [h1, integral_integral_swap_of_hasCompactSupport hc hs]
  exact integral_congr_ae (ae_of_all _ fun l => integral_smul_const _ _)

/-- **Averages over functions of the size commute.** -/
theorem conv_comm (hN : HasSwap N) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfr : IsRadial N f) (hq : Continuous q) (hqc : HasCompactSupport q) (hqr : IsRadial N q)
    (hu : Continuous u) (g : G) :
    conv μ q (conv μ f u) g = conv μ f (conv μ q u) g := by
  rw [conv_conv hf hfc hq hqc hu, conv_conv hq hqc hf hfc hu]
  exact integral_congr_ae (ae_of_all _ fun l => by
    change (∫ k, q k * f (k⁻¹ * l) ∂μ) • u (g * l) = (∫ k, f k * q (k⁻¹ * l) ∂μ) • u (g * l)
    rw [integral_mul_comm hN hqr hfr])

end HyperbolicLatticeCouplings.Lib.Taut.Lr.Nine
