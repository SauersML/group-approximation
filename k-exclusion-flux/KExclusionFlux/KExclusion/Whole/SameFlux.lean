/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Mean
public import KExclusionFlux.KExclusion.Whole.Bridge
public import KExclusionFlux.KExclusion.Whole.WedgeLimit

/-!
# Our flux is the flux in Seppäläinen's paper

`sameFlux` and `paperFluxStrictlyConcave` prove the two statements of `KExclusion/Whole/Conjugate`.
There the function `f`
of the paper by T. Seppäläinen (Trans. Amer. Math. Soc. 353 (2001), 4801-4829, arXiv:math/0009040)
is defined as in the paper: the processes `ξ^k` have the almost sure limit `g`, and `f` is the
conjugate of `g`.  The theorem says that on `[0, K]` this is the function `flux` of
`KExclusion/Whole/Statement`, which is defined by the particles that cross a bond.

*Proof.*  The flux is the speed at which the heights of K-exclusion grow from a straight start
(`flux_eq_speed`).  The processes `ξ^k` are heights for the steepest start, and at large times these
are close to the conjugate of the speed (`isShape_limitShape`), since prices are typical
(`HeightsArePrices.typicalPrices`).  A concave function is the conjugate of its conjugate
(`isConjugate_limitShape`).  Since only one `g` satisfies (5.2) (`IsShape.unique`), every function
that is the flux of the paper agrees with ours on `[0, K]` (`IsPaperFlux.eq_flux`), and ours is
strictly concave there (`strictConcaveOn_flux`).

`IsPaperFlux.tendsto_rateUpTo` says the same without the function `flux`: for every evenly spread
start of the density `ρ`, the mean number of particles that cross a bond in a unit of time tends to
`f ρ`, for the `f` of the paper.

That the limits exist and that the flux and `g` are conjugate to each other is due to
T. Seppäläinen.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace KExclusionFlux.KExclusion.Whole

open Price (TypicalPrices heightsArePrices)

theorem typicalPrices_half {K : ℕ} (hK : 1 ≤ K) : TypicalPrices K ((K : ℝ) / 2) := by
  have h : (1 : ℝ) ≤ K := by exact_mod_cast hK
  exact (heightsArePrices (half_mem K).1 (half_mem K).2).typicalPrices
    ⟨by linarith, by linarith⟩

/-- **The flux of this library is the flux `f` of the paper**: the conjugate of the almost sure
limit `g` of the processes `ξ^k`. -/
theorem sameFlux : SameFlux := by
  intro K hK
  have hS := isShape_limitShape (typicalPrices_half hK)
  have hf : ∀ ρ ∈ Icc (0 : ℝ) K, flux K ρ = speed K ρ := fun ρ h ↦
    (flux_eq h.1 h.2).trans (flux_eq_speed h.1 h.2)
  refine ⟨wedgesExist K, limitShape K, hS, fun g' hg' ↦ hg'.unique hS, fun x ↦ ?_, fun ρ hρ ↦ ?_⟩
  · have e : (fun ρ ↦ flux K ρ - x * ρ) '' Icc (0 : ℝ) K =
        (fun ρ ↦ speed K ρ - x * ρ) '' Icc (0 : ℝ) K :=
      image_congr fun ρ hρ ↦ congrArg (fun y : ℝ ↦ y - x * ρ) (hf ρ hρ)
    rw [e]
    exact isLUB_limitShape K x
  · rw [hf ρ hρ]
    exact isConjugate_limitShape K ρ hρ

/-- Every function that is the flux of the paper agrees with our flux on `[0, K]`. -/
theorem IsPaperFlux.eq_flux {K : ℕ} (hK : 1 ≤ K) {f : ℝ → ℝ} (hf : IsPaperFlux K f) {ρ : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) K) : f ρ = flux K ρ := by
  obtain ⟨g, hg, hgf⟩ := hf
  obtain ⟨-, g', -, h1, -, h2⟩ := sameFlux K hK
  have h3 := hgf ρ hρ
  rw [h1 g hg] at h3
  exact h3.unique (h2 ρ hρ)

/-- **The flux of the paper is the mean number of particles that cross a bond in a unit of time,**
in the limit of long times, for every evenly spread start. -/
theorem IsPaperFlux.tendsto_rateUpTo {K : ℕ} (hK : 1 ≤ K) {f : ℝ → ℝ} (hf : IsPaperFlux K f)
    {ρ : ℝ} {η : ℤ → ℕ} (hη : ∀ i, η i ≤ K) (he : Evenly ρ η) :
    Tendsto (rateUpTo K η) atTop (𝓝 (f ρ)) := by
  have h := KExclusion.Evenly.density_mem (K := K) (η := η) (ρ := ρ) he hη
  rw [hf.eq_flux hK ⟨h.1, h.2⟩]
  exact (fluxIsLimit K ρ η hη he).2

/-- **The flux of the paper is strictly concave.** -/
theorem paperFluxStrictlyConcave : PaperFluxStrictlyConcave := by
  intro K hK
  constructor
  · obtain ⟨-, g, hg, -, -, h⟩ := sameFlux K hK
    exact ⟨flux K, g, hg, h⟩
  · intro f hf
    exact (strictConcaveOn_flux hK).congr fun ρ hρ ↦ (hf.eq_flux hK hρ).symm

end KExclusionFlux.KExclusion.Whole
