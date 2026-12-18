import GroupApproximation.KExclusion.Equilibrium.Means
import GroupApproximation.KExclusion.Equilibrium.TwoWay.Clocks
import GroupApproximation.KExclusion.Equilibrium.TwoWay.Extremal
import GroupApproximation.KExclusion.Equilibrium.TwoWay.Kept
import Mathlib.MeasureTheory.Constructions.Projective

/-!
# K-exclusion with jumps in both directions has exactly one ergodic equilibrium at every density

`statement` proves the statement of `KExclusion/Equilibrium/TwoWay/Statement`.  Its five parts are

* `limitExists`: the process on the line exists,
* `keptByProcess`: the equilibria are the laws that the process keeps,
* `everyDensity`: every density in `[0, K]` has a spatially ergodic equilibrium,
* `onlyOne`: for each density there is only one,
* `extremalAreErgodic`: these are exactly the extremal elements of the set of equilibria that the
  shift keeps.

The work is done in the files that are imported here.  This one passes between the equilibria of
the statement (`IsEquilibrium`, where a mean rate of change is zero) and the laws that the motion
with clocks keeps (`Still`).  The literature is named in the file with the statement.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GroupApproximation.KExclusion.Equilibrium.TwoWay

open Growth (Rings)

variable {K : ℕ} {p q ρ : ℝ} {ν : Measure (ℤ → ℕ)}

/-! ### Between the two notions -/

/-- For a random start with at most `K` particles at every place, the means of a function of
finitely many places converge as the boxes grow.  The limit is the mean on the line. -/
theorem tendsto_mean_clocks (hp : 0 ≤ p) (hq : 0 ≤ q) [IsProbabilityMeasure ν]
    (room : ν (atMost K)ᶜ = 0) {a b : ℤ} {f : (ℤ → ℕ) → ℝ} (hf : LooksAt a b f) (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ∫ x, (Both.clocks K p q (Finset.Icc (-(n : ℤ)) n)).semi t f x ∂ν) atTop
      (𝓝 (∫ z, f (rowAfter K p q t z) ∂ν.prod (law p q))) := by
  obtain ⟨g, C, hg, hC, hfg⟩ := exists_bounded K hf
  have hx : ∀ᵐ x ∂ν, x ∈ atMost K := ae_mem_of_compl_null room
  have hz : ∀ᵐ z ∂ν.prod (law p q), z.1 ∈ atMost K := Measure.quasiMeasurePreserving_fst.ae hx
  have e₁ : ∫ z, f (rowAfter K p q t z) ∂ν.prod (law p q) =
      ∫ z, g (rowAfter K p q t z) ∂ν.prod (law p q) :=
    integral_congr_ae (hz.mono fun z h ↦ hfg _ fun i ↦ rowAfter_le h t z.2 i)
  have i₁ : ∀ n : ℕ, Integrable (fun z ↦ g (rowBox K p q n t z)) (ν.prod (law p q)) := fun n ↦
    integrable_of_abs_le (C := C)
      (hg.measurable.comp (measurable_rowBox K p q n t)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ hC _)
  have e₂ : ∀ n : ℕ, ∫ x, (Both.clocks K p q (Finset.Icc (-(n : ℤ)) n)).semi t f x ∂ν =
      ∫ z, g (rowBox K p q n t z) ∂ν.prod (law p q) := fun n ↦ by
    rw [integral_prod _ (i₁ n)]
    refine integral_congr_ae (hx.mono fun x h ↦ ?_)
    change (Both.clocks K p q (Finset.Icc (-(n : ℤ)) n)).semi t f x =
      ∫ ω, g (rowBox K p q n t (x, ω)) ∂law p q
    rw [mean_rowBox hp hq hC n t x, ← semi_rowRings]
    unfold Rings.semi
    refine tsum_congr fun l ↦ ?_
    rw [hfg _ (run_rowRings_le _ _ h)]
  simp only [e₂]
  rw [e₁]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    (fun n ↦ (i₁ n).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ ae_of_all _ fun z ↦ ?_) (ae_of_all _ fun z ↦ ?_)
  · rw [Real.norm_eq_abs]
    exact hC _
  · have h := tendsto_rowBox (y := fun _ ↦ z.1) tendsto_const_nhds K p q t z.2
    exact (hg.tendsto _).comp h

/-- A law that the motion keeps is an equilibrium. -/
theorem Still.isEquilibrium (hp : 0 ≤ p) (hq : 0 ≤ q) (h : Still K p q ν) :
    IsEquilibrium K p q ν := by
  haveI := h.prob
  have room : ∀ᵐ x ∂ν, ∀ i, x i ≤ K := (ae_mem_of_compl_null h.room).mono fun _ hx ↦ hx
  refine (keptByProcess K p q ν hp hq h.prob room).2 fun t ht a b f hf ↦ ?_
  lift t to ℝ≥0 using ht
  have e := integral_map (μ := ν.prod (law p q)) (φ := rowAfter K p q t) (f := f)
    (measurable_rowAfter K p q t).aemeasurable hf.continuous.measurable.aestronglyMeasurable
  rw [h.stays t] at e
  rw [e]
  exact tendsto_mean_clocks hp hq h.room hf t

/-- The motion keeps every equilibrium that the shift keeps.  The two laws agree on every event
that depends on finitely many places. -/
theorem IsEquilibrium.still (hp : 0 ≤ p) (hq : 0 ≤ q) (h : IsEquilibrium K p q ν)
    (hs : ν.map shift = ν) : Still K p q ν := by
  haveI := h.prob
  have room : ν (atMost K)ᶜ = 0 := ae_iff.1 h.room
  refine ⟨h.prob, room, hs, fun t ↦ ?_⟩
  haveI : IsProbabilityMeasure ((ν.prod (law p q)).map (rowAfter K p q t)) :=
    Measure.isProbabilityMeasure_map (measurable_rowAfter K p q t).aemeasurable
  refine IsProjectiveLimit.unique (P := fun J : Finset ℤ ↦ ν.map J.restrict) (fun I ↦ ?_)
    fun _ ↦ rfl
  refine Measure.ext fun S hS ↦ ?_
  have hr : Measurable (I.restrict : (ℤ → ℕ) → I → ℕ) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply (i : ℤ)
  have hi : Measurable (S.indicator (1 : (I → ℕ) → ℝ)) := measurable_one.indicator hS
  obtain ⟨a, ha⟩ := I.bddBelow
  obtain ⟨b, hb⟩ := I.bddAbove
  have hf : LooksAt a b fun x ↦ S.indicator (1 : (I → ℕ) → ℝ) (I.restrict x) := fun x y hxy ↦ by
    have e : I.restrict x = I.restrict y := funext fun i ↦
      hxy i ⟨ha (Finset.mem_coe.2 i.2), hb (Finset.mem_coe.2 i.2)⟩
    exact congrArg (S.indicator (1 : (I → ℕ) → ℝ)) e
  have hm : ∀ m : Measure (ℤ → ℕ),
      ∫ x, S.indicator (1 : (I → ℕ) → ℝ) (I.restrict x) ∂m = (m.map I.restrict).real S := fun m ↦
    (integral_map hr.aemeasurable hi.aestronglyMeasurable).symm.trans (integral_indicator_one hS)
  have e₁ : ∫ x, S.indicator (1 : (I → ℕ) → ℝ) (I.restrict x)
        ∂(ν.prod (law p q)).map (rowAfter K p q t) =
      ∫ z, S.indicator (1 : (I → ℕ) → ℝ) (I.restrict (rowAfter K p q t z)) ∂ν.prod (law p q) :=
    integral_map (measurable_rowAfter K p q t).aemeasurable (hi.comp hr).aestronglyMeasurable
  have e₂ := tendsto_nhds_unique (tendsto_mean_clocks hp hq room hf t)
    ((keptByProcess K p q ν hp hq h.prob h.room).1 h (t : ℝ) t.coe_nonneg a b _ hf)
  have r : (((ν.prod (law p q)).map (rowAfter K p q t)).map I.restrict).real S =
      (ν.map I.restrict).real S :=
    (hm _).symm.trans (e₁.trans (e₂.trans (hm ν)))
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 r

theorem Still.mem_equilibria (hp : 0 ≤ p) (hq : 0 ≤ q) (h : Still K p q ν) :
    ν ∈ Equilibria K p q :=
  ⟨h.isEquilibrium hp hq, measurable_shift, h.kept⟩

/-- A law that the motion keeps and that has the density `ρ` is a spatially ergodic equilibrium. -/
theorem Still.isErgodicEquilibrium (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p + q)
    (h : Still K p q ν) (hd : HasDensity ρ ν) : IsErgodicEquilibrium K p q ρ ν :=
  { toIsEquilibrium := h.isEquilibrium hp hq
    ergodic := h.ergodic hp hq hpq hd
    density := h.integral_eq hd }

/-- The motion keeps a spatially ergodic equilibrium, and its density is the mean number of
particles at a place, by the ergodic theorem. -/
theorem IsErgodicEquilibrium.still (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : IsErgodicEquilibrium K p q ρ ν) : Still K p q ν ∧ HasDensity ρ ν := by
  have h1 : Still K p q ν :=
    h.toIsEquilibrium.still hp hq h.ergodic.toMeasurePreserving.map_eq
  haveI := h1.prob
  exact ⟨h1, fun ε hε ↦
    exists_forall_integral_abs_sum_sub_le h.ergodic (ae_mem_of_compl_null h1.room) h.density hε⟩

/-! ### The statement -/

/-- **Every density has a spatially ergodic equilibrium.** -/
theorem everyDensity : EveryDensity := by
  intro K p q _ hp hq hpq ρ hρ
  obtain ⟨ν, h, hd⟩ := exists_still_even (K := K) (ρ := ρ) hp hq hρ.1 hρ.2
  exact ⟨ν, h.isErgodicEquilibrium hp hq hpq hd⟩

/-- **For each density there is only one.** -/
theorem onlyOne : OnlyOne := by
  intro K p q ρ ν ν' _ hp hq hpq h h'
  have h1 := h.still hp hq
  have h2 := h'.still hp hq
  exact h1.1.eq hp hq hpq h2.1 h1.2 h2.2

/-- **The extremal equilibria are the spatially ergodic ones.** -/
theorem extremalAreErgodic : ExtremalAreErgodic := by
  intro K p q ν _ hp hq hpq
  constructor
  · intro h
    have h1 : ν ∈ Equilibria K p q := h.1
    have h2 : Still K p q ν := h1.1.still hp hq h1.2.map_eq
    obtain ⟨ρ, hρ, hd⟩ := h2.exists_hasDensity hp hq hpq fun μ₁ μ₂ g₁ g₂ e ↦
      h.2 (g₁.mem_equilibria hp hq) (g₂.mem_equilibria hp hq) e
    exact ⟨ρ, hρ, h2.isErgodicEquilibrium hp hq hpq hd⟩
  · rintro ⟨ρ, -, h⟩
    haveI := h.prob
    have h1 : Equilibria K p q ⊆ {μ | MeasurePreserving shift μ μ ∧ IsProbabilityMeasure μ} :=
      fun μ hμ ↦ ⟨hμ.2, hμ.1.prob⟩
    exact inter_extremePoints_subset_extremePoints_of_subset h1
      ⟨⟨h.toIsEquilibrium, h.ergodic.toMeasurePreserving⟩, h.ergodic.mem_extremePoints⟩

/-- **K-exclusion on the line, with jumps to the right at the rate `p` and to the left at the rate
`q`, has exactly one spatially ergodic equilibrium at every density in `[0, K]`,** and these are
exactly the extremal elements of the set of equilibria that the shift keeps. -/
theorem statement : Statement :=
  ⟨limitExists, keptByProcess, everyDensity, onlyOne, extremalAreErgodic⟩

end GroupApproximation.KExclusion.Equilibrium.TwoWay
