import GroupApproximation.KExclusion.Equilibrium.Extremal
import GroupApproximation.KExclusion.Equilibrium.Means
import GroupApproximation.KExclusion.Whole.Bridge

/-!
# Totally asymmetric K-exclusion has exactly one ergodic equilibrium at every density

`statement` proves the statement of `KExclusion/Equilibrium/Statement`: for every whole number
`K ≥ 1` and every density `ρ` in `[0, K]` there is exactly one spatially ergodic equilibrium of
totally asymmetric K-exclusion, and these are all extremal elements of the set of equilibria that
the shift keeps.

*Proof.*  `Unique` and `Extremal` have this for particles that move to the left.  If particles move
to the right, the holes move to the left by the same clocks: if there are `x i` particles at the
place `i`, there are `K - x i` holes (`rowAt_eq`).  So the equilibria for the one direction are
those for the other with holes in place of particles (`Still.of_isEquilibrium`,
`Still.isEquilibrium`), and the density `ρ` becomes `K - ρ`.

The steps in short, each in its own file:

* `Line`: the process is a continuous random motion of rows, and after the time `s` it goes on with
  fresh clocks.
* `Motion`: a limit of averages over the time is a law that stays.
* `Bound`: the number of particles in `k` neighbouring places differs from `ρ * k` in the mean by at
  most `C * √k + 2`, at all times.  So the limit has the density `ρ`.
* `Rings`, `Order`: two rows that move by the same clocks and have a joint law that stays are
  ordered.
* `Equal`: if they have the same density, they are equal.
* `Far`, `Ergodic`: the law that stays is ergodic.
* `Extremal`: every extremal law is one of these.

*What is due to others.*  That there is at most one for each density, and that extremal equilibria
are ergodic, is due to C. Bahadoran, H. Guiol, K. Ravishankar and E. Saada (arXiv:1701.07994,
Proposition 2.1), for a larger class of processes.  The coupling by the same clocks is due to
T. M. Liggett, and the ergodic theorem in `Means` to J. von Neumann.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GroupApproximation.KExclusion.Equilibrium

open Growth.Neighbours (only_univ)

variable {K : ℕ} {ρ : ℝ} {η : ℤ → ℕ} {ν ν' : Measure (ℤ → ℕ)}

/-! ### Holes in place of particles -/

/-- The numbers of holes. -/
def holes (K : ℕ) (x : ℤ → ℕ) (i : ℤ) : ℕ :=
  K - x i

theorem holes_mem (K : ℕ) (x : ℤ → ℕ) : holes K x ∈ atMost K :=
  fun _ ↦ Nat.sub_le _ _

theorem holes_holes (hη : η ∈ atMost K) : holes K (holes K η) = η :=
  funext fun j ↦ Nat.sub_sub_self (hη j)

theorem measurable_holes (K : ℕ) : Measurable (holes K) :=
  measurable_pi_lambda _ fun i ↦
    (Measurable.of_discrete (f := fun n : ℕ ↦ K - n)).comp (measurable_pi_apply i)

/-- After the same crossings there are `K` particles and holes together at each place. -/
theorem load_holes (hη : η ∈ atMost K) (c : ℤ → ℕ) (j : ℤ) :
    Whole.load η c j = K - load (holes K η) c j := by
  have h : η j ≤ K := hη j
  change (η j : ℤ) + c (j - 1) - c j = K - (((K - η j : ℕ) : ℤ) + c j - c (j - 1))
  rw [Nat.cast_sub h]
  ring

theorem canMove_holes (hη : η ∈ atMost K) (c : ℤ → ℕ) (i : ℤ) :
    Whole.CanMove K η c i ↔ CanMove K (holes K η) c i := by
  unfold Whole.CanMove CanMove
  rw [load_holes hη c i, load_holes hη c (i + 1)]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

/-- **The holes move to the left by the same clocks.** -/
theorem runs_holes (hη : η ∈ atMost K) {ω : Clocks} {c : ℝ≥0 → ℤ → ℕ} :
    Whole.Runs K η ω c ↔ Runs K (holes K η) ω c := by
  classical
  constructor
  · intro h
    exact ⟨h.start, h.still, fun i t hr ↦ (h.ring i t hr).mono fun s hs ↦
      hs.trans (if_congr (canMove_holes hη (c s) i) rfl rfl)⟩
  · intro h
    exact ⟨h.start, h.still, fun i t hr ↦ (h.ring i t hr).mono fun s hs ↦
      hs.trans (if_congr (canMove_holes hη (c s) i).symm rfl rfl)⟩

/-- The crossings are the ones of `KExclusion/Line`. -/
theorem crossings_eq (hη : η ∈ atMost K) {ω : Clocks} (hω : ω ∈ good) {c : ℝ≥0 → ℤ → ℕ}
    (h : Whole.Runs K η ω c) (t : ℝ≥0) :
    c t = fun i ↦ crossings K (holes K η) univ t i ω := by
  have hs := (nice_of_good hω).sparse
  have h1 := follows_crossings (K := K) (η := holes K η) hs univ
  rw [only_univ] at h1
  exact congrFun ((existsUnique_runs K (holes K η) hs).unique ((runs_holes hη).1 h)
    (runs_iff.2 h1)) t

/-- The number of particles after the crossings is `K` less the number of holes. -/
theorem load_eq (hη : η ∈ atMost K) {ω : Clocks} (hω : ω ∈ good) {c : ℝ≥0 → ℤ → ℕ}
    (h : Whole.Runs K η ω c) (t : ℝ≥0) (j : ℤ) :
    Whole.load η (c t) j = K - (rowAfter K t (holes K η, ω) j : ℕ) := by
  rw [load_holes hη, crossings_eq hη hω h t, cast_rowAfter hω]

/-- **There are always at least `0` and at most `K` particles at a place.** -/
theorem ae_load_mem (hη : ∀ i, η i ≤ K) : ∀ᵐ ω ∂Whole.law, ∀ c, Whole.Runs K η ω c →
    ∀ (t : ℝ≥0) (j : ℤ), 0 ≤ Whole.load η (c t) j ∧ Whole.load η (c t) j ≤ K := by
  have h : ∀ᵐ ω ∂Whole.law, ω ∈ good := ae_good
  filter_upwards [h] with ω hω c hc t j
  have h1 := load_eq hη hω hc t j
  have h2 := rowAfter_le (holes_mem K η) t ω j
  constructor <;> omega

/-- **The row at the time `t` in the statement**, by the holes. -/
theorem rowAt_eq (hη : η ∈ atMost K) {ω : Clocks} (hω : ω ∈ good) (t : ℝ≥0) :
    rowAt K η ω t = holes K (rowAfter K t (holes K η, ω)) := by
  have h : ∃! c, Whole.Runs K η ω c := by
    have h' := existsUnique_runs K (holes K η) (nice_of_good hω).sparse
    simpa only [runs_holes hη] using h'
  funext j
  have h3 : rowAt K η ω t j = (Whole.load η (h.choose t) j).toNat := by
    unfold rowAt
    rw [dif_pos h]
  rw [h3, load_eq hη hω h.choose_spec.1 t j]
  change ((K : ℤ) - (rowAfter K t (holes K η, ω) j : ℕ)).toNat =
    K - rowAfter K t (holes K η, ω) j
  omega

/-! ### Laws -/

theorem map_holes_room (ν : Measure (ℤ → ℕ)) : ν.map (holes K) (atMost K)ᶜ = 0 := by
  rw [Measure.map_apply (measurable_holes K) (measurableSet_atMost K).compl]
  exact measure_mono_null (fun x hx ↦ absurd (holes_mem K x) hx) measure_empty

theorem map_holes_holes (h : ν (atMost K)ᶜ = 0) : (ν.map (holes K)).map (holes K) = ν := by
  rw [Measure.map_map (measurable_holes K) (measurable_holes K)]
  exact (Measure.map_congr ((ae_mem_of_compl_null h).mono fun x hx ↦ holes_holes hx)).trans
    Measure.map_id

theorem map_holes_shift (h : ν.map shift = ν) :
    (ν.map (holes K)).map shift = ν.map (holes K) := by
  have e : shift ∘ holes K = holes K ∘ shift := rfl
  rw [Measure.map_map measurable_shift (measurable_holes K), e,
    ← Measure.map_map (measurable_holes K) measurable_shift, h]

/-- The law of the row at the time `t` in the statement, by the holes. -/
theorem map_rowAt [IsProbabilityMeasure ν] (h : ν (atMost K)ᶜ = 0) (t : ℝ≥0) :
    (ν.prod Whole.law).map (fun x ↦ rowAt K x.1 x.2 t) =
      (((ν.map (holes K)).prod law).map (rowAfter K t)).map (holes K) := by
  have hq : IsProbabilityMeasure (ν.map (holes K)) :=
    Measure.isProbabilityMeasure_map (measurable_holes K).aemeasurable
  have e : MeasurePreserving (Prod.map (holes K) id) (ν.prod law) ((ν.map (holes K)).prod law) :=
    (⟨measurable_holes K, rfl⟩ : MeasurePreserving (holes K) ν (ν.map (holes K))).prod
      (MeasurePreserving.id law)
  have h1 : ∀ᵐ x ∂ν.prod law, rowAt K x.1 x.2 t =
      (holes K ∘ rowAfter K t ∘ Prod.map (holes K) id) x := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_of_compl_null h),
      Measure.quasiMeasurePreserving_snd.ae ae_good] with x h2 h3
    exact rowAt_eq h2 h3 t
  rw [← e.map_eq, Measure.map_map (measurable_rowAfter K t) e.measurable,
    Measure.map_map (measurable_holes K) ((measurable_rowAfter K t).comp e.measurable)]
  exact Measure.map_congr h1

/-- **The holes of an equilibrium that the shift keeps have a law that stays.** -/
theorem Still.of_isEquilibrium (h : IsEquilibrium K ν) (hS : ν.map shift = ν) :
    Still K (ν.map (holes K)) := by
  have hp := h.prob
  have hq : IsProbabilityMeasure (ν.map (holes K)) :=
    Measure.isProbabilityMeasure_map (measurable_holes K).aemeasurable
  have hr : ν (atMost K)ᶜ = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (h.room.mono fun x hx h' ↦ h' hx)
  refine ⟨hq, map_holes_room ν, map_holes_shift hS, fun t ↦ ?_⟩
  have h1 := (map_rowAt hr t).symm.trans (h.stays t)
  have h2 : ((ν.map (holes K)).prod law).map (rowAfter K t) (atMost K)ᶜ = 0 :=
    (motion_row K).lawAt_compl (isCompact_atMost K).isClosed (map_holes_room ν) t
  rw [← map_holes_holes h2, h1]

/-- **The holes of a law that stays are an equilibrium that the shift keeps.** -/
theorem Still.isEquilibrium (h : Still K ν) : IsEquilibrium K (ν.map (holes K)) := by
  have hp := h.prob
  have hq : IsProbabilityMeasure (ν.map (holes K)) :=
    Measure.isProbabilityMeasure_map (measurable_holes K).aemeasurable
  refine ⟨hq, ae_mem_of_compl_null (map_holes_room ν), fun t ↦ ?_⟩
  rw [map_rowAt (map_holes_room ν) t, map_holes_holes h.room, h.stays t]

theorem Still.mem_equilibria (h : Still K ν) : ν.map (holes K) ∈ Equilibria K :=
  ⟨h.isEquilibrium, measurable_shift, map_holes_shift h.kept⟩

/-- The mean number of holes. -/
theorem integral_holes [IsProbabilityMeasure ν] (h : ∀ᵐ x ∂ν, ∀ i, x i ≤ K) :
    ∫ x, (x 0 : ℝ) ∂ν.map (holes K) = K - ∫ x, (x 0 : ℝ) ∂ν := by
  have hi : Integrable (fun x : ℤ → ℕ ↦ (x 0 : ℝ)) ν :=
    integrable_of_abs_le (C := K) (measurable_entry 0).aestronglyMeasurable (h.mono fun x hx ↦ by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.2 (hx 0))
  rw [integral_map (measurable_holes K).aemeasurable (measurable_entry 0).aestronglyMeasurable]
  have h1 : ∫ x, (holes K x 0 : ℝ) ∂ν = ∫ x, ((K : ℝ) - x 0) ∂ν :=
    integral_congr_ae (h.mono fun x hx ↦ Nat.cast_sub (hx 0))
  rw [h1, integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul]

/-- The holes of a law that stays and has a density are an ergodic equilibrium. -/
theorem Still.isErgodicEquilibrium (h : Still K ν) (hd : HasDensity ρ ν) :
    IsErgodicEquilibrium K (K - ρ) (ν.map (holes K)) := by
  have hp := h.prob
  refine ⟨h.isEquilibrium, ?_, ?_⟩
  · exact (⟨measurable_holes K, rfl⟩ : MeasurePreserving (holes K) ν
      (ν.map (holes K))).ergodic_of_ergodic_semiconj (h.ergodic hd) measurable_shift fun _ ↦ rfl
  · rw [integral_holes (ae_mem_of_compl_null h.room), h.integral_eq hd]

/-- The holes of an ergodic equilibrium have a law that stays and a density. -/
theorem IsErgodicEquilibrium.still (h : IsErgodicEquilibrium K ρ ν) :
    Still K (ν.map (holes K)) ∧ HasDensity (K - ρ) (ν.map (holes K)) := by
  have hp := h.prob
  have h1 := Still.of_isEquilibrium h.toIsEquilibrium h.ergodic.toMeasurePreserving.map_eq
  have hq := h1.prob
  have h2 : Ergodic shift (ν.map (holes K)) :=
    (⟨measurable_holes K, rfl⟩ : MeasurePreserving (holes K) ν
      (ν.map (holes K))).ergodic_of_ergodic_semiconj h.ergodic measurable_shift fun _ ↦ rfl
  have h3 : ∫ x, (x 0 : ℝ) ∂ν.map (holes K) = K - ρ := by rw [integral_holes h.room, h.density]
  exact ⟨h1, fun ε hε ↦
    exists_forall_integral_abs_sum_sub_le h2 (ae_mem_of_compl_null h1.room) h3 hε⟩

theorem IsEquilibrium.compl_null (h : IsEquilibrium K ν) : ν (atMost K)ᶜ = 0 :=
  measure_eq_zero_iff_ae_notMem.2 (h.room.mono fun _ hx h' ↦ h' hx)

/-! ### The statement -/

/-- **Every density has a spatially ergodic equilibrium.** -/
theorem everyDensity : EveryDensity := by
  intro K _ ρ hρ
  obtain ⟨ν, h, hd⟩ := exists_still_even (K := K) (ρ := K - ρ) (sub_nonneg.2 hρ.2)
    (sub_le_self _ hρ.1)
  have h1 := h.isErgodicEquilibrium hd
  rw [sub_sub_cancel] at h1
  exact ⟨_, h1⟩

/-- **For each density there is only one.** -/
theorem onlyOne : OnlyOne := by
  intro K ρ ν ν' _ h h'
  have h1 := h.still.1.eq h'.still.1 h.still.2 h'.still.2
  rw [← map_holes_holes h.toIsEquilibrium.compl_null,
    ← map_holes_holes h'.toIsEquilibrium.compl_null, h1]

/-- **The extremal equilibria are the spatially ergodic ones.** -/
theorem extremalAreErgodic : ExtremalAreErgodic := by
  intro K ν _
  constructor
  · intro h
    have h1 : ν ∈ Equilibria K := h.1
    have hr := h1.1.compl_null
    have h2 := Still.of_isEquilibrium h1.1 h1.2.map_eq
    obtain ⟨ρ, hρ, hd⟩ := h2.exists_hasDensity fun μ₁ μ₂ g₁ g₂ ⟨a, b, ha, hb, hab, e⟩ ↦ by
      have h3 : ν ∈ openSegment ℝ≥0∞ (μ₁.map (holes K)) (μ₂.map (holes K)) := by
        refine ⟨a, b, ha, hb, hab, ?_⟩
        rw [← Measure.map_smul, ← Measure.map_smul, ← Measure.map_add _ _ (measurable_holes K), e,
          map_holes_holes hr]
      have h4 := h.2 g₁.mem_equilibria g₂.mem_equilibria h3
      rw [← h4, map_holes_holes g₁.room]
    have h3 := h2.isErgodicEquilibrium hd
    rw [map_holes_holes hr] at h3
    exact ⟨K - ρ, ⟨sub_nonneg.2 hρ.2, sub_le_self _ hρ.1⟩, h3⟩
  · rintro ⟨ρ, -, h⟩
    have hp := h.prob
    have h1 : Equilibria K ⊆ {μ | MeasurePreserving shift μ μ ∧ IsProbabilityMeasure μ} :=
      fun μ hμ ↦ ⟨hμ.2, hμ.1.prob⟩
    exact inter_extremePoints_subset_extremePoints_of_subset h1
      ⟨⟨h.toIsEquilibrium, h.ergodic.toMeasurePreserving⟩, h.ergodic.mem_extremePoints⟩

/-- **Totally asymmetric K-exclusion has exactly one spatially ergodic equilibrium at every
density**, and these are the extremal elements of the set of equilibria that the shift keeps. -/
theorem statement : Statement :=
  ⟨Whole.pathsExist, everyDensity, onlyOne, extremalAreErgodic⟩

end GroupApproximation.KExclusion.Equilibrium
