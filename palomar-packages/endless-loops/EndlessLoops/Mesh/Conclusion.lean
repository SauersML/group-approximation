import EndlessLoops.Mesh.Statements
import ElboimSly.Foundations.Ergodic.ZeroOne
import ElboimSly.Foundations.Interchange.GoodAs
import ElboimSly.Paper.Roots.ShiftInfEvent

/-!
# From the mesh in cubes to an infinite cycle on the grid

* `finiteCycleBound`: if the origin lies on a finite cycle, then in all large cubes and on all fine
  meshes its line stays inside. In each cube and on each fine mesh this has probability at most `p`.
  So the cycle of the origin is finite with probability at most `p`.
* `infiniteCycles`: the event that there is an infinite cycle does not change when the grid is
  shifted. So it has probability zero or one, and if `p < 1`, it is not zero.

The second step is the one by which S. Armstrong and A. Bou-Rabee pass from the origin to the grid
(`root_R2_of_R1` in their library `elboim-sly`), and it uses their zero-one law and their lemmas on
measurability and shifts.
-/

namespace EndlessLoops

open MeasureTheory Filter
open scoped ENNReal

universe u

/-- An event that holds from some index on for a sequence of events has at most the probability that
bounds all late events of the sequence. -/
lemma measure_eventually_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℕ → Set Ω}
    {q : ℝ≥0∞} (h : ∀ᶠ k in atTop, P (B k) ≤ q) : P {ω | ∀ᶠ k in atTop, ω ∈ B k} ≤ q := by
  have hmono : Monotone fun K : ℕ => ⋂ k ≥ K, B k := by
    intro K L hKL ω hω
    exact Set.mem_iInter₂.2 fun k hk => Set.mem_iInter₂.1 hω k (le_trans hKL hk)
  have hsub : {ω | ∀ᶠ k in atTop, ω ∈ B k} ⊆ ⋃ K : ℕ, ⋂ k ≥ K, B k := by
    intro ω hω
    obtain ⟨K, hK⟩ := eventually_atTop.1 hω
    exact Set.mem_iUnion.2 ⟨K, Set.mem_iInter₂.2 hK⟩
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun K => ?_
  obtain ⟨k, hk, hKk⟩ := (h.and (eventually_ge_atTop K)).exists
  exact (measure_mono (Set.iInter₂_subset k hKk)).trans hk

lemma ringProb_mem {β : ℝ} (hβ : 0 < β) (k : ℕ) : 0 ≤ ringProb β k ∧ ringProb β k ≤ 1 := by
  have h1 : Real.exp (-(β / (2 * (k+1)))) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have h2 := Real.exp_pos (-(β / (2 * (k+1))))
  unfold ringProb
  exact ⟨by linarith, by linarith⟩

lemma coinWeight_nonneg {d n : ℕ} {β : ℝ} (hβ : 0 < β) (k : ℕ) (c : Tick d n k → Bool) :
    0 ≤ coinWeight d n β k c :=
  OAI.Heisenberg.LayeredExchange.layerWeight_nonneg _ (fun _ => ringProb_mem hβ k) c

open scoped Classical in
/-- On one mesh: if the weights of the coins for which the line of the origin stays inside add up to at
most `p`, then it stays inside with probability at most `p`. -/
lemma measure_inside_le {d : ℕ} (hcoins : CoinLaw d) {β : ℝ} [Fact (0 < β)] {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (Bool × ElboimSly.RingSpace (d+1) β)}
    (hM : ElboimSly.IsPoissonPointProcess M (directedIntensity d β) P) {n k : ℕ} {p : ℝ}
    (hk : ∑ c : Tick d n k → Bool, (if Inside d n k c then coinWeight d n β k c else 0) ≤ p) :
    P {ω | Inside d n k (coins d n k β (M ω))} ≤ ENNReal.ofReal p := by
  have hβ : 0 < β := Fact.out
  have hc : ∀ c : Tick d n k → Bool, P {ω | Inside d n k c ∧ coins d n k β (M ω) = c} ≤
      ENNReal.ofReal (if Inside d n k c then coinWeight d n β k c else 0) := by
    intro c
    by_cases h : Inside d n k c
    · rw [if_pos h]
      refine le_trans (measure_mono ?_) (hcoins β Ω P M hM n k c).2.le
      exact fun ω hω => hω.2
    · have hempty : {ω | Inside d n k c ∧ coins d n k β (M ω) = c} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω => h hω.1
      rw [hempty, measure_empty]
      simp
  calc P {ω | Inside d n k (coins d n k β (M ω))}
      ≤ P (⋃ c : Tick d n k → Bool, {ω | Inside d n k c ∧ coins d n k β (M ω) = c}) :=
        measure_mono fun ω hω => Set.mem_iUnion.2 ⟨coins d n k β (M ω), hω, rfl⟩
    _ ≤ ∑ c : Tick d n k → Bool, P {ω | Inside d n k c ∧ coins d n k β (M ω) = c} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ c : Tick d n k → Bool,
          ENNReal.ofReal (if Inside d n k c then coinWeight d n β k c else 0) :=
        Finset.sum_le_sum fun c _ => hc c
    _ = ENNReal.ofReal (∑ c : Tick d n k → Bool,
          (if Inside d n k c then coinWeight d n β k c else 0)) := by
        refine (ENNReal.ofReal_sum_of_nonneg fun c _ => ?_).symm
        split_ifs
        · exact coinWeight_nonneg hβ k c
        · exact le_rfl
    _ ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal hk

/-- **From cubes to the grid.** The estimate on the meshes bounds the probability that the cycle of
the origin is finite. -/
theorem finiteCycleBound (d : ℕ) (hmesh : MeshBound d) (hcoins : CoinLaw d)
    (hclocks : DirectedClocks d) (hlines : LinesOnTheMesh d) : FiniteCycleBound.{u} d := by
  obtain ⟨p, _, hp1, β₀, hβ₀, hbound⟩ := hmesh
  refine ⟨p, hp1, β₀, hβ₀, fun β hβ _ Ω' _ P' N hN => ?_⟩
  obtain ⟨Ω, _, P, M, hM, hM', hint⟩ := hclocks β
  -- all Poisson clocks have the same law, so we may take those that have directions
  have hlaw : P' {ω | N ω ∈ ElboimSly.finZeroEvent (d+1) β} =
      P {ω | (M ω).map Prod.snd ∈ ElboimSly.finZeroEvent (d+1) β} := by
    have hF : MeasurableSet (ElboimSly.finZeroEvent (d+1) β) :=
      ElboimSly.Roots.measurableSet_finZeroEvent
    have h1 := Measure.map_apply (μ := P') hN.measurable hF
    have h2 := Measure.map_apply (μ := P) hM'.measurable hF
    rw [ElboimSly.map_eq_ringLaw hN] at h1
    rw [ElboimSly.map_eq_ringLaw hM'] at h2
    exact h1.symm.trans h2
  rw [hlaw]
  calc P {ω | (M ω).map Prod.snd ∈ ElboimSly.finZeroEvent (d+1) β}
      ≤ P {ω | ∀ᶠ n in atTop, ω ∈ {ω | ∀ᶠ k in atTop,
          ω ∈ {ω | Inside d n k (coins d n k β (M ω))}}} := by
        refine measure_mono_ae ?_
        filter_upwards [hint] with ω hω hfin
        obtain ⟨n₀, hn₀⟩ := hlines β (M ω) hfin hω
        exact eventually_atTop.2 ⟨n₀, hn₀⟩
    _ ≤ ENNReal.ofReal p :=
        measure_eventually_le (Eventually.of_forall fun n => measure_eventually_le
          ((hbound β hβ n).mono fun k hk => measure_inside_le hcoins hM hk))

/-- **An infinite cycle.** If the cycle of the origin is finite with probability at most `p < 1`,
then almost surely there is an infinite cycle. -/
theorem infiniteCycles (d : ℕ) (hbound : FiniteCycleBound.{u} d) : InfiniteCycles.{u} (d+1) := by
  obtain ⟨p, hp, β₀, hβ₀, h⟩ := hbound
  refine ⟨β₀, hβ₀, fun β hβ _ Ω _ P N hN => ?_⟩
  have hP : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hInf : MeasurableSet (N ⁻¹' ElboimSly.infEvent (d+1) β) :=
    hN.measurable ElboimSly.Roots.measurableSet_infEvent
  have hFin : MeasurableSet (N ⁻¹' ElboimSly.finZeroEvent (d+1) β) :=
    hN.measurable ElboimSly.Roots.measurableSet_finZeroEvent
  rcases ElboimSly.prob_mem_eq_zero_or_one hN ElboimSly.Roots.measurableSet_infEvent
    ElboimSly.Roots.isShiftInvariant_infEvent with h0 | h1
  · -- otherwise all cycles are finite, that of the origin too
    exfalso
    have hall : N ⁻¹' ElboimSly.finZeroEvent (d+1) β ∈ ae P := by
      filter_upwards [compl_mem_ae_iff.2 h0, ElboimSly.Interchange.ae_good hN] with ω hω hgood
      exact ElboimSly.Roots.mem_finZeroEvent_of_good_not_mem_infEvent hgood hω
    have h2 : P (N ⁻¹' ElboimSly.finZeroEvent (d+1) β) ≤ ENNReal.ofReal p := h β hβ Ω P N hN
    rw [(mem_ae_iff_prob_eq_one hFin).1 hall] at h2
    exact absurd h2 (not_le.2 (ENNReal.ofReal_lt_one.2 hp))
  · exact (mem_ae_iff_prob_eq_one hInf).2 h1

end EndlessLoops
