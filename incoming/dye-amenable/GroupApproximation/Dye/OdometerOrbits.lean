import GroupApproximation.Dye.Lift
import GroupApproximation.Dye.Main

/-!
# From one transformation to all groups with odometer orbits

`noRateForGroupsWithOdometerOrbits`: let `G` be a finitely generated group that has a free ergodic
action `σ` with the orbits of the odometer (`HasOdometerOrbits G`).  Then for every rate and every
free ergodic action `S` of a finitely generated group there is a free ergodic action of `G` that is
not orbit equivalent to `S` with this rate.  The condition `HasOdometerOrbits G` holds for every
countably infinite amenable group, by `hasOdometerOrbits_of_isAmenable` in `AmenableGroups`.

The proof starts from the theorem for one transformation, `noRateForExtensions` in `Main`: for every
rate there is an extension `T` of the odometer that is not orbit equivalent to it with this rate.

Suppose that all free ergodic actions of `G` are `φ`-integrably orbit equivalent to `S`.  Then `T`
is orbit equivalent to the lifted action of `G`, this one to `S`, `S` to `σ`, and `σ` to the
odometer.  The tails of the four steps depend on `σ` and `φ` only, so the tail of the composition
does not depend on `T`.  By `lintegral_rateOf_lt_top` it gives one rate for all `T`.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace NoQuantitativeDye

/-! ## From tails back to exponents -/

/-- If `p x d` holds for some small `d` for most `x`, then `d` can be chosen as a function of `x`
with an integrable rate. -/
theorem exists_exponent {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {w : ℕ → ℕ} (p : X → ℤ → Prop)
    (h : ∀ᶠ n in atTop, μ {x | ∀ d, p x d → w n < d.natAbs} ≤ 2⁻¹ ^ n) :
    ∃ α : X → ℤ, (∀ᵐ x ∂μ, p x (α x)) ∧ ∫⁻ x, rateOf w ((α x).natAbs / 1) ∂μ < ∞ := by
  classical
  have h1 : ∀ x, ∃ d : ℤ, (∃ d', p x d') → p x d ∧ ∀ d', p x d' → d.natAbs ≤ d'.natAbs := by
    intro x
    by_cases hx : ∃ d', p x d'
    · have h2 : ∃ k : ℕ, ∃ d : ℤ, p x d ∧ d.natAbs = k := by
        obtain ⟨d, hd⟩ := hx
        exact ⟨d.natAbs, d, hd, rfl⟩
      obtain ⟨d, hd, hdk⟩ := Nat.find_spec h2
      refine ⟨d, fun _ ↦ ⟨hd, fun d' hd' ↦ ?_⟩⟩
      rw [hdk]
      exact Nat.find_min' h2 ⟨d', hd', rfl⟩
    · exact ⟨0, fun hx' ↦ absurd hx' hx⟩
  choose α hα using h1
  refine ⟨α, ?_, ?_⟩
  · have h2 : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.one_half_lt_one
    have h3 : μ {x | ¬ ∃ d, p x d} ≤ 0 := by
      refine ge_of_tendsto h2 (h.mono fun n hn ↦ (measure_mono fun x hx ↦ ?_).trans hn)
      intro d hd
      exact (hx ⟨d, hd⟩).elim
    have h4 : ∀ᵐ x ∂μ, ∃ d, p x d := ae_iff.2 (le_antisymm h3 bot_le)
    exact h4.mono fun x hx ↦ (hα x hx).1
  · refine lintegral_rateOf_lt_top w μ (fun x ↦ (α x).natAbs) ?_
    refine h.mono fun n hn ↦ (measure_mono fun x hx ↦ ?_).trans hn
    intro d hd
    have h2 : w n < (α x).natAbs := hx
    exact lt_of_lt_of_le h2 ((hα x ⟨d, hd⟩).2 d hd)

/-- For the powers of two transformations a tail gives back the definition of `Statement`. -/
theorem integrablyOrbitEquivalent_of_tail {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] {S : X ≃ᵐ X} {T : Y ≃ᵐ Y}
    (hT : MeasurePreserving T ν ν) {w : ℕ → ℕ}
    (h : TailEquivalent w one μ (powers S) one ν (powers T)) :
    IntegrablyOrbitEquivalent (rateOf w) μ S ν T := by
  obtain ⟨F, G, hF, hG, hGF, hFG, h1, h2⟩ := h
  have hone : Multiplicative.ofAdd (1 : ℤ) ∈ one := Finset.mem_singleton_self _
  obtain ⟨β, hβ, hβi⟩ := exists_exponent (μ := μ) (w := w)
    (fun x d ↦ F (S x) = (T.toEquiv ^ d) (F x)) (by
      refine (h1 _ hone).mono fun n hn ↦ (measure_mono fun x hx ↦ ?_).trans hn
      intro d hd
      have h3 : F (S x) = (T.toEquiv ^ d.toAdd) (F x) :=
        (congrArg F (zpow_one_apply S x)).symm.trans hd
      exact lt_of_lt_of_le (hx d.toAdd h3) (natAbs_le_len d))
  have hTF : ∀ᵐ x ∂μ, F (G (T (F x))) = T (F x) := by
    have h := (hT.comp hF).quasiMeasurePreserving.ae hFG
    exact h
  obtain ⟨α, hα, hαi⟩ := exists_exponent (μ := μ) (w := w)
    (fun x d ↦ T (F x) = F ((S.toEquiv ^ d) x)) (by
      refine (h2 _ hone).mono fun n hn ↦
        (measure_mono_ae ?_).trans ((hF.measure_preimage_le _).trans hn)
      filter_upwards [hGF, hTF] with x h3 h4 hx
      intro d hd
      have h5 : G (T (F x)) = (S.toEquiv ^ d.toAdd) (G (F x)) :=
        (congrArg G (zpow_one_apply T (F x))).symm.trans hd
      rw [h3] at h5
      have h6 : T (F x) = F ((S.toEquiv ^ d.toAdd) x) := by rw [← h5, h4]
      exact lt_of_lt_of_le (hx d.toAdd h6) (natAbs_le_len d))
  exact ⟨F, G, α, β, 1, hF, hG, hGF, hFG, hα, hβ, one_pos, hαi, hβi⟩

/-- For the powers of two transformations the definition for actions says the same as the
definition of `Statement`. -/
theorem actionsIntegrablyOrbitEquivalent_powers {X Y : Type} [MeasurableSpace X]
    [MeasurableSpace Y] (φ : ℝ≥0 → ℝ≥0) (μ : Measure X) (S : X ≃ᵐ X) (ν : Measure Y)
    (T : Y ≃ᵐ Y) :
    ActionsIntegrablyOrbitEquivalent φ one μ (powers S) one ν (powers T) ↔
      IntegrablyOrbitEquivalent φ μ S ν T := by
  constructor
  · rintro ⟨F, G, α, β, C, hF, hG, hGF, hFG, hα, hβ, hC, hαi, hβi⟩
    have hone : Multiplicative.ofAdd (1 : ℤ) ∈ one := Finset.mem_singleton_self _
    refine ⟨F, G, fun x ↦ (α (Multiplicative.ofAdd 1) x).toAdd,
      fun x ↦ (β (Multiplicative.ofAdd 1) x).toAdd, C, hF, hG, hGF, hFG, ?_, ?_, hC, ?_, ?_⟩
    · filter_upwards [hα _ hone] with x hx
      exact (zpow_one_apply T (F x)).symm.trans hx
    · filter_upwards [hβ _ hone] with x hx
      exact (congrArg F (zpow_one_apply S x)).symm.trans hx
    · simpa only [len_eq_natAbs] using hαi _ hone
    · simpa only [len_eq_natAbs] using hβi _ hone
  · rintro ⟨F, G, α, β, C, hF, hG, hGF, hFG, hα, hβ, hC, hαi, hβi⟩
    refine ⟨F, G, fun _ x ↦ Multiplicative.ofAdd (α x), fun _ x ↦ Multiplicative.ofAdd (β x), C,
      hF, hG, hGF, hFG, ?_, ?_, hC, ?_, ?_⟩
    · intro b hb
      obtain rfl : b = Multiplicative.ofAdd 1 := Finset.mem_singleton.1 hb
      filter_upwards [hα] with x hx
      exact (zpow_one_apply T (F x)).trans hx
    · intro a ha
      obtain rfl : a = Multiplicative.ofAdd 1 := Finset.mem_singleton.1 ha
      filter_upwards [hβ] with x hx
      exact (congrArg F (zpow_one_apply S x)).trans hx
    · intro _ _
      simpa only [len_eq_natAbs, toAdd_ofAdd] using hαi
    · intro _ _
      simpa only [len_eq_natAbs, toAdd_ofAdd] using hβi

/-! ## The deduction -/

theorem odometer_free (x : ℤ_[2]) (n : ℤ) (h : (odometer.toEquiv ^ n) x = x) : n = 0 := by
  rw [odometer_zpow, add_eq_left] at h
  exact_mod_cast h

/-- The step from extensions of the odometer to all groups with odometer orbits. -/
theorem noRateForGroupsWithOdometerOrbits_of_extensions (h : NoRateForExtensions) :
    NoRateForGroupsWithOdometerOrbits := by
  intro G _ hG A hA Λ _ B hB X _ _ μ _ S hS φ hφ
  obtain ⟨σ, hσ, horb⟩ := hG
  have : Countable G := countable_of_closure hA
  have horb' : ∀ᵐ x ∂haar, x ∈ sameOrbit σ odometer := by
    filter_upwards [horb] with x hx
    constructor
    · intro g
      have h1 : σ g x ∈ Set.range fun n : ℤ ↦ (odometer.toEquiv ^ n) x := by
        rw [← hx]
        exact ⟨g, rfl⟩
      obtain ⟨n, hn⟩ := h1
      exact ⟨n, hn.symm⟩
    · intro n
      have h1 : (odometer.toEquiv ^ n) x ∈ Set.range fun g ↦ σ g x := by
        rw [hx]
        exact ⟨n, rfl⟩
      obtain ⟨g, hg⟩ := h1
      exact ⟨g, hg.symm⟩
  have hσm : ∀ g, Measurable (σ g) := fun g ↦ (hσ.measurePreserving g).measurable
  have hRm : ∀ d, Measurable (powers odometer d) :=
    fun d ↦ (measurePreserving_powers measurePreserving_odometer d).measurable
  obtain ⟨w₁, hw₁⟩ := exists_tail_of_orbits (A := A) (μ := haar) (ρ := σ) (B := one)
    (τ' := powers odometer) closure_one hσm hRm fun a _ ↦ horb'.mono fun x hx ↦ by
      obtain ⟨n, hn⟩ := hx.1 a
      exact ⟨Multiplicative.ofAdd n, hn⟩
  obtain ⟨w₂, hw₂⟩ := exists_tail_of_orbits (A := one) (μ := haar) (ρ := powers odometer) (B := A)
    (τ' := σ) hA hRm hσm fun d _ ↦ horb'.mono fun x hx ↦ hx.2 d.toAdd
  have t₁ : Tail (fun n ↦ w₁ n + w₂ n) A haar σ one (powers odometer) id :=
    hw₁.mono fun n ↦ Nat.le_add_right _ _
  have t₂ : Tail (fun n ↦ w₁ n + w₂ n) one haar (powers odometer) A σ id :=
    hw₂.mono fun n ↦ Nat.le_add_left _ _
  generalize (fun n ↦ w₁ n + w₂ n) = w at t₁ t₂
  have hσR : TailEquivalent w A haar σ one haar (powers odometer) :=
    ⟨id, id, MeasurePreserving.id _, MeasurePreserving.id _, ae_of_all _ fun _ ↦ rfl,
      ae_of_all _ fun _ ↦ rfl, t₁, t₂⟩
  obtain ⟨u, hu⟩ := exists_tail_of_actions hφ
  by_contra hcon
  have hall : ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (ν : Measure Y)
      [IsProbabilityMeasure ν] [NullSingletonClass ν] (τ : G →* Equiv.Perm Y),
      IsFreeErgodic ν τ → TailEquivalent u A ν τ B μ S := by
    intro Y _ _ ν _ _ τ hτ
    refine hu hA hB hτ.measurePreserving hS.measurePreserving ?_
    by_contra hnot
    exact hcon ⟨Y, inferInstance, inferInstance, ν, inferInstance, inferInstance, τ, hτ, hnot⟩
  -- the tail of the composition, fixed before `T` is chosen
  obtain ⟨Y, _, _, ν, _, _, T, π, hT, hπ, hπT, hnot⟩ :=
    h (rateOf (lossTail A (lossTail B (lossTail A w u) u) w)) (tendsto_rateOf _)
  have hτ : IsFreeErgodic ν (lift σ odometer T π odometer_free) :=
    isFreeErgodic_lift odometer_free hσ horb' hT hπ hπT
  have hτT : TailEquivalent w A ν (lift σ odometer T π odometer_free) one ν (powers T) :=
    tailEquivalent_lift odometer_free horb' hT.toMeasurePreserving hπ hπT t₁ t₂
  have c₁ := hτT.symm.trans closure_one hA hB hτ.measurePreserving (hall Y ν _ hτ)
  have c₂ := c₁.trans closure_one hB hA hS.measurePreserving (hall ℤ_[2] haar σ hσ).symm
  have c₃ := c₂.trans closure_one hA closure_one hσ.measurePreserving hσR
  exact hnot (integrablyOrbitEquivalent_of_tail hT.toMeasurePreserving c₃.symm)

/-- **No quantitative Dye theorem for all groups with odometer orbits.** -/
theorem noRateForGroupsWithOdometerOrbits : NoRateForGroupsWithOdometerOrbits :=
  noRateForGroupsWithOdometerOrbits_of_extensions noRateForExtensions

end NoQuantitativeDye
