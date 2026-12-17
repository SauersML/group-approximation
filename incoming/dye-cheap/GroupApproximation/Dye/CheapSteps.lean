import GroupApproximation.Dye.Step
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Cheap steps do not add up

`cheapStepsDoNotAddUp`: for every unbounded rate `φ` there are ergodic transformations `Q` and `T`
such that the `2`-adic odometer and `Q` are `φ`-integrably orbit equivalent, `Q` and `T` are so too,
but the odometer and `T` are not.  So `φ`-integrable orbit equivalence is not transitive.
`cheapStepsDoNotAddUp_rpow` is the case `φ t = t ^ p` with `0 < p < 1`.

The definitions are in `CheapStatement.lean`.  The proof: all three transformations have the same
orbits, and the first two equivalences are the identity (`TwoWalks.lean`).  Suppose that there is an
equivalence `F` of the odometer and `T`, and compare the types of `F x` and `F (x + w)`, where `w`
is divisible by a high power of `2`.

* At a fixed level `i₀` they agree for most `x`, since the translation by `w` is close to the
  identity (`exists_forall_measureReal_ne_le`).
* At a high level they agree for few `x`, for some `w` (`exists_measureReal_eq_le`).
* From one level to the next the measure of agreement grows only by a small number, and the sum of
  these numbers is small (`Matching.agree_le`).
-/

open Filter Finset MeasureTheory
open scoped NNReal Topology

namespace NoQuantitativeDye

variable {φ : ℝ≥0 → ℝ≥0}

theorem Scales.strictMono_U (c : Scales φ) : StrictMono c.U := strictMono_nat_of_lt_succ fun i ↦ by
  have h1 := c.U_le i
  have h2 := c.h_succ i
  have h3 := c.h_lt (i + 1)
  have h4 := c.R_le_U (i + 1)
  omega

namespace Matching

variable (c : Scales φ) (E : Matching φ c.shortOrder.walk)

theorem agree_le_add (hφ : IsRate φ) (i₀ n : ℕ) {w : ℤ_[2]}
    (hw : ∀ i < i₀ + n, pos (c.U i) w = 0) :
    haar.real (E.Agree c i₀ w) ≤ haar.real (E.Agree c (i₀ + n) w) +
      (5 * E.A + 7) * ((1 / 2) ^ i₀ - (1 / 2) ^ (i₀ + n)) := by
  induction n with
  | zero => rw [add_zero, sub_self, mul_zero, add_zero]
  | succ n ih =>
    have h1 := ih fun i hi ↦ hw i (by omega)
    have h2 := E.agree_le c hφ (i₀ + n) (hw (i₀ + n) (by omega))
    have h3 : (1 / 2 : ℝ) ^ (i₀ + n + 5) ≤ (1 / 2) ^ (i₀ + n + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h4 : (1 / 2 : ℝ) ^ (i₀ + n) = 2 * (1 / 2) ^ (i₀ + n + 1) := by
      rw [pow_succ]
      ring
    rw [h4] at h1
    rw [← add_assoc i₀ n 1]
    have h5 : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
    linarith

/-- There is no matching of the odometer with the walk of `T`. -/
theorem false_of_isRate (hφ : IsRate φ) : False := by
  have hA : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
  set K : ℝ := 11 * E.A + 14 with hK
  have hK0 : 0 < K := by positivity
  -- the first level
  obtain ⟨i₀, hi₀⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 / K by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hsmall : K * (1 / 2) ^ i₀ < 1 / 2 := by
    rw [lt_div_iff₀ hK0] at hi₀
    linarith
  -- the last level
  obtain ⟨n₀, hn₀⟩ := exists_forall_measureReal_ne_le (E.measurable_typ c i₀)
    (fun x ↦ c.typ_lt i₀ (E.F x)) (show (0 : ℝ) < 1 / 4 by norm_num)
  set I := i₀ + n₀ with hI
  set n := c.U I
  have hnn : n₀ ≤ n := le_trans (Nat.le_add_left n₀ i₀) c.strictMono_U.le_apply
  -- some translation separates the types of the last level
  have hη : ∀ l, haar.real {x | c.typ (I + 1) (E.F x) = l} ≤ (1 / 2) ^ (I + 1) := by
    intro l
    have h1 : haar.real {x | c.typ (I + 1) (E.F x) = l} = haar.real {z | c.typ (I + 1) z = l} :=
      E.measurePreserving_F.measureReal_preimage
        ((c.typing.measurable_typ (I + 1)) (MeasurableSet.singleton l)).nullMeasurableSet
    rw [h1]
    exact (c.measureReal_typ_eq_le (I + 1) l).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have hκ : haar.real {x | c.typ (I + 1) (E.F (base n x)) ≠ c.typ (I + 1) (E.F x)} ≤
      (2 * E.A + 2) * (1 / 2) ^ (I + 1) := by
    have hm := c.S'_le I
    refine (measureReal_mono fun x hx ↦ ?_).trans (E.measureReal_bad_le hφ (U := n) (m := c.m I)
      (n := I + 1) (j := I + 1) (by rw [c.h_succ]; exact Nat.le_add_right _ _) (by omega)
      (c.dear_U I))
    refine ⟨0, Nat.two_pow_pos _, fun h1 ↦ hx ?_⟩
    have h2 := h1.1
    rw [Nat.cast_zero, add_zero] at h2
    exact (c.typing.typ_eq (I + 1) _ _ h2).symm
  obtain ⟨w, hw, hsep⟩ := exists_measureReal_eq_le (E.measurable_typ c (I + 1)) n hη hκ
  have hsep' : haar.real (E.Agree c (i₀ + (n₀ + 1)) w) ≤
      (1 / 2) ^ (I + 1) + 3 * ((2 * E.A + 2) * (1 / 2) ^ (I + 1)) := hsep
  -- from the first to the last level
  have h1 := E.agree_le_add c hφ i₀ (n₀ + 1) (w := w) fun i hi ↦
    pos_zero_of_le (c.strictMono_U.monotone (by omega)) hw
  -- at the first level most types agree
  have h3 := hn₀ n hnn w hw
  have h4 : (1 : ℝ) ≤ haar.real (E.Agree c i₀ w) +
      haar.real {x | c.typ i₀ (E.F x) ≠ c.typ i₀ (E.F (x + w))} := by
    have h5 := measureReal_union_le (μ := haar) (E.Agree c i₀ w)
      {x | c.typ i₀ (E.F x) ≠ c.typ i₀ (E.F (x + w))}
    have h6 : E.Agree c i₀ w ∪ {x | c.typ i₀ (E.F x) ≠ c.typ i₀ (E.F (x + w))} = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ em (c.typ i₀ (E.F x) = c.typ i₀ (E.F (x + w)))
    rwa [h6, probReal_univ] at h5
  have h7 : (1 / 2 : ℝ) ^ (I + 1) ≤ (1 / 2) ^ i₀ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h8 : (0 : ℝ) ≤ (1 / 2) ^ (i₀ + (n₀ + 1)) := by positivity
  have h9 : (5 * E.A + 7) * ((1 / 2) ^ i₀ - (1 / 2) ^ (i₀ + (n₀ + 1))) ≤
      (5 * E.A + 7) * (1 / 2 : ℝ) ^ i₀ :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h10 : (1 + 3 * (2 * E.A + 2)) * (1 / 2 : ℝ) ^ (I + 1) ≤
      (1 + 3 * (2 * E.A + 2)) * (1 / 2) ^ i₀ := mul_le_mul_of_nonneg_left h7 (by positivity)
  have h11 : K * (1 / 2 : ℝ) ^ i₀ = (5 * E.A + 7) * (1 / 2) ^ i₀ +
      (1 + 3 * (2 * E.A + 2)) * (1 / 2) ^ i₀ := by
    rw [hK]
    ring
  linarith

end Matching

/-! ## The theorems -/

/-- **Cheap steps do not add up.**  For every unbounded rate `φ` there are ergodic transformations
`Q` and `T` such that the `2`-adic odometer and `Q` are `φ`-integrably orbit equivalent, `Q` and `T`
are `φ`-integrably orbit equivalent, but the odometer and `T` are not. -/
theorem cheapStepsDoNotAddUp : CheapStepsDoNotAddUp := by
  intro φ hφ hub
  obtain ⟨c⟩ := hφ.exists_scales hub
  obtain ⟨Q, hQ, hQe⟩ := c.longOrder.walk.exists_follows
  obtain ⟨T, hT, hTe⟩ := c.shortOrder.walk.exists_follows
  refine ⟨Q, T, hQe, hTe, c.odometer_long hφ.mono hQ, c.long_short hφ.mono hQ hT, fun hOE ↦ ?_⟩
  obtain ⟨E⟩ := exists_matching hφ hT hOE
  exact E.false_of_isRate c hφ

theorem isRate_rpow {p : ℝ} (hp : 0 < p) (hp1 : p < 1) : IsRate fun t ↦ t ^ p where
  concaveOn := NNReal.concaveOn_rpow hp.le hp1.le
  mono := NNReal.monotone_rpow_of_nonneg hp.le
  map_zero := NNReal.zero_rpow hp.ne'
  tendsto_div := by
    have h1 : Tendsto (fun t : ℝ≥0 ↦ (t ^ (1 - p))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (NNReal.tendsto_rpow_atTop (by linarith))
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [NNReal.rpow_sub ht.ne', NNReal.rpow_one, inv_div]

/-- **`L ^ p` orbit equivalence is not transitive for `0 < p < 1`.** -/
theorem cheapStepsDoNotAddUp_rpow {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ∃ Q T : ℤ_[2] ≃ᵐ ℤ_[2], Ergodic Q haar ∧ Ergodic T haar ∧
      IntegrablyOrbitEquivalent (fun t ↦ t ^ p) haar odometer haar Q ∧
      IntegrablyOrbitEquivalent (fun t ↦ t ^ p) haar Q haar T ∧
      ¬ IntegrablyOrbitEquivalent (fun t ↦ t ^ p) haar odometer haar T := by
  refine cheapStepsDoNotAddUp _ (isRate_rpow hp hp1) fun hb ↦ ?_
  obtain ⟨B, hB⟩ := hb
  obtain ⟨t, ht⟩ := ((NNReal.tendsto_rpow_atTop hp).eventually_gt_atTop B).exists
  exact absurd (hB ⟨t, rfl⟩) (not_le.2 ht)

end NoQuantitativeDye
