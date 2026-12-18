import GroupApproximation.Kazhdan.Kazhdan
import GroupApproximation.Taut.Lr.Average
import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Averages contract if the lattice has property (T)

Let `Γ` be a cocompact subgroup of `G` with property (T), `π` an orthogonal representation of `Γ`
without a fixed vector, and `Φ` a continuous function on `G` with `Φ (γ g) = π γ (Φ g)`. Then the
average of `Φ` over a density `p` is shorter than `Φ`, by a factor that depends only on `p`
(`exists_contraction`).

The reason is as follows. Let `Ψ` be the average and `V g = ∫ p k ‖Φ (g k) - Ψ g‖ ^ 2`, so
`V = ∫ p k ‖Φ (g k)‖ ^ 2 - ‖Ψ g‖ ^ 2`. The averages at `g` and at `γ g` use the same values of `Φ`
with different weights, so their distance is at most a constant times the root of `V g`, as long as
the weights overlap. But `Ψ (γ g) = π γ (Ψ g)`, and some `γ` of a finite set moves `Ψ g` by
at least a constant times `‖Ψ g‖`.
-/

open MeasureTheory Topology
open GroupApproximation.Taut.Kazhdan (Domain)
open scoped RealInnerProductSpace

noncomputable section

namespace GroupApproximation.Taut.Lr

universe v w

/-- Without a fixed vector some element of a Kazhdan set moves a given vector. -/
theorem exists_moved {Γ : Type w} [Group Γ] {Q : Finset Γ} {ε : ℝ}
    (hT : IsKazhdanPair.{w, v} Γ Q ε) {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (π : Γ →* (E ≃ₗᵢ[ℝ] E)) (hπ : ∀ x, (∀ γ, π γ x = x) → x = 0) {x : E}
    (hx : x ≠ 0) : ∃ q ∈ Q, ε * ‖x‖ ≤ ‖π q x - x‖ := by
  by_contra h
  push Not at h
  have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨y, hy, hy'⟩ := hT.2 E π (‖x‖⁻¹ • x)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']) fun q hq => by
      rw [map_smul, ← smul_sub, norm_smul, norm_inv, norm_norm, inv_mul_lt_iff₀ h0, mul_comm]
      exact h q hq
  exact hy (hπ y hy')

theorem norm_sub_sq_le_two {E : Type*} [NormedAddCommGroup E] (a b c : E) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖c - b‖ ^ 2 + 2 * ‖c - a‖ ^ 2 := by
  have h : ‖a - b‖ ≤ ‖c - b‖ + ‖c - a‖ := by
    have h1 := norm_sub_le (c - b) (c - a)
    rwa [sub_sub_sub_cancel_left] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg (a - b)) h 2
  nlinarith [sq_nonneg (‖c - b‖ - ‖c - a‖)]

variable {G : Type w} [Group G] [TopologicalSpace G] [MeasurableSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] {μ : Measure G}
  [μ.IsHaarMeasure] {p : G → ℝ}

/-! ### The common part of two translates of a density -/

/-- The mass that `p` and its translate by `x` have in common. -/
def overlap (μ : Measure G) (p : G → ℝ) (x : G) : ℝ := ∫ k, min (p k) (p (x⁻¹ * k)) ∂μ

theorem min_eq_zero (h0 : ∀ g, 0 ≤ p g) (x k : G) (h : p k = 0) :
    min (p k) (p (x⁻¹ * k)) = 0 := by
  rw [h]
  exact min_eq_left (h0 _)

theorem continuous_overlap (hp : Continuous p) (hc : HasCompactSupport p) (h0 : ∀ g, 0 ≤ p g) :
    Continuous (overlap μ p) := by
  have h1 : Continuous (Function.uncurry fun x k : G => min (p k) (p (x⁻¹ * k))) :=
    (hp.comp continuous_snd).min (hp.comp (continuous_fst.inv.mul continuous_snd))
  have h2 := continuous_parametric_integral_of_continuous (μ := μ) h1 hc.isCompact
  refine h2.congr fun x => setIntegral_eq_integral_of_forall_compl_eq_zero fun k hk => ?_
  exact min_eq_zero h0 x k (image_eq_zero_of_notMem_tsupport hk)

theorem hasCompactSupport_min (hc : HasCompactSupport p) (h0 : ∀ g, 0 ≤ p g) (x : G) :
    HasCompactSupport fun k => min (p k) (p (x⁻¹ * k)) :=
  hc.mono fun k hk h => hk (min_eq_zero h0 x k h)

theorem continuous_min (hp : Continuous p) (x : G) :
    Continuous fun k => min (p k) (p (x⁻¹ * k)) :=
  hp.min (hp.comp (continuous_const_mul x⁻¹))

theorem overlap_pos (hp : Continuous p) (hc : HasCompactSupport p) (h0 : ∀ g, 0 ≤ p g)
    (h1 : 0 < p 1) {x : G} (hx : 0 < p x) : 0 < overlap μ p x := by
  refine (continuous_min hp x).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (hasCompactSupport_min hc h0 x) (fun k => le_min (h0 _) (h0 _)) (x := x) ?_
  rw [inv_mul_cancel]
  exact (lt_min hx h1).ne'

theorem exists_overlap_le (hp : Continuous p) (hc : HasCompactSupport p) (h0 : ∀ g, 0 ≤ p g)
    (h1 : 0 < p 1) {K : Set G} (hK : IsCompact K) (hx : ∀ x ∈ K, 0 < p x) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ K, a ≤ overlap μ p x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => hx.elim⟩
  obtain ⟨x, hxK, hmin⟩ := hK.exists_isMinOn hne (continuous_overlap (μ := μ) hp hc h0).continuousOn
  exact ⟨overlap μ p x, overlap_pos hp hc h0 h1 (hx x hxK), fun y hy => hmin hy⟩

/-! ### The variance -/

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {Φ : G → E}

/-- The mean square distance of the values of `Φ` from their average. -/
def variance (μ : Measure G) (p : G → ℝ) (Φ : G → E) (g : G) : ℝ :=
  ∫ k, p k * ‖Φ (g * k) - conv μ p Φ g‖ ^ 2 ∂μ

theorem integrable_weight (hp : Continuous p) (hc : HasCompactSupport p) {θ : G → ℝ}
    (hθ : Continuous θ) : Integrable (fun k => p k * θ k) μ :=
  (hp.mul hθ).integrable_of_hasCompactSupport hc.mul_right

theorem continuous_dist_sq (hΦ : Continuous Φ) (g : G) (a : E) :
    Continuous fun k => ‖Φ (g * k) - a‖ ^ 2 :=
  ((hΦ.comp (continuous_const_mul g)).sub continuous_const).norm.pow 2

theorem variance_nonneg (h0 : ∀ g, 0 ≤ p g) (g : G) : 0 ≤ variance μ p Φ g :=
  integral_nonneg fun k => mul_nonneg (h0 k) (sq_nonneg _)

theorem variance_eq (hp : Continuous p) (hc : HasCompactSupport p) (hp1 : ∫ k, p k ∂μ = 1)
    (hΦ : Continuous Φ) (g : G) :
    variance μ p Φ g = conv μ p (fun x => ‖Φ x‖ ^ 2) g - ‖conv μ p Φ g‖ ^ 2 := by
  obtain ⟨a, ha⟩ : ∃ a, a = conv μ p Φ g := ⟨_, rfl⟩
  have i1 : Integrable (fun k => p k * ‖Φ (g * k)‖ ^ 2) μ :=
    integrable_weight hp hc ((hΦ.comp (continuous_const_mul g)).norm.pow 2)
  have i2 : Integrable (fun k => ⟪a, p k • Φ (g * k)⟫) μ :=
    (integrable_conv hp hc hΦ g).const_inner a
  have i3 : Integrable (fun k => p k * ‖a‖ ^ 2) μ :=
    (hp.integrable_of_hasCompactSupport hc).mul_const _
  have i4 : Integrable (fun k => p k * ‖Φ (g * k)‖ ^ 2 - 2 * ⟪a, p k • Φ (g * k)⟫) μ :=
    i1.sub (i2.const_mul 2)
  have h1 : ∫ k, ⟪a, p k • Φ (g * k)⟫ ∂μ = ‖a‖ ^ 2 := by
    rw [integral_inner (integrable_conv hp hc hΦ g) a, ← real_inner_self_eq_norm_sq]
    exact congrArg (fun b : E => ⟪a, b⟫) ha.symm
  have h2 : variance μ p Φ g =
      ∫ k, (p k * ‖Φ (g * k)‖ ^ 2 - 2 * ⟪a, p k • Φ (g * k)⟫ + p k * ‖a‖ ^ 2) ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    change p k * ‖Φ (g * k) - conv μ p Φ g‖ ^ 2 =
      p k * ‖Φ (g * k)‖ ^ 2 - 2 * ⟪a, p k • Φ (g * k)⟫ + p k * ‖a‖ ^ 2
    rw [← ha, norm_sub_sq_real, real_inner_smul_right, real_inner_comm a]
    ring
  rw [h2, integral_add i4 i3, integral_sub i1 (i2.const_mul 2),
    integral_const_mul, h1, integral_mul_const, hp1, ← ha]
  change ∫ k, p k * ‖Φ (g * k)‖ ^ 2 ∂μ - 2 * ‖a‖ ^ 2 + 1 * ‖a‖ ^ 2 =
    ∫ k, p k * ‖Φ (g * k)‖ ^ 2 ∂μ - ‖a‖ ^ 2
  ring

/-- Two averages whose weights overlap are close if the variances are small. -/
theorem overlap_mul_le (hp : Continuous p) (hc : HasCompactSupport p) (h0 : ∀ g, 0 ≤ p g)
    (hΦ : Continuous Φ) (g x : G) :
    overlap μ p x * ‖conv μ p Φ (g * x) - conv μ p Φ g‖ ^ 2 ≤
      2 * variance μ p Φ g + 2 * variance μ p Φ (g * x) := by
  obtain ⟨a, ha⟩ : ∃ a, a = conv μ p Φ g := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = conv μ p Φ (g * x) := ⟨_, rfl⟩
  have hp' : Continuous fun k => p (x⁻¹ * k) := hp.comp (continuous_const_mul x⁻¹)
  have hc' : HasCompactSupport fun k => p (x⁻¹ * k) := hc.comp_homeomorph (Homeomorph.mulLeft x⁻¹)
  have i1 : Integrable (fun k => p k * ‖Φ (g * k) - a‖ ^ 2) μ :=
    integrable_weight hp hc (continuous_dist_sq hΦ g a)
  have i2 : Integrable (fun k => p (x⁻¹ * k) * ‖Φ (g * k) - b‖ ^ 2) μ :=
    integrable_weight hp' hc' (continuous_dist_sq hΦ g b)
  have h1 : variance μ p Φ (g * x) = ∫ k, p (x⁻¹ * k) * ‖Φ (g * k) - b‖ ^ 2 ∂μ := by
    rw [← integral_mul_left_eq_self (μ := μ) (fun k => p (x⁻¹ * k) * ‖Φ (g * k) - b‖ ^ 2) x]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    change p k * ‖Φ (g * x * k) - conv μ p Φ (g * x)‖ ^ 2 =
      p (x⁻¹ * (x * k)) * ‖Φ (g * (x * k)) - b‖ ^ 2
    rw [inv_mul_cancel_left, mul_assoc, ← hb]
  have h2 : variance μ p Φ g = ∫ k, p k * ‖Φ (g * k) - a‖ ^ 2 ∂μ := by rw [ha, variance]
  have i3 : Integrable (fun k => min (p k) (p (x⁻¹ * k)) * ‖b - a‖ ^ 2) μ :=
    ((continuous_min hp x).integrable_of_hasCompactSupport
      (hasCompactSupport_min hc h0 x)).mul_const _
  rw [h1, h2, ← ha, ← hb, overlap, ← integral_mul_const, ← integral_const_mul,
    ← integral_const_mul, ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
  refine integral_mono i3 ((i1.const_mul 2).add (i2.const_mul 2)) fun k => ?_
  change min (p k) (p (x⁻¹ * k)) * ‖b - a‖ ^ 2 ≤
    2 * (p k * ‖Φ (g * k) - a‖ ^ 2) + 2 * (p (x⁻¹ * k) * ‖Φ (g * k) - b‖ ^ 2)
  have h3 : 0 ≤ min (p k) (p (x⁻¹ * k)) := le_min (h0 _) (h0 _)
  have h4 := mul_le_mul_of_nonneg_left (norm_sub_sq_le_two b a (Φ (g * k))) h3
  have h5 := mul_le_mul_of_nonneg_right (min_le_left (p k) (p (x⁻¹ * k)))
    (sq_nonneg ‖Φ (g * k) - a‖)
  have h6 := mul_le_mul_of_nonneg_right (min_le_right (p k) (p (x⁻¹ * k)))
    (sq_nonneg ‖Φ (g * k) - b‖)
  linarith

/-! ### The contraction -/

variable {Γ : Subgroup G}

/-- **Averages contract.** There is a compact set such that every density that is positive on it
has a factor `c < 1` for all orthogonal representations of `Γ` without a fixed vector. -/
theorem exists_contraction [Countable Γ] [μ.IsMulRightInvariant] {Q : Finset Γ} {ε : ℝ}
    (hT : IsKazhdanPair.{w, v} Γ Q ε) (D : Domain μ Γ) (hD : IsCompact (closure D.carrier)) :
    ∃ K : Set G, IsCompact K ∧ ∀ p : G → ℝ, Continuous p → HasCompactSupport p → (∀ g, 0 ≤ p g) →
      ∫ k, p k ∂μ = 1 → (∀ x ∈ K, 0 < p x) → ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
        ∀ (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
          (π : Γ →* (E ≃ₗᵢ[ℝ] E)), (∀ x, (∀ γ, π γ x = x) → x = 0) → ∀ Φ : G → E, Continuous Φ →
            (∀ (γ : Γ) (g : G), Φ (γ • g) = π γ (Φ g)) →
              ∫ g in D.carrier, ‖conv μ p Φ g‖ ^ 2 ∂μ ≤ c * ∫ g in D.carrier, ‖Φ g‖ ^ 2 ∂μ := by
  let j : Γ → G → G := fun q g => g⁻¹ * ((q : G) * g)
  have hj : ∀ q, Continuous (j q) := fun q =>
    continuous_id.inv.mul (continuous_const.mul continuous_id)
  refine ⟨{1} ∪ ⋃ q ∈ Q, j q '' closure D.carrier,
    isCompact_singleton.union (Q.isCompact_biUnion fun q _ => hD.image (hj q)), ?_⟩
  intro p hp hc h0 hp1 hpos
  obtain ⟨a, ha, hov⟩ := exists_overlap_le (μ := μ) hp hc h0 (hpos 1 (Or.inl rfl))
    (Q.isCompact_biUnion fun q _ => hD.image (hj q)) fun x hx => hpos x (Or.inr hx)
  have hε : 0 < ε := hT.1
  have hea : 0 < ε ^ 2 * a := mul_pos (pow_pos hε 2) ha
  refine ⟨4 / (ε ^ 2 * a + 4), by positivity, ?_, ?_⟩
  · rw [div_lt_one (by positivity)]
    linarith
  intro E _ _ _ π hπ Φ hΦ hi
  have hΨ : ∀ (γ : Γ) (g : G), conv μ p Φ (γ • g) = π γ (conv μ p Φ g) := fun γ g =>
    conv_equiv p fun k => (congrArg Φ (mul_assoc (γ : G) g k)).trans (hi γ (g * k))
  have hV : ∀ (γ : Γ) (g : G), variance μ p Φ (γ • g) = variance μ p Φ g := fun γ g => by
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    have h1 : Φ (γ • g * k) = π γ (Φ (g * k)) :=
      (congrArg Φ (mul_assoc (γ : G) g k)).trans (hi γ (g * k))
    change p k * ‖Φ (γ • g * k) - conv μ p Φ (γ • g)‖ ^ 2 =
      p k * ‖Φ (g * k) - conv μ p Φ g‖ ^ 2
    rw [h1, hΨ, ← map_sub, LinearIsometryEquiv.norm_map]
  -- the inequality at one point
  have key : ∀ g ∈ D.carrier, (ε ^ 2 * a + 4) * ‖conv μ p Φ g‖ ^ 2 ≤
      4 * conv μ p (fun x => ‖Φ x‖ ^ 2) g := fun g hg => by
    have h1 := variance_eq hp hc hp1 hΦ g
    have h2 : ε ^ 2 * a * ‖conv μ p Φ g‖ ^ 2 ≤ 4 * variance μ p Φ g := by
      rcases eq_or_ne (conv μ p Φ g) 0 with hz | hz
      · rw [hz, norm_zero]
        have := variance_nonneg (μ := μ) (Φ := Φ) h0 g
        linarith
      obtain ⟨q, hq, hqm⟩ := exists_moved hT π hπ hz
      have h3 : g * j q g = q • g := mul_inv_cancel_left g _
      have h4 := overlap_mul_le (μ := μ) hp hc h0 hΦ g (j q g)
      rw [h3, hV, hΨ] at h4
      have h5 : a ≤ overlap μ p (j q g) :=
        hov _ (Set.mem_biUnion hq (Set.mem_image_of_mem _ (subset_closure hg)))
      have h6 := pow_le_pow_left₀ (mul_nonneg hε.le (norm_nonneg _)) hqm 2
      calc ε ^ 2 * a * ‖conv μ p Φ g‖ ^ 2 = a * (ε * ‖conv μ p Φ g‖) ^ 2 := by ring
        _ ≤ a * ‖π q (conv μ p Φ g) - conv μ p Φ g‖ ^ 2 := mul_le_mul_of_nonneg_left h6 ha.le
        _ ≤ overlap μ p (j q g) * ‖π q (conv μ p Φ g) - conv μ p Φ g‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
        _ ≤ 4 * variance μ p Φ g := by linarith
    linarith
  have hn : Continuous fun x => ‖Φ x‖ ^ 2 := hΦ.norm.pow 2
  have hc2 : Continuous fun g => ‖conv μ p Φ g‖ ^ 2 := (continuous_conv hp hc hΦ).norm.pow 2
  have h1 := setIntegral_mono_on ((integrableOn_domain D hD hc2).const_mul (ε ^ 2 * a + 4))
    ((integrableOn_domain D hD (continuous_conv (μ := μ) hp hc hn)).const_mul 4)
    D.measurableSet key
  rw [integral_const_mul, integral_const_mul, setIntegral_conv D hD hp hc hn fun γ g => by
    rw [hi, LinearIsometryEquiv.norm_map], hp1, one_mul] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact h1

end GroupApproximation.Taut.Lr
