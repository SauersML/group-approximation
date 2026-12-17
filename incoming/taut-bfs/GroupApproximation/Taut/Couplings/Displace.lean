import GroupApproximation.Taut.Couplings.Statement
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# The strong ICC property from displacements

`G` acts by isometries on a metric space `H`. Suppose that an element `g` that moves the points
`c i n • x` by distances that do not tend to infinity with `n`, for each of countably many sequences
`c i` in `G`, is `1`. Then the only probability measure on `G` that is invariant under conjugation is
the point mass at `1` (`stronglyICC_id_of_displacement`).

The reason: the distance from `c • x` to `g • c • x` is the distance from `x` to `(c⁻¹ g c) • x`. If `g` is
chosen by a measure that is invariant under conjugation, the distribution of this number does not
depend on `c`, so along a sequence it tends to infinity with probability `0`.

No boundary at infinity is needed. The strong ICC property is from U. Bader, A. Furman and R. Sauer,
arXiv:1006.5193, where it is proved in another way.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GroupApproximation.Taut.Couplings

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] {κ : Measure G}

/-- A function of `c⁻¹ g c` does not tend to infinity along a sequence of elements `c`, for almost
all `g`. -/
theorem ae_not_tendsto_conj [IsProbabilityMeasure κ]
    (hκ : ∀ h : G, κ.map (fun x => h * x * h⁻¹) = κ) {d : G → ℝ} (hd : Measurable d) (c : ℕ → G) :
    ∀ᵐ g ∂κ, ¬ Tendsto (fun n => d ((c n)⁻¹ * g * ((c n)⁻¹)⁻¹)) atTop atTop := by
  let E : ℕ → Set G := fun K => {g | (K : ℝ) < d g}
  have hE : ∀ K, MeasurableSet (E K) := fun K => measurableSet_lt measurable_const hd
  let A : ℕ → ℕ → Set G := fun K n => (fun g => (c n)⁻¹ * g * ((c n)⁻¹)⁻¹) ⁻¹' E K
  have hA : ∀ K n, κ (A K n) = κ (E K) := by
    intro K n
    have hc : Measurable fun g : G => (c n)⁻¹ * g * ((c n)⁻¹)⁻¹ :=
      (measurable_const.mul measurable_id).mul measurable_const
    have h1 : κ (A K n) = κ.map (fun g => (c n)⁻¹ * g * ((c n)⁻¹)⁻¹) (E K) :=
      (Measure.map_apply hc (hE K)).symm
    rw [h1, hκ]
  let V : ℕ → ℕ → Set G := fun K N => ⋂ n : {n : ℕ // N ≤ n}, A K n
  have hV : ∀ K, Monotone (V K) := fun K N N' h g hg =>
    mem_iInter.2 fun n => mem_iInter.1 hg ⟨n, h.trans n.2⟩
  have hsub : ∀ K, {g | Tendsto (fun n => d ((c n)⁻¹ * g * ((c n)⁻¹)⁻¹)) atTop atTop} ⊆
      ⋃ N, V K N := by
    intro K g hg
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_atTop.1 hg) ((K : ℝ) + 1))
    refine mem_iUnion.2 ⟨N, mem_iInter.2 fun n => ?_⟩
    have h1 : (K : ℝ) + 1 ≤ d ((c n)⁻¹ * g * ((c n)⁻¹)⁻¹) := hN n n.2
    exact lt_of_lt_of_le (lt_add_one _) h1
  have hle : ∀ K, κ {g | Tendsto (fun n => d ((c n)⁻¹ * g * ((c n)⁻¹)⁻¹)) atTop atTop} ≤ κ (E K) := by
    intro K
    refine (measure_mono (hsub K)).trans ?_
    rw [(hV K).measure_iUnion]
    refine iSup_le fun N => ?_
    rw [← hA K N]
    exact measure_mono (iInter_subset (fun n : {n : ℕ // N ≤ n} => A K n) ⟨N, le_rfl⟩)
  have hempty : ⋂ K, E K = ∅ := by
    refine eq_empty_of_forall_notMem fun g hg => ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (d g)
    have h1 : (K : ℝ) < d g := mem_iInter.1 hg K
    exact lt_asymm hK h1
  have hanti : Antitone E := fun K K' h g hg => by
    have h1 : (K' : ℝ) < d g := hg
    have h2 : (K : ℝ) ≤ K' := Nat.cast_le.2 h
    exact lt_of_le_of_lt h2 h1
  have hlim := tendsto_measure_iInter_atTop (μ := κ) (s := E) (fun K => (hE K).nullMeasurableSet)
    hanti ⟨0, measure_ne_top κ _⟩
  rw [hempty, measure_empty] at hlim
  rw [ae_iff]
  refine measure_mono_null (fun g hg => not_not.1 hg) ?_
  exact le_antisymm (ge_of_tendsto' hlim hle) zero_le

/-- **Strongly ICC from displacements.** -/
theorem stronglyICC_id_of_displacement {H I : Type*} [Countable I] [PseudoMetricSpace H]
    [MulAction G H] (hiso : ∀ (g : G) (y z : H), dist (g • y) (g • z) = dist y z) (x : H)
    (hx : Measurable fun g : G => dist x (g • x)) (c : I → ℕ → G)
    (hgeo : ∀ g : G, (∀ i, ¬ Tendsto (fun n => dist (c i n • x) (g • c i n • x)) atTop atTop) →
      g = 1) : StronglyICC (MonoidHom.id G) := by
  intro κ hprob hκ
  have h1 : ∀ᵐ g ∂κ, ∀ i, ¬ Tendsto
      (fun n => dist x (((c i n)⁻¹ * g * ((c i n)⁻¹)⁻¹) • x)) atTop atTop :=
    ae_all_iff.2 fun i => ae_not_tendsto_conj hκ hx (c i)
  filter_upwards [h1] with g hg
  refine hgeo g fun i => ?_
  have e : (fun n => dist (c i n • x) (g • c i n • x)) =
      fun n => dist x (((c i n)⁻¹ * g * ((c i n)⁻¹)⁻¹) • x) := by
    funext n
    rw [← hiso (c i n) x, inv_inv, smul_smul, smul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel,
      one_mul]
  rw [e]
  exact hg i

end GroupApproximation.Taut.Couplings
