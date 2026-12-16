import GroupApproximation.TwoTapes.Collapse

/-!
# Two elements which do not commute have separated commutators

In a separated model the matrices of two noncommuting elements `x`, `y` have
`φ x φ y - φ y φ x` bounded away from zero, because the element `x y (y x)⁻¹` is.
-/

namespace GroupApproximation
namespace TwoTapes

open Filter Topology

universe u

theorem SeparatedModel.comm_sep {G : Type u} [Group G] (M : SeparatedModel G) {x y : G}
    (hxy : x * y ≠ y * x) : ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ i in M.l,
      κ ≤ hsSq ((M.φ i x).1 * (M.φ i y).1 - (M.φ i y).1 * (M.φ i x).1) := by
  have hc : x * y * (y * x)⁻¹ ≠ 1 := fun h ↦ hxy (mul_inv_eq_one.mp h)
  obtain ⟨c, hc0, hsep⟩ := M.sep _ hc
  have hsmall : (0 : ℝ) < c / 40 := by positivity
  have h1 := (M.mul x y).eventually (gt_mem_nhds hsmall)
  have h2 := (M.mul (x * y * (y * x)⁻¹) (y * x)).eventually (gt_mem_nhds hsmall)
  have h3 := (M.mul y x).eventually (gt_mem_nhds hsmall)
  refine ⟨c / 4, by positivity, ?_⟩
  filter_upwards [hsep, h1, h2, h3] with i hi e1 e2 e3
  rw [inv_mul_cancel_right] at e2
  rw [← hsSq_mul_unitary_right (M.φ i (y * x))] at hi
  have key : ((M.φ i (x * y * (y * x)⁻¹)).1 - 1) * (M.φ i (y * x)).1 =
      ((M.φ i x).1 * (M.φ i y).1 - (M.φ i y).1 * (M.φ i x).1) +
      (((M.φ i (x * y)).1 - (M.φ i x).1 * (M.φ i y).1) +
        (-((M.φ i (x * y)).1 - (M.φ i (x * y * (y * x)⁻¹)).1 * (M.φ i (y * x)).1) +
          -((M.φ i (y * x)).1 - (M.φ i y).1 * (M.φ i x).1))) := by
    rw [sub_mul, one_mul]; abel
  rw [key] at hi
  have b1 := hsSq_add_le ((M.φ i x).1 * (M.φ i y).1 - (M.φ i y).1 * (M.φ i x).1)
    (((M.φ i (x * y)).1 - (M.φ i x).1 * (M.φ i y).1) +
      (-((M.φ i (x * y)).1 - (M.φ i (x * y * (y * x)⁻¹)).1 * (M.φ i (y * x)).1) +
        -((M.φ i (y * x)).1 - (M.φ i y).1 * (M.φ i x).1)))
  have b2 := hsSq_add_le ((M.φ i (x * y)).1 - (M.φ i x).1 * (M.φ i y).1)
    (-((M.φ i (x * y)).1 - (M.φ i (x * y * (y * x)⁻¹)).1 * (M.φ i (y * x)).1) +
      -((M.φ i (y * x)).1 - (M.φ i y).1 * (M.φ i x).1))
  have b3 := hsSq_add_le
    (-((M.φ i (x * y)).1 - (M.φ i (x * y * (y * x)⁻¹)).1 * (M.φ i (y * x)).1))
    (-((M.φ i (y * x)).1 - (M.φ i y).1 * (M.φ i x).1))
  rw [hsSq_neg, hsSq_neg] at b3
  linarith

/-- The same for finitely many pairs, with one constant. -/
theorem SeparatedModel.comm_sep_all {G : Type u} [Group G] (M : SeparatedModel G) {β : Type*}
    [Finite β] {x y : β → G} (hxy : ∀ b, x b * y b ≠ y b * x b) : ∃ κ : ℝ, 0 < κ ∧
      ∀ᶠ i in M.l, ∀ b,
        κ ≤ hsSq ((M.φ i (x b)).1 * (M.φ i (y b)).1 - (M.φ i (y b)).1 * (M.φ i (x b)).1) := by
  choose κ hκ h using fun b ↦ M.comm_sep (hxy b)
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exact ⟨1, one_pos, Eventually.of_forall fun _ b ↦ (hβ.false b).elim⟩
  · obtain ⟨b₀, hb₀⟩ := Finite.exists_min κ
    refine ⟨κ b₀, hκ b₀, (eventually_all.mpr h).mono fun i hi b ↦ (hb₀ b).trans (hi b)⟩

end TwoTapes
end GroupApproximation
