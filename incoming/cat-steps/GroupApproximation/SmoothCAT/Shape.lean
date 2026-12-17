import GroupApproximation.SmoothCAT.Charts

/-!
# The lens at the apex of a cone

Let `z` be a point of a conic space `E` of dimension `n + 1`, and `o'` a point near `z` on a segment from `z` to `o`.
Let `a` be the distance from `z`, and `f = dist o' - dist o' z`. For suitable small positive numbers `k, k', b` the
LENS is the set of the points with `-b + k a ≤ f ≤ b - k' a`. It is small, because `(k + k') a ≤ 2 b` there.

`LensIsDisc`: the lens is the product of a disc `B` of dimension `n` and the interval `[-1, 1]`, where the segment
`{p} × [-1, 1]` is contracted to a point for each `p` in the boundary of `B`. The two ends are the two parts of the
boundary, `f = -b + k a` and `f = b - k' a`. So both are discs with the same boundary.

`LensIsServed`: near `z`, except at `z`, one motion decreases `f + k' a` and the distance from `o`; and it can be
chosen so that it decreases `f - k a` too, at the points where `f - k a ≤ -b + τ`.

`ShapeOfCone` says that there are arbitrarily small `k, k', b` with both properties. It also says that near `z`,
except at `z`, one motion decreases the distances from `o` and from `o'`. This does not depend on the lens, so in a
compact set without `z` the rate has a lower bound that is known before the lens. It is used in two cases. For
the critical points of a conic space `Y` it is used with `E = Y`. For the other points it is used for the sphere `Λ`
of a chart `pr`, with `pr z` and `pr p` in place of `z` and `o`, where `p` is a point of the segment from `z` to `o`.
-/

open Set Metric

namespace SmoothCAT

/-- The part of the lens at the apex `z` that concerns its shape. -/
def LensIsDisc (n : ℕ) {E : Type} [MetricSpace E] (z o' : E) (k k' b : ℝ) : Prop :=
  ∃ F : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 × Icc (-1 : ℝ) 1 → E, Continuous F ∧
    (∀ x, x ∈ range F ↔
      -b + k * dist z x ≤ dist o' x - dist o' z ∧ dist o' x - dist o' z ≤ b - k' * dist z x) ∧
    (∀ p q, F p = F q ↔ p.1 = q.1 ∧ (p.2 = q.2 ∨ ‖(p.1 : EuclideanSpace ℝ (Fin n))‖ = 1)) ∧
    (∀ p, dist o' (F p) - dist o' z = -b + k * dist z (F p) ↔
      (p.2 : ℝ) = -1 ∨ ‖(p.1 : EuclideanSpace ℝ (Fin n))‖ = 1) ∧
    ∀ p, dist o' (F p) - dist o' z = b - k' * dist z (F p) ↔
      (p.2 : ℝ) = 1 ∨ ‖(p.1 : EuclideanSpace ℝ (Fin n))‖ = 1

/-- The part of the lens at the apex `z` that concerns the motions, for the points at distance at most `ρ`
from `z`. -/
def LensIsServed (m : ℕ) (D : ℝ → ℝ → ℝ → ℝ) {E : Type} [MetricSpace E] (z o' o : E) (k k' b τ ρ : ℝ) : Prop :=
  ∀ x, x ≠ z → dist z x ≤ ρ → ∃ g ∈ Translations m m D E x, ∃ r > 0,
    Serves g x r (fun y => dist y o) ∧ Serves g x r (fun y => dist o' y + k' * dist z y) ∧
    (dist o' x - dist o' z - k * dist z x ≤ -b + τ → Serves g x r fun y => dist o' y - k * dist z y)

/-- PART B8. At each point `z` of a conic space of dimension `n + 1` there are arbitrarily small lenses. The number
`ρ₀`, up to which the motions are good, and the motions in the first clause do not depend on the lens. -/
def ShapeOfCone (n : ℕ) : Prop :=
  ∀ (D : ℝ → ℝ → ℝ → ℝ) (E : Type) [MetricSpace E] [ProperSpace E], IsCurved D E → IsConic (n + 1) D E →
    ∀ (z o : E), z ≠ o → (D = sphLaw → dist z o < Real.pi / 2) → ∃ R₀ > 0, ∀ o', Between z o' o → o' ≠ z →
      dist z o' ≤ R₀ → ∃ ρ₀ > 0,
        (∀ x, x ≠ z → dist z x ≤ ρ₀ → ∃ g ∈ Translations (n + 1) (n + 1) D E x, ∃ r > 0,
          Serves g x r (fun y => dist y o) ∧ Serves g x r fun y => dist o' y) ∧
        ∀ ρ > 0, ∃ k k' b τ : ℝ, 0 < k ∧ k ≤ ρ ∧ 0 < k' ∧ k' ≤ ρ ∧ 0 < b ∧ b ≤ ρ ∧ 0 < τ ∧
        2 * b ≤ ρ * (k + k') ∧ LensIsDisc n z o' k k' b ∧ LensIsServed (n + 1) D z o' o k k' b τ ρ₀

/-! ### The two halves

The lens is taken with `k' = q k` and `b = M k ^ 2`. The motions need a large `M`, the discs need a `q` that is large
for this `M`, and then `k` is small. -/

/-- FIRST HALF of part B8, from `BallsAreDiscs n` for the link of `z`. -/
def LensesAreDiscs (n : ℕ) : Prop :=
  ∀ (D : ℝ → ℝ → ℝ → ℝ) (E : Type) [MetricSpace E] [ProperSpace E], IsCurved D E → IsConic (n + 1) D E →
    ∀ z : E, ∃ R₀ > 0, ∀ o' : E, o' ≠ z → dist z o' ≤ R₀ → ∀ M > 0, ∃ q₀ > 0, ∀ q ≥ q₀, ∃ k₀ > 0, ∀ k > 0,
      k ≤ k₀ → LensIsDisc n z o' k (q * k) (M * k ^ 2)

/-- SECOND HALF of part B8, from `ChartOfCone` and `RimIsServed n` for the link of `z`. -/
def LensesAreServed (n : ℕ) : Prop :=
  ∀ (D : ℝ → ℝ → ℝ → ℝ) (E : Type) [MetricSpace E] [ProperSpace E], IsCurved D E → IsConic (n + 1) D E →
    ∀ (z o : E), z ≠ o → (D = sphLaw → dist z o < Real.pi / 2) → ∃ R₀ > 0, ∀ o', Between z o' o → o' ≠ z →
      dist z o' ≤ R₀ → ∃ ρ₀ > 0,
        (∀ x, x ≠ z → dist z x ≤ ρ₀ → ∃ g ∈ Translations (n + 1) (n + 1) D E x, ∃ r > 0,
          Serves g x r (fun y => dist y o) ∧ Serves g x r fun y => dist o' y) ∧
        ∃ M₀ > 0, ∀ M ≥ M₀, ∀ q > 0, ∃ k₀ > 0, ∀ k > 0, k ≤ k₀ → ∃ τ > 0,
          LensIsServed (n + 1) D z o' o k (q * k) (M * k ^ 2) τ ρ₀

theorem shapeOfCone_of_halves {n : ℕ} (h1 : LensesAreDiscs n) (h2 : LensesAreServed n) : ShapeOfCone n := by
  intro D E _ _ hD hE z o hz ho
  obtain ⟨R1, R1pos, k1⟩ := h1 D E hD hE z
  obtain ⟨R2, R2pos, k2⟩ := h2 D E hD hE z o hz ho
  refine ⟨min R1 R2, lt_min R1pos R2pos, fun o' b' ne le => ?_⟩
  obtain ⟨ρ₀, ρpos, c1, M, M0, c2⟩ := k2 o' b' ne (le.trans (min_le_right _ _))
  obtain ⟨q, q0, c3⟩ := k1 o' ne (le.trans (min_le_left _ _)) M M0
  obtain ⟨t1, t1pos, c4⟩ := c3 q le_rfl
  obtain ⟨t2, t2pos, c5⟩ := c2 M le_rfl q q0
  refine ⟨ρ₀, ρpos, c1, fun ρ ρ0 => ?_⟩
  -- a small number `k`
  obtain ⟨k, hk, l1, l2, l3, l4, l5, l6⟩ : ∃ k > 0, k ≤ t1 ∧ k ≤ t2 ∧ k ≤ ρ ∧ q * k ≤ ρ ∧ k ≤ 1 ∧ 2 * M * k ≤ ρ := by
    have p1 : 0 < ρ / q := div_pos ρ0 q0
    have p2 : 0 < ρ / (2 * M) := div_pos ρ0 (by linarith)
    refine ⟨min t1 (min t2 (min ρ (min (ρ / q) (min 1 (ρ / (2 * M)))))), lt_min t1pos (lt_min t2pos (lt_min ρ0
      (lt_min p1 (lt_min one_pos p2)))), min_le_left _ _, ?_, ?_, ?_, ?_, ?_⟩
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · have e := (min_le_right t1 (min t2 (min ρ (min (ρ / q) (min 1 (ρ / (2 * M))))))).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      rw [le_div_iff₀ q0] at e
      linarith
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    · have e := (min_le_right t1 (min t2 (min ρ (min (ρ / q) (min 1 (ρ / (2 * M))))))).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      rw [le_div_iff₀ (by linarith : 0 < 2 * M)] at e
      linarith
  have qk : 0 < q * k := mul_pos q0 hk
  have b0 : 0 < M * k ^ 2 := mul_pos M0 (pow_pos hk 2)
  have b1 : 2 * (M * k ^ 2) ≤ ρ * k := by
    have := mul_le_mul_of_nonneg_right l6 hk.le
    have e : 2 * (M * k ^ 2) = 2 * M * k * k := by ring
    rw [e]
    exact this
  have b2 : ρ * k ≤ ρ := mul_le_of_le_one_right ρ0.le l5
  have b3 : ρ * (k + q * k) = ρ * k + ρ * (q * k) := by ring
  have b4 : 0 < ρ * (q * k) := mul_pos ρ0 qk
  obtain ⟨τ, τ0, c6⟩ := c5 k hk l2
  exact ⟨k, q * k, M * k ^ 2, τ, hk, l3, qk, l4, b0, by linarith, τ0, by linarith, c4 k hk l1, c6⟩

end SmoothCAT
