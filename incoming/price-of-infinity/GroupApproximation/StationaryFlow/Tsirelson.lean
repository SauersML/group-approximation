import GroupApproximation.StationaryFlow.LowerBound

/-!
# Tsirelson's Question 1

On `ℤ²` a ball of radius `n` lies in the square `[-n, n]²`, so it has at most `(2 n + 1)² ≤ 9 n²`
elements.  The lower bound with `D = 2` excludes a finite moment of order `1 / 2`.
-/

namespace GroupApproximation.StationaryFlow

open MeasureTheory
open scoped Pointwise

universe w

/-- The group `ℤ²`, written multiplicatively. -/
abbrev Plane : Type := Multiplicative (ℤ × ℤ)

/-- One step to the right. -/
def east : Plane := Multiplicative.ofAdd (1, 0)

/-- One step up. -/
def north : Plane := Multiplicative.ofAdd (0, 1)

theorem east_ne_north : east ≠ north := by decide

/-- One factor of a product in the ball moves each coordinate by at most one. -/
theorem abs_le_one_of_mem {y : Plane} (hy : y = 1 ∨ y ∈ ({east, north} : Finset Plane) ∨
    y⁻¹ ∈ ({east, north} : Finset Plane)) :
    |(Multiplicative.toAdd y).1| ≤ 1 ∧ |(Multiplicative.toAdd y).2| ≤ 1 := by
  have key : y = 1 ∨ (y = east ∨ y = north) ∨ (y = east⁻¹ ∨ y = north⁻¹) := by
    rcases hy with h | h | h
    · exact Or.inl h
    · rw [Finset.mem_insert, Finset.mem_singleton] at h
      exact Or.inr (Or.inl h)
    · rw [Finset.mem_insert, Finset.mem_singleton, inv_eq_iff_eq_inv, inv_eq_iff_eq_inv] at h
      exact Or.inr (Or.inr h)
  rcases key with rfl | (rfl | rfl) | (rfl | rfl) <;> decide

theorem abs_le_of_mem_ball {n : ℕ} {g : Plane} (hg : g ∈ ball {east, north} n) :
    |(Multiplicative.toAdd g).1| ≤ n ∧ |(Multiplicative.toAdd g).2| ≤ n := by
  induction n generalizing g with
  | zero =>
    rw [eq_one_of_mem_ball_zero hg]
    change |(0 : ℤ)| ≤ ((0 : ℕ) : ℤ) ∧ |(0 : ℤ)| ≤ ((0 : ℕ) : ℤ)
    simp
  | succ n ih =>
    obtain ⟨x, hx, y, hy, rfl⟩ := exists_of_mem_ball_succ hg
    obtain ⟨h1, h2⟩ := ih hx
    obtain ⟨h3, h4⟩ := abs_le_one_of_mem hy
    change |(Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1| ≤ ((n + 1 : ℕ) : ℤ) ∧
      |(Multiplicative.toAdd x).2 + (Multiplicative.toAdd y).2| ≤ ((n + 1 : ℕ) : ℤ)
    rw [Nat.cast_succ]
    exact ⟨(abs_add_le _ _).trans (add_le_add h1 h3), (abs_add_le _ _).trans (add_le_add h2 h4)⟩

theorem card_ball_plane_le {n : ℕ} (hn : 1 ≤ n) :
    ((ball ({east, north} : Finset Plane) n).card : ℝ) ≤ 9 * (n : ℝ) ^ (2 : ℝ) := by
  have h1 : (ball ({east, north} : Finset Plane) n).card ≤
      (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).card := by
    refine Finset.card_le_card_of_injOn (fun g ↦ Multiplicative.toAdd g) (fun g hg ↦ ?_)
      Multiplicative.toAdd.injective.injOn
    obtain ⟨h1, h2⟩ := abs_le_of_mem_ball (Finset.mem_coe.1 hg)
    exact Finset.mem_coe.2 (Finset.mem_product.2
      ⟨Finset.mem_Icc.2 (abs_le.1 h1), Finset.mem_Icc.2 (abs_le.1 h2)⟩)
  have h2 : (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1 := by
    rw [Int.card_Icc]
    omega
  rw [Finset.card_product, h2] at h1
  have h3 : ((ball ({east, north} : Finset Plane) n).card : ℝ) ≤ (2 * n + 1) * (2 * n + 1) := by
    exact_mod_cast h1
  have h4 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.rpow_two]
  nlinarith [sq_nonneg ((n : ℝ) - 1)]

/-- **Tsirelson's Question 1 has the answer no.**  A stationary random vector field on the graph
`ℤ²` with divergence `1` does not have `E √|v| < ∞` on all edges. -/
theorem not_tsirelsonQuestionOne : ¬ TsirelsonQuestionOne.{w} := by
  rintro ⟨Ω, _, μ, _, a, b, ha, hb, hshift, hdiv, hia, hib⟩
  obtain ⟨v, hv⟩ : ∃ v : Plane → Plane → Ω → ℝ, v = fun g s ↦
    if s = east then a (Multiplicative.toAdd g) else b (Multiplicative.toAdd g) := ⟨_, rfl⟩
  have hE : ∀ g, v g east = a (Multiplicative.toAdd g) := fun g ↦
    (congrFun (congrFun hv g) east).trans (if_pos rfl)
  have hN : ∀ g, v g north = b (Multiplicative.toAdd g) := fun g ↦
    (congrFun (congrFun hv g) north).trans (if_neg east_ne_north.symm)
  have hS : ∀ {P : Plane → Prop}, P east → P north → ∀ s ∈ ({east, north} : Finset Plane), P s := by
    intro P h1 h2 s hs
    rw [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact h1
    · exact h2
  have hab : ∀ h : ℤ × ℤ, Measurable fun ω (x : ℤ × ℤ) ↦ (a (h + x) ω, b (h + x) ω) := fun h ↦
    measurable_pi_lambda _ fun x ↦ (ha (h + x)).prodMk (hb (h + x))
  have hab0 : Measurable fun ω (x : ℤ × ℤ) ↦ (a x ω, b x ω) :=
    measurable_pi_lambda _ fun x ↦ (ha x).prodMk (hb x)
  have hlaw : ∀ (h : ℤ × ℤ) (φ : ℝ × ℝ → ℝ), Measurable φ →
      μ.map (fun ω ↦ φ (a h ω, b h ω)) = μ.map (fun ω ↦ φ (a 0 ω, b 0 ω)) := by
    intro h φ hφ
    have h0 : Measurable fun x : ℤ × ℤ → ℝ × ℝ ↦ φ (x 0) := hφ.comp (measurable_pi_apply 0)
    have h1 := congrArg (Measure.map fun x : ℤ × ℤ → ℝ × ℝ ↦ φ (x 0)) (hshift h)
    rw [Measure.map_map h0 (hab h), Measure.map_map h0 hab0] at h1
    have h2 : (fun x : ℤ × ℤ → ℝ × ℝ ↦ φ (x 0)) ∘
        (fun ω (x : ℤ × ℤ) ↦ (a (h + x) ω, b (h + x) ω)) = fun ω ↦ φ (a h ω, b h ω) := by
      funext ω
      change φ (a (h + 0) ω, b (h + 0) ω) = φ (a h ω, b h ω)
      rw [add_zero]
    rw [h2] at h1
    exact h1
  refine not_integrable (μ := μ) (S := {east, north}) (v := v) (C := 9) (D := 2) (p := 1 / 2)
    (fun g ↦ hS ?_ ?_) (fun g ↦ hS ?_ ?_) (fun g ↦ ?_) one_le_two (by norm_num)
    (fun n hn ↦ card_ball_plane_le hn) (hS ?_ ?_)
  · rw [hE]
    exact ha _
  · rw [hN]
    exact hb _
  · rw [hE, hE]
    exact hlaw (Multiplicative.toAdd g) Prod.fst measurable_fst
  · rw [hN, hN]
    exact hlaw (Multiplicative.toAdd g) Prod.snd measurable_snd
  · filter_upwards [hdiv (Multiplicative.toAdd g)] with ω hω
    have h1 : Multiplicative.toAdd (g * east⁻¹) = Multiplicative.toAdd g - (1, 0) :=
      (sub_eq_add_neg (Multiplicative.toAdd g) (1, 0)).symm
    have h2 : Multiplicative.toAdd (g * north⁻¹) = Multiplicative.toAdd g - (0, 1) :=
      (sub_eq_add_neg (Multiplicative.toAdd g) (0, 1)).symm
    unfold divergence
    rw [Finset.sum_pair east_ne_north, hE, hE, hN, hN, h1, h2]
    exact hω
  · rw [hE]
    exact (hia 0).congr (ae_of_all _ fun ω ↦ Real.sqrt_eq_rpow _)
  · rw [hN]
    exact (hib 0).congr (ae_of_all _ fun ω ↦ Real.sqrt_eq_rpow _)

end GroupApproximation.StationaryFlow
