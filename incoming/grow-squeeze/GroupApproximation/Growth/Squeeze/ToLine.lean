import GroupApproximation.Growth.Squeeze.Limit
import GroupApproximation.Growth.Squeeze.Path

/-!
# From rings to the line

For a fixed time the values on large rings are within a constant `b` of those on the line, with `b`
independent of the time.  That is enough: the squeeze on the rings (`squeezeOnRing`) gives
`SqueezedBelow` and `FallsUpTo` on the line with constants independent of the time, and these
disappear after dividing by `T ^ (1/3)`.  Nothing has to converge as the ring grows.
-/

set_option autoImplicit false

open Filter Set Topology

namespace GroupApproximation.Growth.Squeeze

variable {β : Type*} {l : Filter β}

/-- `f` on large rings is within `b` of `g` on the line, for all times and rates. -/
def Near (l : Filter β) (b : ℝ) (f : β → ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ T, 0 < T → ∀ k, 0 ≤ k → ∀ c, 0 ≤ c → ∀ᶠ N in l, |f N T k c - g T k c| ≤ b

/-- The local comparison on all large rings at all large times. The constants `C n`, `η n` depend
on the strip and on `n` only, `η n → 0`, and the error `e` that comes from the size of the ring is
at most `1`. The number `κ₀` belongs to the function `A` that measures the size and does not
depend on the time. -/
def ComparedOnRings (l : Filter β) (κ₀ : ℝ) (κ : ℝ → ℝ) (w A J : β → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ k₁, 0 ≤ k₁ → ∀ c₀, 0 < c₀ → ∃ C η : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ (∀ n, 0 ≤ η n) ∧
    Tendsto η atTop (𝓝 0) ∧ ∀ n, ∀ᶠ T in atTop, ∀ᶠ N in l, ∃ e, 0 ≤ e ∧ e ≤ 1 ∧
      Compared k₁ c₀ (C n) (η n) κ₀ e (w N T) (A N T) ∧
      Compared k₁ c₀ (C n) (η n) (κ T) e (w N T) (J N T)

/-- The two signs pass from the rings to the line, up to a constant. -/
theorem fallsUpTo_of_near [NeBot l] {J : β → ℝ → ℝ → ℝ → ℝ} {J' : ℝ → ℝ → ℝ → ℝ} {b : ℝ}
    (hJ : Near l b J J') (hfall : ∀ N T, 0 < T → Falls (J N T)) {T : ℝ} (hT : 0 < T) :
    FallsUpTo (2 * b) (J' T) := by
  intro k k' c c' h0 h1 h2 h3
  obtain ⟨N, h4, h5⟩ := ((hJ T hT k h0 c h2).and
    (hJ T hT k' (h0.trans h1) c' (h2.trans h3))).exists
  have h6 := hfall N T hT h0 h1 h2 h3
  rw [abs_le] at h4 h5
  linarith [h4.2, h5.1]

/-- **The squeeze from below on the line.** -/
theorem squeezedBelow_of_rings [NeBot l] {κ₀ b : ℝ} {κ : ℝ → ℝ} {w A J : β → ℝ → ℝ → ℝ → ℝ}
    {w' J' : ℝ → ℝ → ℝ → ℝ} (hκ₀ : 0 ≤ κ₀) (hcomp : ComparedOnRings l κ₀ κ w A J)
    (hA : ∀ N T, 0 < T → ∀ k₁, Measures k₁ 0 (A N T) (w N T))
    (hfall : ∀ N T, 0 < T → Falls (J N T)) (hJ : Near l b J J') (hw : Near l b w w') :
    SqueezedBelow κ w' J' := by
  intro k₁ hk₁ c hc
  obtain ⟨C, η, hC, hη, hη0, h⟩ := hcomp k₁ hk₁ c hc
  suffices key : ∀ n, ∀ᶠ T in atTop, J' T 0 (c + C n * k₁) -
      k₁ * η n * (κ T + Real.exp (4 * k₁ * η n) * w' T 0 (c + C n * k₁)) -
      (2 * b + k₁ + k₁ * η n * (Real.exp (4 * k₁ * η n) *
        (b + 4 + 4 * k₁ * (η n * κ₀ + 1)))) ≤ J' T k₁ c from
    ⟨C, η, fun n ↦ 2 * b + k₁ + k₁ * η n * (Real.exp (4 * k₁ * η n) *
      (b + 4 + 4 * k₁ * (η n * κ₀ + 1))), hC, hη, hη0, key⟩
  intro n
  have hcn : 0 ≤ c + C n * k₁ := add_nonneg hc.le (mul_nonneg (hC n) hk₁)
  filter_upwards [h n, eventually_gt_atTop 0] with T hN hT
  obtain ⟨N, ⟨e, he0, he1, hcA, hcJ⟩, h1, h2, h3⟩ := (hN.and ((hJ T hT k₁ hk₁ c hc.le).and
    ((hJ T hT 0 le_rfl _ hcn).and (hw T hT 0 le_rfl _ hcn)))).exists
  have hA' : Measures k₁ c (A N T) (w N T) := fun k hk c' hc' ↦
    hA N T hT k₁ k hk c' (hc.le.trans (mem_Ici.1 hc'))
  have h4 := (squeezeOnRing hk₁ hc.le (hC n) (hη n) hκ₀ he0 hA' hcA hcJ (hfall N T hT) c
    (mem_Ici.2 le_rfl)).2.2
  rw [abs_le] at h1 h2 h3
  have hE : 0 < Real.exp (4 * k₁ * η n) := Real.exp_pos _
  -- the size on the ring against the size on the line
  have h5 : sizeBound k₁ (η n) κ₀ e (w N T 0 (c + C n * k₁)) ≤
      Real.exp (4 * k₁ * η n) * w' T 0 (c + C n * k₁) +
        Real.exp (4 * k₁ * η n) * (b + 4 + 4 * k₁ * (η n * κ₀ + 1)) := by
    unfold sizeBound
    have h6 : 4 * k₁ * (η n * κ₀ + e) ≤ 4 * k₁ * (η n * κ₀ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h7 : w N T 0 (c + C n * k₁) + 4 + 4 * k₁ * (η n * κ₀ + e) ≤
        w' T 0 (c + C n * k₁) + (b + 4 + 4 * k₁ * (η n * κ₀ + 1)) := by
      linarith [h3.2]
    have h8 := mul_le_mul_of_nonneg_right h7 hE.le
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hk₁ (hη n))
  have h7 : k₁ * e ≤ k₁ := mul_le_of_le_one_right hk₁ he1
  linarith [h1.2, h2.1]

end GroupApproximation.Growth.Squeeze
