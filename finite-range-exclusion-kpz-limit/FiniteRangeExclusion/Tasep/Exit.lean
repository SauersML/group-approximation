/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Good
public import FiniteRangeExclusion.Donsker.TasepHeight

/-!
# Where the height of a stationary TASEP comes from

The height at time `t` is the smaller of the heights of the two cut data (`cutLeft`,
`cutRight`). `exit_right` and `exit_left` say from which side the height of a good stationary run
comes. `clock_transfer` removes auxiliary random sites from a statement about the clocks.
-/

@[expose] public section

set_option autoImplicit false

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Tasep

open FiniteRangeExclusion FiniteRangeExclusion.Donsker

theorem run_add (l : List ℤ) (c : ℤ) :
    ∀ f : ℤ → ℤ, run l (fun y => f y + c) = fun y => run l f y + c := by
  have up_add : ∀ (x : ℤ) (f : ℤ → ℤ), up x (fun y => f y + c) = fun y => up x f y + c := by
    intro x f
    funext y
    by_cases e : y = x + 1
    · subst e
      rw [up_at, up_at]
      omega
    · rw [up_of_ne e, up_of_ne e]
  induction l with
  | nil => intro f; rfl
  | cons x l ih =>
    intro f
    rw [run_cons, up_add, ih, run_cons]

theorem parity_heightAt (a : ℤ) (η : Config) (y : ℤ) :
    (heightAt a (η, 0) y - a - y) % 2 = 0 := by
  have h := isHeight_heightAt a ((η, 0) : Config × ℤ)
  have z : heightAt a (η, 0) 0 = a := by
    rw [heightAt_zero]
    simp
  rcases le_total 0 y with s | s
  · have := (abs_sub_le_of_isHeight h s).2.2
    omega
  · have := (abs_sub_le_of_isHeight h s).2.2
    omega

theorem lip_heightAt (a : ℤ) (S : Config × ℤ) {x y : ℤ} (h : x ≤ y) :
    heightAt a S y - heightAt a S x ≤ y - x ∧ x - y ≤ heightAt a S y - heightAt a S x :=
  ⟨(abs_sub_le_of_isHeight (isHeight_heightAt a S) h).1,
    (abs_sub_le_of_isHeight (isHeight_heightAt a S) h).2.1⟩

/-- **Attractiveness.** Ordered data give ordered heights. -/
theorem ae_mono {t : ℝ} (ht : 0 ≤ t) (a₁ a₂ : ℤ) (η₁ η₂ : Config) :
    ∀ᵐ ω ∂(clockLaw ℤ), ∀ c : ℤ,
      (∀ y, heightAt a₁ (η₁, 0) y ≤ heightAt a₂ (η₂, 0) y + c) →
      ∀ y, heightAt a₁ (full jumpOne t ω η₁) y ≤ heightAt a₂ (full jumpOne t ω η₂) y + c := by
  filter_upwards [ae_box_run ht, ae_state_heights jumpOne_nonempty η₁ ht,
    ae_state_heights jumpOne_nonempty η₂ ht] with ω hr h1 h2 c h y
  obtain ⟨N, e1, e2⟩ := ((h1 a₁ y).and (h2 a₂ y)).exists
  obtain ⟨l, hl⟩ := hr N
  rw [← e1, ← e2, hl, hl]
  have := run_mono l (g := fun z => heightAt a₂ (η₂, 0) z + c) h y
  rwa [run_add] at this

/-- The smaller of two data gives the smaller of the two heights. -/
theorem ae_min {t : ℝ} (ht : 0 ≤ t) (a₁ a₂ a : ℤ) (η₁ η₂ η : Config) (p₁ : Even a₁)
    (p₂ : Even a₂) :
    ∀ᵐ ω ∂(clockLaw ℤ), ∀ c : ℤ,
      (∀ y, min (heightAt a₁ (η₁, 0) y) (heightAt a₂ (η₂, 0) y) ≤ heightAt a (η, 0) y + c) →
      ∀ y, min (heightAt a₁ (full jumpOne t ω η₁) y) (heightAt a₂ (full jumpOne t ω η₂) y)
        ≤ heightAt a (full jumpOne t ω η) y + c := by
  have par : SameParity (heightAt a₁ (η₁, 0)) (heightAt a₂ (η₂, 0)) := by
    intro y
    have x := parity_heightAt a₁ η₁ y
    have z := parity_heightAt a₂ η₂ y
    obtain ⟨m, hm⟩ := p₁
    obtain ⟨n, hn⟩ := p₂
    omega
  filter_upwards [ae_box_run ht, ae_state_heights jumpOne_nonempty η₁ ht,
    ae_state_heights jumpOne_nonempty η₂ ht,
    ae_state_heights jumpOne_nonempty η ht] with ω hr h1 h2 h3 c h y
  obtain ⟨N, e1, e2, e3⟩ := ((h1 a₁ y).and ((h2 a₂ y).and (h3 a y))).exists
  obtain ⟨l, hl⟩ := hr N
  rw [← e1, ← e2, ← e3, hl, hl, hl,
    ← run_min l (isHeight_heightAt _ _) (isHeight_heightAt _ _) par]
  have := run_mono l (g := fun z => heightAt a (η, 0) z + c) h y
  rwa [run_add] at this

/-- The height at time `t` from the data of `η` kept on the left of `z`. -/
noncomputable def leftHeight (t : ℝ) (ω : Marks ℤ) (a : ℤ) (η : Config) (z y : ℤ) : ℤ :=
  heightAt (leftPart (heightAt a (η, 0)) z 0) (full jumpOne t ω (cutLeft η z)) y

/-- The height at time `t` from the data of `η` kept from `z` on. -/
noncomputable def rightHeight (t : ℝ) (ω : Marks ℤ) (a : ℤ) (η : Config) (z y : ℤ) : ℤ :=
  heightAt (rightPart (heightAt a (η, 0)) z 0) (full jumpOne t ω (cutRight η z)) y

/-- **Exits are ordered.** -/
theorem ae_exit {t : ℝ} (ht : 0 ≤ t) (a : ℤ) (η : Config) (z : ℤ) :
    ∀ᵐ ω ∂(clockLaw ℤ), ∀ x y : ℤ,
      (heightAt a (full jumpOne t ω η) x < leftHeight t ω a η z x → x ≤ y →
        heightAt a (full jumpOne t ω η) y = rightHeight t ω a η z y) ∧
      (heightAt a (full jumpOne t ω η) x < rightHeight t ω a η z x → y ≤ x →
        heightAt a (full jumpOne t ω η) y = leftHeight t ω a η z y) := by
  have hl := isHeight_leftPart (isHeight_heightAt a ((η, 0) : Config × ℤ)) z
  have hr := isHeight_rightPart (isHeight_heightAt a ((η, 0) : Config × ℤ)) z
  have order : StepsLe (rightPart (heightAt a (η, 0)) z) (leftPart (heightAt a (η, 0)) z) := by
    intro y
    have h := isHeight_heightAt a ((η, 0) : Config × ℤ)
    have a1 := hl y
    have a2 := hr y
    have a3 := h y
    unfold leftPart rightPart at *
    split_ifs at * <;> omega
  filter_upwards [ae_box_run ht, ae_state_heights jumpOne_nonempty (cutLeft η z) ht,
    ae_state_heights jumpOne_nonempty (cutRight η z) ht, ae_envelope ht η a z]
    with ω box h2 h3 env x y
  obtain ⟨N, e1, e2, e3, e4⟩ :=
    ((h2 (leftPart (heightAt a (η, 0)) z 0) x).and
      ((h2 (leftPart (heightAt a (η, 0)) z 0) y).and
      ((h3 (rightPart (heightAt a (η, 0)) z 0) x).and
      (h3 (rightPart (heightAt a (η, 0)) z 0) y)))).exists
  obtain ⟨l, hlist⟩ := box N
  rw [hlist, heightAt_cutLeft] at e1 e2
  rw [hlist, heightAt_cutRight] at e3 e4
  have steps := stepsLe_run l hl hr order
  have ex := env x
  have ey := env y
  unfold leftHeight rightHeight
  rw [← e1, ← e3] at ex
  rw [← e2, ← e4] at ey
  rw [← e1, ← e2, ← e3, ← e4]
  constructor
  · intro c s
    have := steps.incr s
    omega
  · intro c s
    have := steps.incr s
    omega

variable (ν : Measure Bool) [IsProbabilityMeasure ν]

/-- What a good run says about the data and the height. -/
theorem good_bounds {C M e L δ τ : ℝ} {ζ : Config} {ω : Marks ℤ}
    (h : (ζ, ω) ∈ good ν C M e L δ τ) (x : ℤ) :
    |(h0 ζ x : ℝ) - x * meanStep ν| ≤ M * (τ + |(x : ℝ)| / τ) ∧
      |(heightAt 0 (full jumpOne (τ ^ 3) ω ζ) x : ℝ) - (1 - meanStep ν ^ 2) / 2 * τ ^ 3
        - x * meanStep ν| ≤ 2 * (C * τ) + M * (τ + |(x : ℝ)| / τ) := by
  obtain ⟨cur, data, fin, -⟩ := h
  simp only [offLine, Set.mem_ofPred_eq, not_exists, not_lt] at data fin
  refine ⟨data x, ?_⟩
  have e : heightAt 0 (full jumpOne (τ ^ 3) ω ζ) x
      = 2 * current (τ ^ 3) ζ ω + h0 (final τ (ζ, ω)) x := by
    unfold h0 heightAt current final heightOf
    simp only [mul_zero, add_zero, zero_add]
    split_ifs <;> ring
  rw [e]
  push_cast
  have a := abs_le.1 cur
  have b := abs_le.1 (fin x)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Auxiliary random sites can be removed from a statement about the clocks. -/
theorem clock_transfer {n : ℕ} (μ : Fin n → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)]
    (G : Fin n → Set (Config × Marks ℤ)) (hG : ∀ i, MeasurableSet (G i))
    (S T : Set (Marks ℤ))
    (h : ∀ ζ : Fin n → Config, ∀ᵐ ω ∂(clockLaw ℤ), ω ∈ T → (∀ i, (ζ i, ω) ∈ G i) → ω ∈ S) :
    (clockLaw ℤ) Sᶜ ≤ (clockLaw ℤ) Tᶜ + ∑ i, jointLaw (μ i) (G i)ᶜ := by
  have := isProbabilityMeasure_clockLaw ℤ
  set f : Fin n → Config → ℝ≥0∞ := fun i ζ => (clockLaw ℤ) (Prod.mk ζ ⁻¹' (G i)ᶜ) with hf
  have fm : ∀ i, Measurable (f i) := fun i => measurable_measure_prodMk_left (hG i).compl
  have one : ∀ ζ : Fin n → Config, (clockLaw ℤ) Sᶜ ≤ (clockLaw ℤ) Tᶜ + ∑ i, f i (ζ i) := by
    intro ζ
    have sub : ∀ᵐ ω ∂(clockLaw ℤ), ω ∈ Sᶜ → ω ∈ Tᶜ ∪ ⋃ i, Prod.mk (ζ i) ⁻¹' (G i)ᶜ := by
      filter_upwards [h ζ] with ω hω c
      by_contra d
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_preimage, not_or,
        not_not, not_exists] at d
      exact c (hω d.1 d.2)
    refine (measure_mono_ae sub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
    exact (measure_iUnion_le _).trans_eq (tsum_fintype _ _)
  set P : Measure (Fin n → Config) := Measure.pi fun i => productLaw (μ i) with hP
  have eval : ∀ i, ∫⁻ ζ, f i (ζ i) ∂P = jointLaw (μ i) (G i)ᶜ := by
    intro i
    have mp := measurePreserving_eval (fun i => productLaw (μ i)) i
    have a := mp.lintegral_comp (fm i)
    change ∫⁻ ζ, f i (ζ i) ∂P = _ at a
    rw [a]
    unfold jointLaw
    rw [Measure.prod_apply (hG i).compl]
  have total := lintegral_mono (μ := P) one
  rw [lintegral_const, measure_univ, mul_one, lintegral_add_left measurable_const, lintegral_const,
    measure_univ, mul_one, lintegral_finsetSum] at total
  · simp only [eval] at total
    exact total
  · exact fun i _ => (fm i).comp (measurable_pi_apply i)

set_option maxHeartbeats 1600000 in
/-- **The height of a stationary run comes from the right of `-L τ ^ 2`** if the tilt is much
smaller than `L`. -/
theorem exit_right (ν' : Measure Bool) [IsProbabilityMeasure ν'] {τ M β L a C C' e e' W W' δ δ' : ℝ}
    {x : ℤ} {ζ ζ' : Config} (τ1 : 1 ≤ τ) (M0 : 0 ≤ M) (hm : meanStep ν = β / τ)
    (hm' : meanStep ν' = L / τ) (hx : |(x : ℝ) - a * τ ^ 2| ≤ 2) (d2 : 2 * M ≤ L - β)
    (big : 2 * (C + C') + 2 * M * (2 + |a| + |L|) + 1 < (L - β) ^ 2 / 2 + (L - β) * a)
    (τbig : 2 * (L - β) + 4 * M + 2 ≤ τ) :
    ∀ᵐ ω ∂(clockLaw ℤ), (ζ, ω) ∈ good ν C M e W δ τ → (ζ', ω) ∈ good ν' C' M e' W' δ' τ →
      heightAt 0 (full jumpOne (τ ^ 3) ω ζ) x < leftHeight (τ ^ 3) ω 0 ζ ⌊-L * τ ^ 2⌋ x := by
  have τ0 : 0 < τ := by linarith
  set z : ℤ := ⌊-L * τ ^ 2⌋ with hz
  set d : ℝ := L - β with hd
  have d0 : 0 ≤ d := by linarith
  set c0 : ℝ := (-(d * L) + 2 * M * (1 + |L|)) * τ with hc0
  set c : ℤ := ⌈c0⌉ with hc
  have zle : (z : ℝ) ≤ -L * τ ^ 2 := Int.floor_le _
  filter_upwards [ae_mono (t := τ ^ 3) (by positivity) 0 (leftPart (heightAt 0 (ζ, 0)) z 0) ζ'
    (cutLeft ζ z)] with ω mono g g'
  have order : ∀ y, heightAt 0 (ζ', 0) y
      ≤ heightAt (leftPart (heightAt 0 (ζ, 0)) z 0) (cutLeft ζ z, 0) y + c := by
    intro y
    rw [heightAt_cutLeft]
    have key : ∀ y : ℤ, y ≤ z → (h0 ζ' y : ℝ) - h0 ζ y ≤ c0 := by
      intro y yz
      have p := (abs_le.1 (good_bounds ν g y).1).1
      have q := (abs_le.1 (good_bounds ν' g' y).1).2
      have yr : (y : ℝ) ≤ z := by exact_mod_cast yz
      have e1 : (y : ℝ) * meanStep ν' - y * meanStep ν = d * (y / τ) := by
        rw [hm, hm', hd]
        ring
      have first : (h0 ζ' y : ℝ) - h0 ζ y ≤ d * (y / τ) + 2 * M * (τ + |(y : ℝ)| / τ) := by
        linarith
      refine first.trans ?_
      have dm : 0 ≤ d - 2 * M := by linarith
      have LT : 0 ≤ (2 * M * |L|) * τ := by positivity
      rcases le_total (y : ℝ) 0 with s | s
      · rw [abs_of_nonpos s]
        have id : d * (y / τ) + 2 * M * (τ + -y / τ)
            = 2 * M * τ - (d - 2 * M) * (-y / τ) := by ring
        rw [id, hc0]
        rcases le_total 0 L with l | l
        · have : L * τ ≤ -y / τ := by
            rw [le_div_iff₀ τ0]
            nlinarith
          have := mul_le_mul_of_nonneg_left this dm
          rw [abs_of_nonneg l]
          nlinarith
        · have h1 : 0 ≤ (d - 2 * M) * (-y / τ) :=
            mul_nonneg dm (div_nonneg (by linarith) τ0.le)
          have h2 : 0 ≤ -(d * L) * τ :=
            mul_nonneg (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos d0 l)) τ0.le
          nlinarith
      · rw [abs_of_nonneg s]
        have l : L ≤ 0 := by
          by_contra con
          rw [not_le] at con
          have : -L * τ ^ 2 < 0 := by
            have := mul_pos con (pow_pos τ0 2)
            linarith
          have y0 : (y : ℝ) = 0 := by linarith
          linarith
        have : (y : ℝ) / τ ≤ -L * τ := by
          rw [div_le_iff₀ τ0]
          nlinarith
        have := mul_le_mul_of_nonneg_left this (show 0 ≤ d + 2 * M by linarith)
        rw [hc0, abs_of_nonpos l]
        nlinarith
    have cc : c0 ≤ c := Int.le_ceil _
    unfold leftPart
    split_ifs with s
    · have := (key y s).trans cc
      have : h0 ζ' y - h0 ζ y ≤ c := by exact_mod_cast this
      unfold h0 at this
      omega
    · have := (key z le_rfl).trans cc
      have : h0 ζ' z - h0 ζ z ≤ c := by exact_mod_cast this
      have := (lip_heightAt 0 (ζ', 0) (show z ≤ y by omega)).1
      unfold h0 at *
      omega
  have main := mono c order x
  have p := (abs_le.1 (good_bounds ν g x).2).2
  have q := (abs_le.1 (good_bounds ν' g' x).2).1
  have cu : (c : ℝ) ≤ c0 + 1 := (Int.ceil_lt_add_one _).le
  have goal : (heightAt 0 (full jumpOne (τ ^ 3) ω ζ) x : ℝ) + c
      < heightAt 0 (full jumpOne (τ ^ 3) ω ζ') x := by
    have xa := abs_le.1 hx
    have xd : d * a * τ - 2 * d / τ ≤ d * x / τ := by
      have := mul_le_mul_of_nonneg_left (show a * τ ^ 2 - 2 ≤ (x : ℝ) by linarith)
        (div_nonneg d0 τ0.le)
      refine le_trans (le_of_eq ?_) (this.trans_eq (by ring))
      field_simp
    have ax : |(x : ℝ)| / τ ≤ |a| * τ + 2 / τ := by
      have h1 : |(x : ℝ)| ≤ |a| * τ ^ 2 + 2 := by
        have h2 := abs_sub_abs_le_abs_sub (x : ℝ) (a * τ ^ 2)
        rw [abs_mul, abs_of_nonneg (sq_nonneg τ)] at h2
        linarith
      refine (div_le_div_of_nonneg_right h1 τ0.le).trans_eq ?_
      field_simp
    have mx := mul_le_mul_of_nonneg_left ax (show 0 ≤ 2 * M by positivity)
    have means : (1 - meanStep ν' ^ 2) / 2 * τ ^ 3 + x * meanStep ν'
        - ((1 - meanStep ν ^ 2) / 2 * τ ^ 3 + x * meanStep ν)
        = (β ^ 2 - L ^ 2) / 2 * τ + d * x / τ := by
      rw [hm, hm', hd]
      field_simp
      ring
    have square : (β ^ 2 - L ^ 2) / 2 + d * L = d ^ 2 / 2 := by
      rw [hd]
      ring
    have sq' := congrArg (fun r => r * τ) square
    simp only [add_mul] at sq'
    have big' := mul_lt_mul_of_pos_right big τ0
    have small : 2 * d / τ + 2 * M * (2 / τ) + 1 ≤ τ := by
      have h1 : 2 * d / τ + 2 * M * (2 / τ) = (2 * d + 4 * M) / τ := by ring
      have h2 : (2 * d + 4 * M) / τ ≤ 2 * d + 4 * M :=
        div_le_self (by positivity) τ1
      linarith
    rw [hc0] at cu
    nlinarith
  have : heightAt 0 (full jumpOne (τ ^ 3) ω ζ) x + c
      < heightAt 0 (full jumpOne (τ ^ 3) ω ζ') x := by exact_mod_cast goal
  unfold leftHeight
  omega

set_option maxHeartbeats 1600000 in
/-- **The height of a stationary run comes from the left of `-L τ ^ 2`** if the tilt is much
larger than `L`. -/
theorem exit_left (ν' : Measure Bool) [IsProbabilityMeasure ν'] {τ M β L a C C' e e' W W' δ δ' : ℝ}
    {x : ℤ} {ζ ζ' : Config} (τ1 : 1 ≤ τ) (M0 : 0 ≤ M) (hm : meanStep ν = β / τ)
    (hm' : meanStep ν' = L / τ) (hx : |(x : ℝ) - a * τ ^ 2| ≤ 2) (d2 : 2 * M ≤ β - L)
    (big : 2 * (C + C') + 2 * M * (2 + |a| + |L|) + 1 < (β - L) ^ 2 / 2 - (β - L) * a)
    (τbig : 4 * (β - L) + 8 * M + 2 ≤ τ) :
    ∀ᵐ ω ∂(clockLaw ℤ), (ζ, ω) ∈ good ν C M e W δ τ → (ζ', ω) ∈ good ν' C' M e' W' δ' τ →
      heightAt 0 (full jumpOne (τ ^ 3) ω ζ) x < rightHeight (τ ^ 3) ω 0 ζ ⌊-L * τ ^ 2⌋ x := by
  have τ0 : 0 < τ := by linarith
  set z : ℤ := ⌊-L * τ ^ 2⌋ with hz
  set d : ℝ := β - L with hd
  have d0 : 0 ≤ d := by linarith
  set c0 : ℝ := (d * L + 2 * M * (1 + |L|)) * τ + 2 * (d + 2 * M) / τ with hc0
  set c : ℤ := ⌈c0⌉ with hc
  have zge : -L * τ ^ 2 - 1 ≤ (z : ℝ) := (Int.sub_one_lt_floor _).le
  have zle : (z : ℝ) ≤ -L * τ ^ 2 := Int.floor_le _
  filter_upwards [ae_mono (t := τ ^ 3) (by positivity) 0 (rightPart (heightAt 0 (ζ, 0)) z 0) ζ'
    (cutRight ζ z)] with ω mono g g'
  have order : ∀ y, heightAt 0 (ζ', 0) y
      ≤ heightAt (rightPart (heightAt 0 (ζ, 0)) z 0) (cutRight ζ z, 0) y + c := by
    intro y
    rw [heightAt_cutRight]
    have key : ∀ y : ℤ, z ≤ y → (h0 ζ' y : ℝ) - h0 ζ y ≤ c0 := by
      intro y yz
      have p := (abs_le.1 (good_bounds ν g y).1).1
      have q := (abs_le.1 (good_bounds ν' g' y).1).2
      have yr : (z : ℝ) ≤ y := by exact_mod_cast yz
      have e1 : (y : ℝ) * meanStep ν' - y * meanStep ν = -(d * (y / τ)) := by
        rw [hm, hm', hd]
        ring
      have first : (h0 ζ' y : ℝ) - h0 ζ y
          ≤ -(d * (y / τ)) + 2 * M * (τ + |(y : ℝ)| / τ) := by
        linarith
      refine first.trans ?_
      have dm : 0 ≤ d - 2 * M := by linarith
      have slack : 0 ≤ 2 * (d + 2 * M) / τ := div_nonneg (by linarith) τ0.le
      have LT : 0 ≤ (2 * M * |L|) * τ := by positivity
      rcases le_or_gt 0 y with s | s
      · have s' : (0 : ℝ) ≤ y := by exact_mod_cast s
        rw [abs_of_nonneg s']
        have id : -(d * (y / τ)) + 2 * M * (τ + y / τ) = 2 * M * τ - (d - 2 * M) * (y / τ) := by
          ring
        rw [id, hc0]
        rcases le_total 0 L with l | l
        · have h1 : 0 ≤ (d - 2 * M) * (y / τ) := mul_nonneg dm (div_nonneg s' τ0.le)
          have h2 : 0 ≤ d * L * τ := mul_nonneg (mul_nonneg d0 l) τ0.le
          nlinarith
        · have : -L * τ - 1 / τ ≤ y / τ := by
            have := div_le_div_of_nonneg_right (zge.trans yr) τ0.le
            refine le_trans (le_of_eq ?_) this
            field_simp
          have h1 := mul_le_mul_of_nonneg_left this dm
          have h2 : (d - 2 * M) * (1 / τ) ≤ 2 * (d + 2 * M) / τ := by
            rw [mul_one_div]
            exact div_le_div_of_nonneg_right (by linarith) τ0.le
          rw [abs_of_nonpos l]
          nlinarith
      · have s' : (y : ℝ) ≤ -1 := by exact_mod_cast (show y ≤ -1 by omega)
        rw [abs_of_nonpos (by linarith : (y : ℝ) ≤ 0)]
        have l : 0 ≤ L := by
          by_contra con
          rw [not_le] at con
          have := mul_pos (neg_pos.2 con) (pow_pos τ0 2)
          linarith
        have : -(y : ℝ) / τ ≤ L * τ + 1 / τ := by
          have := div_le_div_of_nonneg_right (show -(y : ℝ) ≤ L * τ ^ 2 + 1 by linarith) τ0.le
          refine this.trans_eq ?_
          field_simp
        have h1 := mul_le_mul_of_nonneg_left this (show 0 ≤ d + 2 * M by linarith)
        have h2 : (d + 2 * M) * (1 / τ) ≤ 2 * (d + 2 * M) / τ := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (by linarith) τ0.le
        have id : -(d * (y / τ)) + 2 * M * (τ + -y / τ) = (d + 2 * M) * (-y / τ) + 2 * M * τ := by
          ring
        rw [id, hc0, abs_of_nonneg l]
        nlinarith
    have cc : c0 ≤ c := Int.le_ceil _
    unfold rightPart
    split_ifs with s
    · have := (key y s).trans cc
      have : h0 ζ' y - h0 ζ y ≤ c := by exact_mod_cast this
      unfold h0 at this
      omega
    · have := (key z le_rfl).trans cc
      have : h0 ζ' z - h0 ζ z ≤ c := by exact_mod_cast this
      have := (lip_heightAt 0 (ζ', 0) (show y ≤ z by omega)).2
      unfold h0 at *
      omega
  have main := mono c order x
  have p := (abs_le.1 (good_bounds ν g x).2).2
  have q := (abs_le.1 (good_bounds ν' g' x).2).1
  have cu : (c : ℝ) ≤ c0 + 1 := (Int.ceil_lt_add_one _).le
  have goal : (heightAt 0 (full jumpOne (τ ^ 3) ω ζ) x : ℝ) + c
      < heightAt 0 (full jumpOne (τ ^ 3) ω ζ') x := by
    have xa := abs_le.1 hx
    have xd : -(d * a * τ) - 2 * d / τ ≤ -(d * x / τ) := by
      have := mul_le_mul_of_nonneg_left (show (x : ℝ) ≤ a * τ ^ 2 + 2 by linarith)
        (div_nonneg d0 τ0.le)
      have e1 : d / τ * (a * τ ^ 2 + 2) = d * a * τ + 2 * d / τ := by
        field_simp
      have e2 : d / τ * (x : ℝ) = d * x / τ := by ring
      linarith
    have ax : |(x : ℝ)| / τ ≤ |a| * τ + 2 / τ := by
      have h1 : |(x : ℝ)| ≤ |a| * τ ^ 2 + 2 := by
        have h2 := abs_sub_abs_le_abs_sub (x : ℝ) (a * τ ^ 2)
        rw [abs_mul, abs_of_nonneg (sq_nonneg τ)] at h2
        linarith
      refine (div_le_div_of_nonneg_right h1 τ0.le).trans_eq ?_
      field_simp
    have mx := mul_le_mul_of_nonneg_left ax (show 0 ≤ 2 * M by positivity)
    have means : (1 - meanStep ν' ^ 2) / 2 * τ ^ 3 + x * meanStep ν'
        - ((1 - meanStep ν ^ 2) / 2 * τ ^ 3 + x * meanStep ν)
        = (β ^ 2 - L ^ 2) / 2 * τ - d * x / τ := by
      rw [hm, hm', hd]
      field_simp
      ring
    have square : (β ^ 2 - L ^ 2) / 2 - d * L = d ^ 2 / 2 := by
      rw [hd]
      ring
    have sq' := congrArg (fun r => r * τ) square
    simp only [sub_mul] at sq'
    have big' := mul_lt_mul_of_pos_right big τ0
    have small : 2 * d / τ + 2 * M * (2 / τ) + 2 * (d + 2 * M) / τ + 1 ≤ τ := by
      have h1 : 2 * d / τ + 2 * M * (2 / τ) + 2 * (d + 2 * M) / τ = (4 * d + 8 * M) / τ := by
        ring
      have h2 : (4 * d + 8 * M) / τ ≤ 4 * d + 8 * M :=
        div_le_self (by positivity) τ1
      linarith
    rw [hc0] at cu
    nlinarith
  have : heightAt 0 (full jumpOne (τ ^ 3) ω ζ) x + c
      < heightAt 0 (full jumpOne (τ ^ 3) ω ζ') x := by exact_mod_cast goal
  unfold rightHeight
  omega

end FiniteRangeExclusion.Tasep
