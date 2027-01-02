/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Exit
public import FiniteRangeExclusion.Donsker.SeveralTimes
public import FiniteRangeExclusion.Bridge.Limit

/-!
# Tightness of TASEP at one time

From every start with a linear bound at the scale `τ`, the height at time `τ ^ 3` has a linear
bound (`height_linear`) and a small modulus of continuity at the scale `τ ^ 2`
(`height_modulus`), with high probability. Hence `tightAt_tasep`.

The proof compares with stationary runs: from below because the smaller of two data gives the
smaller of the two heights, from above and for the increments because the place from which the
height comes moves with the density.
-/

@[expose] public section

set_option autoImplicit false

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Tasep

open FiniteRangeExclusion FiniteRangeExclusion.Donsker

theorem ev_bern (β : ℝ) : ∀ᶠ τ : ℝ in atTop, |β / τ| ≤ 1 ∧ meanStep (bern (β / τ)) = β / τ := by
  filter_upwards [eventually_ge_atTop (|β| + 1)] with τ h
  have τ0 : 0 < τ := by linarith [abs_nonneg β]
  have : |β / τ| ≤ 1 := by
    rw [abs_div, abs_of_pos τ0, div_le_one τ0]
    linarith
  exact ⟨this, meanStep_bern this⟩

set_option maxHeartbeats 6000000 in
/-- **The linear bound.** -/
theorem height_linear {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ τ : ℝ in atTop, ∀ (η : Config) (a : ℤ), Even a →
      (∀ x : ℤ, |(heightAt a (η, 0) x : ℝ)| ≤ A * (τ + |(x : ℝ)| / τ)) →
      (clockLaw ℤ) {ω | ∀ x : ℤ, |(heightAt a (full jumpOne (τ ^ 3) ω η) x : ℝ) - τ ^ 3 / 2|
          ≤ M * (τ + |(x : ℝ)| / τ)}ᶜ ≤ ENNReal.ofReal ε := by
  have := isProbabilityMeasure_clockLaw ℤ
  obtain ⟨C₀, C00, stat⟩ := good_stationary
  set ε' : ℝ := ε / 16 with hε'
  have e0 : 0 < ε' := by positivity
  obtain ⟨Mg, Mg0, stat'⟩ := stat ε' e0
  obtain ⟨δ, δ0, law⟩ := stat' 1 1 one_pos one_pos
  set Q : ℝ := C₀ / ε' with hQ
  have Q0 : 0 ≤ Q := div_nonneg C00 e0.le
  set κ : ℝ := Mg + A + 1 with hκ
  have κ0 : 0 ≤ κ := by linarith
  set E : ℝ := 4 * Q * κ + 4 * Q + 4 * Mg + 2 * Mg * κ + 1 with hE
  have E0 : 0 ≤ E := by positivity
  set D : ℝ := 4 * (Q + Mg) + 2 * E + 2 * Mg + 2 with hD
  have D1 : 1 ≤ D := by linarith
  have DM : 2 * Mg ≤ D := by linarith
  set L : ℝ := κ + D with hL
  have L0 : 0 ≤ L := by linarith
  have gap : 2 * (Q * (κ + 1) + Q * (L + 1)) + 2 * Mg * (2 + L) + 1 < D ^ 2 / 2 := by
    have e : D ^ 2 / 2 - 2 * (Q + Mg) * D = D * (E + Mg + 1) := by
      rw [hD]
      ring
    have p : E + Mg + 1 ≤ D * (E + Mg + 1) := le_mul_of_one_le_left (by linarith) D1
    have e' : 2 * (Q * (κ + 1) + Q * (L + 1)) + 2 * Mg * (2 + L) + 1 = 2 * (Q + Mg) * D + E := by
      rw [hL, hE]
      ring
    linarith
  set M : ℝ := κ ^ 2 / 2 + 2 * Q * (κ + 1) + 2 * Mg + A + (A + Mg + κ) * (L + 1) + κ + 2 with hM
  have h1 : 0 ≤ (A + Mg + κ) * (L + 1) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ 2 * Q * (κ + 1) := mul_nonneg (by linarith) (by linarith)
  have M0 : 0 ≤ M := by
    have := sq_nonneg κ
    linarith
  refine ⟨M, M0, ?_⟩
  set β : Fin 4 → ℝ := ![κ, -κ, L, -L] with hβ
  have evs : ∀ᶠ τ : ℝ in atTop, ∀ i, (|β i / τ| ≤ 1 ∧ meanStep (bern (β i / τ)) = β i / τ) ∧
      ∀ (ν : Measure Bool) [IsProbabilityMeasure ν], meanStep ν = β i / τ →
        (jointLaw ν).real (good ν (C₀ * (|β i| + 1) / ε') Mg 1 1 δ τ)ᶜ ≤ 4 * ε' :=
    eventually_all.2 fun i => (ev_bern (β i)).and (law (β i))
  filter_upwards [evs, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (4 * D + 8 * Mg + 2)]
    with τ hev τ1 τbig
  intro η a ha data
  have τ0 : 0 < τ := by linarith
  have t0 : 0 ≤ τ ^ 3 := by positivity
  set ν : Fin 4 → Measure Bool := fun i => bern (β i / τ) with hν
  have inst : ∀ i, IsProbabilityMeasure (ν i) := fun i => isProbabilityMeasure_bern (hev i).1.1
  have ms : ∀ i, meanStep (ν i) = β i / τ := fun i => (hev i).1.2
  set C : Fin 4 → ℝ := fun i => C₀ * (|β i| + 1) / ε' with hC
  have Ce : ∀ i, C i = Q * (|β i| + 1) := fun i => by
    simp only [hC, hQ]
    ring
  have b0 : β 0 = κ := by simp [hβ]
  have b1 : β 1 = -κ := by simp [hβ]
  have b2 : β 2 = L := by simp [hβ]
  have b3 : β 3 = -L := by simp [hβ]
  have C0 : C 0 = Q * (κ + 1) := by rw [Ce, b0, abs_of_nonneg κ0]
  have C1 : C 1 = Q * (κ + 1) := by rw [Ce, b1, abs_neg, abs_of_nonneg κ0]
  have C2 : C 2 = Q * (L + 1) := by rw [Ce, b2, abs_of_nonneg L0]
  have C3 : C 3 = Q * (L + 1) := by rw [Ce, b3, abs_neg, abs_of_nonneg L0]
  set S : Set (Marks ℤ) := {ω | ∀ x : ℤ,
    |(heightAt a (full jumpOne (τ ^ 3) ω η) x : ℝ) - τ ^ 3 / 2| ≤ M * (τ + |(x : ℝ)| / τ)}
    with hS
  set G : Fin 4 → Set (Config × Marks ℤ) := fun i => good (ν i) (C i) Mg 1 1 δ τ with hG
  have bound : ∀ i, jointLaw (ν i) (G i)ᶜ ≤ ENNReal.ofReal (4 * ε') := fun i => by
    have := inst i
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2
      ((hev i).2 (ν i) (ms i))
  have main : (clockLaw ℤ) Sᶜ ≤ (clockLaw ℤ) (Set.univ : Set (Marks ℤ))ᶜ
      + ∑ i, jointLaw (ν i) (G i)ᶜ := by
    refine clock_transfer ν G (fun i => measurableSet_good _ _ _ _ _ _ _) S Set.univ fun ζ => ?_
    set zR : ℤ := ⌊-L * τ ^ 2⌋ with hzR
    set zL : ℤ := ⌊- -L * τ ^ 2⌋ with hzL
    set c₁ : ℤ := ⌈(A + Mg) * τ⌉ with hc1
    set c₂ : ℤ := ⌈(A + Mg) * τ + (A + Mg + κ) * (L * τ + 1 / τ)⌉ with hc2
    have zR1 : -L * τ ^ 2 - 1 ≤ (zR : ℝ) := (Int.sub_one_lt_floor _).le
    have zL1 : (zL : ℝ) ≤ L * τ ^ 2 := by
      refine (Int.floor_le _).trans_eq ?_
      ring
    have er := exit_right (ν 0) (ν 2) (τ := τ) (M := Mg) (β := κ) (L := L) (a := 0) (C := C 0)
      (C' := C 2) (e := 1) (e' := 1) (W := 1) (W' := 1) (δ := δ) (δ' := δ) (x := 0) (ζ := ζ 0)
      (ζ' := ζ 2) τ1 Mg0 (by rw [ms, b0]) (by rw [ms, b2]) (by simp) (by rw [hL]; linarith)
      (by
        rw [C0, C2, abs_zero, add_zero, abs_of_nonneg L0, mul_zero, add_zero,
          show L - κ = D by rw [hL]; ring]
        exact gap)
      (by rw [show L - κ = D by rw [hL]; ring]; linarith)
    have el := exit_left (ν 1) (ν 3) (τ := τ) (M := Mg) (β := -κ) (L := -L) (a := 0) (C := C 1)
      (C' := C 3) (e := 1) (e' := 1) (W := 1) (W' := 1) (δ := δ) (δ' := δ) (x := 0) (ζ := ζ 1)
      (ζ' := ζ 3) τ1 Mg0 (by rw [ms, b1]) (by rw [ms, b3]) (by simp) (by rw [hL]; linarith)
      (by
        rw [C1, C3, abs_zero, add_zero, abs_neg, abs_of_nonneg L0, mul_zero, sub_zero,
          show -κ - -L = D by rw [hL]; ring]
        exact gap)
      (by rw [show -κ - -L = D by rw [hL]; ring]; linarith)
    filter_upwards [er, el,
      ae_min t0 0 0 a (ζ 0) (ζ 1) η Even.zero Even.zero,
      ae_mono t0 a (rightPart (heightAt 0 (ζ 0, 0)) zR 0) η (cutRight (ζ 0) zR),
      ae_mono t0 a (leftPart (heightAt 0 (ζ 1, 0)) zL 0) η (cutLeft (ζ 1) zL),
      ae_exit t0 0 (ζ 0) zR, ae_exit t0 0 (ζ 1) zL]
      with ω er el mn mR mL xR xL
    intro _ good
    have g0 := good 0
    have g1 := good 1
    have g2 := good 2
    have g3 := good 3
    -- the data
    have dat : ∀ y : ℤ, -(A * (τ + |(y : ℝ)| / τ)) ≤ (heightAt a (η, 0) y : ℝ) ∧
        (heightAt a (η, 0) y : ℝ) ≤ A * (τ + |(y : ℝ)| / τ) := fun y => abs_le.1 (data y)
    have st0 : ∀ y : ℤ, (heightAt 0 (ζ 0, 0) y : ℝ) ≤ y * (κ / τ) + Mg * (τ + |(y : ℝ)| / τ) ∧
        y * (κ / τ) - Mg * (τ + |(y : ℝ)| / τ) ≤ (heightAt 0 (ζ 0, 0) y : ℝ) := fun y => by
      have := abs_le.1 (good_bounds (ν 0) g0 y).1
      rw [ms, b0] at this
      unfold h0 at this
      constructor <;> linarith [this.1, this.2]
    have st1 : ∀ y : ℤ, (heightAt 0 (ζ 1, 0) y : ℝ) ≤ -(y * (κ / τ)) + Mg * (τ + |(y : ℝ)| / τ) ∧
        -(y * (κ / τ)) - Mg * (τ + |(y : ℝ)| / τ) ≤ (heightAt 0 (ζ 1, 0) y : ℝ) := fun y => by
      have := abs_le.1 (good_bounds (ν 1) g1 y).1
      rw [ms, b1] at this
      unfold h0 at this
      have e : (y : ℝ) * (-κ / τ) = -(y * (κ / τ)) := by ring
      rw [e] at this
      constructor <;> linarith [this.1, this.2]
    have ht0 : ∀ y : ℤ, |(heightAt 0 (full jumpOne (τ ^ 3) ω (ζ 0)) y : ℝ)
        - (τ ^ 3 / 2 - κ ^ 2 * τ / 2) - y * (κ / τ)|
        ≤ 2 * (C 0 * τ) + Mg * (τ + |(y : ℝ)| / τ) := fun y => by
      have := (good_bounds (ν 0) g0 y).2
      rw [ms, b0] at this
      have e : (1 - (κ / τ) ^ 2) / 2 * τ ^ 3 = τ ^ 3 / 2 - κ ^ 2 * τ / 2 := by
        field_simp
      rwa [e] at this
    have ht1 : ∀ y : ℤ, |(heightAt 0 (full jumpOne (τ ^ 3) ω (ζ 1)) y : ℝ)
        - (τ ^ 3 / 2 - κ ^ 2 * τ / 2) + y * (κ / τ)|
        ≤ 2 * (C 1 * τ) + Mg * (τ + |(y : ℝ)| / τ) := fun y => by
      have := (good_bounds (ν 1) g1 y).2
      rw [ms, b1] at this
      have e : (1 - (-κ / τ) ^ 2) / 2 * τ ^ 3 = τ ^ 3 / 2 - κ ^ 2 * τ / 2 := by
        field_simp
      have e' : (y : ℝ) * (-κ / τ) = -(y * (κ / τ)) := by ring
      rwa [e, e', sub_neg_eq_add] at this
    have yk : ∀ y : ℤ, |(y : ℝ) * (κ / τ)| = κ * (|(y : ℝ)| / τ) := fun y => by
      rw [abs_mul, abs_of_nonneg (div_nonneg κ0 τ0.le)]
      ring
    have yt : ∀ y : ℤ, 0 ≤ |(y : ℝ)| / τ := fun y => div_nonneg (abs_nonneg _) τ0.le
    -- the lower bound
    have low := mn c₁ (fun y => by
      have cc : (A + Mg) * τ ≤ c₁ := Int.le_ceil _
      have d := (dat y).1
      have key : Mg * (τ + |(y : ℝ)| / τ) - κ * (|(y : ℝ)| / τ)
          ≤ -(A * (τ + |(y : ℝ)| / τ)) + c₁ := by
        have := yt y
        rw [hκ]
        linarith
      rcases le_total y 0 with s | s
      · have s' : (y : ℝ) ≤ 0 := by exact_mod_cast s
        have e : (y : ℝ) * (κ / τ) = -(κ * (|(y : ℝ)| / τ)) := by
          rw [abs_of_nonpos s']
          ring
        have : (heightAt 0 (ζ 0, 0) y : ℝ) ≤ heightAt a (η, 0) y + c₁ := by
          linarith [(st0 y).1]
        have : heightAt 0 (ζ 0, 0) y ≤ heightAt a (η, 0) y + c₁ := by exact_mod_cast this
        exact (min_le_left _ _).trans this
      · have s' : (0 : ℝ) ≤ y := by exact_mod_cast s
        have e : (y : ℝ) * (κ / τ) = κ * (|(y : ℝ)| / τ) := by
          rw [abs_of_nonneg s']
          ring
        have : (heightAt 0 (ζ 1, 0) y : ℝ) ≤ heightAt a (η, 0) y + c₁ := by
          linarith [(st1 y).1]
        have : heightAt 0 (ζ 1, 0) y ≤ heightAt a (η, 0) y + c₁ := by exact_mod_cast this
        exact (min_le_right _ _).trans this)
    -- the exits
    have e0 := er g0 g2
    have e1 := el g1 g3
    -- the upper bound on the right
    have upR := mR c₂ (fun y => by
      rw [heightAt_cutRight]
      have cc : (A + Mg) * τ + (A + Mg + κ) * (L * τ + 1 / τ) ≤ c₂ := Int.le_ceil _
      have extra : 0 ≤ (A + Mg + κ) * (L * τ + 1 / τ) :=
        mul_nonneg (by linarith) (add_nonneg (mul_nonneg L0 τ0.le) (by positivity))
      have key : ∀ y : ℤ, zR ≤ y → (heightAt a (η, 0) y : ℝ) - heightAt 0 (ζ 0, 0) y ≤ c₂ := by
        intro y yz
        have d := (dat y).2
        have s0 := (st0 y).2
        have yr : (zR : ℝ) ≤ y := by exact_mod_cast yz
        rcases le_total (0 : ℝ) y with s | s
        · have e : (y : ℝ) * (κ / τ) = κ * (|(y : ℝ)| / τ) := by
            rw [abs_of_nonneg s]
            ring
          have := yt y
          have : (A + Mg) * (|(y : ℝ)| / τ) ≤ κ * (|(y : ℝ)| / τ) :=
            mul_le_mul_of_nonneg_right (by linarith) (yt y)
          linarith
        · have e : (y : ℝ) * (κ / τ) = -(κ * (|(y : ℝ)| / τ)) := by
            rw [abs_of_nonpos s]
            ring
          have far : |(y : ℝ)| / τ ≤ L * τ + 1 / τ := by
            rw [abs_of_nonpos s]
            have := div_le_div_of_nonneg_right
              (show -(y : ℝ) ≤ L * τ ^ 2 + 1 by linarith) τ0.le
            refine this.trans_eq ?_
            field_simp
          have := mul_le_mul_of_nonneg_left far (show 0 ≤ A + Mg + κ by linarith)
          linarith
      unfold rightPart
      split_ifs with s
      · have : (heightAt a (η, 0) y : ℝ) ≤ heightAt 0 (ζ 0, 0) y + c₂ := by
          linarith [key y s]
        exact_mod_cast this
      · have : (heightAt a (η, 0) zR : ℝ) ≤ heightAt 0 (ζ 0, 0) zR + c₂ := by
          linarith [key zR le_rfl]
        have : heightAt a (η, 0) zR ≤ heightAt 0 (ζ 0, 0) zR + c₂ := by exact_mod_cast this
        have := (lip_heightAt a (η, 0) (show y ≤ zR by omega)).2
        omega)
    have upL := mL c₂ (fun y => by
      rw [heightAt_cutLeft]
      have cc : (A + Mg) * τ + (A + Mg + κ) * (L * τ + 1 / τ) ≤ c₂ := Int.le_ceil _
      have extra : 0 ≤ (A + Mg + κ) * (L * τ + 1 / τ) :=
        mul_nonneg (by linarith) (add_nonneg (mul_nonneg L0 τ0.le) (by positivity))
      have key : ∀ y : ℤ, y ≤ zL → (heightAt a (η, 0) y : ℝ) - heightAt 0 (ζ 1, 0) y ≤ c₂ := by
        intro y yz
        have d := (dat y).2
        have s0 := (st1 y).2
        have yr : (y : ℝ) ≤ zL := by exact_mod_cast yz
        rcases le_total (y : ℝ) 0 with s | s
        · have e : (y : ℝ) * (κ / τ) = -(κ * (|(y : ℝ)| / τ)) := by
            rw [abs_of_nonpos s]
            ring
          have : (A + Mg) * (|(y : ℝ)| / τ) ≤ κ * (|(y : ℝ)| / τ) :=
            mul_le_mul_of_nonneg_right (by linarith) (yt y)
          linarith
        · have e : (y : ℝ) * (κ / τ) = κ * (|(y : ℝ)| / τ) := by
            rw [abs_of_nonneg s]
            ring
          have far : |(y : ℝ)| / τ ≤ L * τ + 1 / τ := by
            rw [abs_of_nonneg s]
            have := div_le_div_of_nonneg_right
              (show (y : ℝ) ≤ L * τ ^ 2 + 1 by linarith) τ0.le
            refine this.trans_eq ?_
            field_simp
          have := mul_le_mul_of_nonneg_left far (show 0 ≤ A + Mg + κ by linarith)
          linarith
      unfold leftPart
      split_ifs with s
      · have : (heightAt a (η, 0) y : ℝ) ≤ heightAt 0 (ζ 1, 0) y + c₂ := by
          linarith [key y s]
        exact_mod_cast this
      · have : (heightAt a (η, 0) zL : ℝ) ≤ heightAt 0 (ζ 1, 0) zL + c₂ := by
          linarith [key zL le_rfl]
        have : heightAt a (η, 0) zL ≤ heightAt 0 (ζ 1, 0) zL + c₂ := by exact_mod_cast this
        have := (lip_heightAt a (η, 0) (show zL ≤ y by omega)).1
        omega)
    intro x
    set X : ℝ := |(x : ℝ)| / τ with hX
    have X0 : 0 ≤ X := yt x
    have xk := abs_le.1 (yk x).le
    rw [← hX] at xk
    have tot : M * (τ + X) = (κ ^ 2 / 2 + 2 * Q * (κ + 1) + 2 * Mg + A
        + (A + Mg + κ) * (L + 1) + κ + 2) * τ + M * X := by
      rw [hM]
      ring
    have MX : (κ + Mg) * X ≤ M * X := by
      refine mul_le_mul_of_nonneg_right ?_ X0
      have := sq_nonneg κ
      linarith
    have c1u : (c₁ : ℝ) ≤ (A + Mg) * τ + 1 := (Int.ceil_lt_add_one _).le
    have c2u : (c₂ : ℝ) ≤ (A + Mg) * τ + (A + Mg + κ) * (L * τ + 1 / τ) + 1 :=
      (Int.ceil_lt_add_one _).le
    have inv : 1 / τ ≤ τ := by
      rw [div_le_iff₀ τ0]
      nlinarith
    have c2v : (A + Mg + κ) * (L * τ + 1 / τ) ≤ (A + Mg + κ) * (L + 1) * τ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [abs_le]
    constructor
    · have l := low x
      have a0 := (abs_le.1 (ht0 x)).1
      have a1 := (abs_le.1 (ht1 x)).1
      rw [← hX, C0] at a0
      rw [← hX, C1] at a1
      have both : τ ^ 3 / 2 - κ ^ 2 * τ / 2 - κ * X - 2 * (Q * (κ + 1) * τ) - Mg * (τ + X)
          ≤ min (heightAt 0 (full jumpOne (τ ^ 3) ω (ζ 0)) x : ℝ)
            (heightAt 0 (full jumpOne (τ ^ 3) ω (ζ 1)) x : ℝ) :=
        le_min (by linarith) (by linarith)
      have l' : min (heightAt 0 (full jumpOne (τ ^ 3) ω (ζ 0)) x : ℝ)
            (heightAt 0 (full jumpOne (τ ^ 3) ω (ζ 1)) x : ℝ)
          ≤ heightAt a (full jumpOne (τ ^ 3) ω η) x + c₁ := by exact_mod_cast l
      have nn : 0 ≤ (A + Mg + κ) * (L + 1) * τ := mul_nonneg h1 τ0.le
      have q2 : 0 ≤ Q * (κ + 1) * τ := mul_nonneg (mul_nonneg Q0 (by linarith)) τ0.le
      linarith
    · have q2 : 0 ≤ κ ^ 2 * τ := mul_nonneg (sq_nonneg _) τ0.le
      rcases le_total 0 x with s | s
      · have ex := (xR 0 x).1 e0 s
        have u := upR x
        change heightAt a (full jumpOne (τ ^ 3) ω η) x
          ≤ rightHeight (τ ^ 3) ω 0 (ζ 0) zR x + c₂ at u
        rw [← ex] at u
        have u' : (heightAt a (full jumpOne (τ ^ 3) ω η) x : ℝ)
            ≤ heightAt 0 (full jumpOne (τ ^ 3) ω (ζ 0)) x + c₂ := by exact_mod_cast u
        have a0 := (abs_le.1 (ht0 x)).2
        rw [← hX, C0] at a0
        linarith
      · have ex := (xL 0 x).2 e1 s
        have u := upL x
        change heightAt a (full jumpOne (τ ^ 3) ω η) x
          ≤ leftHeight (τ ^ 3) ω 0 (ζ 1) zL x + c₂ at u
        rw [← ex] at u
        have u' : (heightAt a (full jumpOne (τ ^ 3) ω η) x : ℝ)
            ≤ heightAt 0 (full jumpOne (τ ^ 3) ω (ζ 1)) x + c₂ := by exact_mod_cast u
        have a1 := (abs_le.1 (ht1 x)).2
        rw [← hX, C1] at a1
        linarith
  refine main.trans ?_
  rw [Set.compl_univ, measure_empty, zero_add]
  refine (sum_le_sum fun i _ => bound i).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [hε']
  push_cast
  ring

/-- The increments of a good run. -/
theorem good_incr (ν : Measure Bool) [IsProbabilityMeasure ν] {C M e W δ τ : ℝ} {ζ : Config}
    {ω : Marks ℤ} (h : (ζ, ω) ∈ good ν C M e W δ τ) {x y : ℤ} (hx : |(x : ℝ)| ≤ W * τ ^ 2)
    (hy : |(y : ℝ)| ≤ W * τ ^ 2) (hxy : |(x : ℝ) - y| ≤ δ * τ ^ 2) :
    |(heightAt 0 (full jumpOne (τ ^ 3) ω ζ) y : ℝ) - heightAt 0 (full jumpOne (τ ^ 3) ω ζ) x
      - ((y : ℝ) - x) * meanStep ν| ≤ e * τ := by
  obtain ⟨-, -, -, r⟩ := h
  simp only [rough, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at r
  have id : ∀ z : ℤ, heightAt 0 (full jumpOne (τ ^ 3) ω ζ) z
      = 2 * (full jumpOne (τ ^ 3) ω ζ).2 + h0 (final τ (ζ, ω)) z := by
    intro z
    unfold h0 heightAt final heightOf
    simp only [mul_zero, add_zero, zero_add]
    split_ifs <;> ring
  rw [id x, id y]
  have := r x y hx hy hxy
  push_cast
  refine le_trans (le_of_eq (congrArg _ ?_)) this
  ring

set_option maxHeartbeats 6000000 in
/-- **The modulus of continuity.** -/
theorem height_modulus {A ε L e : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) (hL : 0 < L) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ τ : ℝ in atTop, ∀ (η : Config) (a : ℤ), Even a →
      (∀ x : ℤ, |(heightAt a (η, 0) x : ℝ)| ≤ A * (τ + |(x : ℝ)| / τ)) →
      (clockLaw ℤ) {ω | ∀ x y : ℤ, |(x : ℝ)| ≤ L * τ ^ 2 → |(y : ℝ)| ≤ L * τ ^ 2 →
          |(x : ℝ) - y| ≤ δ * τ ^ 2 →
          |(heightAt a (full jumpOne (τ ^ 3) ω η) y : ℝ)
            - heightAt a (full jumpOne (τ ^ 3) ω η) x| ≤ e * τ}ᶜ ≤ ENNReal.ofReal ε := by
  have := isProbabilityMeasure_clockLaw ℤ
  obtain ⟨M1, M10, lin⟩ := height_linear hA (half_pos hε)
  obtain ⟨C₀, C00, stat⟩ := good_stationary
  set ε' : ℝ := ε / 48 with hε'
  have e0' : 0 < ε' := by positivity
  obtain ⟨Mg, Mg0, stat'⟩ := stat ε' e0'
  obtain ⟨δ1, δ10, law⟩ := stat' (e / 2) L (half_pos he) hL
  set Q : ℝ := C₀ / ε' with hQ
  have Q0 : 0 ≤ Q := div_nonneg C00 e0'.le
  set b : ℝ := Mg + A + 1 with hb
  have b0 : 0 ≤ b := by linarith
  set L1 : ℝ := b * b + 2 * Q * (b + 1) + 2 * Mg + A + M1 + (b + Mg + M1) * L + 10 with hL1
  have p1 : 0 ≤ 2 * Q * (b + 1) := mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ (b + Mg + M1) * L := mul_nonneg (by linarith) hL.le
  have L10 : 0 ≤ L1 := by
    have := mul_self_nonneg b
    linarith
  set E : ℝ := 4 * Q * (L1 + 1) + 2 * Mg * (2 + L + L1) + 1 with hE
  have E0 : 0 ≤ E := by
    have h1 : 0 ≤ 4 * Q * (L1 + 1) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ 2 * Mg * (2 + L + L1) := mul_nonneg (by linarith) (by linarith)
    linarith
  set D : ℝ := 2 * (L + 2 * Q) + 2 * E + 2 * Mg + 2 with hD
  have D1 : 1 ≤ D := by linarith
  have DM : 2 * Mg ≤ D := by linarith
  set K : ℝ := L1 + D with hK
  have K0 : 0 ≤ K := by linarith
  have gap : 2 * (Q * (K + 1) + Q * (L1 + 1)) + 2 * Mg * (2 + L + L1) + 1
      < D ^ 2 / 2 - D * L := by
    have e1 : D ^ 2 / 2 - D * L - 2 * Q * D = D * (E + Mg + 1) := by
      rw [hD]
      ring
    have p : E + Mg + 1 ≤ D * (E + Mg + 1) := le_mul_of_one_le_left (by linarith) D1
    have e' : 2 * (Q * (K + 1) + Q * (L1 + 1)) + 2 * Mg * (2 + L + L1) + 1 = 2 * Q * D + E := by
      rw [hK, hE]
      ring
    linarith
  set δ : ℝ := min δ1 (e / (2 * K + 1)) with hδ
  have δ0 : 0 < δ := lt_min δ10 (div_pos he (by linarith))
  refine ⟨δ, δ0, ?_⟩
  set β : Fin 6 → ℝ := ![-b, b, K, L1, -K, -L1] with hβ
  have evs : ∀ᶠ τ : ℝ in atTop, ∀ i, (|β i / τ| ≤ 1 ∧ meanStep (bern (β i / τ)) = β i / τ) ∧
      ∀ (ν : Measure Bool) [IsProbabilityMeasure ν], meanStep ν = β i / τ →
        (jointLaw ν).real (good ν (C₀ * (|β i| + 1) / ε') Mg (e / 2) L δ1 τ)ᶜ ≤ 4 * ε' :=
    eventually_all.2 fun i => (ev_bern (β i)).and (law (β i))
  filter_upwards [evs, lin, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (4 * D + 8 * Mg + 2), eventually_ge_atTop (b + Mg + M1 + 2),
    eventually_ge_atTop (2 / L + 1)] with τ hev hlin τ1 τbig τb τL
  intro η a ha data
  have τ0 : 0 < τ := by linarith
  have t0 : 0 ≤ τ ^ 3 := by positivity
  set ν : Fin 6 → Measure Bool := fun i => bern (β i / τ) with hν
  have inst : ∀ i, IsProbabilityMeasure (ν i) := fun i => isProbabilityMeasure_bern (hev i).1.1
  have ms : ∀ i, meanStep (ν i) = β i / τ := fun i => (hev i).1.2
  set C : Fin 6 → ℝ := fun i => C₀ * (|β i| + 1) / ε' with hC
  have Ce : ∀ i, C i = Q * (|β i| + 1) := fun i => by
    simp only [hC, hQ]
    ring
  have v0 : β 0 = -b := by simp [hβ]
  have v1 : β 1 = b := by simp [hβ]
  have v2 : β 2 = K := by simp [hβ]
  have v3 : β 3 = L1 := by simp [hβ]
  have v4 : β 4 = -K := by simp [hβ]
  have v5 : β 5 = -L1 := by simp [hβ]
  have C0 : C 0 = Q * (b + 1) := by rw [Ce, v0, abs_neg, abs_of_nonneg b0]
  have C1 : C 1 = Q * (b + 1) := by rw [Ce, v1, abs_of_nonneg b0]
  have C2 : C 2 = Q * (K + 1) := by rw [Ce, v2, abs_of_nonneg K0]
  have C3 : C 3 = Q * (L1 + 1) := by rw [Ce, v3, abs_of_nonneg L10]
  have C4 : C 4 = Q * (K + 1) := by rw [Ce, v4, abs_neg, abs_of_nonneg K0]
  have C5 : C 5 = Q * (L1 + 1) := by rw [Ce, v5, abs_neg, abs_of_nonneg L10]
  set T : Set (Marks ℤ) := {ω | ∀ x : ℤ,
    |(heightAt a (full jumpOne (τ ^ 3) ω η) x : ℝ) - τ ^ 3 / 2| ≤ M1 * (τ + |(x : ℝ)| / τ)}
    with hT
  set S : Set (Marks ℤ) := {ω | ∀ x y : ℤ, |(x : ℝ)| ≤ L * τ ^ 2 → |(y : ℝ)| ≤ L * τ ^ 2 →
    |(x : ℝ) - y| ≤ δ * τ ^ 2 →
    |(heightAt a (full jumpOne (τ ^ 3) ω η) y : ℝ)
      - heightAt a (full jumpOne (τ ^ 3) ω η) x| ≤ e * τ} with hS
  set G : Fin 6 → Set (Config × Marks ℤ) := fun i => good (ν i) (C i) Mg (e / 2) L δ1 τ with hG
  have bound : ∀ i, jointLaw (ν i) (G i)ᶜ ≤ ENNReal.ofReal (4 * ε') := fun i => by
    have := inst i
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2
      ((hev i).2 (ν i) (ms i))
  have main : (clockLaw ℤ) Sᶜ ≤ (clockLaw ℤ) Tᶜ + ∑ i, jointLaw (ν i) (G i)ᶜ := by
    refine clock_transfer ν G (fun i => measurableSet_good _ _ _ _ _ _ _) S T fun ζ => ?_
    set X : ℤ := ⌊L * τ ^ 2⌋ + 1 with hX
    set Z : ℤ := ⌊- -L1 * τ ^ 2⌋ with hZ
    set Z' : ℤ := ⌊-L1 * τ ^ 2⌋ with hZ'
    set c : ℤ := ⌈(Mg + A - L1) * τ + 1 / τ⌉ with hc
    have Lτ : 2 ≤ L * τ ^ 2 := by
      have a1 : 2 / L ≤ τ := by linarith
      rw [div_le_iff₀ hL] at a1
      have := mul_le_mul_of_nonneg_left τ1 (mul_nonneg hL.le τ0.le)
      nlinarith
    have X1 : L * τ ^ 2 ≤ (X : ℝ) := by
      rw [hX]
      push_cast
      exact (Int.lt_floor_add_one _).le
    have X2 : (X : ℝ) ≤ L * τ ^ 2 + 1 := by
      rw [hX]
      push_cast
      have := Int.floor_le (L * τ ^ 2)
      linarith
    have Zge : L1 * τ ^ 2 - 1 ≤ (Z : ℝ) := by
      refine le_trans (le_of_eq ?_) (Int.sub_one_lt_floor _).le
      ring
    have Z'le : (Z' : ℝ) ≤ -L1 * τ ^ 2 := Int.floor_le _
    have el := exit_left (ν 2) (ν 3) (τ := τ) (M := Mg) (β := K) (L := L1) (a := L) (C := C 2)
      (C' := C 3) (e := e / 2) (e' := e / 2) (W := L) (W' := L) (δ := δ1) (δ' := δ1) (x := X)
      (ζ := ζ 2) (ζ' := ζ 3) τ1 Mg0 (by rw [ms, v2]) (by rw [ms, v3])
      (abs_le.2 ⟨by linarith, by linarith⟩) (by rw [hK]; linarith)
      (by
        rw [C2, C3, abs_of_nonneg hL.le, abs_of_nonneg L10,
          show K - L1 = D by rw [hK]; ring]
        exact gap)
      (by rw [show K - L1 = D by rw [hK]; ring]; linarith)
    have er := exit_right (ν 4) (ν 5) (τ := τ) (M := Mg) (β := -K) (L := -L1) (a := -L)
      (C := C 4) (C' := C 5) (e := e / 2) (e' := e / 2) (W := L) (W' := L) (δ := δ1) (δ' := δ1)
      (x := -X) (ζ := ζ 4) (ζ' := ζ 5) τ1 Mg0 (by rw [ms, v4]) (by rw [ms, v5])
      (by
        push_cast
        exact abs_le.2 ⟨by linarith, by linarith⟩)
      (by rw [hK]; linarith)
      (by
        rw [C4, C5, abs_neg, abs_of_nonneg hL.le, abs_neg, abs_of_nonneg L10,
          show -L1 - -K = D by rw [hK]; ring, mul_neg, ← sub_eq_add_neg]
        exact gap)
      (by rw [show -L1 - -K = D by rw [hK]; ring]; linarith)
    filter_upwards [el, er,
      ae_mono t0 0 (rightPart (heightAt a (η, 0)) Z 0) (ζ 0) (cutRight η Z),
      ae_mono t0 0 (leftPart (heightAt a (η, 0)) Z' 0) (ζ 1) (cutLeft η Z'),
      ae_exit t0 a η Z, ae_exit t0 a η Z', ae_exit t0 0 (ζ 2) Z', ae_exit t0 0 (ζ 4) Z,
      ae_crossing t0 (ζ 2) η 0 a Z', ae_crossing t0 η (ζ 4) a 0 Z]
      with ω el er mR mL xR xL x2 x4 cr1 cr2
    intro hT' good
    have dat : ∀ y : ℤ, -(A * (τ + |(y : ℝ)| / τ)) ≤ (heightAt a (η, 0) y : ℝ) ∧
        (heightAt a (η, 0) y : ℝ) ≤ A * (τ + |(y : ℝ)| / τ) := fun y => abs_le.1 (data y)
    have yt : ∀ y : ℤ, 0 ≤ |(y : ℝ)| / τ := fun y => div_nonneg (abs_nonneg _) τ0.le
    have st0 : ∀ y : ℤ, (heightAt 0 (ζ 0, 0) y : ℝ)
        ≤ -(y * (b / τ)) + Mg * (τ + |(y : ℝ)| / τ) := fun y => by
      have := (abs_le.1 (good_bounds (ν 0) (good 0) y).1).2
      rw [ms, v0] at this
      unfold h0 at this
      have e' : (y : ℝ) * (-b / τ) = -(y * (b / τ)) := by ring
      linarith
    have st1 : ∀ y : ℤ, (heightAt 0 (ζ 1, 0) y : ℝ)
        ≤ y * (b / τ) + Mg * (τ + |(y : ℝ)| / τ) := fun y => by
      have := (abs_le.1 (good_bounds (ν 1) (good 1) y).1).2
      rw [ms, v1] at this
      unfold h0 at this
      linarith
    have cc : (Mg + A - L1) * τ + 1 / τ ≤ c := Int.le_ceil _
    have cu : (c : ℝ) ≤ (Mg + A - L1) * τ + 1 / τ + 1 := (Int.ceil_lt_add_one _).le
    have iτ : 0 ≤ 1 / τ := by positivity
    have mR' := mR c (fun y => by
      rw [heightAt_cutRight]
      have key : ∀ y : ℤ, Z ≤ y → (heightAt 0 (ζ 0, 0) y : ℝ) - heightAt a (η, 0) y ≤ c := by
        intro y yz
        have yr : (Z : ℝ) ≤ y := by exact_mod_cast yz
        have y0 : (0 : ℝ) ≤ y := by
          have : 0 ≤ Z := Int.floor_nonneg.2 (by
            rw [neg_neg]
            positivity)
          exact_mod_cast this.trans yz
        have e' : (y : ℝ) * (b / τ) = b * (|(y : ℝ)| / τ) := by
          rw [abs_of_nonneg y0]
          ring
        have far : L1 * τ - 1 / τ ≤ |(y : ℝ)| / τ := by
          rw [abs_of_nonneg y0]
          have := div_le_div_of_nonneg_right (Zge.trans yr) τ0.le
          refine le_trans (le_of_eq ?_) this
          field_simp
        have d := (dat y).1
        have s := st0 y
        have split : b * (|(y : ℝ)| / τ)
            = (Mg + A) * (|(y : ℝ)| / τ) + |(y : ℝ)| / τ := by
          rw [hb]
          ring
        linarith
      unfold rightPart
      split_ifs with s
      · have : (heightAt 0 (ζ 0, 0) y : ℝ) ≤ heightAt a (η, 0) y + c := by linarith [key y s]
        exact_mod_cast this
      · have : (heightAt 0 (ζ 0, 0) Z : ℝ) ≤ heightAt a (η, 0) Z + c := by
          linarith [key Z le_rfl]
        have : heightAt 0 (ζ 0, 0) Z ≤ heightAt a (η, 0) Z + c := by exact_mod_cast this
        have := (lip_heightAt 0 (ζ 0, 0) (show y ≤ Z by omega)).2
        omega)
    have mL' := mL c (fun y => by
      rw [heightAt_cutLeft]
      have key : ∀ y : ℤ, y ≤ Z' → (heightAt 0 (ζ 1, 0) y : ℝ) - heightAt a (η, 0) y ≤ c := by
        intro y yz
        have yr : (y : ℝ) ≤ Z' := by exact_mod_cast yz
        have y0 : (y : ℝ) ≤ 0 := by
          have : 0 ≤ L1 * τ ^ 2 := by positivity
          linarith
        have e' : (y : ℝ) * (b / τ) = -(b * (|(y : ℝ)| / τ)) := by
          rw [abs_of_nonpos y0]
          ring
        have far : L1 * τ ≤ |(y : ℝ)| / τ := by
          rw [abs_of_nonpos y0, le_div_iff₀ τ0]
          nlinarith
        have d := (dat y).1
        have s := st1 y
        have split : b * (|(y : ℝ)| / τ)
            = (Mg + A) * (|(y : ℝ)| / τ) + |(y : ℝ)| / τ := by
          rw [hb]
          ring
        linarith
      unfold leftPart
      split_ifs with s
      · have : (heightAt 0 (ζ 1, 0) y : ℝ) ≤ heightAt a (η, 0) y + c := by linarith [key y s]
        exact_mod_cast this
      · have : (heightAt 0 (ζ 1, 0) Z' : ℝ) ≤ heightAt a (η, 0) Z' + c := by
          linarith [key Z' le_rfl]
        have : heightAt 0 (ζ 1, 0) Z' ≤ heightAt a (η, 0) Z' + c := by exact_mod_cast this
        have := (lip_heightAt 0 (ζ 1, 0) (show Z' ≤ y by omega)).1
        omega)
    -- the exits of the run itself
    have X0 : (0 : ℝ) ≤ X := by linarith
    have Xτ : |(X : ℝ)| / τ ≤ L * τ + 1 / τ := by
      rw [abs_of_nonneg X0]
      have := div_le_div_of_nonneg_right X2 τ0.le
      refine this.trans_eq ?_
      field_simp
    have nXτ : |((-X : ℤ) : ℝ)| / τ = |(X : ℝ)| / τ := by
      rw [Int.cast_neg, abs_neg]
    have strict : ∀ (u w : ℤ) (y : ℤ) (i : Fin 6) (s : ℝ), C i = Q * (b + 1) →
        meanStep (ν i) = s * b / τ → s ^ 2 = 1 → (y : ℝ) * s = -(X : ℝ) →
        (y = X ∨ y = -X) →
        heightAt 0 (full jumpOne (τ ^ 3) ω (ζ i)) y ≤ u + c →
        w = heightAt a (full jumpOne (τ ^ 3) ω η) y → w < u := by
      intro u w y i s Ci mi s2 ys yX le hw
      have yτ : |(y : ℝ)| / τ = |(X : ℝ)| / τ := by
        rcases yX with h | h
        · rw [h]
        · rw [h, nXτ]
      have low := (abs_le.1 (good_bounds (ν i) (good i) y).2).1
      have e1 : (1 - (s * b / τ) ^ 2) / 2 * τ ^ 3 = τ ^ 3 / 2 - b * b * τ / 2 := by
        rw [div_pow, mul_pow, s2]
        field_simp
      have e2 : (y : ℝ) * (s * b / τ) = -(b * ((X : ℝ) / τ)) := by
        have : (y : ℝ) * (s * b / τ) = (y * s) * (b / τ) := by ring
        rw [this, ys]
        ring
      have Xa : (X : ℝ) / τ = |(X : ℝ)| / τ := by rw [abs_of_nonneg X0]
      rw [mi, e1, e2, Xa, yτ, Ci] at low
      have up := (abs_le.1 (hT' y)).2
      rw [yτ] at up
      have le' : (heightAt 0 (full jumpOne (τ ^ 3) ω (ζ i)) y : ℝ) ≤ u + c := by exact_mod_cast le
      have main : (heightAt a (full jumpOne (τ ^ 3) ω η) y : ℝ) < u := by
        have m := mul_le_mul_of_nonneg_left Xτ (show 0 ≤ b + Mg + M1 by linarith)
        have big : (b + Mg + M1 + 1) * (1 / τ) + 1 < 10 * τ := by
          have : (b + Mg + M1 + 1) * (1 / τ) ≤ 1 := by
            rw [mul_one_div, div_le_one τ0]
            linarith
          linarith
        have Lv : L1 * τ = b * b * τ + 2 * (Q * (b + 1) * τ) + 2 * (Mg * τ) + A * τ + M1 * τ
            + (b + Mg + M1) * (L * τ) + 10 * τ := by
          rw [hL1]
          ring
        have sq : 0 ≤ b * b * τ := mul_nonneg (mul_self_nonneg b) τ0.le
        linarith
      rw [hw]
      exact_mod_cast main
    have hR0 : heightAt a (full jumpOne (τ ^ 3) ω η) X < rightHeight (τ ^ 3) ω a η Z X := by
      refine strict _ _ X 0 (-1) C0 (by rw [ms, v0]; ring) (by norm_num) (by ring) (Or.inl rfl)
        (mR' X) rfl
    have hL0 : heightAt a (full jumpOne (τ ^ 3) ω η) (-X) < leftHeight (τ ^ 3) ω a η Z' (-X) := by
      refine strict _ _ (-X) 1 1 C1 (by rw [ms, v1, one_mul]) (by norm_num)
        (by push_cast; ring) (Or.inr rfl) (mL' (-X)) rfl
    have e2 := el (good 2) (good 3)
    have e4 := er (good 4) (good 5)
    intro x y hx hy hxy
    have key : ∀ x y : ℤ, x ≤ y → |(x : ℝ)| ≤ L * τ ^ 2 → |(y : ℝ)| ≤ L * τ ^ 2 →
        |(x : ℝ) - y| ≤ δ * τ ^ 2 →
        |(heightAt a (full jumpOne (τ ^ 3) ω η) y : ℝ)
          - heightAt a (full jumpOne (τ ^ 3) ω η) x| ≤ e * τ := by
      intro x y s hx hy hxy
      have bx : -X ≤ x ∧ x ≤ X := by
        have h := abs_le.1 (hx.trans X1)
        exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
      have by' : -X ≤ y ∧ y ≤ X := by
        have h := abs_le.1 (hy.trans X1)
        exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
      have up := cr1 x y s ((x2 X y).2 e2 by'.2) ((xL (-X) x).1 hL0 bx.1)
      have dn := cr2 x y s ((xR X y).2 hR0 by'.2) ((x4 (-X) x).1 e4 bx.1)
      have d1 : |(x : ℝ) - y| ≤ δ1 * τ ^ 2 :=
        hxy.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg τ))
      have inc : ∀ i : Fin 6, |β i| = K →
          |(heightAt 0 (full jumpOne (τ ^ 3) ω (ζ i)) y : ℝ)
            - heightAt 0 (full jumpOne (τ ^ 3) ω (ζ i)) x| ≤ e * τ := by
        intro i βi
        have a1 := good_incr (ν i) (good i) hx hy d1
        have a2 : |((y : ℝ) - x) * meanStep (ν i)| ≤ e / 2 * τ := by
          rw [abs_mul, ms, abs_div, abs_of_pos τ0, βi, abs_sub_comm]
          have h1 := hxy.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg τ))
          refine (mul_le_mul_of_nonneg_right h1 (div_nonneg K0 τ0.le)).trans ?_
          have e1 : e / (2 * K + 1) * τ ^ 2 * (K / τ) = e * (K / (2 * K + 1)) * τ := by
            have : 2 * K + 1 ≠ 0 := by positivity
            field_simp
          have e2 : K / (2 * K + 1) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          rw [e1]
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 he.le) τ0.le
          linarith
        have t1 := abs_le.1 a1
        have t2 := abs_le.1 a2
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have i2 := (abs_le.1 (inc 2 (by rw [v2, abs_of_nonneg K0]))).2
      have i4 := (abs_le.1 (inc 4 (by rw [v4, abs_neg, abs_of_nonneg K0]))).1
      have up' : (heightAt a (full jumpOne (τ ^ 3) ω η) y : ℝ)
            - heightAt a (full jumpOne (τ ^ 3) ω η) x
          ≤ heightAt 0 (full jumpOne (τ ^ 3) ω (ζ 2)) y
            - heightAt 0 (full jumpOne (τ ^ 3) ω (ζ 2)) x := by exact_mod_cast up
      have dn' : (heightAt 0 (full jumpOne (τ ^ 3) ω (ζ 4)) y : ℝ)
            - heightAt 0 (full jumpOne (τ ^ 3) ω (ζ 4)) x
          ≤ heightAt a (full jumpOne (τ ^ 3) ω η) y
            - heightAt a (full jumpOne (τ ^ 3) ω η) x := by exact_mod_cast dn
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rcases le_total x y with s | s
    · exact key x y s hx hy hxy
    · rw [abs_sub_comm]
      exact key y x s hy hx (by rwa [abs_sub_comm])
  refine main.trans ?_
  refine (add_le_add (hlin η a ha data) (sum_le_sum fun i _ => bound i)).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [hε']
  push_cast
  ring

end FiniteRangeExclusion.Tasep
