/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Window.BowlMean
public import FiniteRangeExclusion.Growth.Window.LateMoments
public import FiniteRangeExclusion.Growth.Window.PairNear

/-!
# Window moves do not matter at late times, for two heights in equilibrium

`Slope a K β g`: the function `g` of the integers increases from `0` to `1` within the distance `K` of `a`,
in steps of at most `β`.

`exists_late_loss`: read one such function of the height at `x` at time `0` and another of the height at `z`
at time `T = ρ ^ 3`, both of width `A * ρ` and with steps of at most `A / ρ`, with `x` and `z` within
`A * ρ ^ 2`.  Then what window moves at a fixed rate change is at most `η * ρ`, for every `η > 0`, all late
times and all large boxes.  The sum runs over all heights of the start; there are about `ρ` of them that
count, so each of them changes by a small amount in the mean.

The squeeze (`equilibrium_squeeze`) bounds the change by what a symmetric exclusion at a large but
fixed rate `c'` changes, up to a small part of `ρ`.  For the exclusion process the change is at most a
quarter of the largest step of the second function times the growth of a second moment
(`exists_ramp_loss`), and at late times this second moment hardly depends on `c'`
(`exists_late_moments`).

`exists_ring_loss` is the same on large rings.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix

namespace FiniteRangeExclusion.Growth.Window

variable {a K β : ℝ} {f g : ℤ → ℝ}

/-- An increasing function of the integers that is `0` below `a - K` and `1` above `a + K`, with steps of at
most `β`. -/
structure Slope (a K β : ℝ) (g : ℤ → ℝ) : Prop where
  mono : Monotone g
  low : ∀ y : ℤ, (y : ℝ) ≤ a - K → g y = 0
  high : ∀ y : ℤ, a + K ≤ y → g y = 1
  step : ∀ y, g (y + 1) - g y ≤ β

namespace Slope

theorem ramp (h : Slope a K β g) : Ramp ⌈|a| + K⌉ β g where
  mono := h.mono
  low y hy := by
    have h1 : (y : ℝ) ≤ -(⌈|a| + K⌉ : ℤ) := by exact_mod_cast hy
    have h2 := Int.le_ceil (|a| + K)
    exact h.low y (by linarith [neg_abs_le a])
  high y hy := by
    have h1 : ((⌈|a| + K⌉ : ℤ) : ℝ) ≤ y := by exact_mod_cast hy
    have h2 := Int.le_ceil (|a| + K)
    exact h.high y (by linarith [le_abs_self a])
  step := h.step

theorem widen (h : Slope a K β g) {a' K' β' : ℝ} (h1 : |a - a'| + K ≤ K') (h2 : β ≤ β') :
    Slope a' K' β' g where
  mono := h.mono
  low y hy := h.low y (by linarith [neg_abs_le (a - a')])
  high y hy := h.high y (by linarith [le_abs_self (a - a')])
  step y := (h.step y).trans h2

theorem shift (h : Slope a K β g) (r : ℤ) : Slope (a - r) K β fun y ↦ g (y + r) where
  mono y y' e := h.mono (by linarith)
  low y hy := h.low _ (by
    push_cast
    linarith)
  high y hy := h.high _ (by
    push_cast
    linarith)
  step y := by
    have e : y + 1 + r = y + r + 1 := by ring
    rw [e]
    exact h.step (y + r)

/-- As a test function of theorem A. -/
theorem isTest (h : Slope a K β g) {A : Finset ℤ} {x : ℤ} (hx : x ∈ A) :
    IsTest A a K fun f : Front ↦ g (f x) where
  mono _ _ e := h.mono (e x)
  nonneg f := h.ramp.nonneg (f x)
  le_one f := h.ramp.le_one (f x)
  sites f f' e := by rw [e x hx]
  one f e := h.high _ (e x hx)
  zero f e := h.low _ (e x hx)

/-- As a function of finitely many heights that can be read on every ring. -/
theorem climb (h : Slope a K β g) {S : Finset ℤ} {x : ℤ} (hx : x ∈ S) {D : ℕ}
    (hD : |a| + K + |(x : ℝ)| ≤ D) : LocalClimb S D fun f : Front ↦ g (f x) where
  sees f f' e := by
    change g (f x) = g (f' x)
    rw [e x hx]
  mono _ _ e := h.mono (e x)
  nonneg f := h.ramp.nonneg (f x)
  le_one f := h.ramp.le_one (f x)
  low f hf := by
    have h1 : (f x : ℝ) - f 0 ≤ |(x : ℝ)| := by exact_mod_cast (Front.height_bound f x).1
    have h2 : (f 0 : ℝ) < -(D : ℝ) := by exact_mod_cast hf
    exact h.low _ (by linarith [neg_abs_le a])
  high f hf := by
    have h1 : (f 0 : ℝ) - f x ≤ |(x : ℝ)| := by exact_mod_cast (Front.height_bound f x).2
    have h2 : (D : ℝ) < f 0 := by exact_mod_cast hf
    exact h.high _ (by linarith [le_abs_self a])

end Slope

/-! ### The loss in a box -/

section Box

variable {N m : ℕ} {k t : ℝ} {F G : Front → ℝ}

theorem goes_grow (hk : 0 ≤ k) (ht : 0 ≤ t) (hG : Exact.Goes G) :
    Exact.Goes ((Growth.grow N m 0 0 0 k).semi t G) := by
  obtain ⟨D, hD⟩ := hG
  obtain ⟨D', h⟩ := keeps_rising m (1 + k) D t
  have h0 : |(0 : ℝ)| ≤ 1 := by
    rw [abs_zero]
    exact zero_le_one
  exact ⟨D', (h N 0 0 (1 + 0) 0 k t G G h0 h0 (by linarith) (by linarith) le_rfl (by linarith) hk
    (by linarith) ht le_rfl hD hD).1⟩

/-- The loss is a difference of two values of `J`. -/
theorem boxLoss_eq (hk : 0 ≤ k) (ht : 0 ≤ t) (hF : Exact.Goes F) (hG : Exact.Goes G) :
    boxLoss N m k t F G = boxJ N 0 0 (Growth.grow N m 0 0 0 0) [(F, t)] G -
      boxJ N 0 0 (Growth.grow N m 0 0 0 k) [(F, t)] G := by
  have hab : |(0 : ℝ) - 0| ≤ 1 / 2 := by norm_num
  have h1 := (hF.mul (goes_grow (N := N) (m := m) le_rfl ht hG)).near' (N := N) Corner.converges hab
  have h2 := (hF.mul (goes_grow (N := N) (m := m) hk ht hG)).near' (N := N) Corner.converges hab
  have e : ∀ k : ℝ, boxRule N m 0 0 1 0 k = Growth.grow N m 0 0 0 k := fun k ↦ by
    change _ = boxRule N m 0 0 (1 + 0) 0 k
    rw [add_zero]
  unfold boxLoss
  rw [e 0, e k]
  refine (tsum_congr fun h ↦ ?_).trans (h1.hasSum.sub h2.hasSum).tsum_eq
  change boxWeight N 0 0 h * (F h * ((Growth.grow N m 0 0 0 0).semi t G h -
    (Growth.grow N m 0 0 0 k).semi t G h)) =
      boxWeight N 0 0 h * (F h * (Growth.grow N m 0 0 0 0).semi t G h - isUp h) -
        boxWeight N 0 0 h * (F h * (Growth.grow N m 0 0 0 k).semi t G h - isUp h)
  ring

/-- Raising all heights by an even number changes nothing. -/
theorem boxLoss_shift (u : ℤ) :
    boxLoss N m k t (fun h ↦ F (h.shift u)) (fun h ↦ G (h.shift u)) = boxLoss N m k t F G := by
  refine Eq.trans (tsum_congr fun h ↦ ?_) ((Front.shiftEquiv u).tsum_eq fun f : Front ↦
    boxWeight N 0 0 f *
      (F f * ((boxRule N m 0 0 1 0 0).semi t G f - (boxRule N m 0 0 1 0 k).semi t G f)))
  change boxWeight N 0 0 h * (F (h.shift u) *
    ((boxRule N m 0 0 1 0 0).semi t (fun g ↦ G (g.shift u)) h -
      (boxRule N m 0 0 1 0 k).semi t (fun g ↦ G (g.shift u)) h)) =
    boxWeight N 0 0 (h.shift u) * (F (h.shift u) *
      ((boxRule N m 0 0 1 0 0).semi t G (h.shift u) - (boxRule N m 0 0 1 0 k).semi t G (h.shift u)))
  rw [boxWeight_shift, semi_boxRule_shift, semi_boxRule_shift]

end Box

theorem sum_sqrt_le {A ρ : ℝ} (hA : 0 ≤ A) (hρ : 0 ≤ ρ) {x z : ℤ} (hx : |(x : ℝ)| ≤ A * ρ ^ 2)
    (hz : |(z : ℝ)| ≤ A * ρ ^ 2) : ∑ y ∈ ({x, z} : Finset ℤ), √|(y : ℝ)| ≤ 2 * √A * ρ := by
  have e : √(A * ρ ^ 2) = √A * ρ := by rw [Real.sqrt_mul hA, Real.sqrt_sq hρ]
  have h1 : ∀ y ∈ ({x, z} : Finset ℤ), √|(y : ℝ)| ≤ √A * ρ := by
    intro y hy
    rw [← e]
    rcases mem_insert.1 hy with h | h
    · rw [h]
      exact Real.sqrt_le_sqrt hx
    · rw [mem_singleton.1 h]
      exact Real.sqrt_le_sqrt hz
  refine (sum_le_card_nsmul _ _ _ h1).trans ?_
  have h2 : ((#({x, z} : Finset ℤ) : ℕ) : ℝ) ≤ 2 := by exact_mod_cast card_le_two
  have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (Real.sqrt_nonneg A) hρ)
  rw [nsmul_eq_mul]
  linarith

/-- **Two heights at late times**: window moves at a fixed rate change little, in large boxes. -/
theorem exists_late_loss (m : ℕ) {k : ℝ} (hk : 0 ≤ k) {A : ℝ} (hA : 0 < A) {η : ℝ} (hη : 0 < η) :
    ∃ ρ₀ : ℝ, 1 ≤ ρ₀ ∧ ∀ ρ ≥ ρ₀, ∀ x z : ℤ, |(x : ℝ)| ≤ A * ρ ^ 2 → |(z : ℝ)| ≤ A * ρ ^ 2 →
      ∀ f g : ℤ → ℝ, Slope 0 (A * ρ) (A / ρ) f → Slope (ρ ^ 3 / 2) (A * ρ) (A / ρ) g →
        ∃ N₀ : ℕ, ∀ N ≥ N₀,
          boxLoss N m k (ρ ^ 3) (fun h ↦ f (h x)) (fun h ↦ g (h z)) ≤ η * ρ := by
  obtain ⟨W, hW, size⟩ := exists_late_size
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 + A + 2 * √A + W := ⟨_, rfl⟩
  have Z0 : 0 < Z := by
    rw [hZ]
    have h1 := Real.sqrt_nonneg A
    linarith
  obtain ⟨ε, hε⟩ : ∃ ε, ε = η / 2 / Z := ⟨_, rfl⟩
  have ε0 : 0 < ε := by
    rw [hε]
    exact div_pos (half_pos hη) Z0
  have ε1 : ε * Z = η / 2 := by
    rw [hε]
    exact div_mul_cancel₀ _ Z0.ne'
  obtain ⟨c, hc, squeeze⟩ := equilibrium_squeeze m 0 k ε le_rfl hk ε0
  obtain ⟨ρ₁, h1, moments⟩ := exists_late_moments hc A (div_pos hη hA)
  obtain ⟨ρ₂, -, size'⟩ := size c hc
  refine ⟨max ρ₁ ρ₂, h1.trans (le_max_left _ _), fun ρ hρ x z hx hz f g hf hg ↦ ?_⟩
  have r1 : 1 ≤ ρ := h1.trans ((le_max_left _ _).trans hρ)
  have r0 : 0 < ρ := one_pos.trans_le r1
  have hT1 : 1 ≤ ρ ^ 3 := one_le_pow₀ r1
  have hT0 : 0 ≤ ρ ^ 3 := zero_le_one.trans hT1
  have ne : ({x, z} : Finset ℤ).Nonempty := ⟨x, mem_insert_self x {z}⟩
  obtain ⟨L₀, a4⟩ := exists_ramp_loss hc hT0 m x z hf.ramp hg.ramp (div_pos hA r0) (ρ ^ 3 / 2)
    (by positivity : 0 < η / 4 * ρ)
  obtain ⟨N₁, a1⟩ := squeeze (ρ ^ 3) hT1 {x, z} (A * ρ) (mul_nonneg hA.le r0.le) ne
  obtain ⟨N₂, a5⟩ := size' ρ ((le_max_right _ _).trans hρ) m
  refine ⟨max (L₀ + 1) (max N₁ N₂), fun N hN ↦ ?_⟩
  have n1 := (le_max_left (L₀ + 1) (max N₁ N₂)).trans hN
  have n2 := ((le_max_left N₁ N₂).trans (le_max_right (L₀ + 1) _)).trans hN
  have n3 := ((le_max_right N₁ N₂).trans (le_max_right (L₀ + 1) _)).trans hN
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  have tF := hf.isTest (mem_insert_self x {z})
  have tG := hg.isTest (mem_insert_of_mem (mem_singleton_self z) : z ∈ ({x, z} : Finset ℤ))
  have gF : Exact.Goes fun h : Front ↦ f (h x) := by
    obtain ⟨D, hD⟩ := test_rises {x, z} 0 (A * ρ) ne
    exact ⟨D, hD _ tF⟩
  have gG : Exact.Goes fun h : Front ↦ g (h z) := by
    obtain ⟨D, hD⟩ := test_rises {x, z} (ρ ^ 3 / 2) (A * ρ) ne
    exact ⟨D, hD _ tG⟩
  have b0 : |(0 : ℝ)| ≤ 1 := by
    rw [abs_zero]
    exact zero_le_one
  have b1 := (a1 (L + 1) n2 _ _ tF tG).2
  have b2 := boxLoss_eq (N := L + 1) (m := m) hk hT0 gF gG
  have b3 := Exact.loss_eq (m := m) Corner.converges
    (⟨Nat.succ_pos L, b0, b0, by norm_num, hc⟩ : Exact.InRange (L + 1) 0 0 c) hT0 gF gG
  have b4 := a4 L (by omega)
  have b5 := a5 (L + 1) n3
  have b6 := mul_le_mul_of_nonneg_left (moments ρ ((le_max_left _ _).trans hρ) x z hx hz)
    (by positivity : 0 ≤ A / ρ / 4)
  have b7 := sum_sqrt_le hA.le r0.le hx hz
  have hA1 : A * A⁻¹ = 1 := mul_inv_cancel₀ hA.ne'
  have hr1 : ρ⁻¹ * ρ = 1 := inv_mul_cancel₀ r0.ne'
  have b8 : A / ρ / 4 * (η / A * ρ ^ 2) = η / 4 * ρ := by
    linear_combination η / 4 * ρ * (ρ⁻¹ * ρ) * hA1 + η / 4 * ρ * hr1
  have b9 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add r1 (le_refl (A * ρ))) b7) b5)
    ε0.le
  have b10 : ε * (ρ + A * ρ + 2 * √A * ρ + W * ρ) = η / 2 * ρ := by
    rw [← ε1, hZ]
    ring
  rw [b8] at b6
  rw [b10] at b9
  rw [b3] at b4
  rw [b2]
  linarith

/-! ### The loss on a ring -/

/-- **Two heights at late times, on large rings.**  The first function is read around the height `a`, the
second one around `a + T / 2`. -/
theorem exists_ring_loss (m : ℕ) {k : ℝ} (hk : 0 ≤ k) {A : ℝ} (hA : 0 < A) {η : ℝ} (hη : 0 < η) :
    ∃ ρ₀ : ℝ, 1 ≤ ρ₀ ∧ ∀ ρ ≥ ρ₀, ∀ x z : ℤ, |(x : ℝ)| ≤ A * ρ ^ 2 → |(z : ℝ)| ≤ A * ρ ^ 2 →
      ∀ (a : ℝ) (f g : ℤ → ℝ), Slope a (A * ρ) (A / ρ) f →
        Slope (a + ρ ^ 3 / 2) (A * ρ) (A / ρ) g →
          ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N →
            (shapes N)⁻¹ * lossAt (fun _ : RingHeight N ↦ 1) (grow N)
              (grow N + k • total N (meanMat m - 1)) (ρ ^ 3) (fun h ↦ f (unroll h x))
                (fun h ↦ g (unroll h z)) ≤ η * ρ := by
  obtain ⟨ρ₀, h1, h2⟩ := exists_late_loss m hk (by linarith : 0 < A + 2) (half_pos hη)
  refine ⟨ρ₀, h1, fun ρ hρ x z hx hz a f g hf hg ↦ ?_⟩
  have r1 : 1 ≤ ρ := h1.trans hρ
  have r0 : 0 < ρ := one_pos.trans_le r1
  have hT0 : 0 ≤ ρ ^ 3 := (pow_pos r0 3).le
  -- all heights are raised so that the first function is read near `0`
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = ⌊a / 2⌋ := ⟨_, rfl⟩
  have u1 : (u : ℝ) ≤ a / 2 := by
    rw [hu]
    exact Int.floor_le _
  have u2 : a / 2 < u + 1 := by
    rw [hu]
    exact Int.lt_floor_add_one _
  have near : |a - ((2 * u : ℤ) : ℝ)| ≤ 2 := by
    push_cast
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have wide : 2 + A * ρ ≤ (A + 2) * ρ := by linarith
  have steep : A / ρ ≤ (A + 2) / ρ := div_le_div_of_nonneg_right (by linarith) r0.le
  have hf' : Slope 0 ((A + 2) * ρ) ((A + 2) / ρ) fun y ↦ f (y + 2 * u) :=
    (hf.shift (2 * u)).widen (by
      rw [sub_zero]
      linarith) steep
  have hg' : Slope (ρ ^ 3 / 2) ((A + 2) * ρ) ((A + 2) / ρ) fun y ↦ g (y + 2 * u) :=
    (hg.shift (2 * u)).widen (by
      have e : a + ρ ^ 3 / 2 - ((2 * u : ℤ) : ℝ) - ρ ^ 3 / 2 = a - ((2 * u : ℤ) : ℝ) := by ring
      rw [e]
      linarith) steep
  have far : ∀ y : ℤ, |(y : ℝ)| ≤ A * ρ ^ 2 → |(y : ℝ)| ≤ (A + 2) * ρ ^ 2 := fun y hy ↦ by
    have h3 := sq_nonneg ρ
    linarith
  obtain ⟨N₁, h3⟩ := h2 ρ hρ x z (far x hx) (far z hz) _ _ hf' hg'
  -- the two functions as functions of fronts
  obtain ⟨D, hD⟩ := exists_nat_ge (|a| + ρ ^ 3 / 2 + A * ρ + (|(x : ℝ)| + |(z : ℝ)|))
  have cF : LocalClimb {x, z} D fun h : Front ↦ f (h x) := hf.climb (mem_insert_self x {z}) (by
    linarith [abs_nonneg (z : ℝ)])
  have cG : LocalClimb {x, z} D fun h : Front ↦ g (h z) :=
    hg.climb (mem_insert_of_mem (mem_singleton_self z)) (by
      have h4 := abs_add_le a (ρ ^ 3 / 2)
      rw [abs_of_nonneg (by linarith : 0 ≤ ρ ^ 3 / 2)] at h4
      linarith [abs_nonneg (x : ℝ)])
  obtain ⟨N₀, h4⟩ := exists_pair_near m hk {x, z} D (ρ ^ 3) (by positivity : 0 < η / 2 * ρ)
  refine ⟨N₀, fun N _ hN he ↦ ?_⟩
  have h5 := (abs_le.1 (h4 N hN he (max N₀ N₁) (le_max_left _ _) _ _ cF cG (ρ ^ 3) hT0 le_rfl)).2
  have h6 : boxLoss (max N₀ N₁) m k (ρ ^ 3) (fun h ↦ f (h x + 2 * u)) (fun h ↦ g (h z + 2 * u)) ≤
      η / 2 * ρ := h3 (max N₀ N₁) (le_max_right _ _)
  have h7 : boxLoss (max N₀ N₁) m k (ρ ^ 3) (fun h ↦ f (h x + 2 * u)) (fun h ↦ g (h z + 2 * u)) =
      boxLoss (max N₀ N₁) m k (ρ ^ 3) (fun h ↦ f (h x)) (fun h ↦ g (h z)) :=
    boxLoss_shift (F := fun h : Front ↦ f (h x)) (G := fun h : Front ↦ g (h z)) u
  linarith

end FiniteRangeExclusion.Growth.Window
