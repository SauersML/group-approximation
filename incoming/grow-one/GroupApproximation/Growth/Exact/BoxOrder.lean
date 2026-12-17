import GroupApproximation.Growth.Exact.OneHeightStatement
import GroupApproximation.Growth.Exact.RingBox
import GroupApproximation.Growth.Frame.Statement

/-!
# Convex functions of one height difference have larger means for larger asymmetry

Let `ψ` be a `Bowl` and `d y = ψ y - ψ (y + 2)`, a falling function between `S` and `0`.  Then
`ψ y` is the sum of `d (y + 2 * v)` over all `v ≥ 0` (`hasSum_drop`).  Take the integral over all
starts, the height counted, of the indicator that the first height is at least `r`, times the mean
of `d` of the second height minus `r`.  Sorted by the height of the start, this is the mean of
`ψ (h_T(z) - h_0(x))` (`hasSum_start`).  Up to a constant that does not depend on the rule it is
`-S * J` for the two increasing functions `h_0(x) ≥ r` and `1 - d / S`, and `J` falls in the
asymmetry (`Falls`).
-/

set_option autoImplicit false

open Finset

namespace GroupApproximation.Growth.Exact

open Rings Variance

/-! ### Convex functions -/

section Bowl

variable {K : ℤ} {S : ℝ} {ψ : ℤ → ℝ}

theorem Bowl.antitone (h : Bowl K S ψ) : Antitone fun y ↦ ψ y - ψ (y + 2) :=
  antitone_int_of_succ_le fun y ↦ by
    have h1 := h.convex y
    change ψ (y + 1) - ψ (y + 1 + 2) ≤ ψ y - ψ (y + 2)
    rw [show y + 1 + 2 = y + 3 by ring]
    linarith

theorem Bowl.drop_right (h : Bowl K S ψ) {y : ℤ} (hy : K ≤ y) : ψ y - ψ (y + 2) = 0 := by
  rw [h.right y hy, h.right (y + 2) (by omega), sub_self]

theorem Bowl.drop_mem (h : Bowl K S ψ) (y : ℤ) : 0 ≤ ψ y - ψ (y + 2) ∧ ψ y - ψ (y + 2) ≤ S := by
  have h1 : ψ (max y K) - ψ (max y K + 2) ≤ ψ y - ψ (y + 2) := h.antitone (le_max_left y K)
  have h2 : ψ y - ψ (y + 2) ≤ ψ (min y (-K)) - ψ (min y (-K) + 2) := h.antitone (min_le_left y (-K))
  rw [h.drop_right (le_max_right y K)] at h1
  rw [h.left _ (min_le_right y (-K))] at h2
  exact ⟨h1, h2⟩

/-- A function that is zero far to the right is the sum of its differences. -/
theorem Bowl.hasSum_drop (h : Bowl K S ψ) (y : ℤ) :
    HasSum (fun v : ℤ ↦ if 0 ≤ v then ψ (y + 2 * v) - ψ (y + 2 * v + 2) else 0) (ψ y) := by
  have h1 : ∀ v ∉ Set.range ((↑) : ℕ → ℤ),
      (if 0 ≤ v then ψ (y + 2 * v) - ψ (y + 2 * v + 2) else 0) = 0 := fun v hv ↦
    if_neg fun h0 ↦ hv ⟨v.toNat, Int.toNat_of_nonneg h0⟩
  refine (Nat.cast_injective.hasSum_iff h1).1 ?_
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, ∀ n, f n = ψ (y + 2 * (n : ℤ)) := ⟨_, fun _ ↦ rfl⟩
  have e : ((fun v : ℤ ↦ if 0 ≤ v then ψ (y + 2 * v) - ψ (y + 2 * v + 2) else 0) ∘
      ((↑) : ℕ → ℤ)) = fun n ↦ f n - f (n + 1) := by
    funext n
    change (if 0 ≤ (n : ℤ) then ψ (y + 2 * (n : ℤ)) - ψ (y + 2 * (n : ℤ) + 2) else 0) = _
    rw [if_pos (Int.natCast_nonneg n), hf, hf]
    exact congrArg (fun u ↦ ψ (y + 2 * (n : ℤ)) - ψ u) (by push_cast; ring)
  rw [e]
  have h2 : ∀ n : ℕ, (K - y).toNat ≤ n → f n = 0 := fun n hn ↦ by
    rw [hf]
    exact h.right _ (by omega)
  have h3 : HasSum (fun n ↦ f n - f (n + 1)) (∑ n ∈ range (K - y).toNat, (f n - f (n + 1))) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      have h4 := not_lt.1 fun h5 ↦ hn (mem_range.2 h5)
      rw [h2 n h4, h2 (n + 1) (by omega), sub_self]
  rw [sum_range_sub', h2 _ le_rfl, sub_zero, hf, Nat.cast_zero, mul_zero, add_zero] at h3
  exact h3

end Bowl

/-! ### The sum over all starts -/

/-- The height at `x` is even or odd like `x`. -/
theorem front_parity (h : Front) (x : ℤ) : Even (h x + x) := by
  induction x using Int.induction_on with
  | zero =>
    rw [add_zero]
    exact h.2.1
  | succ i ih =>
    have h1 := h.step (i : ℤ)
    rw [Int.even_iff] at ih ⊢
    omega
  | pred i ih =>
    have h1 := h.step_left (-(i : ℤ))
    rw [Int.even_iff] at ih ⊢
    omega

section Start

variable {L m : ℕ} {c T : ℝ} {x z K : ℤ} {S : ℝ} {ψ : ℤ → ℝ}

/-- **The sum over all starts, sorted by the height of the start.** -/
theorem hasSum_start (hc : 0 ≤ c) (hT : 0 ≤ T) (hm : Mild ψ) (h : Bowl K S ψ) :
    HasSum (fun g : Front ↦ boxWeight (L + 1) 0 0 g * (if x % 2 ≤ g x then
      (boxRule (L + 1) m 0 0 (1 + c) c 0).semi T
        (fun y : Front ↦ ψ (y z - x % 2) - ψ (y z - x % 2 + 2)) g else 0))
      (gapMean (L + 1) m c T x z ψ) := by
  have hR : (boxRule (L + 1) m 0 0 (1 + c) c 0).Nonneg := boxRule_nonneg (by linarith) hc le_rfl
  refine hasSum_fronts (fun g ↦ ?_) (flat_hasSum fun g _ ↦ ?_)
  · split_ifs
    · exact (semi_mem hR hT (fun y : Front ↦ h.drop_mem (y z - x % 2)) g).1
    · exact le_rfl
  · -- the first height of the raised start that counts
    obtain ⟨u₀, hu₀⟩ : ∃ u₀ : ℤ, g x + 2 * u₀ = x % 2 := by
      have h1 := Int.even_iff.1 (front_parity g x)
      exact ⟨(x % 2 - g x) / 2, by omega⟩
    obtain ⟨f, hf⟩ : ∃ f : ℤ → Front → ℝ, ∀ u y, f u y = if x % 2 ≤ g x + 2 * u then
        ψ (y z + 2 * u - x % 2) - ψ (y z + 2 * u - x % 2 + 2) else 0 := ⟨_, fun _ _ ↦ rfl⟩
    have f0 : ∀ u y, 0 ≤ f u y ∧ f u y ≤ S := fun u y ↦ by
      rw [hf]
      split_ifs
      · exact h.drop_mem _
      · exact ⟨le_rfl, (h.drop_mem 0).1.trans (h.drop_mem 0).2⟩
    have k1 : ∀ y : Front, HasSum (fun u ↦ f u y) (ψ (y z - g x)) := fun y ↦ by
      refine (Equiv.addRight u₀).hasSum_iff.1 ?_
      have e : (fun u ↦ f u y) ∘ Equiv.addRight u₀ = fun v : ℤ ↦
          if 0 ≤ v then ψ (y z - g x + 2 * v) - ψ (y z - g x + 2 * v + 2) else 0 := by
        funext v
        change f (v + u₀) y =
          if 0 ≤ v then ψ (y z - g x + 2 * v) - ψ (y z - g x + 2 * v + 2) else 0
        have e1 : y z + 2 * (v + u₀) - x % 2 = y z - g x + 2 * v := by omega
        rw [hf, e1]
        exact if_congr (by constructor <;> intro i <;> omega) rfl rfl
      rw [e]
      exact h.hasSum_drop _
    have k2 := hasSum_semi_index hR hT (f := f) (g := fun y : Front ↦ ψ (y z - g x))
      (fun u y ↦ (f0 u y).1) k1 (fun u ↦ tame_of_bounded (M := S) fun y ↦ by
        rw [abs_of_nonneg (f0 u y).1]
        exact (f0 u y).2) (tame_front_gap hm g) g
    refine k2.congr_fun fun u ↦ ?_
    have e0 : (g.shift u) x = g x + 2 * u := Front.shift_apply u g x
    by_cases hu : x % 2 ≤ g x + 2 * u
    · have e1 : f u = fun y : Front ↦
          ψ ((y.shift u) z - x % 2) - ψ ((y.shift u) z - x % 2 + 2) := by
        funext y
        rw [hf, if_pos hu, Front.shift_apply]
      rw [e0, if_pos hu, semi_boxRule_shift, e1]
    · have e1 : f u = fun _ ↦ 0 := funext fun y ↦ by rw [hf, if_neg hu]
      rw [e0, if_neg hu, e1, semi_const]

end Start

/-! ### The two test functions -/

theorem isTest_first (x : ℤ) :
    IsTest {x} (x % 2 : ℤ) 1 fun g : Front ↦ if x % 2 ≤ g x then 1 else 0 where
  mono g g' hg := by
    have h0 : ∀ y, g y ≤ g' y := hg
    change (if x % 2 ≤ g x then (1 : ℝ) else 0) ≤ if x % 2 ≤ g' x then 1 else 0
    by_cases h1 : x % 2 ≤ g x
    · rw [if_pos h1, if_pos (h1.trans (h0 x))]
    · rw [if_neg h1]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
  nonneg g := by
    change 0 ≤ if x % 2 ≤ g x then (1 : ℝ) else 0
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  le_one g := by
    change (if x % 2 ≤ g x then (1 : ℝ) else 0) ≤ 1
    split_ifs
    · exact le_rfl
    · exact zero_le_one
  sites g g' hg := by
    change (if x % 2 ≤ g x then (1 : ℝ) else 0) = if x % 2 ≤ g' x then 1 else 0
    rw [hg x (mem_singleton_self x)]
  one g hg := by
    have h1 := hg x (mem_singleton_self x)
    have h2 : ((x % 2 : ℤ) : ℝ) ≤ (g x : ℝ) := by linarith
    exact if_pos (by exact_mod_cast h2)
  zero g hg := by
    have h1 := hg x (mem_singleton_self x)
    have h2 : (g x : ℝ) < ((x % 2 : ℤ) : ℝ) := by linarith
    exact if_neg (not_le.2 (by exact_mod_cast h2))

theorem isTest_second {K : ℤ} {S : ℝ} {ψ : ℤ → ℝ} (hS : 0 < S) (h : Bowl K S ψ) (x z : ℤ) :
    IsTest {z} 0 ((|K| + 2 : ℤ) : ℝ)
      fun g : Front ↦ 1 + -(1 / S) * (ψ (g z - x % 2) - ψ (g z - x % 2 + 2)) where
  mono g g' hg := by
    have h0 : ∀ y, g y ≤ g' y := hg
    have h1 : ψ (g' z - x % 2) - ψ (g' z - x % 2 + 2) ≤ ψ (g z - x % 2) - ψ (g z - x % 2 + 2) :=
      h.antitone (sub_le_sub_right (h0 z) (x % 2))
    have h2 : 0 ≤ 1 / S := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    change 1 + -(1 / S) * (ψ (g z - x % 2) - ψ (g z - x % 2 + 2)) ≤
      1 + -(1 / S) * (ψ (g' z - x % 2) - ψ (g' z - x % 2 + 2))
    linarith
  nonneg g := by
    have h2 : 0 ≤ 1 / S := by positivity
    have h3 := mul_le_mul_of_nonneg_left (h.drop_mem (g z - x % 2)).2 h2
    rw [one_div_mul_cancel hS.ne'] at h3
    change 0 ≤ 1 + -(1 / S) * (ψ (g z - x % 2) - ψ (g z - x % 2 + 2))
    linarith
  le_one g := by
    have h2 : 0 ≤ 1 / S := by positivity
    have h3 := mul_nonneg h2 (h.drop_mem (g z - x % 2)).1
    change 1 + -(1 / S) * (ψ (g z - x % 2) - ψ (g z - x % 2 + 2)) ≤ 1
    linarith
  sites g g' hg := by
    change 1 + -(1 / S) * (ψ (g z - x % 2) - ψ (g z - x % 2 + 2)) =
      1 + -(1 / S) * (ψ (g' z - x % 2) - ψ (g' z - x % 2 + 2))
    rw [hg z (mem_singleton_self z)]
  one g hg := by
    have h1 := hg z (mem_singleton_self z)
    rw [zero_add] at h1
    have h2 : |K| + 2 ≤ g z := by exact_mod_cast h1
    have h3 := le_abs_self K
    change 1 + -(1 / S) * (ψ (g z - x % 2) - ψ (g z - x % 2 + 2)) = 1
    rw [h.drop_right (by omega : K ≤ g z - x % 2), mul_zero, add_zero]
  zero g hg := by
    have h1 := hg z (mem_singleton_self z)
    rw [zero_sub] at h1
    have h2 : g z ≤ -(|K| + 2) := by exact_mod_cast h1
    have h3 := le_abs_self K
    change 1 + -(1 / S) * (ψ (g z - x % 2) - ψ (g z - x % 2 + 2)) = 0
    rw [h.left _ (by omega : g z - x % 2 ≤ -K), neg_mul, one_div_mul_cancel hS.ne']
    exact add_neg_cancel 1

/-! ### The order -/

/-- See `BoxOrder`. -/
theorem boxOrder_of (hF : Falls) (hT : TestRises) (hC : Converges) : BoxOrder := by
  intro N m c T hN hc hT0 x z K S ψ hS hm h
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  obtain ⟨F, eF⟩ : ∃ F : Front → ℝ, F = fun g ↦ if x % 2 ≤ g x then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨d, ed⟩ : ∃ d : Front → ℝ,
      d = fun g ↦ ψ (g z - x % 2) - ψ (g z - x % 2 + 2) := ⟨_, rfl⟩
  obtain ⟨D₁, hD₁⟩ := hT {x} (x % 2 : ℤ) 1 (singleton_nonempty x)
  obtain ⟨D₂, hD₂⟩ := hT {z} 0 ((|K| + 2 : ℤ) : ℝ) (singleton_nonempty z)
  have hmax : ∀ {E : ℝ} {H : Front → ℝ}, Rising E H → E ≤ max D₁ D₂ → Rising (max D₁ D₂) H :=
    fun hH hE ↦ ⟨hH.mono, hH.nonneg, hH.le_one,
      fun g ↦ (hH.low g).trans (mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le),
      fun g ↦ (hH.high g).trans (mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le)⟩
  have r1 : Rising (max D₁ D₂) F := by
    rw [eF]
    exact hmax (hD₁ _ (isTest_first x)) (le_max_left _ _)
  have r2 : Rising (max D₁ D₂) fun g ↦ 1 + -(1 / S) * d g := by
    rw [ed]
    exact hmax (hD₂ _ (isTest_second hS h x z)) (le_max_right _ _)
  have hw : ∀ g, 0 ≤ boxWeight (L + 1) 0 0 g := fun g ↦ Corner.boxWeight_nonneg _ _ _ g
  have hs : Summable fun g ↦ boxWeight (L + 1) 0 0 g * (F g - isUp g) := by
    refine Summable.of_norm ((hC (L + 1) 0 0 _ F (by norm_num) r1).congr fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw g)]
  have key : ∀ c, 0 ≤ c → boxJ (L + 1) 0 0 (grow (L + 1) m 0 0 c 0) [(F, T)]
      (fun g ↦ 1 + -(1 / S) * d g) = ∑' g, boxWeight (L + 1) 0 0 g * (F g - isUp g) -
        1 / S * gapMean (L + 1) m c T x z ψ := by
    intro c hc
    have h1 := (hasSum_start (L := L) (m := m) (x := x) (z := z) hc hT0 hm h).mul_left (1 / S)
    refine (tsum_congr fun g ↦ ?_).trans (hs.hasSum.sub h1).tsum_eq
    have td : (boxRule (L + 1) m 0 0 (1 + c) c 0).Tame d := tame_of_bounded (M := S) fun y ↦ by
      have h2 := h.drop_mem (y z - x % 2)
      rw [ed, abs_of_nonneg h2.1]
      exact h2.2
    change boxWeight (L + 1) 0 0 g * (F g * (boxRule (L + 1) m 0 0 (1 + c) c 0).semi T
      (fun g ↦ 1 + -(1 / S) * d g) g - isUp g) = _
    rw [semi_affine td 1 (-(1 / S)) T g, ← ed, eF]
    change boxWeight (L + 1) 0 0 g * ((if x % 2 ≤ g x then (1 : ℝ) else 0) *
      (1 + -(1 / S) * (boxRule (L + 1) m 0 0 (1 + c) c 0).semi T d g) - isUp g) =
      boxWeight (L + 1) 0 0 g * ((if x % 2 ≤ g x then (1 : ℝ) else 0) - isUp g) -
        1 / S * (boxWeight (L + 1) 0 0 g *
          (if x % 2 ≤ g x then (boxRule (L + 1) m 0 0 (1 + c) c 0).semi T d g else 0))
    by_cases h3 : x % 2 ≤ g x
    · rw [if_pos h3, if_pos h3]
      ring
    · rw [if_neg h3, if_neg h3]
      ring
  have h1 := hF (L + 1) m 0 0 0 0 c 0 T (max D₁ D₂) F (fun g ↦ 1 + -(1 / S) * d g) hN
    (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl hc le_rfl hT0 r1 r2
  rw [key c hc, key 0 le_rfl] at h1
  exact le_of_mul_le_mul_left (by linarith) (one_div_pos.2 hS)

end GroupApproximation.Growth.Exact
