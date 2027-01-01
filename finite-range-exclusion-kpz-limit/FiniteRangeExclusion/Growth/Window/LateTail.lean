/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Window.BoxStart
public import FiniteRangeExclusion.Growth.Window.FlowNear
public import FiniteRangeExclusion.Growth.Window.LateMoments
public import FiniteRangeExclusion.Growth.Window.Looks

/-!
# Large heights are rare at late times, on rings

For the totally asymmetric process on a large ring the height at the time `s * R ^ 3`, at a site at a
distance of at most `A * R ^ 2`, minus its mean and divided by `R`, is seldom larger than `W`: a function `κ`
with `1 - κ u ≤ (u / W) ^ 2` has a mean of at least `1 - V / W ^ 2 - ε`, where `V` does not depend on `W`,
`κ`, `ε` or `R` (`exists_growth_tail`).

One look at a large ring and one look at a large box have nearly the same mean (`exists_single_near`), and the
means in large boxes have the limit `Exact.lineMean`.  Its second moment is bounded by `Variance.growthBound`.
-/

@[expose] public section

set_option autoImplicit false

open Finset Filter Topology

namespace FiniteRangeExclusion.Growth.Window

open Exact (gapMean lineMean)
open Line (Sees)
open Variance (Mild mild_sq)

/-! ### One look on a ring and in a box -/

/-- **One look on a large ring and in a large box**, from starts with the height `0` at the site `0`. -/
theorem exists_single_near (S : Finset ℤ) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N → ∀ L' ≥ N₀, ∀ G : Front → ℝ, Sees S G →
      (∀ f, 0 ≤ G f ∧ G f ≤ 1) → ∀ t, 0 ≤ t → t ≤ T →
        |(shapes N)⁻¹ * ∑' h : RingHeight N, (if h.1 0 = 0 then
            (exclusionRings N (Finsupp.single 1 1)).semi t (fun h ↦ G (unroll h)) h else 0) -
          cornerMean (L' + 1) 0 0 ((boxRule (L' + 1) 0 0 0 1 0 0).semi t G)| ≤ ε := by
  have k0 : (0 : ℝ) ≤ 0 := le_rfl
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨N₁, ring₀⟩ := exists_ring_box_close 0 k0 S T hδ
  obtain ⟨N₂, box₀⟩ := exists_box_box_close 0 k0 S T hδ
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, N₁ ≤ Q ∧ N₂ ≤ Q := ⟨N₁ + N₂, by omega, by omega⟩
  obtain ⟨S₀, sees₀⟩ := exists_sees_semi (Line.boxRule_short Q 0 0 0 zero_le_one le_rfl k0) S
  obtain ⟨L, hL⟩ := Line.exists_bound S₀
  obtain ⟨N₃, start⟩ := near_mean L 0 zero_le_one hδ
  refine ⟨Q + N₃ + L + 3, fun N _ hN he L' hL' G hG hG1 t ht htT ↦ ?_⟩
  have G1 : ∀ f, |G f| ≤ 1 := fun f ↦ abs_le.2 ⟨by linarith [(hG1 f).1], (hG1 f).2⟩
  have hsh := shapes_pos he
  -- one function of finitely many heights
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Front → ℝ, Φ = (boxRule Q 0 0 0 1 0 0).semi t G := ⟨_, rfl⟩
  have memΦ : ∀ f, 0 ≤ Φ f ∧ Φ f ≤ 1 := by
    rw [hΦ]
    exact Rings.semi_mem (boxRule_nonneg zero_le_one le_rfl k0) ht hG1
  have seeΦ : Sees S₀ Φ := by
    rw [hΦ]
    exact sees₀ G hG t
  obtain ⟨E, hE⟩ : ∃ E : Front → ℝ, ∀ f, E f = if f 0 = 0 then Φ f else 0 := ⟨_, fun _ ↦ rfl⟩
  have memE : ∀ f, 0 ≤ E f ∧ E f ≤ 1 := by
    intro f
    rw [hE]
    split_ifs
    · exact memΦ f
    · exact ⟨le_rfl, zero_le_one⟩
  have highE : ∀ f : Front, ((0 : ℕ) : ℤ) < |f 0| → E f = 0 := by
    intro f hf
    have h0 : f 0 ≠ 0 := fun a ↦ by
      rw [a, abs_zero] at hf
      exact absurd hf (lt_irrefl _)
    rw [hE, if_neg h0]
  have seesE : Sees (Icc (-(L : ℤ)) L) E := by
    intro f g e
    have h0 : f 0 = g 0 := e 0 (mem_Icc.2 ⟨by omega, by omega⟩)
    rw [hE, hE, h0, seeΦ f g fun x hx ↦ e x (mem_Icc.2 (hL x hx))]
  have start₀ := start N (by omega) he E seesE
    (fun f ↦ abs_le.2 ⟨by linarith [(memE f).1], (memE f).2⟩) highE
  -- the box
  have box₁ : cornerMean (L' + 1) 0 0 Φ = limitMean L 0 E := by
    rw [← (box_start (L' := L') (by omega) seesE (fun f ↦ (memE f).1) highE).tsum_eq]
    refine tsum_congr fun h ↦ ?_
    rw [hE]
    split_ifs
    · rfl
    · rw [mul_zero]
  have box₂ : |cornerMean (L' + 1) 0 0 ((boxRule (L' + 1) 0 0 0 1 0 0).semi t G) -
      limitMean L 0 E| ≤ ε / 3 := by
    rw [← box₁]
    have c1 : ∀ f, |(boxRule (L' + 1) 0 0 0 1 0 0).semi t G f - Φ f| ≤ ε / 3 := fun f ↦ by
      rw [hΦ]
      exact box₀ (L' + 1) (by omega) Q hQ.2 G hG G1 f t ht htT
    have c2 : cornerMean (L' + 1) 0 0 ((boxRule (L' + 1) 0 0 0 1 0 0).semi t G) ≤
        cornerMean (L' + 1) 0 0 fun f ↦ Φ f + ε / 3 :=
      flat_mono fun f _ ↦ by linarith [(abs_le.1 (c1 f)).2]
    have c3 : cornerMean (L' + 1) 0 0 Φ ≤ cornerMean (L' + 1) 0 0 fun f ↦
        (boxRule (L' + 1) 0 0 0 1 0 0).semi t G f + ε / 3 :=
      flat_mono fun f _ ↦ by linarith [(abs_le.1 (c1 f)).1]
    have c4 : (cornerMean (L' + 1) 0 0 fun f ↦ Φ f + ε / 3) =
        cornerMean (L' + 1) 0 0 Φ + ε / 3 :=
      (flat_add L' Φ fun _ ↦ ε / 3).trans (by rw [flat_const])
    have c5 : (cornerMean (L' + 1) 0 0 fun f ↦ (boxRule (L' + 1) 0 0 0 1 0 0).semi t G f + ε / 3) =
        cornerMean (L' + 1) 0 0 ((boxRule (L' + 1) 0 0 0 1 0 0).semi t G) + ε / 3 :=
      (flat_add L' _ fun _ ↦ ε / 3).trans (by rw [flat_const])
    rw [c4] at c2
    rw [c5] at c3
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the ring
  have N2 : 2 < N := by omega
  have rule : (exclusionRings N (Finsupp.single 1 1)).gen =
      grow N + (0 : ℝ) • total N (meanMat 0 - 1) := by
    rw [gen_exclusion_single N2, zero_smul, add_zero]
  have flow_eq : ∀ h : RingHeight N,
      (exclusionRings N (Finsupp.single 1 1)).semi t (fun h ↦ G (unroll h)) h =
        Sign.flow (grow N + (0 : ℝ) • total N (meanMat 0 - 1)) t (fun h ↦ G (unroll h)) h := by
    intro h
    rw [← rule]
    exact (congrFun (Sign.flow_gen (Rings.tame_of_bounded fun h ↦ G1 (unroll h)) t) h).symm
  have ring₁ : |(shapes N)⁻¹ * ∑' h : RingHeight N, (if h.1 0 = 0 then
      (exclusionRings N (Finsupp.single 1 1)).semi t (fun h ↦ G (unroll h)) h else 0) -
        (shapes N)⁻¹ * ∑' h : RingHeight N, E (unroll h)| ≤ ε / 3 := by
    have e1 : ∀ h : RingHeight N, E (unroll h) = if h.1 0 = 0 then Φ (unroll h) else 0 := by
      intro h
      rw [hE, unroll_zero]
    rw [tsum_congr e1, ← mul_sub, ← (summable_zero _).tsum_sub (summable_zero _), abs_mul,
      abs_of_pos (inv_pos.2 hsh), inv_mul_le_iff₀ hsh]
    have s1 : HasSum (fun h : RingHeight N ↦ if h.1 0 = 0 then (1 : ℝ) else 0) (shapes N) := by
      rw [← tsum_shapes]
      exact (summable_zero fun _ ↦ (1 : ℝ)).hasSum
    refine (Real.norm_eq_abs _).symm.trans_le
      (tsum_of_norm_bounded (s1.mul_right (ε / 3)) fun h ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases h0 : h.1 0 = 0
    · rw [if_pos h0, if_pos h0, if_pos h0, one_mul, flow_eq, hΦ]
      exact ring₀ N (by omega) Q hQ.1 G hG G1 h t ht htT
    · rw [if_neg h0, if_neg h0, if_neg h0, sub_zero, abs_zero, zero_mul]
  have a1 := abs_le.1 ring₁
  have a2 := abs_le.1 start₀
  have a3 := abs_le.1 box₂
  exact abs_le.2 ⟨by linarith [a1.1, a2.1, a3.2], by linarith [a1.2, a2.2, a3.1]⟩

/-! ### Second moments -/

/-- At time `0` the height at the site `0` is `0`. -/
theorem lineMean_zero : lineMean 0 0 0 0 (fun u ↦ ((u : ℝ) - 0) ^ 2) = 0 := by
  refine tendsto_nhds_unique (Exact.tendsto_gapMean (mild_sq 0) le_rfl le_rfl 0)
    (tendsto_const_nhds.congr fun L ↦ ?_)
  refine (flat_const L 0).symm.trans (flat_congr fun h _ ↦ ?_)
  have h1 : (boxRule (L + 1) 0 0 0 (1 + 0) 0 0).Tame
      fun g : Front ↦ (((g 0 - h 0 : ℤ) : ℝ) - 0) ^ 2 := Exact.tame_front_gap (mild_sq 0) h
  refine Eq.trans ?_ (congrFun (Rings.semi_zero h1) h).symm
  rw [sub_self, Int.cast_zero, sub_zero, zero_pow two_ne_zero]

/-- **Second moments for the totally asymmetric process**, at a time `s * R ^ 3`. -/
theorem exists_growth_moment {s : ℝ} (hs : 0 ≤ s) (A : ℝ) : ∃ V : ℝ, 0 ≤ V ∧ ∃ R₁ : ℝ, 1 ≤ R₁ ∧
    ∀ R ≥ R₁, ∀ z : ℤ, |(z : ℝ)| ≤ A * R ^ 2 →
      lineMean 0 (s * R ^ 3) 0 z (fun u ↦ ((u : ℝ) - s * R ^ 3 / 2) ^ 2) ≤ V * R ^ 2 := by
  obtain ⟨C, hC, h⟩ := lineMean_flat_le
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = s ^ (((3 : ℕ) : ℝ)⁻¹) := ⟨_, rfl⟩
  have σ0 : 0 ≤ σ := by
    rw [hσ]
    exact Real.rpow_nonneg hs _
  have σ3 : σ ^ 3 = s := by
    rw [hσ]
    exact Real.rpow_inv_natCast_pow hs three_ne_zero
  have site : |((0 : ℤ) : ℝ)| = 0 := by rw [Int.cast_zero, abs_zero]
  obtain ⟨V, hV⟩ : ∃ V, V = 3 * (C * σ ^ 2) + 3 * |A| := ⟨_, rfl⟩
  have V0 : 0 ≤ V := by
    rw [hV]
    positivity
  have wide : ∀ R : ℝ, ∀ z : ℤ, |(z : ℝ)| ≤ A * R ^ 2 → |(z : ℝ)| ≤ |A| * R ^ 2 := fun R z hz ↦
    hz.trans (mul_le_mul_of_nonneg_right (le_abs_self A) (sq_nonneg R))
  rcases σ0.eq_or_lt with e | σ1
  · have s0 : s = 0 := by rw [← σ3, ← e, zero_pow three_ne_zero]
    refine ⟨V, V0, 1, le_rfl, fun R _ z hz ↦ ?_⟩
    have h1 := lineMean_two_le (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) 0 z 0
    rw [lineMean_zero, site] at h1
    rw [s0, zero_mul, zero_div, hV, ← e]
    refine h1.trans ?_
    have h2 := wide R z hz
    linarith
  · refine ⟨V, V0, max 1 (1 / σ), le_max_left _ _, fun R hR z hz ↦ ?_⟩
    have R1 : 1 ≤ R := (le_max_left _ _).trans hR
    have h1 : 1 ≤ σ * R := by
      have h2 := (div_le_iff₀ σ1).1 ((le_max_right 1 (1 / σ)).trans hR)
      linarith
    have e1 : s * R ^ 3 = (σ * R) ^ 3 := by rw [mul_pow, σ3]
    have h2 := lineMean_two_le (le_refl (0 : ℝ)) (pow_nonneg (zero_le_one.trans h1) 3) 0 z
      ((σ * R) ^ 3 / 2)
    have h3 := h (σ * R) h1
    have h4 := wide R z hz
    rw [site] at h2
    rw [e1, hV]
    linarith

/-! ### One look -/

/-- **One look at a large height is rare**, for the totally asymmetric process on large rings. -/
theorem exists_growth_tail {s : ℝ} (hs : 0 ≤ s) {A : ℝ} {x : ℝ → ℤ}
    (hx : ∀ R, 1 ≤ R → |((x R : ℤ) : ℝ)| ≤ A * R ^ 2) : ∃ V : ℝ, 0 ≤ V ∧ ∃ R₁ : ℝ, 1 ≤ R₁ ∧
      ∀ (W : ℝ) (κ : ℝ → ℝ), 0 < W → (∀ u, 0 ≤ κ u ∧ κ u ≤ 1) → (∀ u, 1 - κ u ≤ (u / W) ^ 2) →
        ∀ ε > 0, ∀ R ≥ R₁, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N →
          1 - ringMean N (Finsupp.single 1 1) R [⟨s, x, κ⟩] ≤ V / W ^ 2 + ε := by
  obtain ⟨V, V0, R₁, h1, h2⟩ := exists_growth_moment hs A
  refine ⟨V, V0, R₁, h1, fun W κ hW hκ hκW ε hε R hR ↦ ?_⟩
  have R1 : 1 ≤ R := h1.trans hR
  have R0 : 0 < R := one_pos.trans_le R1
  have T0 : 0 ≤ s * R ^ 3 := mul_nonneg hs (pow_nonneg R0.le 3)
  obtain ⟨φ, hφ⟩ : ∃ φ : ℤ → ℝ, ∀ u, φ u = κ (((u : ℝ) - s * R ^ 3 / 2) / R) := ⟨_, fun _ ↦ rfl⟩
  have mφ : Mild φ := Exact.mild_of_growth (a := 1) (b := 0) zero_le_one le_rfl fun u ↦ by
    rw [zero_mul, Real.exp_zero, mul_one, hφ]
    exact abs_le.2 ⟨by linarith [(hκ (((u : ℝ) - s * R ^ 3 / 2) / R)).1], (hκ _).2⟩
  -- the mean on the line
  have line : 1 - V / W ^ 2 ≤ lineMean 0 (s * R ^ 3) 0 (x R) φ := by
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 / (R * W)) ^ 2 := ⟨_, rfl⟩
    have h3 := Exact.lineMean_mono (x := 0) (z := x R) (le_refl (0 : ℝ)) T0
      (Exact.mild_add (Exact.mild_const 1) (Exact.mild_mul_left (mild_sq (s * R ^ 3 / 2)) (-c))) mφ
      fun u ↦ by
        have h4 := hκW (((u : ℝ) - s * R ^ 3 / 2) / R)
        have e : (((u : ℝ) - s * R ^ 3 / 2) / R / W) ^ 2 = c * ((u : ℝ) - s * R ^ 3 / 2) ^ 2 := by
          rw [hc]
          ring
        change 1 + -c * ((u : ℝ) - s * R ^ 3 / 2) ^ 2 ≤ φ u
        rw [hφ]
        rw [e] at h4
        linarith
    rw [Exact.lineMean_add le_rfl T0 (Exact.mild_const 1)
        (Exact.mild_mul_left (mild_sq (s * R ^ 3 / 2)) (-c)), Exact.lineMean_const le_rfl T0,
      Exact.lineMean_mul_left le_rfl T0 (mild_sq (s * R ^ 3 / 2))] at h3
    have h4 := mul_le_mul_of_nonneg_left (h2 R hR (x R) (hx R R1)) (by
      rw [hc]
      positivity : 0 ≤ c)
    have e : c * (V * R ^ 2) = V / W ^ 2 := by
      have i := one_div_mul_cancel (mul_pos R0 hW).ne'
      rw [eq_div_iff (pow_pos hW 2).ne', hc]
      linear_combination V * (1 / (R * W) * (R * W) + 1) * i
    rw [e] at h4
    linarith
  -- the box
  have h3 := Exact.tendsto_gapMean (x := 0) (z := x R) mφ (le_refl (0 : ℝ)) T0 0
  have h4 : 1 - V / W ^ 2 - ε / 2 < lineMean 0 (s * R ^ 3) 0 (x R) φ := by linarith
  obtain ⟨L₀, h5⟩ := eventually_atTop.1 (h3.eventually (lt_mem_nhds h4))
  -- the ring
  obtain ⟨G, hG⟩ : ∃ G : Front → ℝ, G = fun f ↦ φ (f (x R)) := ⟨_, rfl⟩
  have seesG : Sees {x R} G := by
    intro f g e
    rw [hG]
    exact congrArg φ (e (x R) (mem_singleton_self _))
  have memG : ∀ f, 0 ≤ G f ∧ G f ≤ 1 := fun f ↦ by
    rw [hG]
    change 0 ≤ φ (f (x R)) ∧ φ (f (x R)) ≤ 1
    rw [hφ]
    exact hκ _
  obtain ⟨N₀, h6⟩ := exists_single_near {x R} (s * R ^ 3) (half_pos hε)
  refine ⟨N₀, fun N _ hN he ↦ ?_⟩
  obtain ⟨L', hL'⟩ : ∃ L' : ℕ, N₀ ≤ L' ∧ L₀ ≤ L' := ⟨N₀ + L₀, by omega, by omega⟩
  have h7 := h6 N hN he L' hL'.1 G seesG memG (s * R ^ 3) T0 le_rfl
  have h8 := h5 L' hL'.2
  have e1 : gapMean (L' + 1) 0 0 (s * R ^ 3) 0 (x R) φ =
      cornerMean (L' + 1) 0 0 ((boxRule (L' + 1) 0 0 0 1 0 0).semi (s * R ^ 3) G) := by
    refine flat_congr fun h hh ↦ ?_
    rw [add_zero, hh, hG]
    exact congrArg (fun F ↦ (boxRule (L' + 1) 0 0 0 1 0 0).semi (s * R ^ 3) F h) (funext fun g ↦ by
      rw [sub_zero])
  have e2 : ringMean N (Finsupp.single 1 1) R [⟨s, x, κ⟩] = (shapes N)⁻¹ * ∑' h : RingHeight N,
      (if h.1 0 = 0 then (exclusionRings N (Finsupp.single 1 1)).semi (s * R ^ 3)
        (fun h ↦ G (unroll h)) h else 0) := by
    have e3 : (fun g : RingHeight N ↦ (⟨s, x, κ⟩ : Look).value R (0 + s) (unroll g) *
        (exclusionRings N (Finsupp.single 1 1)).later [] 1 g) = fun h ↦ G (unroll h) := by
      funext g
      rw [hG]
      change κ ((((unroll g (x R) : ℤ) : ℝ) - (0 + s) * R ^ 3 / 2) / R) * 1 = φ (unroll g (x R))
      rw [zero_add, mul_one, hφ]
    rw [← e3]
    rfl
  change 1 - V / W ^ 2 - ε / 2 < gapMean (L' + 1) 0 0 (s * R ^ 3) 0 (x R) φ at h8
  rw [e1] at h8
  rw [e2]
  have h9 := abs_le.1 h7
  linarith [h9.1]

end FiniteRangeExclusion.Growth.Window
