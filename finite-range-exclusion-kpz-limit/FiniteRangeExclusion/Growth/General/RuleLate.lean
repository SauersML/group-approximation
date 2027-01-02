/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.General.RuleMeans
public import FiniteRangeExclusion.Growth.General.Follows
public import FiniteRangeExclusion.Growth.Window.LateTests
public import FiniteRangeExclusion.Growth.Window.LateMean
public import FiniteRangeExclusion.Growth.Window.LateHeights

/-!
# Window rules have the late heights of growth
-/

@[expose] public section

set_option autoImplicit false

open Finset Filter Matrix Topology
open Rings (diff pick words)
open Sign (Bdd Factor J)

namespace FiniteRangeExclusion.Growth.Window.Local

open FiniteRangeExclusion.Growth.Window.Line (Sees)

/-- The comparison with growth for a window rule. -/
theorem late_tests {μ m : ℕ} (U : WindowRule μ m) {A : ℝ} (hA : 0 < A) {γ₀ : ℝ} {Γ : List ℝ} (h0 : 0 ≤ γ₀)
    (hΓ : ∀ γ ∈ Γ, 0 ≤ γ) {F F' G G' : ℝ → Front → ℝ}
    {L : ℝ → List ((Front → ℝ) × (Front → ℝ) × ℝ)}
    (h : ∀ R, 1 ≤ R → ReadsPairs A R 0 (γ₀ :: Γ) ((F R, F' R, γ₀ * R ^ 3) :: L R) (G R) (G' R))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N →
      |(shapes N)⁻¹ * (∑' h, Sign.chain (windowRings N U.K).gen
            (pull N (differences ((F R, F' R, γ₀ * R ^ 3) :: L R)))
              (fun h ↦ G R (unroll h) - G' R (unroll h)) h -
          ∑' h, Sign.chain (grow N) (pull N (differences ((F R, F' R, γ₀ * R ^ 3) :: L R)))
              (fun h ↦ G R (unroll h) - G' R (unroll h)) h)| ≤ ε * R := by
  obtain ⟨N₁, key⟩ := rule_follows_growth.{0} U
  -- the index is the scale `R` together with the length of the ring
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, n₀ = N₁ + m + 3 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ × ℕ → ℝ, ∀ i, ρ i = max i.1 1 := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨size, hsize⟩ : ∃ size : ℝ × ℕ → ℕ, ∀ i, size i = 2 * (i.2 + n₀) := ⟨_, fun _ ↦ rfl⟩
  haveI hz : ∀ i, NeZero (size i) := fun i ↦ ⟨by
    rw [hsize]
    omega⟩
  haveI := neBot_curry (atTop : Filter ℝ) (atTop : Filter ℕ)
  have ρ1 : ∀ i, 1 ≤ ρ i := fun i ↦ by
    rw [hρ]
    exact le_max_right _ _
  have ρ0 : ∀ i, 0 < ρ i := fun i ↦ one_pos.trans_le (ρ1 i)
  have he : ∀ i, Even (size i) := fun i ↦ by
    rw [hsize]
    exact even_two_mul _
  have hs : ∀ i, 0 < shapes (size i) := fun i ↦ shapes_pos (he i)
  have reads := fun i ↦ h (ρ i) (ρ1 i)
  have Γ0 : ∀ γ ∈ γ₀ :: Γ, 0 ≤ γ := by
    intro γ hγ
    rcases List.mem_cons.1 hγ with rfl | hγ
    · exact h0
    · exact hΓ γ hγ
  have entries := fun i ↦ (reads i).mem (ρ0 i).le Γ0
  have last := fun i ↦ (reads i).last
  have climbs : ∀ (N : ℕ) [NeZero N] {s R : ℝ} {E E' : Front → ℝ}, ReadsBoth A R s E E' →
      (Climbs fun h : RingHeight N ↦ E (unroll h)) ∧ Climbs fun h : RingHeight N ↦ E' (unroll h) := by
    intro N _ s R E E' hE
    obtain ⟨S, D, h1⟩ := hE.left.climb
    obtain ⟨S', D', h2⟩ := hE.right.climb
    exact ⟨h1.climbs, h2.climbs⟩
  have near : ∀ (N : ℕ) [NeZero N] {s R : ℝ} {E E' : Front → ℝ}, ReadsBoth A R s E E' →
      (Summable fun h : RingHeight N ↦ E (unroll h) - front h) ∧
        Summable fun h : RingHeight N ↦ E' (unroll h) - front h := by
    intro N _ s R E E' hE
    obtain ⟨S, D, h1⟩ := hE.left.climb
    obtain ⟨S', D', h2⟩ := hE.right.climb
    exact ⟨h1.summable_last, h2.summable_last⟩
  -- the sums of the squares
  have squares : ∀ i {s : ℝ} {E E' : Front → ℝ}, ReadsBoth A (ρ i) s E E' →
      (Summable fun h : RingHeight (size i) ↦ (E (unroll h) - E' (unroll h)) ^ 2) ∧
        ∑' h : RingHeight (size i), (E (unroll h) - E' (unroll h)) ^ 2 ≤
          (2 * A + 7) * ρ i * shapes (size i) := by
    intro i s E E' hE
    obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ⌈A * ρ i + 2⌉₊ := ⟨_, rfl⟩
    have d1 : A * ρ i + 2 ≤ D := by
      rw [hD]
      exact Nat.le_ceil _
    have d2 : (D : ℝ) < A * ρ i + 2 + 1 := by
      rw [hD]
      exact Nat.ceil_lt_add_one (by linarith [mul_pos hA (ρ0 i)])
    obtain ⟨h1, h2⟩ := hE.sum_sq_le (N := size i) (he i) d1
    refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_right ?_ (hs i).le)⟩
    linarith [ρ1 i]
  have first : ∀ i, ReadsBoth A (ρ i) 0 (F (ρ i)) (F' (ρ i)) := by
    intro i
    obtain ⟨E, E', L', e, h1, -⟩ := reads i
    have e1 := (List.cons.inj e).1
    rw [(Prod.mk.inj e1).1, (Prod.mk.inj (Prod.mk.inj e1).2).1]
    exact h1
  have len : ∀ i, (pullPairs (size i) (L (ρ i))).length = Γ.length := by
    intro i
    have h1 := (reads i).length
    rw [List.length_cons, List.length_cons] at h1
    rw [pullPairs, List.length_map]
    exact Nat.succ.inj h1
  have main := key (l := (atTop : Filter ℝ).curry (atTop : Filter ℕ)) (size := size)
    (n := Γ.length) (c := fun i ↦ (ρ i)⁻¹ * (shapes (size i))⁻¹) (M := 2 * A + 7)
    (H := fun i h ↦ F (ρ i) (unroll h)) (H' := fun i h ↦ F' (ρ i) (unroll h))
    (t := fun i ↦ γ₀ * ρ i ^ 3) (L := fun i ↦ pullPairs (size i) (L (ρ i)))
    (G := fun i h ↦ G (ρ i) (unroll h)) (G' := fun i h ↦ G' (ρ i) (unroll h))
    (fun i ↦ by
      rw [hsize]
      omega)
    (fun i ↦ mul_nonneg (inv_nonneg.2 (ρ0 i).le) (inv_nonneg.2 (hs i).le)) len
    (fun i e he' ↦ by
      have h1 : e ∈ pullPairs (size i) ((F (ρ i), F' (ρ i), γ₀ * ρ i ^ 3) :: L (ρ i)) := he'
      obtain ⟨e', h2, rfl⟩ := List.mem_map.1 h1
      obtain ⟨⟨s, h3⟩, h4⟩ := entries i e' h2
      exact ⟨climbs (size i) h3, h4⟩)
    (fun i ↦ (last i).elim fun s h1 ↦ climbs (size i) h1)
    (fun i ↦ (last i).elim fun s h1 ↦ near (size i) h1)
    (fun i ↦ ⟨(squares i (first i)).1, (last i).elim fun s h1 ↦ (squares i h1).1⟩)
    (Eventually.of_forall fun i ↦ by
      obtain ⟨s, h1⟩ := last i
      have h2 := (squares i (first i)).2
      have h3 := (squares i h1).2
      have q0 : 0 ≤ (2 * A + 7) * ρ i * shapes (size i) :=
        mul_nonneg (mul_nonneg (by linarith) (ρ0 i).le) (hs i).le
      have h4 := mul_le_mul (Real.sqrt_le_sqrt h2) (Real.sqrt_le_sqrt h3) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt q0] at h4
      refine (mul_le_mul_of_nonneg_left h4
        (mul_nonneg (inv_nonneg.2 (ρ0 i).le) (inv_nonneg.2 (hs i).le))).trans (le_of_eq ?_)
      have i1 := inv_mul_cancel₀ (ρ0 i).ne'
      have i2 := inv_mul_cancel₀ (hs i).ne'
      linear_combination (2 * A + 7) * ((ρ i)⁻¹ * ρ i) * i2 + (2 * A + 7) * i1)
    (fun M' hM' w hw ↦ by
      -- window moves do not matter
      have hw' := length_words w hw
      have small : ∀ E : ℝ → Front → ℝ,
          (∀ R, 1 ≤ R → ReadsAll A R 0 (γ₀ :: Γ)
            (Rings.pick w ((F R, F' R, γ₀ * R ^ 3) :: L R)) (E R)) →
          (∀ R, 1 ≤ R → ∃ s, Reads A R s (E R)) →
          Tendsto (fun i ↦ (ρ i)⁻¹ * (shapes (size i))⁻¹ *
            (J (fun _ ↦ 1) front (grow (size i))
                (pick w ((fun h ↦ F (ρ i) (unroll h), fun h ↦ F' (ρ i) (unroll h), γ₀ * ρ i ^ 3) ::
                  pullPairs (size i) (L (ρ i)))) (fun h ↦ E (ρ i) (unroll h)) -
              J (fun _ ↦ 1) front (grow (size i) + M' • total (size i) (meanMat m - 1))
                (pick w ((fun h ↦ F (ρ i) (unroll h), fun h ↦ F' (ρ i) (unroll h), γ₀ * ρ i ^ 3) ::
                  pullPairs (size i) (L (ρ i)))) (fun h ↦ E (ρ i) (unroll h))))
            ((atTop : Filter ℝ).curry (atTop : Filter ℕ)) (𝓝 0) := by
        intro E hE hE'
        refine Metric.tendsto_nhds.2 fun η hη ↦ eventually_curry_iff.2 ?_
        obtain ⟨R₀, h1, h2⟩ := exists_pairLoss m hM' hA (γ₀ :: Γ) Γ0 (half_pos hη)
        filter_upwards [eventually_ge_atTop R₀] with R hR
        have R1 : 1 ≤ R := h1.trans hR
        obtain ⟨N₀, h3⟩ := h2 R hR 0 _ (E R) (hE R R1)
        filter_upwards [eventually_ge_atTop N₀] with j hj
        have eR' : ρ (R, j) = R := (hρ (R, j)).trans (max_eq_left R1)
        have hsz : size (R, j) = 2 * (j + n₀) := hsize (R, j)
        have R0 : 0 < R := one_pos.trans_le R1
        have h4 := h3 (size (R, j)) (by omega) (he (R, j))
        have e1 : pick w ((fun h : RingHeight (size (R, j)) ↦ F R (unroll h),
            fun h : RingHeight (size (R, j)) ↦ F' R (unroll h), γ₀ * R ^ 3) ::
              pullPairs (size (R, j)) (L R)) =
            pull (size (R, j)) (Rings.pick w ((F R, F' R, γ₀ * R ^ 3) :: L R)) :=
          pick_pullPairs w ((F R, F' R, γ₀ * R ^ 3) :: L R)
        have ne : Rings.pick w ((F R, F' R, γ₀ * R ^ 3) :: L R) ≠ [] := by
          cases w with
          | nil => exact absurd hw' (Nat.succ_ne_zero Γ.length).symm
          | cons b w => exact List.cons_ne_nil _ _
        have good := Rings.forall_pick
          (P := fun f t ↦ (∃ (S : Finset ℤ) (D : ℕ), LocalClimb S D f) ∧ 0 ≤ t) w
          ((F R, F' R, γ₀ * R ^ 3) :: L R) fun e he' ↦ by
            obtain ⟨⟨s, h5⟩, h6⟩ := (h R R1).mem R0.le Γ0 e he'
            exact ⟨⟨h5.left.climb, h6⟩, ⟨h5.right.climb, h6⟩⟩
        obtain ⟨s, h5⟩ := hE' R R1
        obtain ⟨h6, h7⟩ := J_window (N := size (R, j)) (m := m) (by omega) (by omega) hM' ne
          h5.climb good
        rw [eR', e1, dist_zero_right, Real.norm_eq_abs]
        have c0 : 0 ≤ (shapes (size (R, j)))⁻¹ := inv_nonneg.2 (hs (R, j)).le
        have h8 := (mul_le_mul_of_nonneg_left h7 c0).trans h4
        have h9 := mul_nonneg c0 h6
        have h10 := mul_le_mul_of_nonneg_left h8 (inv_nonneg.2 R0.le)
        have h11 := mul_nonneg (inv_nonneg.2 R0.le) h9
        have e2 : R⁻¹ * (η / 2 * R) = η / 2 := by
          linear_combination η / 2 * inv_mul_cancel₀ R0.ne'
        rw [e2, ← mul_assoc] at h10
        rw [← mul_assoc] at h11
        rw [abs_of_nonneg h11]
        linarith
      exact ⟨small G (fun R hR ↦ ((h R hR).pick w hw').1) fun R hR ↦
          (h R hR).last.elim fun s h1 ↦ ⟨s, h1.left⟩,
        small G' (fun R hR ↦ ((h R hR).pick w hw').2) fun R hR ↦
          (h R hR).last.elim fun s h1 ↦ ⟨s, h1.right⟩⟩)
  -- read off the result
  have h1 := eventually_curry_iff.1 (Metric.tendsto_nhds.1 main ε hε)
  obtain ⟨R₀, h2⟩ := eventually_atTop.1 h1
  refine ⟨max R₀ 1, le_max_right _ _, fun R hR ↦ ?_⟩
  have R1 : 1 ≤ R := (le_max_right _ _).trans hR
  have R0 : 0 < R := one_pos.trans_le R1
  obtain ⟨j₀, h3⟩ := eventually_atTop.1 (h2 R ((le_max_left _ _).trans hR))
  refine ⟨2 * (j₀ + n₀), fun N _ hN heN ↦ ?_⟩
  obtain ⟨M, hM⟩ := heN
  obtain ⟨j, hj⟩ : ∃ j, N = size (R, j) := ⟨M - n₀, by
    have h4 : size (R, M - n₀) = 2 * (M - n₀ + n₀) := hsize (R, M - n₀)
    omega⟩
  have hsz : size (R, j) = 2 * (j + n₀) := hsize (R, j)
  subst hj
  have eR : ρ (R, j) = R := (hρ (R, j)).trans (max_eq_left R1)
  have h4 : dist ((ρ (R, j))⁻¹ * (shapes (size (R, j)))⁻¹ *
      ∑' h, Sign.chain (windowRings (size (R, j)) U.K).gen
        (diff ((fun h : RingHeight (size (R, j)) ↦ F (ρ (R, j)) (unroll h),
          fun h : RingHeight (size (R, j)) ↦ F' (ρ (R, j)) (unroll h), γ₀ * ρ (R, j) ^ 3) ::
            pullPairs (size (R, j)) (L (ρ (R, j)))))
          (fun h ↦ G (ρ (R, j)) (unroll h) - G' (ρ (R, j)) (unroll h)) h -
      (ρ (R, j))⁻¹ * (shapes (size (R, j)))⁻¹ * ∑' h, Sign.chain (grow (size (R, j)))
        (diff ((fun h : RingHeight (size (R, j)) ↦ F (ρ (R, j)) (unroll h),
          fun h : RingHeight (size (R, j)) ↦ F' (ρ (R, j)) (unroll h), γ₀ * ρ (R, j) ^ 3) ::
            pullPairs (size (R, j)) (L (ρ (R, j)))))
          (fun h ↦ G (ρ (R, j)) (unroll h) - G' (ρ (R, j)) (unroll h)) h) 0 < ε :=
    h3 j (by omega)
  have e3 : diff ((fun h : RingHeight (size (R, j)) ↦ F R (unroll h),
      fun h : RingHeight (size (R, j)) ↦ F' R (unroll h), γ₀ * R ^ 3) ::
        pullPairs (size (R, j)) (L R)) =
      pull (size (R, j)) (differences ((F R, F' R, γ₀ * R ^ 3) :: L R)) :=
    diff_pullPairs ((F R, F' R, γ₀ * R ^ 3) :: L R)
  rw [eR, e3, dist_zero_right, Real.norm_eq_abs, ← mul_sub, mul_assoc, abs_mul,
    abs_of_pos (inv_pos.2 R0)] at h4
  have h5 := mul_lt_mul_of_pos_left h4 R0
  rw [← mul_assoc, mul_inv_cancel₀ R0.ne', one_mul, mul_comm R ε] at h5
  exact h5.le

/-- The comparison with growth for a window rule. -/
theorem late_list {μ m : ℕ} (U : WindowRule μ m) {A : ℝ} (hA : 0 < A) {γ₀ : ℝ} {Γ : List ℝ} (h0 : 0 ≤ γ₀)
    (hΓ : ∀ γ ∈ Γ, 0 ≤ γ) {G G' : ℝ → Front → ℝ} {L : ℝ → List ((Front → ℝ) × (Front → ℝ) × ℝ)}
    (h : ∀ R, 1 ≤ R → ReadsPairs A R 0 (γ₀ :: Γ) (L R) (G R) (G' R)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N →
      |(shapes N)⁻¹ * (∑' h, Sign.chain (windowRings N U.K).gen
            (pull N (differences (L R))) (fun h ↦ G R (unroll h) - G' R (unroll h)) h -
          ∑' h, Sign.chain (grow N) (pull N (differences (L R)))
              (fun h ↦ G R (unroll h) - G' R (unroll h)) h)| ≤ ε * R := by
  have h1 : ∀ R : ℝ, ∃ (F F' : Front → ℝ) (L' : List ((Front → ℝ) × (Front → ℝ) × ℝ)),
      1 ≤ R → L R = (F, F', γ₀ * R ^ 3) :: L' := by
    intro R
    by_cases hR : 1 ≤ R
    · obtain ⟨F, F', L', e, -⟩ := h R hR
      exact ⟨F, F', L', fun _ ↦ e⟩
    · exact ⟨0, 0, [], fun a ↦ absurd a hR⟩
  choose F F' L' e using h1
  obtain ⟨R₀, h2, h3⟩ := late_tests U hA h0 hΓ (F := F) (F' := F') (L := L') (G := G) (G' := G')
    (fun R hR ↦ by
      rw [← e R hR]
      exact h R hR) hε
  refine ⟨R₀, h2, fun R hR ↦ ?_⟩
  rw [e R (h2.trans hR)]
  exact h3 R hR

/-- The comparison with growth for a window rule. -/
theorem ring_means_agree {μ m : ℕ} (U : WindowRule μ m) {A Λ : ℝ} (hA : 1 ≤ A) (hΛ : 0 < Λ) {P : List Look}
    (hP : ∀ r ∈ P, r.Fits A Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N →
      |meanOf N (windowRings N U.K) R P - ringMean N (Finsupp.single 1 1) R P| ≤ ε := by
  rcases P with _ | ⟨r₁, P⟩
  · refine ⟨1, le_rfl, fun R _ ↦ ⟨0, fun N _ _ _ ↦ ?_⟩⟩
    have e : meanOf N (windowRings N U.K) R [] = ringMean N (Finsupp.single 1 1) R [] := rfl
    rw [e, sub_self, abs_zero]
    exact hε.le
  have A0 : 0 < A := one_pos.trans_le hA
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * Λ * A + 1 := ⟨_, rfl⟩
  have B1 : 1 ≤ B := by
    rw [hB]
    linarith [mul_pos (mul_pos two_pos hΛ) A0]
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (r₁ :: P).length * B ^ (r₁ :: P).length := ⟨_, rfl⟩
  have C0 : 0 ≤ C * Λ := by
    rw [hC]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans B1) _)) hΛ.le
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min 1 (ε / (4 * (C * Λ + 1))) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by
    rw [hδ]
    exact lt_min one_pos (by positivity)
  have δ1 : δ ≤ 1 := by
    rw [hδ]
    exact min_le_left _ _
  have δ2 : C * Λ * δ ≤ ε / 4 := by
    have h1 : δ ≤ ε / (4 * (C * Λ + 1)) := by
      rw [hδ]
      exact min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity)).1 h1
    linarith
  -- the first look goes through a narrow tent
  obtain ⟨Λ', hΛ'⟩ : ∃ Λ', Λ' = max Λ (1 / δ) := ⟨_, rfl⟩
  have Λ1 : Λ ≤ Λ' := by
    rw [hΛ']
    exact le_max_left _ _
  have Λ2 : 1 / δ ≤ Λ' := by
    rw [hΛ']
    exact le_max_right _ _
  have Λ0 : 0 < Λ' := hΛ.trans_le Λ1
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Look, r₀ = ⟨0, fun _ ↦ 0, tent δ⟩ := ⟨_, rfl⟩
  have fit₀ : r₀.Fits A Λ' := by
    rw [hr₀]
    refine ⟨le_rfl, fun R _ ↦ ?_, fun u v ↦ (tent_lipschitz δ0 u v).trans
      (mul_le_mul_of_nonneg_right Λ2 (abs_nonneg _)), fun u hu ↦ tent_zero δ0 (δ1.trans (hA.trans hu))⟩
    change |((0 : ℤ) : ℝ)| ≤ A * R ^ 2
    rw [Int.cast_zero, abs_zero]
    positivity
  have val₀ : ∀ (R : ℝ) (f : Front), r₀.value R 0 f = tent δ (((f 0 : ℤ) : ℝ) / R) := by
    intro R f
    rw [hr₀]
    change tent δ ((((f 0 : ℤ) : ℝ) - 0 * R ^ 3 / 2) / R) = _
    rw [zero_mul, zero_div, sub_zero]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (2 * Λ' * A) ^ ((r₁ :: P).length + 1) := ⟨_, rfl⟩
  have M0 : 0 < M := by
    rw [hM]
    positivity
  have pairs : ∀ R : ℝ, ∃ (L : List ((Front → ℝ) × (Front → ℝ) × ℝ)) (G G' : Front → ℝ), 1 ≤ R →
      ReadsPairs A R 0 ((r₁ :: P).map Look.wait) L G G' ∧
        ∀ (N : ℕ) [NeZero N] (I : Type) [Fintype I] (Q : Rings (RingHeight N) I), Q.Nonneg →
          ∀ h : RingHeight N,
          M * Sign.chain Q.gen
            (pull N (differences L)) (fun h ↦ G (unroll h) - G' (unroll h)) h =
              r₀.value R 0 (unroll h) *
                Q.later (plan N R 0 (r₁ :: P)) 1 h := by
    intro R
    by_cases hR : 1 ≤ R
    · obtain ⟨L, G, G', h1⟩ := exists_pairsG hA Λ0 hR (r₁ :: P) r₀ 0 fit₀ fun r hr ↦ (hP r hr).mono Λ1
      rw [← hM] at h1
      exact ⟨L, G, G', fun _ ↦ h1⟩
    · exact ⟨[], 0, 0, fun a ↦ absurd a hR⟩
  choose L G G' hL using pairs
  have ε' : 0 < ε / 2 * (δ / 8) / M := by positivity
  obtain ⟨R₀, h1, h2⟩ := late_list U A0 (hP r₁ List.mem_cons_self).wait_nonneg
    (Γ := P.map Look.wait) (fun γ hγ ↦ by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hγ
      exact (hP r (List.mem_cons_of_mem r₁ hr)).wait_nonneg)
    (fun R hR ↦ (hL R hR).1) ε'
  refine ⟨R₀, h1, fun R hR ↦ ?_⟩
  have R1 : 1 ≤ R := h1.trans hR
  have R0 : 0 < R := one_pos.trans_le R1
  obtain ⟨N₀, h3⟩ := h2 R hR
  refine ⟨max N₀ 3, fun N _ hN he ↦ ?_⟩
  have N2 : 2 < N := (le_max_right N₀ 3).trans hN
  have h4 := h3 N ((le_max_left _ _).trans hN) he
  rw [← gen_exclusion_single N2] at h4
  have s0 := shapes_pos he
  have hq : (windowRings N U.K).Nonneg := windowRings_nonneg_of U.nonneg
  have hs : (exclusionRings N (Finsupp.single 1 1)).Nonneg := exclusionRings_nonneg single_nonneg
  have key : ∀ (I : Type) [Fintype I] (Q : Rings (RingHeight N) I), Q.Nonneg →
      ∑' h : RingHeight N, tent δ (((h.1 0 : ℤ) : ℝ) / R) * Q.later (plan N R 0 (r₁ :: P)) 1 h =
        M * ∑' h : RingHeight N, Sign.chain Q.gen (pull N (differences (L R)))
          (fun h ↦ G R (unroll h) - G' R (unroll h)) h := by
    intro I _ Q hQ
    rw [← tsum_mul_left]
    refine tsum_congr fun h ↦ ?_
    rw [(hL R R1).2 N I Q hQ h, val₀, unroll_zero]
  have hY : |∑' h : RingHeight N, tent δ (((h.1 0 : ℤ) : ℝ) / R) *
      (windowRings N U.K).later (plan N R 0 (r₁ :: P)) 1 h -
        ∑' h : RingHeight N, tent δ (((h.1 0 : ℤ) : ℝ) / R) *
          (exclusionRings N (Finsupp.single 1 1)).later (plan N R 0 (r₁ :: P)) 1 h| ≤
            ε / 2 * (δ * R / 8) * shapes N := by
    rw [key _ _ hq, key _ _ hs, ← mul_sub, abs_mul, abs_of_pos M0]
    rw [abs_mul, abs_of_pos (inv_pos.2 s0), inv_mul_le_iff₀ s0] at h4
    refine (mul_le_mul_of_nonneg_left h4 M0.le).trans (le_of_eq ?_)
    have e : M * (ε / 2 * (δ / 8) / M) = ε / 2 * (δ / 8) := mul_div_cancel₀ _ M0.ne'
    linear_combination shapes N * R * e
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ⌈δ * R⌉₊ := ⟨_, rfl⟩
  have hD' : δ * R ≤ D := by
    rw [hD]
    exact Nat.le_ceil _
  have h5 := meanOf_sub_le he hq hs (window_lift U.K) (exclusion_lift _) B1 hΛ.le (P := r₁ :: P) (fun r hr ↦ by
    rw [hB]
    exact (hP r hr).tame A0.le hΛ.le) R0 hD' (a := fun v : ℤ ↦ tent δ ((v : ℝ) / R))
    (fun v ↦ tent_nonneg _ _) (fun v hv ↦ tent_zero δ0 (by
      rw [abs_div, abs_of_pos R0]
      exact ((le_div_iff₀ R0).2 hv.le))) rfl hY
  have h6 := le_sum_tent δ0 R0 hD'
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = ∑ v ∈ Icc (-(D : ℤ)) D, if Even v then tent δ ((v : ℝ) / R) else 0 :=
    ⟨_, rfl⟩
  rw [← hμ] at h5 h6
  have μ0 : 0 < μ := (by positivity : 0 < δ * R / 8).trans_le h6
  rw [← hC] at h5
  refine le_of_mul_le_mul_left (h5.trans ?_) μ0
  have h7 := mul_le_mul_of_nonneg_left h6 (half_pos hε).le
  have h8 := mul_le_mul_of_nonneg_left δ2 μ0.le
  linarith

theorem ring_heights_agree {μ m : ℕ} (U : WindowRule μ m) {A B Λ : ℝ} {P : List Look} (hP : ∀ r ∈ P, r.Tame B Λ)
    (hA : ∀ r ∈ P, ∀ R, 1 ≤ R → |((r.site R : ℤ) : ℝ)| ≤ A * R ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N →
      |meanOf N (windowRings N U.K) R P - ringMean N (Finsupp.single 1 1) R P| ≤ ε := by
  obtain ⟨B', hB'⟩ : ∃ B', B' = max B 1 := ⟨_, rfl⟩
  have B1 : 1 ≤ B' := by
    rw [hB']
    exact le_max_right _ _
  have bound : ∀ r ∈ P, 0 ≤ r.wait ∧ ∀ u, |r.test u| ≤ B' := fun r hr ↦
    ⟨(hP r hr).wait_nonneg, fun u ↦ ((hP r hr).bound u).trans (by
      rw [hB']
      exact le_max_left _ _)⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = B' ^ P.length * (P.length + 1) := ⟨_, rfl⟩
  have K0 : 0 < K := by
    rw [hK]
    exact mul_pos (pow_pos (one_pos.trans_le B1) _) (by positivity)
  have length_singles : ∀ (κ : ℝ → ℝ) (P : List Look) (s : ℝ), (singles κ s P).length = P.length := by
    intro κ P
    induction P with
    | nil => exact fun _ ↦ rfl
    | cons r P ih => exact fun s ↦ congrArg (· + 1) (ih (s + r.wait))
  -- a bound for the second moments of all looks
  have tails : ∃ V : ℝ, 0 ≤ V ∧ ∀ (W : ℝ), 0 < W → ∀ η > 0, ∀ e ∈ singles (plateau W) 0 P,
      ∃ R₁ : ℝ, ∀ R ≥ R₁, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ [NeZero N], Even N →
        1 - ringMean N (Finsupp.single 1 1) R [e] ≤ V / W ^ 2 + η := by
    have h1 : ∀ (P' : List Look) (s : ℝ), 0 ≤ s → (∀ r ∈ P', 0 ≤ r.wait) →
        (∀ r ∈ P', ∀ R, 1 ≤ R → |((r.site R : ℤ) : ℝ)| ≤ A * R ^ 2) →
        ∃ V : ℝ, 0 ≤ V ∧ ∀ (W : ℝ), 0 < W → ∀ η > 0, ∀ e ∈ singles (plateau W) s P',
          ∃ R₁ : ℝ, ∀ R ≥ R₁, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ [NeZero N], Even N →
            1 - ringMean N (Finsupp.single 1 1) R [e] ≤ V / W ^ 2 + η := by
      intro P'
      induction P' with
      | nil => exact fun _ _ _ _ ↦ ⟨0, le_rfl, fun _ _ _ _ e he ↦ absurd he List.not_mem_nil⟩
      | cons r P' ih =>
        intro s hs w hA'
        have s1 : 0 ≤ s + r.wait := add_nonneg hs (w r List.mem_cons_self)
        obtain ⟨V₁, V0, h2⟩ := ih (s + r.wait) s1 (fun r' h ↦ w r' (List.mem_cons_of_mem r h))
          fun r' h ↦ hA' r' (List.mem_cons_of_mem r h)
        obtain ⟨V₂, V0', R₁, -, h3⟩ := exists_growth_tail s1 (hA' r List.mem_cons_self)
        refine ⟨V₁ + V₂, add_nonneg V0 V0', fun W hW η hη e he ↦ ?_⟩
        have W2 : 0 < W ^ 2 := pow_pos hW 2
        rcases List.mem_cons.1 he with rfl | he
        · refine ⟨R₁, fun R hR ↦ ?_⟩
          obtain ⟨N₀, h4⟩ := h3 W (plateau W) hW (plateau_mem W) (plateau_near hW) η hη R hR
          refine ⟨N₀, fun N hN _ heN ↦ (h4 N hN heN).trans ?_⟩
          have h5 : V₂ / W ^ 2 ≤ (V₁ + V₂) / W ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) W2.le
          linarith
        · obtain ⟨R₂, h4⟩ := h2 W hW η hη e he
          refine ⟨R₂, fun R hR ↦ ?_⟩
          obtain ⟨N₀, h5⟩ := h4 R hR
          refine ⟨N₀, fun N hN _ heN ↦ (h5 N hN heN).trans ?_⟩
          have h6 : V₁ / W ^ 2 ≤ (V₁ + V₂) / W ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) W2.le
          linarith
    exact h1 P 0 le_rfl (fun r hr ↦ (hP r hr).wait_nonneg) hA
  obtain ⟨V, V0, tail⟩ := tails
  -- the height where the functions are cut off
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ε / (12 * K) := ⟨_, rfl⟩
  have η0 : 0 < η := by
    rw [hη]
    positivity
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = max 1 (V / η) := ⟨_, rfl⟩
  have W1 : 1 ≤ W := by
    rw [hW]
    exact le_max_left _ _
  have W0 : 0 < W := one_pos.trans_le W1
  have VW : V / W ^ 2 ≤ η := by
    have h1 : V / η ≤ W := by
      rw [hW]
      exact le_max_right _ _
    have h2 := (div_le_iff₀ η0).1 h1
    have h3 : W ≤ W ^ 2 := by
      rw [sq]
      exact le_mul_of_one_le_left W0.le W1
    exact (div_le_iff₀ (pow_pos W0 2)).2
      ((h2.trans (mul_le_mul_of_nonneg_right h3 η0.le)).trans (le_of_eq (mul_comm _ _)))
  -- the functions with bounded support
  obtain ⟨A', hA'⟩ : ∃ A', A' = max (max A 1) (2 * W) := ⟨_, rfl⟩
  have A1 : 1 ≤ A' := by
    rw [hA']
    exact (le_max_right A 1).trans (le_max_left _ _)
  have A2 : A ≤ A' := by
    rw [hA']
    exact (le_max_left A 1).trans (le_max_left _ _)
  have A3 : 2 * W ≤ A' := by
    rw [hA']
    exact le_max_right _ _
  obtain ⟨Λ', hΛ'⟩ : ∃ Λ', Λ' = |Λ| + B' * (1 / W) := ⟨_, rfl⟩
  have B0 : 0 < B' := one_pos.trans_le B1
  have Λ0 : 0 < Λ' := by
    rw [hΛ']
    positivity
  have Λ1 : 1 / W ≤ Λ' := by
    have h1 : 1 * (1 / W) ≤ B' * (1 / W) := mul_le_mul_of_nonneg_right B1 (by positivity)
    rw [hΛ']
    linarith [abs_nonneg Λ]
  have fits : ∀ r ∈ cutLooks (plateau W) P, r.Fits A' Λ' := by
    intro r hr
    obtain ⟨r', h1, rfl⟩ := List.mem_map.1 hr
    refine ⟨(hP r' h1).wait_nonneg, fun R hR ↦ (hA r' h1 R hR).trans
      (mul_le_mul_of_nonneg_right A2 (sq_nonneg R)), fun u v ↦ ?_, fun u hu ↦ ?_⟩
    · change |r'.test u * plateau W u - r'.test v * plateau W v| ≤ Λ' * |u - v|
      have e : r'.test u * plateau W u - r'.test v * plateau W v =
          (r'.test u - r'.test v) * plateau W u + r'.test v * (plateau W u - plateau W v) := by ring
      have h2 : |r'.test u - r'.test v| ≤ |Λ| * |u - v| := ((hP r' h1).lipschitz u v).trans
        (mul_le_mul_of_nonneg_right (le_abs_self Λ) (abs_nonneg _))
      have h3 := mul_le_mul ((bound r' h1).2 v) (plateau_lipschitz W0 u v) (abs_nonneg _) B0.le
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (plateau_mem W u).1, hΛ']
      have h4 := (mul_le_of_le_one_right (abs_nonneg (r'.test u - r'.test v)) (plateau_mem W u).2).trans h2
      linarith
    · change r'.test u * plateau W u = 0
      rw [plateau_zero W0 (A3.trans hu), mul_zero]
  obtain ⟨R₁, h1, main⟩ := ring_means_agree U A1 Λ0 fits (half_pos hε)
  -- the single looks
  have fit1 : ∀ e ∈ singles (plateau W) 0 P, ∀ r ∈ [e], r.Fits A' Λ' := by
    intro e he r hr
    rw [List.mem_singleton.1 hr]
    obtain ⟨h2, h3, r', h4, h5⟩ := mem_singles le_rfl (fun r hr ↦ (hP r hr).wait_nonneg) e he
    refine ⟨h2, fun R hR ↦ ?_, fun u v ↦ ?_, fun u hu ↦ ?_⟩
    · rw [h5]
      exact (hA r' h4 R hR).trans (mul_le_mul_of_nonneg_right A2 (sq_nonneg R))
    · rw [h3]
      exact (plateau_lipschitz W0 u v).trans (mul_le_mul_of_nonneg_right Λ1 (abs_nonneg _))
    · rw [h3]
      exact plateau_zero W0 (A3.trans hu)
  obtain ⟨R₂, single⟩ := list_eventually (Q := fun e R N ↦ ∀ [NeZero N], Even N →
      1 - ringMean N (Finsupp.single 1 1) R [e] ≤ V / W ^ 2 + η ∧
        |meanOf N (windowRings N U.K) R [e] - ringMean N (Finsupp.single 1 1) R [e]| ≤ η)
    (singles (plateau W) 0 P) (fun e he ↦ by
      obtain ⟨R₃, h2⟩ := tail W W0 η η0 e he
      obtain ⟨R₄, -, h3⟩ := ring_means_agree U A1 Λ0 (fit1 e he) η0
      refine ⟨max R₃ R₄, fun R hR ↦ ?_⟩
      obtain ⟨N₁, h4⟩ := h2 R ((le_max_left _ _).trans hR)
      obtain ⟨N₂, h5⟩ := h3 R ((le_max_right _ _).trans hR)
      exact ⟨max N₁ N₂, fun N hN _ heN ↦ ⟨h4 N ((le_max_left _ _).trans hN) heN,
        h5 N ((le_max_right _ _).trans hN) heN⟩⟩)
  refine ⟨max R₁ R₂, h1.trans (le_max_left _ _), fun R hR ↦ ?_⟩
  have R1 : 1 ≤ R := (h1.trans (le_max_left _ _)).trans hR
  have R0 : 0 ≤ R := zero_le_one.trans R1
  obtain ⟨N₁, h2⟩ := main R ((le_max_left _ _).trans hR)
  obtain ⟨N₂, h3⟩ := single R ((le_max_right _ _).trans hR)
  refine ⟨max N₁ N₂, fun N _ hN heN ↦ ?_⟩
  have m0 := h2 N ((le_max_left _ _).trans hN) heN
  have small : ∀ e ∈ singles (plateau W) 0 P,
      1 - ringMean N (Finsupp.single 1 1) R [e] ≤ V / W ^ 2 + η ∧
        |meanOf N (windowRings N U.K) R [e] - ringMean N (Finsupp.single 1 1) R [e]| ≤ η :=
    fun e he ↦ h3 N ((le_max_right _ _).trans hN) e he heN
  have cutBound : ∀ (I : Type) [Fintype I] (Q : Rings (RingHeight N) I), Q.Nonneg →
      (∀ e ∈ singles (plateau W) 0 P, 1 - meanOf N Q R [e] ≤ 2 * η + η) →
        |meanOf N Q R P - meanOf N Q R (cutLooks (plateau W) P)| ≤ ε / 4 := by
    intro I _ Q hQ h4
    refine (abs_meanOf_cut_le heN hQ B1 (plateau_mem W) R0 bound).trans ?_
    have h5 : ((singles (plateau W) 0 P).map fun e ↦ 1 - meanOf N Q R [e]).sum ≤
        P.length * (3 * η) := by
      have h6 := List.sum_le_card_nsmul ((singles (plateau W) 0 P).map fun e ↦ 1 - meanOf N Q R [e])
        (3 * η) fun y hy ↦ by
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
          linarith [h4 e he]
      rwa [List.length_map, length_singles, nsmul_eq_mul] at h6
    have h7 : (P.length : ℝ) * (3 * η) ≤ (P.length + 1) * (3 * η) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h8 := mul_le_mul_of_nonneg_left (h5.trans h7) (pow_nonneg B0.le P.length)
    refine h8.trans (le_of_eq ?_)
    have e1 : ε / (12 * K) * (12 * K) = ε := div_mul_cancel₀ _ (by positivity)
    rw [← hη] at e1
    have e2 : B' ^ P.length * ((P.length + 1) * (3 * η)) = 3 * (η * K) := by
      rw [hK]
      ring
    rw [e2]
    linarith
  have c1 := cutBound _ (windowRings N U.K) (windowRings_nonneg_of U.nonneg) fun e he ↦ by
    obtain ⟨g1, g2⟩ := small e he
    linarith [(abs_le.1 g2).1]
  have c2 : |ringMean N (Finsupp.single 1 1) R P -
      ringMean N (Finsupp.single 1 1) R (cutLooks (plateau W) P)| ≤ ε / 4 :=
    cutBound _ (exclusionRings N (Finsupp.single 1 1)) (exclusionRings_nonneg single_nonneg)
      fun e he ↦ by
        change 1 - ringMean N (Finsupp.single 1 1) R [e] ≤ 2 * η + η
        linarith [(small e he).1]
  -- the three parts
  have c1' := abs_le.1 c1
  have c2' := abs_le.1 c2
  have m0' := abs_le.1 m0
  exact abs_le.2 ⟨by linarith [c1'.1, c2'.2, m0'.1], by linarith [c1'.2, c2'.1, m0'.2]⟩

/-- The comparison with growth for a window rule. -/
theorem exists_line_meanK {m : ℕ} {K : Matrix (Steps m) (Steps m) ℝ} (hq : ∀ s t, 0 ≤ K s t) {B : ℝ} {P : List Look}
    (hP : ∀ r ∈ P, 0 ≤ r.wait ∧ ∀ u, |r.test u| ≤ B) {R : ℝ} (hR : 0 ≤ R) :
    ∃ y : ℝ, ∀ ε > 0, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N → |meanOf N (windowRings N K) R P - y| ≤ ε := by
  rcases P with _ | ⟨r, P⟩
  · refine ⟨1, fun ε hε ↦ ⟨0, fun N _ _ he ↦ ?_⟩⟩
    have e : meanOf N (windowRings N K) R [] = 1 := by
      change (shapes N)⁻¹ * ∑' h : RingHeight N, (if h.1 0 = 0 then (1 : ℝ) else 0) = 1
      rw [tsum_shapes, inv_mul_cancel₀ (shapes_pos he).ne']
    rw [e, sub_self, abs_zero]
    exact hε.le
  obtain ⟨S, hS⟩ : ∃ S : Finset ℤ, S = insert 0 ((r :: P).map fun r ↦ r.site R).toFinset := ⟨_, rfl⟩
  have S0 : 0 ∈ S := by
    rw [hS]
    exact mem_insert_self _ _
  have sites : ∀ r' ∈ r :: P, r'.site R ∈ S := fun r' h ↦ by
    rw [hS]
    exact mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2 ⟨r', h, rfl⟩))
  have w := (hP r List.mem_cons_self).1
  obtain ⟨l, G, h1, h2, h3⟩ := exists_linksG hR P r (0 + r.wait) fun r' h ↦ ⟨hP r' h, sites r' h⟩
  obtain ⟨F, hF⟩ : ∃ F : Front → ℝ, ∀ f, F f = if f 0 = 0 then 1 else 0 := ⟨_, fun _ ↦ rfl⟩
  have F1 : ∀ f, |F f| ≤ max B 1 := by
    intro f
    rw [hF]
    split_ifs
    · rw [abs_one]
      exact le_max_right _ _
    · rw [abs_zero]
      exact zero_le_one.trans (le_max_right _ _)
  have wide : ∀ {E : Front → ℝ}, (∀ f, |E f| ≤ B) ∧ Sees S E → (∀ f, |E f| ≤ max B 1) ∧ Sees S E :=
    fun h ↦ ⟨fun f ↦ (h.1 f).trans (le_max_left _ _), h.2⟩
  obtain ⟨y, hy⟩ := window_converges (K := K) hq S 0 (max B 1) F G (r.wait * R ^ 3) l (fun E hE ↦ by
      rcases List.mem_cons.1 hE with rfl | hE
      · exact ⟨F1, fun f g e ↦ by rw [hF, hF, e 0 S0]⟩
      rcases List.mem_cons.1 hE with rfl | hE
      · exact wide h1
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hE
        exact wide (h2 g hg).1)
    (fun f hf ↦ by
      have h0 : f 0 ≠ 0 := fun a ↦ by
        rw [a, Int.cast_zero, abs_zero] at hf
        exact lt_irrefl _ hf
      rw [hF, if_neg h0])
    (mul_nonneg w (pow_nonneg hR 3)) fun g hg ↦ (h2 g hg).2
  refine ⟨y, fun ε hε ↦ ?_⟩
  obtain ⟨N₀, h4⟩ := hy ε hε
  refine ⟨N₀, fun N _ hN he ↦ ?_⟩
  have h5 := h4 N hN he
  have e : ∀ h : RingHeight N, Sign.chain (windowRings N K).gen (pull N ((F, r.wait * R ^ 3) :: l))
      (fun h ↦ G (unroll h)) h =
        if h.1 0 = 0 then (windowRings N K).later (plan N R 0 (r :: P)) 1 h else 0 := by
    intro h
    have h6 := Rings.chain_cons (R := windowRings N K) (G := fun h : RingHeight N ↦ G (unroll h))
      (Rings.tame_of_bounded fun h ↦ h1.1 (unroll h))
      (fun h : RingHeight N ↦ F (unroll h), r.wait * R ^ 3) (pull N l) (fun e he ↦ by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 he
        exact ⟨B, fun h ↦ (h2 g hg).1.1 (unroll h)⟩) h
    have h7 : Sign.chain (windowRings N K).gen (pull N l) (fun h ↦ G (unroll h)) =
        fun g ↦ r.value R (0 + r.wait) (unroll g) *
          (windowRings N K).later (plan N R (0 + r.wait) P) 1 g := funext (h3 N _ (windowRings N K))
    rw [h7] at h6
    refine Eq.trans h6 ?_
    change F (unroll h) * (windowRings N K).later (plan N R 0 (r :: P)) 1 h = _
    rw [hF, unroll_zero]
    split_ifs
    · rw [one_mul]
    · rw [zero_mul]
  rw [tsum_congr e] at h5
  exact h5

/-- The mean of a product of looks on the line for a window rule. -/
noncomputable def lineOf {m : ℕ} (K : Matrix (Steps m) (Steps m) ℝ) (R : ℝ) (P : List Look) : ℝ :=
  limUnder atTop fun M : ℕ ↦
    haveI : NeZero (2 * M + 2) := ⟨by omega⟩
    meanOf (2 * M + 2) (windowRings (2 * M + 2) K) R P

/-- The comparison with growth for a window rule. -/
theorem lineOf_spec {m : ℕ} {K : Matrix (Steps m) (Steps m) ℝ} (hq : ∀ s t, 0 ≤ K s t) {B : ℝ} {P : List Look}
    (hP : ∀ r ∈ P, 0 ≤ r.wait ∧ ∀ u, |r.test u| ≤ B) {R : ℝ} (hR : 0 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N → |meanOf N (windowRings N K) R P - lineOf K R P| ≤ ε := by
  obtain ⟨y, hy⟩ := exists_line_meanK hq hP hR
  have e : lineOf K R P = y := by
    refine Tendsto.limUnder_eq (Metric.tendsto_atTop.2 fun δ hδ ↦ ?_)
    obtain ⟨N₀, h⟩ := hy (δ / 2) (half_pos hδ)
    refine ⟨N₀, fun M hM ↦ ?_⟩
    haveI : NeZero (2 * M + 2) := ⟨by omega⟩
    rw [Real.dist_eq]
    exact (h (2 * M + 2) (by omega) ⟨M + 1, by omega⟩).trans_lt (half_lt_self hδ)
  rw [e]
  exact hy ε hε

/-- The comparison with growth for a window rule. -/
theorem late_heights_agree {μ m : ℕ} (U : WindowRule μ m) {A B Λ : ℝ} {P : List Look} (hP : ∀ r ∈ P, r.Tame B Λ)
    (hA : ∀ r ∈ P, ∀ R, 1 ≤ R → |((r.site R : ℤ) : ℝ)| ≤ A * R ^ 2) :
    Tendsto (fun R ↦ lineOf U.K R P - lineProduct (Finsupp.single 1 1) R P)
      atTop (𝓝 0) := by
  have hP' : ∀ r ∈ P, 0 ≤ r.wait ∧ ∀ u, |r.test u| ≤ B := fun r h ↦
    ⟨(hP r h).wait_nonneg, (hP r h).bound⟩
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨R₀, h1, h2⟩ := ring_heights_agree U hP hA (by positivity : 0 < ε / 4)
  refine ⟨R₀, fun R hR ↦ ?_⟩
  have R0 : 0 ≤ R := zero_le_one.trans (h1.trans hR)
  obtain ⟨N₁, h3⟩ := h2 R hR
  obtain ⟨N₂, h4⟩ := lineOf_spec U.nonneg hP' R0 (by positivity : 0 < ε / 4)
  obtain ⟨N₃, h5⟩ := lineProduct_spec (q := Finsupp.single 1 1) single_nonneg hP' R0
    (by positivity : 0 < ε / 4)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 * (N₁ + N₂ + N₃ + 1) := ⟨_, rfl⟩
  haveI : NeZero N := ⟨by omega⟩
  have he : Even N := ⟨N₁ + N₂ + N₃ + 1, by omega⟩
  have a1 := abs_le.1 (h3 N (by omega) he)
  have a2 := abs_le.1 (h4 N (by omega) he)
  have a3 := abs_le.1 (h5 N (by omega) he)
  rw [Real.dist_eq, sub_zero]
  exact abs_lt.2 ⟨by linarith [a1.1, a2.2, a3.1], by linarith [a1.2, a2.1, a3.2]⟩

/-- The comparison with growth for a window rule. -/
theorem late_limit {μ m : ℕ} (U : WindowRule μ m) {A B Λ : ℝ} {P : List Look} (hP : ∀ r ∈ P, r.Tame B Λ)
    (hA : ∀ r ∈ P, ∀ R, 1 ≤ R → |((r.site R : ℤ) : ℝ)| ≤ A * R ^ 2) {y : ℝ}
    (hy : Tendsto (fun R ↦ lineProduct (Finsupp.single 1 1) R P) atTop (𝓝 y)) :
    Tendsto (fun R ↦ lineOf U.K R P) atTop (𝓝 y) := by
  have h := (late_heights_agree U hP hA).add hy
  rw [zero_add] at h
  exact h.congr fun R ↦ sub_add_cancel _ _


end FiniteRangeExclusion.Growth.Window.Local
