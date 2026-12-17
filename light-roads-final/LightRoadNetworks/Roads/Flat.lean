/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LightRoadNetworks.Roads.Place
public import LightRoadNetworks.Crowded.Directions
public import LightRoadNetworks.Report
/-!
# Places that are not crowded

If a place is not crowded, then the set `P` near `q` is covered by few small balls, and each of them meets few boxes of each
direction. If `P` is also near a line, then few directions occur. So the number of road boxes is bounded by the flatness
`beta`. The exponent `d - 1 ≥ 2` of the number of directions is what allows the square of `beta`.
-/

@[expose] public section

open Metric Set

namespace LightRoadNetworks

variable {d : ℕ}

#report in /-- A unit vector has a coordinate that is not small. -/
theorem exists_large_coord {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) : ∃ i, 1 / (8 * d) ≤ |w i| := by
  by_contra hcon
  have h1 : ∀ i, |w i| ≤ 1 / (8 * d) := fun i ↦ (not_le.1 fun h ↦ hcon ⟨i, h⟩).le
  have h2 := dist_le_sum_coord w 0
  rw [dist_zero_right, hw] at h2
  have h3 : ∑ i, |w i - (0 : EuclideanSpace ℝ (Fin d)) i| ≤ d * (1 / (8 * d)) := by
    refine (Finset.sum_le_card_nsmul _ _ (1 / (8 * (d : ℝ))) fun i _ ↦ ?_).trans (le_of_eq ?_)
    · rw [PiLp.zero_apply, sub_zero]
      exact h1 i
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h4 : (d : ℝ) * (1 / (8 * d)) ≤ 1 / 8 := by
    by_cases hd : (d : ℝ) = 0
    · rw [hd, zero_mul]
      norm_num
    · have h5 : (d : ℝ) * (1 / (8 * d)) = d / d * (1 / 8) := by ring
      rw [h5, div_self hd, one_mul]
  linarith

#report in /-- **Directions near a given vector.** -/
theorem card_near_le (V : Finset (EuclideanSpace ℝ (Fin d))) (hV : ∀ w ∈ V, ‖w‖ = 1) {φ : ℝ} (hφ : 0 < φ)
    (hsep : Sep V φ) (v : EuclideanSpace ℝ (Fin d)) {ψ : ℝ} (hψ : 0 ≤ ψ) :
    ((V.filter fun w ↦ dist w v ≤ ψ).card : ℝ) ≤ 2 * d * (2 ^ d * (10 * d ^ 2 * ψ / φ + 1) ^ (d - 1)) := by
  classical
  let sg : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hsg : ∀ b, |sg b| = 1 := by
    intro b
    cases b
    · change |(-1 : ℝ)| = 1
      rw [abs_neg, abs_one]
    · change |(1 : ℝ)| = 1
      exact abs_one
  have h1 : (V.filter fun w ↦ dist w v ≤ ψ) ⊆ (Finset.univ : Finset (Fin d × Bool)).biUnion fun r ↦
      (V.filter fun w ↦ dist w v ≤ ψ).filter fun w ↦ 1 / (8 * d) ≤ sg r.2 * w r.1 := by
    intro w hw
    obtain ⟨i, hi⟩ := exists_large_coord (hV w (Finset.mem_filter.1 hw).1)
    rcases le_abs.1 hi with h | h
    · refine Finset.mem_biUnion.2 ⟨(i, true), Finset.mem_univ _, Finset.mem_filter.2 ⟨hw, ?_⟩⟩
      change 1 / (8 * (d : ℝ)) ≤ 1 * w i
      rwa [one_mul]
    · refine Finset.mem_biUnion.2 ⟨(i, false), Finset.mem_univ _, Finset.mem_filter.2 ⟨hw, ?_⟩⟩
      change 1 / (8 * (d : ℝ)) ≤ -1 * w i
      rwa [neg_one_mul]
  have h2 : ∀ r : Fin d × Bool, ((((V.filter fun w ↦ dist w v ≤ ψ).filter fun w ↦ 1 / (8 * d) ≤ sg r.2 * w r.1).card : ℕ) : ℝ)
      ≤ 2 ^ d * (10 * d ^ 2 * ψ / φ + 1) ^ (d - 1) := by
    intro r
    have hmem : ∀ w ∈ (V.filter fun w ↦ dist w v ≤ ψ).filter fun w ↦ 1 / (8 * d) ≤ sg r.2 * w r.1,
        w ∈ V ∧ dist w v ≤ ψ ∧ 1 / (8 * d) ≤ sg r.2 * w r.1 := fun w hw ↦
      ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).1, (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).2,
        (Finset.mem_filter.1 hw).2⟩
    exact card_directions_le _ (fun w hw ↦ hV w (hmem w hw).1) hφ
      (fun w hw w' hw' ↦ hsep w (hmem w hw).1 w' (hmem w' hw').1) r.1 (hsg r.2) (fun w hw ↦ (hmem w hw).2.2) v hψ
      (fun w hw i ↦ (abs_coord_sub_le w v i).trans (hmem w hw).2.1)
  have h3 : ((V.filter fun w ↦ dist w v ≤ ψ).card : ℝ) ≤ ∑ r : Fin d × Bool,
      ((((V.filter fun w ↦ dist w v ≤ ψ).filter fun w ↦ 1 / (8 * d) ≤ sg r.2 * w r.1).card : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_le_card h1).trans Finset.card_biUnion_le
  refine h3.trans ((Finset.sum_le_card_nsmul _ _ _ fun r _ ↦ h2 r).trans (le_of_eq ?_))
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  ring

#report in /-- **Two far points near a line.** The direction from one to the other is near one of the two directions of the line. -/
theorem direction_near {p v a b : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {t t' r D : ℝ} (hD : 0 < D)
    (ha : dist a (p + t • v) ≤ r * D) (hb : dist b (p + t' • v) ≤ r * D) (hab : D ≤ dist a b) :
    dist ((dist a b)⁻¹ • (b - a)) v ≤ 4 * r ∨ dist ((dist a b)⁻¹ • (b - a)) (-v) ≤ 4 * r := by
  have hδ : 0 < dist a b := hD.trans_le hab
  have hr : 0 ≤ r := by
    have h := dist_nonneg.trans ha
    by_contra hr
    linarith [mul_neg_of_neg_of_pos (not_le.1 hr) hD]
  have h1 : ‖(b - a) - (t' - t) • v‖ ≤ 2 * (r * D) := by
    have h2 : (b - a) - (t' - t) • v = (b - (p + t' • v)) - (a - (p + t • v)) := by
      rw [sub_smul]
      abel
    rw [h2]
    rw [dist_eq_norm] at ha hb
    exact (norm_sub_le _ _).trans (by linarith)
  have h2 : |(|t' - t|) - dist a b| ≤ 2 * (r * D) := by
    have h3 := abs_norm_sub_norm_le ((t' - t) • v) (b - a)
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, ← dist_eq_norm b a, dist_comm b a, norm_sub_rev] at h3
    exact h3.trans h1
  have key : ∀ v' : EuclideanSpace ℝ (Fin d), ‖(b - a) - dist a b • v'‖ ≤ 4 * (r * D) →
      dist ((dist a b)⁻¹ • (b - a)) v' ≤ 4 * r := by
    intro v' h3
    have h4 : (dist a b)⁻¹ • (b - a) - v' = (dist a b)⁻¹ • ((b - a) - dist a b • v') := by
      rw [smul_sub (dist a b)⁻¹ (b - a) (dist a b • v'), smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
    rw [dist_eq_norm, h4, norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, inv_mul_le_iff₀ hδ]
    refine h3.trans ?_
    have h5 := mul_le_mul_of_nonneg_right hab (show 0 ≤ 4 * r by linarith)
    linarith
  rcases le_total 0 (t' - t) with h3 | h3
  · left
    refine key v ?_
    have h4 : (b - a) - dist a b • v = ((b - a) - (t' - t) • v) + ((t' - t) - dist a b) • v := by
      rw [sub_smul (t' - t)]
      abel
    rw [abs_of_nonneg h3] at h2
    rw [h4]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
    linarith
  · right
    refine key (-v) ?_
    have h4 : (b - a) - dist a b • (-v) = ((b - a) - (t' - t) • v) - (-(t' - t) - dist a b) • v := by
      rw [sub_smul (-(t' - t)), neg_smul, smul_neg]
      abel
    rw [abs_of_nonpos h3] at h2
    rw [h4]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
    linarith

section Beta

variable (Γ : Set (EuclideanSpace ℝ (Fin d))) (q : EuclideanSpace ℝ (Fin d))

#report in theorem beta_nonneg' (r D : ℝ) : 0 ≤ beta Γ q r D := Real.sInf_nonneg fun _ hb ↦ hb.1

#report in /-- The number `beta` is at most the radius of the ball, in units of the scale. -/
theorem beta_le (o : Fin d) {A D : ℝ} (hA : 0 ≤ A) : beta Γ q (A * D) D ≤ A := by
  refine csInf_le ⟨0, fun _ hb ↦ hb.1⟩ ⟨hA, q, EuclideanSpace.single o 1, ?_, fun x hx ↦ ⟨0, ?_⟩⟩
  · rw [PiLp.norm_single, norm_one]
  · rw [zero_smul, add_zero]
    exact mem_closedBall.1 hx.2

#report in /-- There is a line that is almost as good as `beta` says. -/
theorem exists_line (o : Fin d) {A D b : ℝ} (hA : 0 ≤ A) (hb : beta Γ q (A * D) D < b) :
    ∃ p v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧ ∃ r, 0 ≤ r ∧ r < b ∧
      ∀ x ∈ Γ ∩ closedBall q (A * D), ∃ t : ℝ, dist x (p + t • v) ≤ r * D := by
  obtain ⟨r, ⟨hr, p, v, hv, h⟩, hrb⟩ := exists_lt_of_csInf_lt (⟨A, hA, q, EuclideanSpace.single o 1, by
    rw [PiLp.norm_single, norm_one], fun x hx ↦ ⟨0, by
      rw [zero_smul, add_zero]
      exact mem_closedBall.1 hx.2⟩⟩ : {b : ℝ | 0 ≤ b ∧ ∃ p v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧
        ∀ x ∈ Γ ∩ closedBall q (A * D), ∃ t : ℝ, dist x (p + t • v) ≤ b * D}.Nonempty) hb
  exact ⟨p, v, hv, r, hr, hrb, h⟩

end Beta

#report in /-- The inequality between the number of directions and the square of `beta`, for `d = m + 3`. -/
theorem directions_le_sq (m : ℕ) {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1000) :
    φ⁻¹ * (1 + β / φ) ^ (m + 2) ≤ 2 ^ (m + 2) * 1000 ^ m * (φ⁻¹ + β ^ 2 * (φ ^ (m + 3))⁻¹) := by
  have h0 : (0 : ℝ) < 2 ^ (m + 2) := by positivity
  have h1 : (1 : ℝ) ≤ 1000 ^ m := one_le_pow₀ (by norm_num)
  have h2 : 0 < φ⁻¹ := inv_pos.2 hφ
  have h3 : 0 ≤ β ^ 2 * (φ ^ (m + 3))⁻¹ := by positivity
  rcases le_total β φ with h | h
  · have h4 : (1 + β / φ) ^ (m + 2) ≤ 2 ^ (m + 2) := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have h5 := (div_le_one hφ).2 h
      linarith
    calc φ⁻¹ * (1 + β / φ) ^ (m + 2) ≤ φ⁻¹ * 2 ^ (m + 2) := mul_le_mul_of_nonneg_left h4 h2.le
      _ = 2 ^ (m + 2) * 1 * (φ⁻¹ + 0) := by ring
      _ ≤ 2 ^ (m + 2) * 1000 ^ m * (φ⁻¹ + β ^ 2 * (φ ^ (m + 3))⁻¹) := by gcongr
  · have h4 : (1 + β / φ) ^ (m + 2) ≤ (2 * (β / φ)) ^ (m + 2) := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have h5 := (one_le_div hφ).2 h
      linarith
    have h6 : β ^ m ≤ 1000 ^ m := pow_le_pow_left₀ hβ hβ1 m
    have h7 : (φ ^ (m + 3))⁻¹ = φ⁻¹ * (φ ^ (m + 2))⁻¹ := by
      rw [pow_succ φ (m + 2), mul_inv, mul_comm]
    calc φ⁻¹ * (1 + β / φ) ^ (m + 2) ≤ φ⁻¹ * (2 * (β / φ)) ^ (m + 2) := mul_le_mul_of_nonneg_left h4 h2.le
      _ = 2 ^ (m + 2) * β ^ m * (0 + β ^ 2 * (φ ^ (m + 3))⁻¹) := by
          rw [mul_pow, div_pow, pow_add β m 2, h7, div_eq_mul_inv]
          ring
      _ ≤ 2 ^ (m + 2) * 1000 ^ m * (φ⁻¹ + β ^ 2 * (φ ^ (m + 3))⁻¹) := by gcongr

#report in /-- **Places that are not crowded.** -/
theorem exists_flat_bound (hd : 3 ≤ d) (o : Fin d) {C₀ : ℝ} (hC₀ : 0 < C₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Finset (EuclideanSpace ℝ (Fin d))) (N : ℤ → Finset (EuclideanSpace ℝ (Fin d))), IsNet P N →
    ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ Γ →
    ∀ (h φ : ℝ) (x : ℤ × EuclideanSpace ℝ (Fin d)) (k : ℕ), 0 < h → h ≤ 2 ^ x.1 → 0 < φ → φ ≤ 1 →
    2 * (2 : ℝ) ^ (x.1 - k) ≤ φ * h → φ * h < 4 * 2 ^ (x.1 - k) →
    ∀ V : Finset (EuclideanSpace ℝ (Fin d)), (∀ w ∈ V, ‖w‖ = 1) → Sep V φ →
    ∀ frame : EuclideanSpace ℝ (Fin d) → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
    (∀ w, ‖w‖ = 1 → frame w o = w) → ¬ Crowded N C₀ k x →
    h * ((roadBoxes P V frame o φ h (φ * h) (2 ^ x.1) x.2).ncard : ℝ) ≤
      C * (2 ^ x.1 * (φ⁻¹ + beta Γ x.2 (1000 * 2 ^ x.1) (2 ^ x.1) ^ 2 * (φ ^ d)⁻¹)) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 3 := ⟨d - 3, (Nat.sub_add_cancel hd).symm⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ((m + 3 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := by
    rw [hn]
    exact Nat.cast_nonneg _
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 50 * n ^ 2 + 1 := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by
    rw [hG]
    positivity
  refine ⟨4 * C₀ * 6 ^ (m + 3) * (4 * n * 2 ^ (m + 3) * G ^ (m + 2)) * (2 ^ (m + 2) * 1000 ^ m), by positivity, ?_⟩
  intro P N hN Γ hPΓ h φ x k hh hhD hφ hφ1 hk hk' V hV hVs frame hframe hcr
  obtain ⟨j, q⟩ := x
  simp only at hhD hk hk' ⊢
  have hD : (0 : ℝ) < 2 ^ j := by positivity
  have hs : 0 < φ * h := mul_pos hφ hh
  have hsh : φ * h ≤ h := by
    have h1 := mul_le_mul_of_nonneg_right hφ1 hh.le
    rwa [one_mul] at h1
  obtain ⟨β, hβ⟩ : ∃ β, β = beta Γ q (1000 * 2 ^ j) (2 ^ j) := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by
    rw [hβ]
    exact beta_nonneg' Γ q _ _
  have hβ1 : β ≤ 1000 := by
    rw [hβ]
    exact beta_le Γ q o (by norm_num)
  obtain ⟨p, v, hv, r, hr0, hr, hline⟩ := exists_line Γ q o (A := 1000) (D := 2 ^ j) (b := β + φ) (by norm_num) (by
    rw [← hβ]
    linarith)
  rw [← hβ]
  have hψ : 0 ≤ 4 * r + φ := by linarith
  -- the directions that occur
  let W : Finset (EuclideanSpace ℝ (Fin (m + 3))) :=
    (V.filter fun w ↦ dist w v ≤ 4 * r + φ) ∪ (V.filter fun w ↦ dist w (-v) ≤ 4 * r + φ)
  have hW : (W.card : ℝ) ≤ 4 * n * 2 ^ (m + 3) * G ^ (m + 2) * (1 + β / φ) ^ (m + 2) := by
    have h1 := card_near_le V hV hφ hVs v hψ
    have h2 := card_near_le V hV hφ hVs (-v) hψ
    rw [← hn, show m + 3 - 1 = m + 2 from rfl] at h1 h2
    have h3 : (W.card : ℝ) ≤ ((V.filter fun w ↦ dist w v ≤ 4 * r + φ).card : ℝ) +
        ((V.filter fun w ↦ dist w (-v) ≤ 4 * r + φ).card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have h4 : 10 * n ^ 2 * (4 * r + φ) / φ + 1 ≤ G * (1 + β / φ) := by
      have h5 : 10 * n ^ 2 * (4 * r + φ) / φ ≤ 10 * n ^ 2 * (4 * β + 5 * φ) / φ := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hφ.le
        linarith
      have h6 : 10 * n ^ 2 * (4 * β + 5 * φ) / φ = 40 * n ^ 2 * (β / φ) + 50 * n ^ 2 := by
        have h9 : β / φ * φ = β := by rw [div_mul_eq_mul_div, div_eq_iff hφ.ne']
        rw [div_eq_iff hφ.ne']
        linear_combination (-(40 * n ^ 2)) * h9
      have h7 : 0 ≤ β / φ := div_nonneg hβ0 hφ.le
      have h8 : 0 ≤ n ^ 2 * (β / φ) := mul_nonneg (sq_nonneg n) h7
      rw [hG]
      rw [h6] at h5
      nlinarith
    have h5 : (10 * n ^ 2 * (4 * r + φ) / φ + 1) ^ (m + 2) ≤ G ^ (m + 2) * (1 + β / φ) ^ (m + 2) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h4 _
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * (2 * n * 2 ^ (m + 3)) by positivity)
    linarith
  -- the net points that cover `P` near `q`
  let Y : Finset (EuclideanSpace ℝ (Fin (m + 3))) := (N (j - k)).filter fun y ↦ dist y q ≤ 16 * 2 ^ j
  have hY : (Y.card : ℝ) * (φ * h) ≤ 4 * C₀ * 2 ^ j := by
    have h1 : ((netCount N (j - k) (j, q) : ℕ) : ℝ) * 2 ^ (j - k) ≤ C₀ * 2 ^ j := not_lt.1 hcr
    have h2 : (Y.card : ℝ) * 2 ^ (j - k) ≤ C₀ * 2 ^ j := h1
    have h3 := mul_le_mul_of_nonneg_left hk'.le (Nat.cast_nonneg Y.card : (0 : ℝ) ≤ Y.card)
    linarith
  -- the boxes near one net point
  let B : Finset (EuclideanSpace ℝ (Fin (m + 3)) × (Fin (m + 3) → ℤ)) :=
    (roadBoxes_finite P V frame o φ h (φ * h) (2 ^ j) q).toFinset
  let near : EuclideanSpace ℝ (Fin (m + 3)) → Finset (EuclideanSpace ℝ (Fin (m + 3)) × (Fin (m + 3) → ℤ)) := fun y ↦
    B.filter fun t ↦ t.1 ∈ W ∧ ∃ e, t.2 = boxIndex (frame t.1) o h (φ * h) e ∧ dist e y ≤ φ * h
  have hnear : ∀ y, ((near y).card : ℝ) ≤ W.card * 6 ^ (m + 3) := by
    intro y
    have h1 := card_dirs_index_le (near y) W (fun t ht ↦ (Finset.mem_filter.1 ht).2.1)
      (fun w ↦ boxIndex (frame w) o h (φ * h) y) (K := 1 + 1) (by norm_num) (fun t ht i ↦ by
        obtain ⟨-, e, he, hey⟩ := (Finset.mem_filter.1 ht).2
        rw [he]
        have h2 : ∀ i, |inner ℝ (frame t.1 i) (e - y)| ≤ φ * h := fun i ↦
          (abs_inner_le_norm _ i _).trans (by rwa [← dist_eq_norm])
        refine abs_index_sub_le (frame t.1) o hh hs e y (K := 1) ?_ (fun i _ ↦ ?_) i
        · rw [one_mul]
          exact (h2 o).trans hsh
        · rw [one_mul]
          exact h2 i)
    have h3 : (2 * (1 + 1) + 2 : ℝ) = 6 := by norm_num
    rwa [h3] at h1
  have hcover : B ⊆ Y.biUnion near := by
    intro t ht
    have ht' : t ∈ roadBoxes P V frame o φ h (φ * h) (2 ^ j) q := (Set.Finite.mem_toFinset _).1 ht
    obtain ⟨htV, a, ha, b, hb, haq, hbq, hab, -, htu, hbox⟩ := ht'
    have hball : ∀ e ∈ P, dist e q ≤ 4 * 2 ^ j → e ∈ Γ ∩ closedBall q (1000 * 2 ^ j) := fun e he heq ↦
      ⟨hPΓ (Finset.mem_coe.2 he), mem_closedBall.2 (by linarith)⟩
    obtain ⟨t₁, h1⟩ := hline a (hball a ha haq)
    obtain ⟨t₂, h2⟩ := hline b (hball b hb hbq)
    have htW : t.1 ∈ W := by
      rw [← dist_eq_norm] at htu
      rcases direction_near hv hD h1 h2 hab with h3 | h3
      · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨htV, ?_⟩)
        exact (dist_triangle t.1 ((dist a b)⁻¹ • (b - a)) v).trans (by linarith)
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨htV, ?_⟩)
        exact (dist_triangle t.1 ((dist a b)⁻¹ • (b - a)) (-v)).trans (by linarith)
    have hpoint : ∀ e ∈ P, dist e q ≤ 4 * 2 ^ j → t.2 = boxIndex (frame t.1) o h (φ * h) e → t ∈ Y.biUnion near := by
      intro e he heq het
      obtain ⟨y, hy, hey⟩ := hN.dense (j - k) e he
      have h3 : (2 : ℝ) ^ (j - k + 1) = 2 * 2 ^ (j - k) := by
        rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
        ring
      rw [h3] at hey
      have h4 : dist e y ≤ φ * h := hey.trans hk
      have h5 := dist_triangle_left y q e
      refine Finset.mem_biUnion.2 ⟨y, Finset.mem_filter.2 ⟨hy, by linarith⟩, Finset.mem_filter.2 ⟨ht, htW, e, het, h4⟩⟩
    rcases hbox with hbox | hbox
    · exact hpoint a ha haq hbox
    · exact hpoint b hb hbq hbox
  have hB : ((roadBoxes P V frame o φ h (φ * h) (2 ^ j) q).ncard : ℝ) ≤ Y.card * (W.card * 6 ^ (m + 3)) := by
    rw [Set.ncard_eq_toFinset_card _ (roadBoxes_finite P V frame o φ h (φ * h) (2 ^ j) q)]
    have h1 : (B.card : ℝ) ≤ ∑ y ∈ Y, ((near y).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    refine h1.trans ((Finset.sum_le_card_nsmul _ _ _ fun y _ ↦ hnear y).trans (le_of_eq ?_))
    rw [nsmul_eq_mul]
  -- the end of the computation
  have h1 := directions_le_sq m hφ hβ0 hβ1
  have h2 : h * ((roadBoxes P V frame o φ h (φ * h) (2 ^ j) q).ncard : ℝ) ≤
      φ⁻¹ * (Y.card * (φ * h)) * (W.card * 6 ^ (m + 3)) := by
    refine (mul_le_mul_of_nonneg_left hB hh.le).trans (le_of_eq ?_)
    have h5 : φ⁻¹ * φ = 1 := inv_mul_cancel₀ hφ.ne'
    linear_combination (-(h * (Y.card * (W.card * 6 ^ (m + 3))))) * h5
  refine h2.trans ?_
  have hφi : 0 ≤ φ⁻¹ := (inv_pos.2 hφ).le
  have h3 : φ⁻¹ * (Y.card * (φ * h)) * (W.card * 6 ^ (m + 3)) ≤ φ⁻¹ * (4 * C₀ * 2 ^ j) *
      (4 * n * 2 ^ (m + 3) * G ^ (m + 2) * (1 + β / φ) ^ (m + 2) * 6 ^ (m + 3)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hY hφi) (mul_le_mul_of_nonneg_right hW (by positivity)) (by positivity)
      (by positivity)
  refine h3.trans ?_
  have h4 : 0 ≤ 4 * C₀ * 6 ^ (m + 3) * (4 * n * 2 ^ (m + 3) * G ^ (m + 2)) * 2 ^ j := by positivity
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h1 h4).trans (le_of_eq ?_))
  · ring
  · ring

end LightRoadNetworks
