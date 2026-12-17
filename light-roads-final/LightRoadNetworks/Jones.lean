/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LightRoadNetworks.Count
public import LightRoadNetworks.Crofton
public import LightRoadNetworks.JonesStatement
public import LightRoadNetworks.Measure
public import LightRoadNetworks.Paths

/-!
# The theorem of Jones and Okikiolu for connected finite unions of segments

The theorem is due to P. Jones in the plane and to K. Okikiolu in all dimensions. The proof follows
Section 3 of C. J. Bishop, *The traveling salesman theorem for Jordan curves*, Adv. Math. 404
(2022).

Let `Γ` be a connected finite union of segments and `(j, q)` a place, with `D = 2 ^ j` and `4 ≤ A`.

* If `Γ` lies in the ball of radius `2 * A * D` around `q`, then `β * D` is at most the diameter of
  `Γ`. For each such scale there are only boundedly many places, and the sum over the scales is a
  geometric series (`sum_scales_le`). The diameter is at most the sum of the lengths
  (`dist_le_sum`).
* If not, then the hyperplanes that meet `Γ` in two points of this ball with distance at least `D`
  have measure at least `c * β ^ 2 * D` (`exists_large`). By `exists_card_places_le` a hyperplane
  that meets `Γ` in `N` points belongs in this way to at most `C * N` places. By
  `sum_measure_hyperplanes_le` the measures add up to at most a constant times the sum of the
  lengths.
-/

@[expose] public section

open Metric Set MeasureTheory

namespace LightRoadNetworks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For each `c < β` and each line there is a point of `Γ` with distance at most `r` from `q` and
distance more than `c * D` from the line. If `β` is positive, there is a line. -/
def Bends (Γ : Set E) (q : E) (r D β : ℝ) : Prop :=
  0 ≤ β ∧ (0 < β → ∃ v : E, ‖v‖ = 1) ∧
    ∀ c, 0 ≤ c → c < β → ∀ p v : E, ‖v‖ = 1 →
      ∃ z ∈ Γ, dist z q ≤ r ∧ ∀ t : ℝ, c * D < dist z (p + t • v)

theorem bends_beta {d : ℕ} (Γ : Set (EuclideanSpace ℝ (Fin d))) (q : EuclideanSpace ℝ (Fin d))
    {r r' : ℝ} (hr : r ≤ r') (D : ℝ) : Bends Γ q r' D (beta Γ q r D) := by
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {b : ℝ | 0 ≤ b ∧ ∃ p v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧
      ∀ x ∈ Γ ∩ closedBall q r, ∃ t : ℝ, dist x (p + t • v) ≤ b * D} := ⟨_, rfl⟩
  have hβ : beta Γ q r D = sInf S := by rw [hS, beta]
  have hS0 : ∀ b ∈ S, 0 ≤ b := by
    intro b hb
    rw [hS] at hb
    exact hb.1
  have hbdd : BddBelow S := ⟨0, fun b hb => hS0 b hb⟩
  rw [hβ]
  refine ⟨Real.sInf_nonneg hS0, fun h => ?_, fun c hc h p v hv => ?_⟩
  · by_contra! h1
    have h2 : S = ∅ := by
      refine eq_empty_of_forall_notMem fun b hb => ?_
      rw [hS] at hb
      obtain ⟨-, p, v, hv, -⟩ := hb
      exact h1 v hv
    rw [h2, Real.sInf_empty] at h
    exact lt_irrefl _ h
  · by_contra! h1
    have h2 : c ∈ S := by
      rw [hS]
      refine ⟨hc, p, v, hv, fun x hx => ?_⟩
      exact h1 x hx.1 ((mem_closedBall.1 hx.2).trans hr)
    exact absurd h (not_lt.2 (csInf_le hbdd h2))

/-- Two points of a connected union of segments have distance at most the sum of the lengths. -/
theorem dist_le_sum {n : ℕ} (a b : Fin n → E) (h : IsPreconnected (⋃ i, segment ℝ (a i) (b i)))
    {x y : E} (hx : x ∈ ⋃ i, segment ℝ (a i) (b i)) (hy : y ∈ ⋃ i, segment ℝ (a i) (b i)) :
    dist x y ≤ ∑ i, dist (a i) (b i) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ i, dist (a i) (b i) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact Finset.sum_nonneg fun i _ => dist_nonneg
  -- the images of the segments under the inner product with `x - y` cover an interval
  have h0 : Continuous fun p : E => (inner ℝ (x - y) p : ℝ) := by fun_prop
  have h1 : IsPreconnected ((fun p : E => (inner ℝ (x - y) p : ℝ)) '' ⋃ i, segment ℝ (a i) (b i)) :=
    h.image _ h0.continuousOn
  have h2 : ∀ p ∈ ⋃ i, segment ℝ (a i) (b i), (inner ℝ (x - y) p : ℝ) ∈
      (fun p : E => (inner ℝ (x - y) p : ℝ)) '' ⋃ i, segment ℝ (a i) (b i) :=
    fun p hp => ⟨p, hp, rfl⟩
  have h3 : Icc (inner ℝ (x - y) y : ℝ) (inner ℝ (x - y) x) ⊆
      ⋃ i, uIcc (inner ℝ (x - y) (a i) : ℝ) (inner ℝ (x - y) (b i)) := by
    refine (h1.Icc_subset (h2 y hy) (h2 x hx)).trans ?_
    rintro t ⟨p, hp, hpt⟩
    have hpt' : (inner ℝ (x - y) p : ℝ) = t := hpt
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    refine mem_iUnion.2 ⟨i, ?_⟩
    rw [segment_eq_image'] at hi
    obtain ⟨s, ⟨h4, h5⟩, h6⟩ := hi
    have h6' : a i + s • (b i - a i) = p := h6
    have h7 : (inner ℝ (x - y) p : ℝ) = inner ℝ (x - y) (a i) +
        s * (inner ℝ (x - y) (b i) - inner ℝ (x - y) (a i)) := by
      rw [← h6', inner_add_right, real_inner_smul_right, inner_sub_right (x - y) (b i) (a i)]
    rw [← hpt', h7]
    rcases le_total (inner ℝ (x - y) (a i) : ℝ) (inner ℝ (x - y) (b i)) with h8 | h8
    · have h9 := mul_nonneg h4 (sub_nonneg.2 h8)
      have h10 := mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h8)
      exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
    · have h9 := mul_nonneg h4 (sub_nonneg.2 h8)
      have h10 := mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h8)
      exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
  -- compare the lengths
  have h4 : ENNReal.ofReal (∑ i, ‖x - y‖ * dist (a i) (b i)) =
      ∑ i, ENNReal.ofReal (‖x - y‖ * dist (a i) (b i)) :=
    ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (norm_nonneg _) dist_nonneg
  have h5 : ENNReal.ofReal (‖x - y‖ * ‖x - y‖) ≤ ENNReal.ofReal (‖x - y‖ * M) := by
    calc ENNReal.ofReal (‖x - y‖ * ‖x - y‖)
        = volume (Icc (inner ℝ (x - y) y : ℝ) (inner ℝ (x - y) x)) := by
          rw [Real.volume_Icc, ← inner_sub_right, real_inner_self_eq_norm_mul_norm]
      _ ≤ volume (⋃ i, uIcc (inner ℝ (x - y) (a i) : ℝ) (inner ℝ (x - y) (b i))) :=
          measure_mono h3
      _ ≤ ∑ i, volume (uIcc (inner ℝ (x - y) (a i) : ℝ) (inner ℝ (x - y) (b i))) :=
          measure_iUnion_fintype_le volume _
      _ ≤ ∑ i, ENNReal.ofReal (‖x - y‖ * dist (a i) (b i)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.volume_interval, ← inner_sub_right, dist_comm (a i), dist_eq_norm (b i)]
          exact ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm _ _)
      _ = ENNReal.ofReal (‖x - y‖ * M) := by rw [← h4, ← Finset.mul_sum, ← hM]
  have h6 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg _) hM0)).1 h5
  rw [← hM, dist_eq_norm]
  rcases (norm_nonneg (x - y)).eq_or_lt with h7 | h7
  · rw [← h7]
    exact hM0
  · exact le_of_mul_le_mul_left h6 h7

/-- The inverse powers of `2` with exponents at least `j₀` add up to at most twice the largest. -/
theorem sum_two_zpow_le (J : Finset ℤ) (j₀ : ℤ) (h : ∀ j ∈ J, j₀ ≤ j) :
    ∑ j ∈ J, ((2 : ℝ) ^ j)⁻¹ ≤ 2 * ((2 : ℝ) ^ j₀)⁻¹ := by
  have h1 : ∀ j ∈ J, ((2 : ℝ) ^ j)⁻¹ = ((2 : ℝ) ^ j₀)⁻¹ * (1 / 2) ^ (j - j₀).toNat := by
    intro j hj
    obtain ⟨k, hk⟩ : ∃ k : ℕ, k = (j - j₀).toNat := ⟨_, rfl⟩
    have h2 : j = j₀ + (k : ℤ) := by
      have h3 := h j hj
      omega
    rw [← hk, h2, zpow_add₀ two_ne_zero, zpow_natCast, mul_inv, one_div, inv_pow]
  have h2 : Set.InjOn (fun j : ℤ => (j - j₀).toNat) J := by
    intro i hi j hj hij
    have h3 := h i (Finset.mem_coe.1 hi)
    have h4 := h j (Finset.mem_coe.1 hj)
    have h5 : (i - j₀).toNat = (j - j₀).toNat := hij
    omega
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc ∑ j ∈ J, ((1 : ℝ) / 2) ^ (j - j₀).toNat
      = ∑ k ∈ J.image (fun j : ℤ => (j - j₀).toNat), ((1 : ℝ) / 2) ^ k :=
        (Finset.sum_image (f := fun k : ℕ => ((1 : ℝ) / 2) ^ k) h2).symm
    _ ≤ ∑' k : ℕ, ((1 : ℝ) / 2) ^ k :=
        summable_geometric_two.sum_le_tsum _ fun k _ => pow_nonneg (by norm_num) k
    _ = 2 := tsum_geometric_two

/-- **The top scales.** If each scale has at most `N` places and all scales are at least `δ / K`,
then the values `δ ^ 2 / 2 ^ j` add up to at most `2 * N * K * δ`. -/
theorem sum_scales_le {κ : Type*} (F : Finset κ) (j : κ → ℤ) (N : ℕ) (w : κ → ℝ) {δ K : ℝ}
    (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hN : ∀ i, ∀ G ⊆ F, (∀ x ∈ G, j x = i) → G.card ≤ N)
    (hw : ∀ x ∈ F, w x ≤ δ ^ 2 * ((2 : ℝ) ^ j x)⁻¹) (hj : ∀ x ∈ F, δ * ((2 : ℝ) ^ j x)⁻¹ ≤ K) :
    ∑ x ∈ F, w x ≤ N * (2 * K) * δ := by
  classical
  rcases F.eq_empty_or_nonempty with hF | hF
  · rw [hF, Finset.sum_empty]
    positivity
  obtain ⟨x₀, hx₀, hmin⟩ := F.exists_min_image j hF
  have h1 : ∑ i ∈ F.image j, ((2 : ℝ) ^ i)⁻¹ ≤ 2 * ((2 : ℝ) ^ j x₀)⁻¹ := by
    refine sum_two_zpow_le _ (j x₀) fun i hi => ?_
    obtain ⟨x, hx, h2⟩ := Finset.mem_image.1 hi
    rw [← h2]
    exact hmin x hx
  have h2 : ∀ i ∈ F.image j,
      ∑ x ∈ F.filter (fun x => j x = i), w x ≤ N * (δ ^ 2 * ((2 : ℝ) ^ i)⁻¹) := by
    intro i _
    have h3 : (F.filter fun x => j x = i).card ≤ N :=
      hN i _ (Finset.filter_subset _ _) fun x hx => (Finset.mem_filter.1 hx).2
    have h4 : ((F.filter fun x => j x = i).card : ℝ) ≤ N := by exact_mod_cast h3
    calc ∑ x ∈ F.filter (fun x => j x = i), w x
        ≤ ∑ _x ∈ F.filter (fun x => j x = i), δ ^ 2 * ((2 : ℝ) ^ i)⁻¹ := by
          refine Finset.sum_le_sum fun x hx => ?_
          obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hx
          rw [← h6]
          exact hw x h5
      _ = ((F.filter fun x => j x = i).card : ℝ) * (δ ^ 2 * ((2 : ℝ) ^ i)⁻¹) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * (δ ^ 2 * ((2 : ℝ) ^ i)⁻¹) := mul_le_mul_of_nonneg_right h4 (by positivity)
  calc ∑ x ∈ F, w x
      = ∑ i ∈ F.image j, ∑ x ∈ F.filter (fun x => j x = i), w x :=
        (Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem j hx) w).symm
    _ ≤ ∑ i ∈ F.image j, N * (δ ^ 2 * ((2 : ℝ) ^ i)⁻¹) := Finset.sum_le_sum h2
    _ = N * δ ^ 2 * ∑ i ∈ F.image j, ((2 : ℝ) ^ i)⁻¹ := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]
    _ ≤ N * δ ^ 2 * (2 * ((2 : ℝ) ^ j x₀)⁻¹) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = N * 2 * δ * (δ * ((2 : ℝ) ^ j x₀)⁻¹) := by ring
    _ ≤ N * 2 * δ * K := mul_le_mul_of_nonneg_left (hj x₀ hx₀) (by positivity)
    _ = N * (2 * K) * δ := by ring

variable (E) [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Many hyperplanes see two far points near a place where `Γ` is not flat.** Here `Γ` has a point
outside the ball of radius `2 * A * D` around `q`. -/
theorem exists_large {A : ℝ} (hA : 4 ≤ A) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Γ : Set E) (D β : ℝ) (q x₁ : E),
      (∀ x ∈ Γ, ∀ y ∈ Γ, ∃ γ : ℝ → E, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧ ∀ t, γ t ∈ Γ) →
      0 < D → Bends Γ q (A * D) D β → x₁ ∈ Γ → 2 * A * D ≤ dist x₁ q →
      ∃ W : Set (E × ℝ), MeasurableSet W ∧ (∀ w ∈ W, ‖w.1‖ ≤ 1) ∧
        ENNReal.ofReal (c * (β ^ 2 * D)) ≤ volume W ∧
        ∀ w ∈ W, ∃ p ∈ Γ, ∃ p' ∈ Γ, inner ℝ w.1 p = w.2 ∧ inner ℝ w.1 p' = w.2 ∧
          dist p q ≤ 2 * A * D ∧ dist p' q ≤ 2 * A * D ∧ D ≤ dist p p' := by
  obtain ⟨c, hc, hcuts⟩ := exists_measure_cuts_ge E A (by linarith)
  refine ⟨c / 4, by positivity, fun Γ D β q x₁ hΓ hD hβ hx₁ h₁ => ?_⟩
  obtain ⟨hβ0, hunit, hfar⟩ := hβ
  rcases hβ0.eq_or_lt with h0 | h0
  · refine ⟨∅, MeasurableSet.empty, fun w hw => absurd hw (notMem_empty w), ?_,
      fun w hw => absurd hw (notMem_empty w)⟩
    rw [← h0, measure_empty]
    simp
  · obtain ⟨v, hv⟩ := hunit h0
    have h2 : 0 < β / 2 := by linarith
    have h3 : β / 2 < β := by linarith
    -- the line through the ends of a piece of `Γ`
    obtain ⟨x₀, hx₀, h₀, -⟩ := hfar (β / 2) h2.le h3 0 v hv
    obtain ⟨b, y, hl1, hl2, hbq, hsee⟩ := exists_sees hΓ hA hD hx₀ h₀ hx₁ h₁
    have hAD : 0 < A * D := mul_pos (by linarith) hD
    have hl0 : 0 < ‖y - b‖ := by linarith
    have hv' : ‖‖y - b‖⁻¹ • (y - b)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hl0.ne']
    -- a point of `Γ` far from this line
    obtain ⟨z, hz, hzq, hzline⟩ := hfar (β / 2) h2.le h3 b _ hv'
    obtain ⟨z', hz', hW⟩ := hsee z hz hzq
    have hzb : ‖z - b‖ ≤ 3 * (A * D) := by
      rw [← dist_eq_norm]
      have h4 := dist_triangle_right z b q
      linarith
    have hline : ∀ t : ℝ, β / 2 * D ≤ ‖z - b - t • (y - b)‖ := by
      intro t
      have h4 := hzline (t * ‖y - b‖)
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hl0.ne', mul_one, dist_eq_norm, ← sub_sub] at h4
      exact h4.le
    refine ⟨cuts b y z z', measurableSet_cuts b y z z', fun w hw => hw.1, ?_, hW⟩
    have h5 := hcuts D (β / 2 * D) b y z z' hD (mul_pos h2 hD) hline hl1 hl2 hzb hz'
    have h6 : (β / 2 * D) ^ 2 / D = β ^ 2 * D / 4 := by
      field_simp <;> ring
    rw [h6] at h5
    have h7 : c / 4 * (β ^ 2 * D) = c * (β ^ 2 * D / 4) := by ring
    rw [h7]
    exact h5

/-- **The theorem of Jones and Okikiolu, for numbers `β` as in `Bends`.** -/
theorem exists_sum_bends_le {A : ℝ} (hA : 4 ≤ A) :
    ∃ C : ℝ, ∀ (n : ℕ) (a b : Fin n → E), IsPreconnected (⋃ i, segment ℝ (a i) (b i)) →
      ∀ (F : Finset (ℤ × E)) (β : ℤ × E → ℝ),
        (∀ x ∈ F, ∀ y ∈ F, x.1 = y.1 → x ≠ y → (2 : ℝ) ^ x.1 ≤ dist x.2 y.2) →
        (∀ x ∈ F, Bends (⋃ i, segment ℝ (a i) (b i)) x.2 (A * 2 ^ x.1) (2 ^ x.1) (β x)) →
        ∑ x ∈ F, β x ^ 2 * 2 ^ x.1 ≤ C * ∑ i, dist (a i) (b i) := by
  classical
  have hA0 : 0 ≤ A := by linarith
  have hpow : ∀ i : ℤ, (0 : ℝ) < 2 ^ i := fun i => by positivity
  obtain ⟨N, hN⟩ := exists_card_le_of_sep E (2 * A)
  obtain ⟨C₀, hC₀⟩ := exists_card_places_le E (2 * A) (by linarith)
  obtain ⟨c, hc, hlarge⟩ := exists_large E hA
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (volume (closedBall (0 : E) 1)).toReal := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by
    rw [hV]
    exact ENNReal.toReal_nonneg
  have hVol : volume (closedBall (0 : E) 1) = ENNReal.ofReal V := by
    rw [hV, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
  refine ⟨N * (2 * (4 * A)) + C₀ * V / c, fun n a b h F β hF hβ => ?_⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Set E, Γ = ⋃ i, segment ℝ (a i) (b i) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ i, dist (a i) (b i) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact Finset.sum_nonneg fun i _ => dist_nonneg
  have hpath : ∀ x ∈ Γ, ∀ y ∈ Γ,
      ∃ γ : ℝ → E, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧ ∀ t, γ t ∈ Γ := by
    intro x hx y hy
    rw [hΓ] at hx hy ⊢
    exact exists_path a b h hx hy
  have hdist : ∀ x ∈ Γ, ∀ y ∈ Γ, dist x y ≤ M := by
    intro x hx y hy
    rw [hΓ] at hx hy
    rw [hM]
    exact dist_le_sum a b h hx hy
  have hbd : Bornology.IsBounded Γ := by
    rw [hΓ]
    exact (isCompact_iUnion fun i => isCompact_seg (a i) (b i)).isBounded
  rw [← hΓ] at hβ
  rw [← hM]
  -- the empty set
  rcases Γ.eq_empty_or_nonempty with hE | ⟨p₀, hp₀⟩
  · have h1 : ∀ x ∈ F, β x ^ 2 * 2 ^ x.1 = 0 := by
      intro x hx
      obtain ⟨h2, h3, h4⟩ := hβ x hx
      rcases h2.eq_or_lt with h5 | h5
      · rw [← h5, zero_pow two_ne_zero, zero_mul]
      · exfalso
        obtain ⟨v, hv⟩ := h3 h5
        obtain ⟨z, hz, -⟩ := h4 0 le_rfl h5 0 v hv
        rw [hE] at hz
        exact notMem_empty z hz
    rw [Finset.sum_eq_zero h1]
    positivity
  -- the places whose large ball contains `Γ`, and the others
  obtain ⟨F₁, hF₁⟩ : ∃ G : Finset (ℤ × E),
      G = F.filter fun x => Γ ⊆ closedBall x.2 (2 * A * 2 ^ x.1) := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ G : Finset (ℤ × E),
      G = F.filter fun x => ¬Γ ⊆ closedBall x.2 (2 * A * 2 ^ x.1) := ⟨_, rfl⟩
  have hsplit : ∑ x ∈ F₁, β x ^ 2 * 2 ^ x.1 + ∑ x ∈ F₂, β x ^ 2 * 2 ^ x.1 =
      ∑ x ∈ F, β x ^ 2 * 2 ^ x.1 := by
    rw [hF₁, hF₂]
    exact Finset.sum_filter_add_sum_filter_not F
      (fun x => Γ ⊆ closedBall x.2 (2 * A * 2 ^ x.1)) _
  have hF₁' : ∀ x ∈ F₁, x ∈ F ∧ ∀ p ∈ Γ, dist p x.2 ≤ 2 * A * 2 ^ x.1 := by
    intro x hx
    rw [hF₁] at hx
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact ⟨h1, fun p hp => mem_closedBall.1 (h2 hp)⟩
  have hF₂' : ∀ x ∈ F₂, x ∈ F ∧ ∃ p ∈ Γ, 2 * A * 2 ^ x.1 ≤ dist p x.2 := by
    intro x hx
    rw [hF₂] at hx
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    obtain ⟨p, hp, h3⟩ := not_subset.1 h2
    rw [mem_closedBall, not_le] at h3
    exact ⟨h1, p, hp, h3.le⟩
  -- the first part of the sum
  have h₁ : ∑ x ∈ F₁, β x ^ 2 * 2 ^ x.1 ≤ N * (2 * (4 * A)) * M := by
    have hδM : diam Γ ≤ M := diam_le_of_forall_dist_le hM0 hdist
    have hcount : ∀ i, ∀ G ⊆ F₁, (∀ x ∈ G, x.1 = i) → G.card ≤ N := by
      intro i G hG h2
      have h3 : (G.image Prod.snd).card = G.card := by
        refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
        exact Prod.ext ((h2 x (Finset.mem_coe.1 hx)).trans (h2 y (Finset.mem_coe.1 hy)).symm) hxy
      rw [← h3]
      refine hN (2 ^ i) (hpow i) p₀ _ (fun q hq => ?_) fun q hq q' hq' hne => ?_
      · obtain ⟨x, hx, h4⟩ := Finset.mem_image.1 hq
        rw [← h4, ← h2 x hx, dist_comm]
        exact (hF₁' x (hG hx)).2 p₀ hp₀
      · obtain ⟨x, hx, h4⟩ := Finset.mem_image.1 hq
        obtain ⟨y, hy, h5⟩ := Finset.mem_image.1 hq'
        have h6 := hF x (hF₁' x (hG hx)).1 y (hF₁' y (hG hy)).1
          ((h2 x hx).trans (h2 y hy).symm) fun e => hne (by rw [← h4, ← h5, e])
        rwa [h2 x hx, h4, h5] at h6
    have hvalue : ∀ x ∈ F₁, β x ^ 2 * 2 ^ x.1 ≤ diam Γ ^ 2 * ((2 : ℝ) ^ x.1)⁻¹ := by
      intro x hx
      obtain ⟨h2, h3, h4⟩ := hβ x (hF₁' x hx).1
      have hD := hpow x.1
      have h5 : β x * 2 ^ x.1 ≤ diam Γ := by
        by_contra! h5
        have h6 : diam Γ / 2 ^ x.1 < β x := (div_lt_iff₀ hD).2 h5
        have h7 : 0 ≤ diam Γ / 2 ^ x.1 := div_nonneg diam_nonneg hD.le
        obtain ⟨v, hv⟩ := h3 (h7.trans_lt h6)
        obtain ⟨z, hz, -, h8⟩ := h4 _ h7 h6 p₀ v hv
        have h9 := h8 0
        rw [div_mul_cancel₀ _ hD.ne', zero_smul, add_zero] at h9
        exact absurd (dist_le_diam_of_mem hbd hz hp₀) (not_le.2 h9)
      have h6 : β x ^ 2 * 2 ^ x.1 = (β x * 2 ^ x.1) ^ 2 * ((2 : ℝ) ^ x.1)⁻¹ := by
        rw [mul_pow, sq ((2 : ℝ) ^ x.1), mul_assoc, mul_assoc, mul_inv_cancel₀ hD.ne', mul_one]
      rw [h6]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg h2 hD.le) h5 2)
        (inv_nonneg.2 hD.le)
    have hscale : ∀ x ∈ F₁, diam Γ * ((2 : ℝ) ^ x.1)⁻¹ ≤ 4 * A := by
      intro x hx
      have hD := hpow x.1
      refine (mul_inv_le_iff₀ hD).2 ?_
      refine diam_le_of_forall_dist_le (by positivity) fun p hp p' hp' => ?_
      have h2 := (hF₁' x hx).2 p hp
      have h3 := (hF₁' x hx).2 p' hp'
      have h4 := dist_triangle_right p p' x.2
      linarith
    exact (sum_scales_le F₁ (fun x => x.1) N (fun x => β x ^ 2 * 2 ^ x.1) diam_nonneg
      (by positivity) hcount hvalue hscale).trans (mul_le_mul_of_nonneg_left hδM (by positivity))
  -- the second part of the sum
  have h₂ : ∑ x ∈ F₂, β x ^ 2 * 2 ^ x.1 ≤ C₀ * V / c * M := by
    have h1 : ∀ x ∈ F₂, ∃ W : Set (E × ℝ), MeasurableSet W ∧ (∀ w ∈ W, ‖w.1‖ ≤ 1) ∧
        ENNReal.ofReal (c * (β x ^ 2 * 2 ^ x.1)) ≤ volume W ∧
        ∀ w ∈ W, ∃ p ∈ Γ, ∃ p' ∈ Γ, inner ℝ w.1 p = w.2 ∧ inner ℝ w.1 p' = w.2 ∧
          dist p x.2 ≤ 2 * A * 2 ^ x.1 ∧ dist p' x.2 ≤ 2 * A * 2 ^ x.1 ∧
          (2 : ℝ) ^ x.1 ≤ dist p p' := by
      intro x hx
      obtain ⟨h2, x₁, hx₁, h3⟩ := hF₂' x hx
      exact hlarge Γ (2 ^ x.1) (β x) x.2 x₁ hpath (hpow x.1) (hβ x h2) hx₁ h3
    choose! W hW hW1 hWvol hWsee using h1
    have h2 := sum_measure_hyperplanes_le a b F₂ W hW hW1 C₀ (by
      intro w X s hs hw hX
      have hsep : ∀ x ∈ s, ∀ y ∈ s, x.1 = y.1 → x ≠ y → (2 : ℝ) ^ x.1 ≤ dist x.2 y.2 :=
        fun x hx y hy => hF x (hF₂' x (hs hx)).1 y (hF₂' y (hs hy)).1
      refine hC₀ X s hsep fun x hx => ?_
      obtain ⟨p, hp, p', hp', h3, h4, h5, h6, h7⟩ := hWsee x (hs hx) w (hw x hx)
      rw [hΓ] at hp hp'
      exact ⟨p, hX p hp h3, p', hX p' hp' h4, h5, h6, h7⟩)
    have h3 : ENNReal.ofReal (∑ x ∈ F₂, c * (β x ^ 2 * 2 ^ x.1)) =
        ∑ x ∈ F₂, ENNReal.ofReal (c * (β x ^ 2 * 2 ^ x.1)) :=
      ENNReal.ofReal_sum_of_nonneg fun x _ =>
        mul_nonneg hc.le (mul_nonneg (sq_nonneg _) (hpow x.1).le)
    have h4 : ENNReal.ofReal (c * ∑ x ∈ F₂, β x ^ 2 * 2 ^ x.1) ≤
        ENNReal.ofReal (C₀ * (V * M)) := by
      calc ENNReal.ofReal (c * ∑ x ∈ F₂, β x ^ 2 * 2 ^ x.1)
          = ∑ x ∈ F₂, ENNReal.ofReal (c * (β x ^ 2 * 2 ^ x.1)) := by rw [Finset.mul_sum, h3]
        _ ≤ ∑ x ∈ F₂, volume (W x) := Finset.sum_le_sum hWvol
        _ ≤ C₀ * (volume (closedBall (0 : E) 1) * ENNReal.ofReal (∑ i, dist (a i) (b i))) := h2
        _ = ENNReal.ofReal (C₀ * (V * M)) := by
            rw [hVol, ← hM, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul hV0,
              ENNReal.ofReal_natCast]
    have h5 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  rw [← hsplit, add_mul]
  exact add_le_add h₁ h₂

/-- **The theorem of Jones and Okikiolu for connected finite unions of segments.** -/
theorem jonesOkikiolu : JonesOkikiolu := by
  intro d A
  obtain ⟨C, hC⟩ := exists_sum_bends_le (EuclideanSpace ℝ (Fin d)) (le_max_right A 4)
  refine ⟨C, fun n a b h F hF => ?_⟩
  refine hC n a b h F
    (fun x => beta (⋃ i, segment ℝ (a i) (b i)) x.2 (A * 2 ^ x.1) (2 ^ x.1)) hF fun x _ => ?_
  exact bends_beta _ _ (mul_le_mul_of_nonneg_right (le_max_left A 4) (by positivity)) _

end LightRoadNetworks
