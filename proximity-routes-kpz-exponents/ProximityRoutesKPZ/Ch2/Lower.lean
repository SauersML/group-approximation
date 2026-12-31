/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.Pieces
public import ProximityRoutesKPZ.Ch2.First

/-!
# Chapter 2, §2: many steps from below, statement (2.2)

`E exp (θ (k a - T_(k a))⁺ / Q_a) ≤ C ^ k` for all `k`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open ProximityRoutesKPZ.Grid ProximityRoutesKPZ.Good ProximityRoutesKPZ.Cells
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}
  {E : Set ℂ → ℂ → ℂ → Prop} {V V' : Set ℂ} {μ α L A : ℝ}

/-! ### Sums over lists -/

lemma tsum_pi_prod (f : ℤ → ℝ≥0∞) : ∀ k : ℕ, ∑' d : Fin k → ℤ, ∏ i, f (d i) = (∑' n, f n) ^ k
  | 0 => by
    rw [pow_zero, tsum_eq_single (fun _ => 0) fun d hd => (hd (Subsingleton.elim _ _)).elim]
    simp
  | k + 1 => by
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => ℤ).tsum_eq]
    rw [ENNReal.tsum_prod', pow_succ', ← ENNReal.tsum_mul_right]
    refine tsum_congr fun n => ?_
    rw [← tsum_pi_prod f k, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun d => ?_
    rw [Fin.prod_univ_succ]
    simp [Fin.consEquiv]

lemma summable_exp_abs {κ : ℝ} (hκ : 0 < κ) : Summable fun n : ℤ => exp (-κ * |(n : ℝ)|) := by
  have h : Summable fun n : ℕ => exp (-κ * n) := by
    have := summable_geometric_of_lt_one (exp_pos (-κ)).le (exp_lt_one_iff.2 (neg_lt_zero.2 hκ))
    refine this.congr fun n => ?_
    rw [← exp_nat_mul, mul_comm]
  refine Summable.of_nat_of_neg ?_ ?_
  · refine h.congr fun n => ?_
    simp
  · refine h.congr fun n => ?_
    simp

/-! ### The hole at a place -/

lemma exists_hole : ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∀ x : ℂ,
      ∃ N : Ω → ℝ, ExpBound P N C ∧ (∀ a, 0 ≤ N a) ∧
        ∀ᵐ a ∂P, ∀ u ∈ nearest (ω a) x, dist x u ≤ N a := by
  obtain ⟨C, hC, h⟩ := exists_expBound_of_tail.{u} (K := 1) (B := exp 1) (c := 1) one_pos
    (exp_pos _).le one_pos
  refine ⟨C * (1 + 1), by positivity, fun Ω _ P _ ω hω x => ?_⟩
  have hfail : ∀ n : ℕ, P {a | ¬ (ω a ∩ ball x (n + 1)).Nonempty}
      ≤ ENNReal.ofReal (1 * exp (-1 * n)) := by
    intro n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hvol : (n : ℝ) ≤ (volume (ball x ((n : ℝ) + 1))).toReal := by
      rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal, NNReal.coe_real_pi]
      have h1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
      have h2 := le_mul_of_one_le_right (sq_nonneg ((n : ℝ) + 1))
        (show 1 ≤ π by linarith [pi_gt_three])
      linarith
    refine (measure_mono fun a ha => ?_).trans
      ((hω.void (A := ball x ((n : ℝ) + 1)) measurableSet_ball isBounded_ball).trans_le
        (ENNReal.ofReal_le_ofReal ?_))
    · have e : ω a ∩ ball x ((n : ℝ) + 1) = ∅ := not_nonempty_iff_eq_empty.1 ha
      simp [e]
    · rw [one_mul]
      exact exp_le_exp.2 (by linarith)
  obtain ⟨N, hNm, hNQ, hNt⟩ := exists_first (P := P)
    (Q := fun n a => (ω a ∩ ball x (n + 1)).Nonempty) zero_le_one one_pos hfail
  set Z : Ω → ℝ := fun a => (N a : ℝ) + 1 with hZ
  have hZm : Measurable Z :=
    ((measurable_from_top (f := fun k : ℕ => (k : ℝ))).comp hNm).add_const 1
  have hZ0 : ∀ a, 0 ≤ Z a := fun a => by positivity
  refine ⟨Z, h Ω P Z 1 hZm hZ0 zero_le_one fun t ht => ?_, hZ0, ?_⟩
  · refine (measure_mono (show {a | 1 * (1 + t) < Z a} ⊆ {a | ⌊t⌋₊ < N a} from
      fun a ha => ?_)).trans ((hNt _).trans (ENNReal.ofReal_le_ofReal ?_))
    · change 1 * (1 + t) < (N a : ℝ) + 1 at ha
      change ⌊t⌋₊ < N a
      rw [Nat.floor_lt (by linarith)]
      linarith
    · have h1 := (Nat.lt_floor_add_one t).le
      rw [one_mul, ← exp_add]
      exact exp_le_exp.2 (by linarith)
  · filter_upwards [hNQ] with a ⟨w, hw, hwb⟩ u hu
    have h1 := hu.2 w hw
    have h2 : dist x w < N a + 1 := by
      rw [dist_comm]
      exact mem_ball.1 hwb
    exact h1.trans h2.le

/-! ### Locality -/

lemma cell_mem {n : ℕ} {c : ℂ} {q : ℤ × ℤ} (h : dist (xc q) c + 2 ≤ n) :
    ∃ t ∈ sqr n, cellAt c t = q := by
  set t : ℤ × ℤ := (q.1 - ⌊c.re⌋, q.2 - ⌊c.im⌋) with ht
  have e : cellAt c t = q := by simp [cellAt, ht]
  have hn : ‖xc q - c‖ + 2 ≤ n := by rwa [← dist_eq_norm]
  have key : ∀ (z : ℤ) (r : ℝ), |(z : ℝ) + 1 / 2 - r| + 2 ≤ n →
      -(n : ℝ) - 1 < ((z - ⌊r⌋ : ℤ) : ℝ) ∧ ((z - ⌊r⌋ : ℤ) : ℝ) < n + 1 := by
    intro z r h
    have h1 := abs_le.1 (le_refl |(z : ℝ) + 1 / 2 - r|)
    have a1 := Int.floor_le r
    have a2 := Int.lt_floor_add_one r
    push_cast
    constructor <;> linarith [h1.1, h1.2]
  have e1 : (xc q - c).re = (q.1 : ℝ) + 1 / 2 - c.re := by simp [xc]
  have e2 : (xc q - c).im = (q.2 : ℝ) + 1 / 2 - c.im := by simp [xc]
  have k1 := key q.1 c.re (le_trans (add_le_add (e1 ▸ Complex.abs_re_le_norm (xc q - c)) le_rfl) hn)
  have k2 := key q.2 c.im (le_trans (add_le_add (e2 ▸ Complex.abs_im_le_norm (xc q - c)) le_rfl) hn)
  exact ⟨t, mem_sqr k1.1 k1.2 k2.1 k2.2, e⟩

/-- A cell of the set `Gset` is near the centre of the cell of the cut. -/
lemma dist_Gset {x e : ℂ} (he : ‖e‖ = 1) {a W : ℝ} {i : ℕ} {j : ℤ} {q : ℤ × ℤ}
    (h : q ∈ Gset x e a W i j) : dist (xc q) (cen x e a W i j) ≤ 1 + W / 2 := by
  obtain ⟨y, hy, hd⟩ := h
  refine (dist_triangle _ (x + e * ⟨i * a, y⟩) _).trans (add_le_add hd ?_)
  unfold cen
  rw [norm_unit_mul he]
  have e1 : (⟨i * a, y⟩ : ℂ) - ⟨i * a, j * W⟩ = (((y - j * W : ℝ)) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [e1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
  exact hy

/-- The ends of a piece survive a change of the points far away. -/
lemma ends_transfer (hE : IsNetworkRule E) {x e : ℂ} (he : ‖e‖ = 1) {a W σ ρ D : ℝ} {k n i : ℕ}
    {j : ℤ} {c : ℂ} (hσ : 10 ≤ σ) (hW : 0 ≤ W) (hD0 : 0 ≤ D)
    (hρ : 2 * n + 4 + 22 * σ ≤ ρ) (hn : D + W + 10 ≤ n) (hDρ : D + W + 10 * σ + 10 ≤ ρ)
    (ag : V ∩ closedBall c ρ = V' ∩ closedBall c ρ) (hocc : AllOcc V c n σ)
    (hD : dist (cen x e a W i j) c ≤ D) {u : ℂ} (hu : u ∈ Ends E V x e a W k i j) :
    u ∈ Ends E V' x e a W k i j ∧ dist u c ≤ D + W + 8 * σ := by
  have hσ0 : 0 < σ := by linarith
  have to' : ∀ v ∈ V, dist v c ≤ ρ → v ∈ V' := fun v hv hd =>
    (ag ▸ ⟨hv, mem_closedBall.2 hd⟩ : v ∈ V' ∩ closedBall c ρ).1
  have back : ∀ v ∈ V', dist v c ≤ ρ → v ∈ V := fun v hv hd =>
    (ag.symm ▸ ⟨hv, mem_closedBall.2 hd⟩ : v ∈ V ∩ closedBall c ρ).1
  obtain ⟨huV, hroad | ⟨hfl, hnear⟩⟩ := hu
  · obtain ⟨q, hq, v, hv, huv, hN⟩ := hroad
    have h1 := dist_Gset he hq
    have h2 := dist_triangle (xc q) (cen x e a W i j) c
    have h3 : dist (xc q) c + 2 ≤ n := by linarith
    obtain ⟨t, ht, htq⟩ := cell_mem h3
    obtain ⟨p, hp, hpq⟩ := near_point hN
    have hO : Occ V q σ := htq ▸ hocc t ht
    have ha := htq ▸ agree_cell hσ0 hρ ag ht
    have near := hO.near hσ hE huv hp hpq
    have du : dist u c ≤ D + W + 8 * σ := by
      have := dist_triangle u (xc q) c
      linarith [near.1]
    have dv : dist v c ≤ D + W + 8 * σ := by
      have := dist_triangle v (xc q) c
      linarith [near.2]
    refine ⟨⟨to' u huV (by linarith), Or.inl ⟨q, hq, v, to' v hv (by linarith), ?_, hN⟩⟩, du⟩
    exact adj_of_agree hE hσ hO ha huv hp hpq
  · have hj : j = 0 := hfl.2
    subst hj
    set w : ℂ := cen x e a W i 0 with hw
    have close : ∃ v ∈ V, dist v w < 3 / 2 * σ := by
      obtain ⟨t, ht, hzt⟩ := exists_cell (n := n) (w := w) (x := c) (by linarith)
      exact (hocc t ht).fill hσ0 (by linarith)
    obtain ⟨v, hv, hvw⟩ := close
    have huw : dist u w < 3 / 2 * σ := by
      rw [dist_comm]
      exact (hnear.2 v hv).trans_lt (by rwa [dist_comm])
    have du : dist u c ≤ D + W + 8 * σ := by
      have := dist_triangle u w c
      linarith
    refine ⟨⟨to' u huV (by linarith), Or.inr ⟨hfl, to' u huV (by linarith), fun z hz => ?_⟩⟩, du⟩
    by_contra hcon
    rw [not_le] at hcon
    have hzw : dist z w < 3 / 2 * σ := by
      rw [dist_comm]
      exact hcon.trans (by rwa [dist_comm])
    have hzc : dist z c ≤ ρ := by
      have := dist_triangle z w c
      linarith
    exact absurd (hnear.2 z (back z hz hzc)) (not_le.2 hcon)

/-- A short route of a piece survives a change of the points far away. -/
lemma Dc_le_of_agree (hE : IsNetworkRule E) {x e : ℂ} (he : ‖e‖ = 1) {a W σ ρ D M : ℝ}
    {k n i : ℕ} {j j' : ℤ} (hσ : 10 ≤ σ) (hW : 0 ≤ W) (hD0 : 0 ≤ D) (hM : 0 ≤ M)
    (hρ : 2 * n + 4 + 22 * σ ≤ ρ) (hn : D + W + 10 * σ + M + 10 ≤ n)
    (ag : V ∩ closedBall (cen x e a W i j) ρ = V' ∩ closedBall (cen x e a W i j) ρ)
    (hocc : AllOcc V (cen x e a W i j) n σ)
    (hD : dist (cen x e a W (i + 1) j') (cen x e a W i j) ≤ D) :
    Dc E V' (Ends E V' x e a W k i j) (Ends E V' x e a W k (i + 1) j') M
      ≤ Dc E V (Ends E V x e a W k i j) (Ends E V x e a W k (i + 1) j') M := by
  set c : ℂ := cen x e a W i j with hc
  have hσ0 : 0 < σ := by linarith
  have hn0 : (n : ℝ) ≤ ρ := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hDρ : D + W + 10 * σ + 10 ≤ ρ := by linarith
  have hD' : D + W + 10 ≤ n := by linarith
  refine le_csInf ⟨M, mem_insert _ _⟩ ?_
  rintro b (rfl | ⟨l, hl, rfl⟩)
  · exact Dc_le hM
  rcases le_or_gt M (pathLength l) with hge | hlt
  · exact (Dc_le hM).trans hge
  refine Dc_le_length hM ?_
  obtain ⟨s, hs, hsh⟩ := hl.head
  obtain ⟨t, ht, htl⟩ := hl.last
  have S := ends_transfer hE he hσ hW hD0 hρ hD' hDρ ag hocc (by rw [← hc, dist_self]; exact hD0) hs
  have T := ends_transfer hE he hσ hW hD0 hρ hD' hDρ ag hocc hD ht
  have all : ∀ w ∈ l, dist w c + 2 ≤ n := by
    intro w hw
    have h1 := dist_le_pathLength_of_mem l s w hsh hw
    have h2 := dist_triangle w s c
    rw [dist_comm w s] at h2
    linarith [S.2]
  refine ⟨fun w hw => ?_, ?_, ⟨s, S.1, hsh⟩, ⟨t, T.1, htl⟩⟩
  · have h1 : dist w c ≤ ρ := by
      have := all w hw
      linarith
    exact (ag ▸ ⟨hl.mem w hw, mem_closedBall.2 h1⟩ : w ∈ V' ∩ closedBall c ρ).1
  · refine hl.chain.imp_of_mem_imp fun p q hp _ hpq => ?_
    obtain ⟨t, ht, hpt⟩ := exists_cell (all p hp)
    exact adj_of_agree hE hσ (hocc t ht) (agree_cell hσ0 hρ ag ht) hpq (left_mem_segment ℝ p q) hpt

lemma aemeasurable_series {α ι : Type*} [MeasurableSpace α] [Countable ι] {ν : Measure α}
    {f : ι → α → ℝ≥0∞} (h : ∀ i, AEMeasurable (f i) ν) :
    AEMeasurable (fun a => ∑' i, f i a) ν :=
  ⟨fun a => ∑' i, (h i).mk (f i) a, by
    simp only [ENNReal.tsum_eq_iSup_sum]
    exact Measurable.iSup fun s => Finset.measurable_sum s fun i _ => (h i).measurable_mk, by
    filter_upwards [ae_all_iff.2 fun i => (h i).ae_eq_mk] with a ha
    exact tsum_congr ha⟩

/-! ### The statement -/

set_option maxHeartbeats 1600000 in
/-- **Statement (2.2)**, keeping the cells of the shortest route. -/
theorem exists_lower_paths (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ) (hα : 0 < α)
    (hα3 : α ≤ 1 / 3) (μ : ℝ) (hμ : 1 ≤ μ) :
    ∃ θ κ C B : ℝ, 0 < θ ∧ 0 < κ ∧ 1 ≤ C ∧ 1 ≤ B ∧ ∀ (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (ω : Ω → Set ℂ), IsPoissonProcess P ω →
        ∀ L A : ℝ, Setting E μ P ω α L A → ∀ (x e : ℂ), ‖e‖ = 1 → ∀ (s : ℝ) (k : ℕ),
          1000000 ≤ s → Qs α L A s ≤ s / 1000000 → B * s ≤ L → 1 ≤ k →
            ∃ Gv : Ω → ℝ≥0∞, AEMeasurable Gv P ∧ ∫⁻ a, Gv a ∂P ≤ ENNReal.ofReal (C ^ k) ∧
              ∀ᵐ a ∂P, ∀ l : List ℂ, Connects E (ω a) (nearest (ω a) x)
                  (nearest (ω a) (x + e * ((k * s : ℝ) : ℂ))) l →
                pathLength l = Rate.T E (ω a) x (x + e * ((k * s : ℝ) : ℂ)) →
                  ∃ j : ℕ → ℤ, j 0 = 0 ∧ j k = 0 ∧
                    ENNReal.ofReal (exp (θ * (k * s - cst E μ (ω a) x (x + e * ((k * s : ℝ) : ℂ)))
                        / Qs α L A s
                        + κ * ∑ i ∈ Finset.range k, |((j (i + 1) - j i : ℤ) : ℝ)|)) ≤ Gv a ∧
                    ((∀ u ∈ nearest (ω a) x, dist x u ≤ s / 4) →
                      (∀ u ∈ nearest (ω a) (x + e * ((k * s : ℝ) : ℂ)),
                        dist (x + e * ((k * s : ℝ) : ℂ)) u ≤ s / 4) →
                      ∀ i, 1 ≤ i → i < k →
                        CutVertex x e s (√(s * Qs α L A s)) l i (j i)) := by
  have hμ0 : 0 < μ := one_pos.trans_le hμ
  obtain ⟨C1, hC1, hfirst⟩ := exists_first_bound.{u} E hE α hα hα3 1 le_rfl
  obtain ⟨Ke, Be, ce, hKe, hBe, hce, hroad⟩ := exists_roadErr.{u}
  obtain ⟨Ce, hCe, hnorm⟩ := exists_expBound_of_tail.{u} (K := Ke) (B := Be * exp ce) (c := ce)
    hKe (by positivity) hce
  obtain ⟨Ch, hCh, hhole⟩ := exists_hole.{u}
  set B0 : ℝ := 16 * μ ^ 2 + 1 with hB0
  have hμ2 : 1 ≤ μ ^ 2 := one_le_pow₀ hμ
  have hB01 : 1 ≤ B0 := by rw [hB0]; linarith [sq_nonneg μ]
  set c3 : ℝ := 1 / (180 * μ) with hc3
  have hc30 : 0 < c3 := by positivity
  have hc34 : c3 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  set F : ℝ := 6 / (α * log 2) + 6 with hF
  have hl2 : (0 : ℝ) < log 2 := log_pos one_lt_two
  have hF0 : 0 < F := by positivity
  set Cs : ℝ := C1 * (1 + 4 * μ) + 2 * (F * (Ce * (1 + 1))) with hCs
  have hCs0 : 0 < Cs := by positivity
  set R : ℝ := 2 * (μ * B0) + 100 * μ with hR
  have hR0 : 0 < R := by positivity
  set b : ℕ := ⌈2 * (2 * R + 40)⌉₊ + 1 with hb
  have hb0 : 0 < b := Nat.succ_pos _
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb0
  have hb2R : 2 * (2 * R + 40) < b := by
    have := Nat.le_ceil (2 * (2 * R + 40))
    rw [hb]; push_cast; linarith
  set θ : ℝ := min (1 / (2 * b * (Cs + 1))) (1 / (4 * (9 * B0 + 1) * (Ch + 1))) with hθ
  have hθ0 : 0 < θ := lt_min (by positivity) (by positivity)
  set lam : ℝ := 2 * b * θ with hlam
  have hlam0 : 0 < lam := by positivity
  have hlamCs : lam * (Cs + 1) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left (show θ ≤ 1 / (2 * b * (Cs + 1)) by rw [hθ]; exact min_le_left _ _)
      (show (0 : ℝ) ≤ 2 * b * (Cs + 1) by positivity)
    rw [mul_one_div_cancel (by positivity)] at h1
    rw [hlam]
    linarith
  have hlam1 : lam ≤ 1 :=
    (le_mul_of_one_le_right hlam0.le (show 1 ≤ Cs + 1 by linarith)).trans hlamCs
  set κ : ℝ := lam * min c3 (1 / (4 * μ)) with hκ
  have hκ0 : 0 < κ := mul_pos hlam0 (lt_min hc30 (by positivity))
  set N0 : ℝ := 2 * R + 5 with hN0
  set G : ℝ := 2 * exp 3 + N0 ^ 2 * 41 ^ 2 * (2 * exp ((μ + 4) ^ 2 / 4)) + 1 with hG
  have hG1 : 1 ≤ G := by
    have : 0 ≤ N0 ^ 2 * 41 ^ 2 * (2 * exp ((μ + 4) ^ 2 / 4)) := by positivity
    have := exp_pos (3 : ℝ)
    linarith
  set κ' : ℝ := κ / (4 * b) with hκ'
  have hκ'0 : 0 < κ' := by positivity
  set f0 : ℤ → ℝ := fun d => G ^ (1 / (2 * b) : ℝ) * exp (-(κ / (2 * b)) * |(d : ℝ)|) with hf0d
  have hf00 : ∀ d, 0 ≤ f0 d := fun d => by positivity
  set f : ℤ → ℝ := fun d => f0 d * exp (κ' * |(d : ℝ)|) with hf
  have hf0 : ∀ d, 0 ≤ f d := fun d => mul_nonneg (hf00 d) (exp_pos _).le
  have hfs : Summable f := by
    have e : f = fun d : ℤ => G ^ (1 / (2 * b) : ℝ) * exp (-κ' * |(d : ℝ)|) := by
      funext d
      simp only [hf, hf0d, hκ']
      rw [mul_assoc, ← exp_add]
      congr 2
      field_simp
      ring
    rw [e]
    exact (summable_exp_abs hκ'0).mul_left _
  set Sf : ℝ := ∑' d, f d with hSf
  have hSf0 : 0 ≤ Sf := tsum_nonneg hf0
  set B : ℝ := 4 * (1 + 4 * μ) with hB
  have hB1 : 1 ≤ B := by rw [hB]; linarith
  clear_value B0 c3 F Cs R b θ lam κ N0 G κ' f0 Sf B
  refine ⟨θ, κ', 1 + 2 * Sf, B, hθ0, hκ'0, by linarith, hB1,
    fun Ω _ P _ ω hω L A hS x e he s k hs hQs hsL hk => ?_⟩
  have hL0 : 0 < L := one_pos.trans_le hS.one_le
  have hA0 : 0 < A := (rpow_pos_of_pos hL0 _).trans_le hS.rpow_le
  have hs0 : (0 : ℝ) < s := by linarith
  have hs1 : (1 : ℝ) ≤ s := by linarith
  set Q : ℝ := Qs α L A s with hQ
  have hsQ : s ^ α ≤ Q := rpow_le_Qs hL0 hS.rpow_le hs0.le
  have hQ1 : 1 ≤ Q := (one_le_rpow hs1 hα.le).trans hsQ
  have hQ0 : 0 < Q := one_pos.trans_le hQ1
  set W : ℝ := √(s * Q) with hW
  have hW2 : W ^ 2 = s * Q := sq_sqrt (by positivity)
  have hW0 : 0 < W := sqrt_pos.2 (by positivity)
  have hWs : W ≤ s / 1000 := by
    refine (sqrt_le_left (by positivity)).2 ?_
    have := mul_le_mul_of_nonneg_left hQs hs0.le
    refine this.trans_eq (by ring)
  have hQW : Q ≤ W := by
    refine le_sqrt_of_sq_le ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (by linarith) hQ0.le
  have hsW2 : s ≤ W ^ 2 := by
    rw [hW2]
    exact le_mul_of_one_le_right hs0.le hQ1
  have hW2' : 2 ≤ W := by
    by_contra h
    have := mul_lt_mul'' (not_le.1 h) (not_le.1 h) hW0.le hW0.le
    rw [pow_two] at hsW2
    linarith
  clear_value Q W
  set n : ℕ := ⌈R * s⌉₊ with hn
  have hnlo : R * s ≤ n := Nat.le_ceil _
  have hnhi : (n : ℝ) ≤ R * s + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  set ρ : ℝ := 2 * n + 4 + 22 * s with hρ
  have hρR : ρ ≤ (2 * R + 40) * s := by
    have e1 : (2 * R + 40) * s = 2 * (R * s) + 40 * s := by ring
    linarith
  have h2n : (2 * n + 1 : ℝ) ≤ N0 * s := by
    have e1 : N0 * s = 2 * (R * s) + 5 * s := by rw [hN0]; ring
    linarith
  clear_value n ρ
  set X : ℕ → ℤ → ℤ → Set ℂ → ℝ := fun i j j' V => Xp E V x e s W μ B0 k n i j j' with hX
  set Fn : ℕ → ℤ → ℤ → Set ℂ → ℝ≥0∞ := fun i j j' V =>
    ENNReal.ofReal (exp (θ * X i j j' V / Q)) with hFn
  clear_value X Fn
  have hM0 : 0 ≤ μ * (B0 * s) := by positivity
  have hrp : Meas.RandomPoints (fun Ξ : Law.Config => Ξ.1) := Law.randomPoints
  have hXm : ∀ i j j', Measurable fun Ξ : Law.Config => X i j j' Ξ.1 := by
    intro i j j'
    have h1 := measurable_Dc (E := E) Law.randomPoints hE
      (fun Ξ : Law.Config => Ends E Ξ.1 x e s W k i j)
      (fun Ξ : Law.Config => Ends E Ξ.1 x e s W k (i + 1) j')
      (fun g hg u hu => by
        simp only [Ends]
        exact measurableSet_srcSet Law.randomPoints hE _ _ _ hg hu)
      (fun g hg u hu => by
        simp only [Ends]
        exact measurableSet_srcSet Law.randomPoints hE _ _ _ hg hu) hM0
    simp only [hX, Xp]
    exact Measurable.ite (measurableSet_allOcc Law.randomPoints _ n hs0)
      (((h1.max measurable_const).div_const μ).const_sub _) measurable_const
  have hFm : ∀ i j j', Measurable fun Ξ : Law.Config => Fn i j j' Ξ.1 := fun i j j' =>
    by
      simp only [hFn]
      exact ENNReal.measurable_ofReal.comp (measurable_exp.comp
        (((hXm i j j').const_mul _).div_const _))
  -- locality
  have hloc : ∀ i j j', ∀ V : Set ℂ, X i j j' (V ∩ closedBall (cen x e s W i j) ρ)
      = X i j j' V := by
    intro i j j' V
    set c : ℂ := cen x e s W i j with hc
    set V' : Set ℂ := V ∩ closedBall c ρ with hV'
    have ag : V ∩ closedBall c ρ = V' ∩ closedBall c ρ := by rw [hV', inter_assoc, inter_self]
    have occ : AllOcc V c n s ↔ AllOcc V' c n s :=
      ⟨allOcc_of_agree hs0 hρ.ge ag, allOcc_of_agree hs0 hρ.ge ag.symm⟩
    simp only [hX, Xp, ← hc]
    by_cases ho : AllOcc V c n s
    swap
    · rw [if_neg ho, if_neg fun h => ho (occ.2 h)]
    rw [if_pos ho, if_pos (occ.1 ho)]
    rcases le_or_gt (μ * (B0 * s)) (far W s j j') with hfar | hfar
    · rw [max_eq_right ((Dc_le hM0).trans hfar), max_eq_right ((Dc_le hM0).trans hfar)]
    set D : ℝ := (μ * B0 + 5) * s with hD
    have hD0 : 0 ≤ D := by positivity
    have hDd : dist (cen x e s W (i + 1) j') c ≤ D := by
      rw [hc]
      unfold cen
      rw [norm_unit_mul he]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have e1 : ((⟨((i + 1 : ℕ) : ℝ) * s, (j' : ℝ) * W⟩ : ℂ) - ⟨(i : ℝ) * s, (j : ℝ) * W⟩).re = s := by
        simp only [Complex.sub_re]
        push_cast
        ring
      have e2 : ((⟨((i + 1 : ℕ) : ℝ) * s, (j' : ℝ) * W⟩ : ℂ) - ⟨(i : ℝ) * s, (j : ℝ) * W⟩).im
          = ((j' - j : ℤ) : ℝ) * W := by
        simp only [Complex.sub_im]
        push_cast
        ring
      rw [e1, e2, abs_of_pos hs0, abs_mul, abs_of_pos hW0]
      unfold far at hfar
      rw [sub_mul, one_mul] at hfar
      have e3 : D = μ * (B0 * s) + 5 * s := by rw [hD]; ring
      linarith
    have hnD : D + W + 10 * s + μ * (B0 * s) + 10 ≤ n := by
      refine le_trans ?_ hnlo
      have e3 : D = μ * (B0 * s) + 5 * s := by rw [hD]; ring
      have e4 : R * s = 2 * (μ * (B0 * s)) + 100 * (μ * s) := by rw [hR]; ring
      have h1 := mul_le_mul_of_nonneg_right hμ hs0.le
      linarith
    have h1 := Dc_le_of_agree (k := k) hE he (D := D) (M := μ * (B0 * s)) (by linarith : (10 : ℝ) ≤ s) hW0.le hD0 hM0 hρ.ge
      hnD ag ho hDd
    have h2 := Dc_le_of_agree (k := k) hE he (D := D) (M := μ * (B0 * s)) (by linarith : (10 : ℝ) ≤ s) hW0.le hD0 hM0 hρ.ge
      hnD ag.symm (occ.1 ho) hDd
    rw [le_antisymm h1 h2]
  -- the errors of the roads and of the holes
  choose er herm her0 herc hert using fun q : ℤ × ℤ => hroad Ω P ω hω E hE q
  have her : ∀ q, ExpBound P (er q) (Ce * (1 + 1)) := by
    intro q
    refine hnorm Ω P (er q) 1 (herm q) (her0 q) zero_le_one fun t ht => ?_
    refine (measure_mono (show {a | Ke * (1 + t) < er q a} ⊆ {a | Ke * ((⌊t⌋₊ : ℝ) + 1) < er q a}
      from fun a ha => ?_)).trans ((hert q _).trans (ENNReal.ofReal_le_ofReal ?_))
    · change Ke * (1 + t) < er q a at ha
      change Ke * ((⌊t⌋₊ : ℝ) + 1) < er q a
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hKe.le) ha
      have := Nat.floor_le (show (0 : ℝ) ≤ t by linarith)
      linarith
    · have h1 := (Nat.lt_floor_add_one t).le
      have h2 := mul_le_mul_of_nonneg_left h1 hce.le
      rw [mul_assoc, ← exp_add]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hBe.le
      linarith
  set N : ℕ := ⌈W⌉₊ + 3 with hN
  have hsqr : (sqr N).Nonempty := by
    have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    refine ⟨0, mem_sqr ?_ ?_ ?_ ?_⟩ <;> simp only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero]
      <;> linarith
  set Em : ℕ → ℤ → Ω → ℝ := fun i j a =>
    (sqr N).sup' hsqr fun t => |er (cellAt (cen x e s W i j) t) a| with hEm
  have hEmb : ∀ i j, ExpBound P (Em i j) (F * (Ce * (1 + 1)) * Q) := by
    intro i j
    have h1 := ExpBound.sup hsqr (Z := fun t => er (cellAt (cen x e s W i j) t))
      (a := Ce * (1 + 1)) fun t _ => her _
    refine h1.mono ?_
    have hNW : (N : ℝ) ≤ W + 4 := by
      have := (Nat.ceil_lt_add_one hW0.le).le
      rw [hN]; push_cast; linarith
    have hcard : ((sqr N).card : ℝ) ≤ s ^ 2 := by
      rw [card_sqr]
      push_cast
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hlog : ((Nat.log 2 (sqr N).card : ℕ) : ℝ) * log 2 ≤ 2 * log s := by
      have h0 : (sqr N).card ≠ 0 := (Finset.card_pos.2 hsqr).ne'
      have h2 : ((2 : ℝ) ^ Nat.log 2 (sqr N).card) ≤ s ^ 2 :=
        le_trans (by exact_mod_cast Nat.pow_log_le_self 2 h0) hcard
      have h3 := log_le_log (by positivity) h2
      rw [log_pow, log_pow] at h3
      exact_mod_cast h3
    have h4 : log s ≤ Q / α :=
      (log_le_rpow_div hs0.le hα).trans (div_le_div_of_nonneg_right hsQ hα.le)
    have h5 : ((Nat.log 2 (sqr N).card + 2 : ℕ) : ℝ) ≤ F * Q := by
      have h6 : ((Nat.log 2 (sqr N).card : ℕ) : ℝ) ≤ 2 * (Q / α) / log 2 := by
        rw [le_div_iff₀ hl2]
        linarith
      have e1 : F * Q = 3 * (2 * (Q / α) / log 2) + 6 * Q := by
        rw [hF]; field_simp; ring
      have h7 : 0 ≤ 2 * (Q / α) / log 2 := by positivity
      push_cast
      linarith
    refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans_eq (by ring)
  have huniq : ∀ᵐ a ∂P, (∀ q : ℤ × ℤ, (nearest (ω a) (xc q)).Subsingleton) ∧
      ∀ p : ℕ × ℤ, (nearest (ω a) (cen x e s W p.1 p.2)).Subsingleton :=
    (ae_all_iff.2 fun q => Rate.ae_nearest_unique hω _).and
      (ae_all_iff.2 fun p => Rate.ae_nearest_unique hω _)
  -- one factor
  have factor : ∀ (i : ℕ) (j j' : ℤ), ∫⁻ a, Fn i j j' (ω a) ^ (2 * b : ℝ) ∂P
      ≤ ENNReal.ofReal (G * exp (-κ * |((j' - j : ℤ) : ℝ)|)) := by
    intro i j j'
    set d : ℤ := j' - j with hd
    have hpow : ∀ a, Fn i j j' (ω a) ^ (2 * b : ℝ)
        = ENNReal.ofReal (exp (lam * X i j j' (ω a) / Q)) := by
      intro a
      simp only [hFn]
      rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul]
      congr 2
      rw [hlam]; ring
    simp only [hpow]
    have hdabs : |(d : ℝ)| ≤ (d : ℝ) ^ 2 := by
      rcases eq_or_ne d 0 with h | h
      · simp [h]
      have h1 : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs h
      rw [← sq_abs, pow_two]
      exact le_mul_of_one_le_left (abs_nonneg _) h1
    have hκ3 : κ * |(d : ℝ)| ≤ lam * c3 * (d : ℝ) ^ 2 := by
      rw [hκ]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (show min c3 (1 / (4 * μ)) ≤ c3 from min_le_left _ _)
        hlam0.le) hdabs
        (abs_nonneg _) (by positivity)
    have hfarX : ∀ a, X i j j' (ω a) ≤ s - far W s j j' / μ := fun a => by
      simp only [hX]
      exact Xp_le_far hμ0
    have efar : far W s j j' = |(d : ℝ)| * W - W - s := by
      unfold far
      rw [← hd]; ring
    rcases le_or_gt (4 * μ * s) (|(d : ℝ)| * W) with hbig | hsmall
    · -- far cells
      have key : ∀ a, exp (lam * X i j j' (ω a) / Q) ≤ exp (-κ * |(d : ℝ)|) := by
        intro a
        refine exp_le_exp.2 ?_
        have h1 : X i j j' (ω a) ≤ -(|(d : ℝ)| * W / (4 * μ)) := by
          refine (hfarX a).trans ?_
          have h2 : |(d : ℝ)| * W / 4 + μ * s ≤ far W s j j' := by
            have h3 := mul_le_mul_of_nonneg_right hμ hs0.le
            rw [efar]
            linarith
          have h4 := div_le_div_of_nonneg_right h2 hμ0.le
          rw [add_div, mul_div_cancel_left₀ _ hμ0.ne', div_div] at h4
          linarith
        rw [div_le_iff₀ hQ0]
        refine (mul_le_mul_of_nonneg_left h1 hlam0.le).trans ?_
        have h5 : κ ≤ lam * (1 / (4 * μ)) := by
          rw [hκ]
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) hlam0.le
        have h6 := mul_le_mul h5 (mul_le_mul_of_nonneg_left hQW (abs_nonneg (d : ℝ)))
          (by positivity) (by positivity)
        have e1 : lam * -(|(d : ℝ)| * W / (4 * μ)) = -(lam * (1 / (4 * μ)) * (|(d : ℝ)| * W)) := by
          ring
        have e2 : -κ * |(d : ℝ)| * Q = -(κ * (|(d : ℝ)| * Q)) := by ring
        rw [e1, e2]
        exact neg_le_neg h6
      refine (lintegral_mono fun a => ENNReal.ofReal_le_ofReal (key a)).trans ?_
      rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (exp_pos _).le hG1)
    -- near cells
    have hdW : |(d : ℝ)| * W ≤ 4 * μ * s := hsmall.le
    have hd2 : (d : ℝ) ^ 2 ≤ 16 * μ ^ 2 * s := by
      have h1 := pow_le_pow_left₀ (by positivity) hdW 2
      rw [mul_pow, sq_abs] at h1
      have h2 := mul_le_mul_of_nonneg_left hsW2 (sq_nonneg (d : ℝ))
      have h3 : (d : ℝ) ^ 2 * s ≤ 16 * μ ^ 2 * s * s := by
        refine h2.trans (h1.trans_eq (by ring))
      exact le_of_mul_le_mul_right h3 hs0
    have hd2Q : (d : ℝ) ^ 2 * Q ≤ 16 * μ ^ 2 * s := by
      have h1 := pow_le_pow_left₀ (by positivity) hdW 2
      rw [mul_pow, sq_abs, hW2] at h1
      have h3 : (d : ℝ) ^ 2 * Q * s ≤ 16 * μ ^ 2 * s * s := by
        refine le_trans (le_of_eq (by ring)) (h1.trans_eq (by ring))
      exact le_of_mul_le_mul_right h3 hs0
    set c : ℂ := cen x e s W i j with hc
    set c' : ℂ := cen x e s W (i + 1) j' with hc'
    set σ : ℝ := dist c c' with hσ
    have ecc : c' - c = e * ⟨s, (d : ℝ) * W⟩ := by
      have e1 : (⟨((i + 1 : ℕ) : ℝ) * s, (j' : ℝ) * W⟩ : ℂ) - ⟨(i : ℝ) * s, (j : ℝ) * W⟩
          = ⟨s, (d : ℝ) * W⟩ := by
        apply Complex.ext
        · simp only [Complex.sub_re]; push_cast; ring
        · simp only [Complex.sub_im, hd]; push_cast; ring
      rw [hc, hc', cen, cen, ← e1]; ring
    have eσ : σ = ‖(⟨s, (d : ℝ) * W⟩ : ℂ)‖ := by
      rw [hσ, dist_comm, dist_eq_norm, ecc, norm_mul, he, one_mul]
    have hσlo : s ≤ σ := by
      rw [eσ]
      exact (le_abs_self _).trans (Complex.abs_re_le_norm (⟨s, (d : ℝ) * W⟩ : ℂ))
    have hσhi : σ ≤ (1 + 4 * μ) * s := by
      rw [eσ]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      change |s| + |(d : ℝ) * W| ≤ (1 + 4 * μ) * s
      rw [abs_of_pos hs0, abs_mul, abs_of_pos hW0]
      linarith
    have hσ0 : 0 < σ := hs0.trans_le hσlo
    set fd : ℂ := (c' - c) / (σ : ℂ) with hfd
    have hσC : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ0.ne'
    have hfd1 : ‖fd‖ = 1 := by
      rw [hfd, norm_div, Complex.norm_real, norm_of_nonneg hσ0.le, ← dist_eq_norm, dist_comm,
        div_self hσ0.ne']
    have hfdσ : fd * (σ : ℂ) = c' - c := by rw [hfd, div_mul_cancel₀ _ hσC]
    have hff : fd * (starRingEnd ℂ) fd = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hfd1]
      simp
    have hσL : 9 / 8 * σ ≤ L := by
      refine le_trans ?_ hsL
      have h1 : 0 ≤ (1 + 4 * μ) * s := by positivity
      have e1 : B * s = 4 * ((1 + 4 * μ) * s) := by rw [hB]; ring
      linarith
    obtain ⟨Z, hZ, hZb⟩ := hfirst Ω P ω hω μ hμ L A hS c fd hfd1 σ (by linarith) hσL
    have hQσ : Qs α L A σ ≤ (1 + 4 * μ) * Q := by
      refine (Qs_mono hα.le hL0 hA0.le hσ0.le hσhi).trans ?_
      rw [Qs_mul hL0 (by positivity) hs0.le, ← hQ]
      refine mul_le_mul_of_nonneg_right ?_ hQ0.le
      have := rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 1 + 4 * μ by linarith)
        (show α ≤ 1 by linarith)
      rwa [rpow_one] at this
    have hQQσ : Q ≤ Qs α L A σ := by
      rw [hQ]
      exact Qs_mono hα.le hL0 hA0.le hs0.le hσlo
    set Zs : Ω → ℝ := fun a => |Z a| + Em i j a + Em (i + 1) j' a with hZs
    have hZsb : ExpBound P Zs (Cs * Q) := by
      have h1 : ExpBound P (fun a => |Z a|) (C1 * (1 + 4 * μ) * Q) := by
        refine (hZ.mono' (continuous_abs.comp_aestronglyMeasurable hZ.meas) le_rfl
          (ae_of_all _ fun a => by rw [abs_abs])).mono ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hQσ hC1.le
      have h2 := (h1.add (hEmb i j)).add (hEmb (i + 1) j')
      refine h2.mono (le_of_eq ?_)
      rw [hCs]; ring
    have hEm0 : ∀ i j a, 0 ≤ Em i j a := fun i j a => by
      obtain ⟨t, ht⟩ := hsqr
      exact (abs_nonneg _).trans (Finset.le_sup' (fun t => |er (cellAt (cen x e s W i j) t) a|) ht)
    -- the points to which the ends of a piece are tied
    have anchor : ∀ᵐ a ∂P, ∀ (i : ℕ) (j : ℤ), ∀ u ∈ Ends E (ω a) x e s W k i j,
        ∃ (z : ℂ) (h : ℝ) (p : List ℂ), Connects E (ω a) {u} (nearest (ω a) z) p ∧
          pathLength p ≤ Em i j a ∧ |h - j * W| ≤ W / 2 ∧
          dist z (x + e * ⟨i * s, h⟩) ≤ 1 ∧ dist z (cen x e s W i j) ≤ W ∧
          (nearest (ω a) z).Subsingleton := by
      filter_upwards [huniq, ae_all_iff.2 herc] with a hu hr i j u hmem
      obtain ⟨huV, ⟨q, hq, v, hv, huv, hN'⟩ | ⟨hfl, hnear⟩⟩ := hmem
      · obtain ⟨z, hz, hzq⟩ := near_point hN'
        obtain ⟨p, hp, hpl⟩ := hr q u huV v z huv hz hzq
        have hqc := dist_Gset he hq
        obtain ⟨h, hh, hdh⟩ := hq
        have hqN : dist (xc q) (cen x e s W i j) + 2 ≤ N := by
          have h1 := Nat.le_ceil W
          rw [hN]; push_cast
          linarith
        obtain ⟨t, ht, htq⟩ := cell_mem hqN
        refine ⟨xc q, h, p, hp, hpl.trans ?_, hh, hdh, by linarith, hu.1 q⟩
        refine (le_abs_self _).trans ?_
        have := Finset.le_sup' (fun t => |er (cellAt (cen x e s W i j) t) a|) ht
        rwa [htq] at this
      · have hj : j = 0 := hfl.2
        subst hj
        refine ⟨cen x e s W i 0, 0, [u], ?_, ?_, ?_, ?_, ?_, hu.2 (i, 0)⟩
        · exact ⟨fun w hw => by rw [List.mem_singleton.1 hw]; exact huV, List.isChain_singleton u,
            ⟨u, rfl, rfl⟩, ⟨u, hnear, rfl⟩⟩
        · simp only [pathLength]
          exact hEm0 _ _ _
        · simp only [Int.cast_zero, zero_mul, sub_zero, abs_zero]
          positivity
        · have e1 : cen x e s W i 0 = x + e * ⟨i * s, 0⟩ := by
            unfold cen
            congr 2
            apply Complex.ext <;> simp
          rw [e1, dist_self]
          exact zero_le_one
        · rw [dist_self]; exact hW0.le
    -- below the cost of a piece
    have low : ∀ᵐ a ∂P, ∀ l : List ℂ, Connects E (ω a) (Ends E (ω a) x e s W k i j)
        (Ends E (ω a) x e s W k (i + 1) j') l →
          s - 2 + c3 * (d : ℝ) ^ 2 * Q - 4 * c3 * Q - Zs a ≤ pathLength l / μ := by
      filter_upwards [anchor, hZb, Rate.ae_nearest_unique hω c] with a han hZa _ l hl
      obtain ⟨u, hu, hhead⟩ := hl.head
      obtain ⟨u', hu', hlast⟩ := hl.last
      obtain ⟨z, h, p, hp, hpl, hh, hzl, hzc, hzu⟩ := han i j u hu
      obtain ⟨z', h', p', hp', hpl', hh', hzl', hzc', hzu'⟩ := han (i + 1) j' u' hu'
      have hl' : Connects E (ω a) {u} {u'} l :=
        ⟨hl.mem, hl.chain, ⟨u, rfl, hhead⟩, ⟨u', rfl, hlast⟩⟩
      obtain ⟨m1, hm1, len1⟩ := connects_trans (connects_symm hE hp) hl'
      obtain ⟨m2, hm2, len2⟩ := connects_trans hm1 hp'
      have hT : Rate.T E (ω a) z z' ≤ pathLength p + pathLength l + pathLength p' := by
        have := routeDist_le hm2
        rw [len2, len1, Rate.pathLength_reverse] at this
        exact this
      have hT' : cst E μ (ω a) z z' ≤ pathLength l / μ + Em i j a + Em (i + 1) j' a := by
        have h1 : Rate.T E (ω a) z z' ≤ pathLength l + (Em i j a + Em (i + 1) j' a) := by
          linarith
        have h2 := div_le_div_of_nonneg_right h1 hμ0.le
        rw [add_div] at h2
        have h3 := div_le_self (add_nonneg (hEm0 i j a) (hEm0 (i + 1) j' a)) hμ
        unfold cst
        linarith
      -- the first bound
      set w : ℂ := (starRingEnd ℂ) fd * (z - c) with hw
      set w' : ℂ := (starRingEnd ℂ) fd * (z' - c') with hw'
      have nw : ‖w‖ ≤ W := by
        rw [hw, norm_mul, Complex.norm_conj, hfd1, one_mul, ← dist_eq_norm]
        exact hzc
      have nw' : ‖w'‖ ≤ W := by
        rw [hw', norm_mul, Complex.norm_conj, hfd1, one_mul, ← dist_eq_norm]
        exact hzc'
      have ez : c + fd * ⟨w.re, w.im⟩ = z := by
        rw [Complex.eta, hw, ← mul_assoc, hff, one_mul, add_sub_cancel]
      have ez' : c + fd * ⟨σ + w'.re, w'.im⟩ = z' := by
        have e1 : (⟨σ + w'.re, w'.im⟩ : ℂ) = (σ : ℂ) + w' := by
          apply Complex.ext <;> simp
        rw [e1, mul_add, hfdσ, hw', ← mul_assoc, hff, one_mul]
        ring
      have hWσ : W ≤ 1 * √(σ * Qs α L A σ) := by
        rw [one_mul, hW]
        exact sqrt_le_sqrt (mul_le_mul hσlo hQQσ hQ0.le hσ0.le)
      have hWσ' : W ≤ σ / 256 := by linarith
      have hfb := hZa w.re w.im w'.re w'.im
        (((Complex.abs_re_le_norm w).trans nw).trans hWσ')
        (((Complex.abs_im_le_norm w).trans nw).trans hWσ)
        (((Complex.abs_re_le_norm w').trans nw').trans hWσ')
        (((Complex.abs_im_le_norm w').trans nw').trans hWσ)
      rw [ez, ez'] at hfb
      have h4 := hfb hzu hzu'
      have h5 := (abs_le.1 (h4.trans (le_abs_self (Z a)))).1
      -- the distance
      have hdz : s - 2 + c3 * (d : ℝ) ^ 2 * Q - 4 * c3 * Q ≤ dist z z' := by
        set Δ : ℝ := h' - h with hΔ
        set w0 : ℂ := ⟨s, Δ⟩ with hw0
        have e1 : dist (x + e * ⟨i * s, h⟩) (x + e * ⟨((i + 1 : ℕ) : ℝ) * s, h'⟩) = ‖w0‖ := by
          rw [norm_unit_mul he, ← norm_neg]
          congr 1
          apply Complex.ext
          · simp only [hw0, Complex.neg_re, Complex.sub_re]; push_cast; ring
          · simp only [hw0, hΔ, Complex.neg_im, Complex.sub_im]; ring
        have h6 : ‖w0‖ - 2 ≤ dist z z' := by
          have t1 := dist_triangle4 (x + e * ⟨i * s, h⟩) z z' (x + e * ⟨((i + 1 : ℕ) : ℝ) * s, h'⟩)
          rw [e1, dist_comm _ z] at t1
          linarith
        have h7 : s ≤ ‖w0‖ := (le_abs_self _).trans (Complex.abs_re_le_norm w0)
        rcases le_or_gt |(d : ℝ)| 2 with hd3 | hd3
        · have h8 : (d : ℝ) ^ 2 ≤ 4 := by
            have := pow_le_pow_left₀ (abs_nonneg _) hd3 2
            rw [sq_abs] at this
            linarith
          have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ c3 * Q by positivity)
          linarith
        have hd3' : (3 : ℝ) ≤ |(d : ℝ)| := by
          have : (2 : ℤ) < |d| := by exact_mod_cast hd3
          exact_mod_cast (show (3 : ℤ) ≤ |d| by omega)
        have hΔd : |Δ - (d : ℝ) * W| ≤ W := by
          have e2 : Δ - (d : ℝ) * W = (h' - j' * W) - (h - j * W) := by
            rw [hΔ, hd]; push_cast; ring
          rw [e2]
          exact (abs_sub _ _).trans (by linarith)
        have hΔlo : |(d : ℝ)| * W / 3 ≤ |Δ| := by
          have h10 : |(d : ℝ) * W| - |Δ| ≤ |Δ - (d : ℝ) * W| := by
            rw [abs_sub_comm Δ]
            exact abs_sub_abs_le_abs_sub _ _
          rw [abs_mul, abs_of_pos hW0] at h10
          have h11 := mul_le_mul_of_nonneg_right hd3' hW0.le
          linarith
        have hΔhi : |Δ| ≤ |(d : ℝ)| * W + W := by
          have h10 := abs_sub_abs_le_abs_sub Δ ((d : ℝ) * W)
          rw [abs_mul, abs_of_pos hW0] at h10
          linarith
        have hR2 : ‖w0‖ ^ 2 = s ^ 2 + Δ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [hw0]; ring
        have hRhi : ‖w0‖ ≤ 6 * μ * s := by
          refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
          change |s| + |Δ| ≤ 6 * μ * s
          rw [abs_of_pos hs0]
          have h12 := mul_le_mul_of_nonneg_right hμ hs0.le
          linarith
        have hgain : (d : ℝ) ^ 2 * Q / (90 * μ) ≤ ‖w0‖ - s := by
          rw [div_le_iff₀ (by positivity)]
          have h13 := pow_le_pow_left₀ (by positivity) hΔlo 2
          rw [sq_abs, div_pow, mul_pow, sq_abs, hW2] at h13
          have h14 : Δ ^ 2 = (‖w0‖ - s) * (‖w0‖ + s) := by
            have : (‖w0‖ - s) * (‖w0‖ + s) = ‖w0‖ ^ 2 - s ^ 2 := by ring
            rw [this, hR2]; ring
          have h15 : ‖w0‖ + s ≤ 10 * μ * s := by
            have h12 := mul_le_mul_of_nonneg_right hμ hs0.le
            linarith
          have h16 := mul_le_mul_of_nonneg_left h15 (show 0 ≤ ‖w0‖ - s by linarith)
          have h17 : (d : ℝ) ^ 2 * Q * s ≤ (‖w0‖ - s) * (90 * μ) * s := by
            have e3 : (d : ℝ) ^ 2 * (s * Q) / 3 ^ 2 = (d : ℝ) ^ 2 * Q * s / 9 := by ring
            have e4 : (‖w0‖ - s) * (10 * μ * s) = (‖w0‖ - s) * (90 * μ) * s / 9 := by ring
            linarith
          exact le_of_mul_le_mul_right h17 hs0
        have h18 : c3 * (d : ℝ) ^ 2 * Q ≤ (d : ℝ) ^ 2 * Q / (90 * μ) := by
          have e5 : c3 * (d : ℝ) ^ 2 * Q = (d : ℝ) ^ 2 * Q / (180 * μ) := by rw [hc3]; ring
          rw [e5]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        have : 0 ≤ c3 * Q := by positivity
        linarith
      simp only [hZs]
      linarith
    set bad : Set Ω := {a | ¬ AllOcc (ω a) c n s} with hbad
    have hbm : MeasurableSet bad :=
      (measurableSet_allOcc (ω := ω) ⟨hω.locallyFinite, hω.measurable_count⟩ _ n hs0).compl
    set v1 : ℝ := exp (3 - κ * |(d : ℝ)|) with hv1
    set v2 : ℝ := exp (3 * s) with hv2
    have key : ∀ᵐ a ∂P, ENNReal.ofReal (exp (lam * X i j j' (ω a) / Q))
        ≤ ENNReal.ofReal (v1 * exp (|Zs a| / (Cs * Q)))
          + bad.indicator (fun _ => ENNReal.ofReal v2) a := by
      filter_upwards [low] with a hlow
      by_cases hocc : AllOcc (ω a) c n s
      · refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
        rw [hv1, ← exp_add]
        refine exp_le_exp.2 ?_
        have hX' : X i j j' (ω a) ≤ -(c3 * (d : ℝ) ^ 2 * Q) + 3 * Q + Zs a := by
          have hZs0 : 0 ≤ Zs a := by
            simp only [hZs]
            have := hEm0 i j a
            have := hEm0 (i + 1) j' a
            positivity
          set LB : ℝ := s - 2 + c3 * (d : ℝ) ^ 2 * Q - 4 * c3 * Q - Zs a with hLB
          have hDc : μ * min (B0 * s) LB
              ≤ Dc E (ω a) (Ends E (ω a) x e s W k i j) (Ends E (ω a) x e s W k (i + 1) j')
                (μ * (B0 * s)) := by
            refine le_csInf ⟨_, mem_insert _ _⟩ ?_
            rintro y (rfl | ⟨l, hl, rfl⟩)
            · exact mul_le_mul_of_nonneg_left (min_le_left _ _) hμ0.le
            have h1 := hlow l hl
            rw [le_div_iff₀ hμ0, mul_comm] at h1
            exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hμ0.le).trans h1
          have h2 : X i j j' (ω a) ≤ s - min (B0 * s) LB := by
            simp only [hX, Xp, ← hc]
            rw [if_pos hocc]
            refine sub_le_sub_left ?_ _
            rw [le_div_iff₀ hμ0, mul_comm]
            exact hDc.trans (le_max_left _ _)
          refine h2.trans ?_
          have h3 : c3 * (d : ℝ) ^ 2 * Q ≤ 16 * μ ^ 2 * s := by
            rw [mul_assoc]
            exact (mul_le_of_le_one_left (by positivity) (by linarith)).trans hd2Q
          rcases min_cases (B0 * s) LB with ⟨h4, _⟩ | ⟨h4, _⟩
          · rw [h4]
            have e1 : s - B0 * s = -(16 * μ ^ 2 * s) := by rw [hB0]; ring
            linarith
          · rw [h4, hLB]
            have h5 := mul_le_mul_of_nonneg_right hc34 hQ0.le
            linarith
        rw [div_le_iff₀ hQ0]
        refine (mul_le_mul_of_nonneg_left hX' hlam0.le).trans ?_
        have h6 : lam * Zs a ≤ |Zs a| / Cs := by
          rw [le_div_iff₀ hCs0]
          have h7 : lam * Cs ≤ 1 := by
            refine le_trans ?_ hlamCs
            exact mul_le_mul_of_nonneg_left (by linarith) hlam0.le
          have h8 := mul_le_mul h7 (le_abs_self (Zs a)) (by
            simp only [hZs]
            have := hEm0 i j a
            have := hEm0 (i + 1) j' a
            positivity) zero_le_one
          linarith
        have e1 : (3 - κ * |(d : ℝ)| + |Zs a| / (Cs * Q)) * Q
            = 3 * Q - κ * |(d : ℝ)| * Q + |Zs a| / Cs := by
          field_simp
        rw [e1]
        have h9 := mul_le_mul_of_nonneg_right hκ3 hQ0.le
        have h10 := mul_le_mul_of_nonneg_right hlam1 (show 0 ≤ 3 * Q by positivity)
        linarith
      · refine le_trans ?_ le_add_self
        rw [indicator_of_mem (show a ∈ bad from hocc), hv2]
        refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
        have h1 : X i j j' (ω a) ≤ 3 * s := by
          refine (hfarX a).trans ?_
          have h2 : -(2 * s) ≤ far W s j j' := by
            rw [efar]
            have : 0 ≤ |(d : ℝ)| * W := by positivity
            linarith
          have h3 := div_le_div_of_nonneg_right h2 hμ0.le
          rw [neg_div] at h3
          have h4 := div_le_self (show 0 ≤ 2 * s by positivity) hμ
          linarith
        rw [div_le_iff₀ hQ0]
        refine (mul_le_mul_of_nonneg_left h1 hlam0.le).trans ?_
        have h5 := mul_le_mul_of_nonneg_right hlam1 (show 0 ≤ 3 * s by positivity)
        have h6 := le_mul_of_one_le_right (show 0 ≤ 3 * s by positivity) hQ1
        linarith
    have hI1 : ∫⁻ a, ENNReal.ofReal (v1 * exp (|Zs a| / (Cs * Q))) ∂P
        ≤ ENNReal.ofReal (v1 * 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hZsb.integrable.const_mul _)
        (ae_of_all _ fun _ => by positivity), integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hZsb.le_two (exp_pos _).le)
    have hI2 : ENNReal.ofReal v2 * P bad ≤ ENNReal.ofReal
        (N0 ^ 2 * 41 ^ 2 * (2 * exp ((μ + 4) ^ 2 / 4)) * exp (-κ * |(d : ℝ)|)) := by
      refine (mul_le_mul_right (measure_not_allOcc hω c n hs1) _).trans ?_
      rw [← ENNReal.ofReal_mul (exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (2 * n + 1 : ℝ) ^ 2 ≤ (N0 * s) ^ 2 := pow_le_pow_left₀ (by positivity) h2n 2
      have h2 : s ^ 2 ≤ 2 * exp s := by
        have := quadratic_le_exp_of_nonneg hs0.le
        linarith
      have hκs : κ * |(d : ℝ)| ≤ μ * s := by
        refine hκ3.trans ?_
        have h3 : lam * c3 ≤ c3 := mul_le_of_le_one_left hc30.le hlam1
        have h4 := mul_le_mul h3 hd2 (sq_nonneg _) hc30.le
        refine h4.trans ?_
        have e1 : c3 * (16 * μ ^ 2 * s) = 16 / 180 * (μ * s) := by
          rw [hc3]; field_simp
        have : 0 ≤ μ * s := by positivity
        linarith
      have h5 : exp s * (v2 * exp (-s ^ 2))
          ≤ exp ((μ + 4) ^ 2 / 4) * exp (-κ * |(d : ℝ)|) := by
        rw [hv2, ← exp_add, ← exp_add, ← exp_add]
        refine exp_le_exp.2 ?_
        have e : (μ + 4) ^ 2 / 4 - (4 * s + μ * s - s ^ 2) = (s - (μ + 4) / 2) ^ 2 := by ring
        linarith [sq_nonneg (s - (μ + 4) / 2)]
      have h6 : s ^ 2 * (v2 * exp (-s ^ 2))
          ≤ 2 * exp ((μ + 4) ^ 2 / 4) * exp (-κ * |(d : ℝ)|) := by
        refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left h5 two_pos.le
      have h7 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ v2 * (41 ^ 2 * exp (-s ^ 2)) by positivity)
      have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ N0 ^ 2 * 41 ^ 2 by positivity)
      calc v2 * ((2 * n + 1) ^ 2 * (41 ^ 2 * exp (-s ^ 2)))
          = (2 * n + 1) ^ 2 * (v2 * (41 ^ 2 * exp (-s ^ 2))) := by ring
        _ ≤ (N0 * s) ^ 2 * (v2 * (41 ^ 2 * exp (-s ^ 2))) := h7
        _ = N0 ^ 2 * 41 ^ 2 * (s ^ 2 * (v2 * exp (-s ^ 2))) := by ring
        _ ≤ N0 ^ 2 * 41 ^ 2 * (2 * exp ((μ + 4) ^ 2 / 4) * exp (-κ * |(d : ℝ)|)) := h8
        _ = _ := by ring
    refine (lintegral_mono_ae key).trans ?_
    rw [lintegral_add_right _ (measurable_const.indicator hbm), lintegral_indicator_const hbm]
    refine (add_le_add hI1 hI2).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : v1 * 2 = 2 * exp 3 * exp (-κ * |(d : ℝ)|) := by
      rw [hv1, sub_eq_add_neg, exp_add, neg_mul]; ring
    have e2 : G * exp (-κ * |(d : ℝ)|) = 2 * exp 3 * exp (-κ * |(d : ℝ)|)
        + N0 ^ 2 * 41 ^ 2 * (2 * exp ((μ + 4) ^ 2 / 4)) * exp (-κ * |(d : ℝ)|)
        + exp (-κ * |(d : ℝ)|) := by rw [hG]; ring
    linarith [exp_pos (-κ * |(d : ℝ)|)]
  -- the sum over the lists of cells
  obtain ⟨D0, hD0b, hD00, hD0n⟩ := hhole Ω P ω hω x
  obtain ⟨D1, hD1b, hD10, hD1n⟩ := hhole Ω P ω hω (cen x e s W k 0)
  set H : Ω → ℝ := fun a => exp (θ * (9 * B0 + 1) * (D0 a + D1 a) / Q) with hH
  have hHm : AEMeasurable (fun a => ENNReal.ofReal (H a)) P :=
    (continuous_exp.comp_aestronglyMeasurable
      (((hD0b.meas.add hD1b.meas).const_mul (θ * (9 * B0 + 1))).mul_const Q⁻¹)).aemeasurable.ennreal_ofReal
  have hH2 : ∫⁻ a, ENNReal.ofReal (H a) ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal 2 := by
    have h1 := hD0b.add hD1b
    have hθH : 2 * θ * (9 * B0 + 1) * (Ch + Ch) ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_left
        (show θ ≤ 1 / (4 * (9 * B0 + 1) * (Ch + 1)) by rw [hθ]; exact min_le_right _ _)
        (show (0 : ℝ) ≤ 4 * (9 * B0 + 1) * (Ch + 1) by positivity)
      rw [mul_one_div_cancel (by positivity)] at h2
      have h3 : 0 ≤ θ * (9 * B0 + 1) := by positivity
      linarith
    have key : ∀ a, ENNReal.ofReal (H a) ^ (2 : ℝ)
        ≤ ENNReal.ofReal (exp (|D0 a + D1 a| / (Ch + Ch))) := by
      intro a
      rw [ENNReal.ofReal_rpow_of_pos (exp_pos _)]
      try simp only [hH]
      rw [← exp_mul]
      refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
      have h0 : 0 ≤ D0 a + D1 a := add_nonneg (hD00 a) (hD10 a)
      rw [abs_of_nonneg h0, le_div_iff₀ (by positivity)]
      have h2 := mul_le_mul_of_nonneg_right hθH h0
      have h3 : θ * (9 * B0 + 1) * (D0 a + D1 a) / Q ≤ θ * (9 * B0 + 1) * (D0 a + D1 a) :=
        div_le_self (by positivity) hQ1
      have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 2 * (Ch + Ch) by positivity)
      linarith
    refine (lintegral_mono key).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal h1.integrable (ae_of_all _ fun _ => (exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal h1.le_two
  set dz : (Fin k → ℤ) → ℕ → ℤ := fun d m => if h : m < k then d ⟨m, h⟩ else 0 with hdz
  set Jd : (Fin k → ℤ) → ℕ → ℤ := fun d i => ∑ m ∈ Finset.range i, dz d m with hJd
  set Pd : (Fin k → ℤ) → Ω → ℝ≥0∞ := fun d a =>
    ∏ i ∈ Finset.range k, Fn i (Jd d i) (Jd d (i + 1)) (ω a) with hPd
  have hPm : ∀ d, Measurable (Pd d) := fun d =>
    Finset.measurable_prod _ fun i _ => (hFm _ _ _).comp (Law.measurable_conf hω)
  have term : ∀ d : Fin k → ℤ, ∫⁻ a, Pd d a * ENNReal.ofReal (H a) ∂P
      ≤ (∏ i, ENNReal.ofReal (f0 (d i))) * ENNReal.ofReal 2 := by
    intro d
    have hJ : ∀ i, Jd d (i + 1) - Jd d i = dz d i := fun i => by
      simp only [hJd, Finset.sum_range_succ, add_sub_cancel_left]
    have hsq : ∫⁻ a, Pd d a ^ (2 : ℝ) ∂P ≤ ∏ i ∈ Finset.range k,
        ENNReal.ofReal (G * exp (-κ * |(dz d i : ℝ)|)) ^ (1 / b : ℝ) := by
      have e1 : ∀ a, Pd d a ^ (2 : ℝ)
          = ∏ i ∈ Finset.range k, Fn i (Jd d i) (Jd d (i + 1)) (ω a) ^ (2 : ℝ) := fun a => by
        simp only [hPd]
        rw [ENNReal.prod_rpow_of_nonneg two_pos.le]
      simp only [e1]
      refine (lintegral_prod_classes hω hb0
        (fun i => closedBall (cen x e s W i (Jd d i)) ρ) (fun _ => measurableSet_closedBall)
        (fun i _ i' _ hne hmod => ?_)
        (fun i V => Fn i (Jd d i) (Jd d (i + 1)) V ^ (2 : ℝ))
        (fun i _ => (hFm _ _ _).pow_const _) (fun i _ V => by
          simp only [hFn, hloc])).trans (Finset.prod_le_prod' fun i _ => ?_)
      · refine closedBall_disjoint_closedBall ?_
        have h1 : (b : ℝ) ≤ |(i : ℝ) - i'| := by
          have h2 : (b : ℤ) ∣ (i : ℤ) - i' := by
            have : (i : ℤ) % b = (i' : ℤ) % b := by exact_mod_cast hmod
            exact Int.ModEq.dvd (Int.ModEq.symm this)
          have h3 : (i : ℤ) - i' ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
          have h4 := Int.le_of_dvd (abs_pos.2 h3) ((dvd_abs _ _).2 h2)
          exact_mod_cast h4
        have h5 : |(i : ℝ) - i'| * s ≤ dist (cen x e s W i (Jd d i)) (cen x e s W i' (Jd d i')) := by
          unfold cen
          rw [norm_unit_mul he]
          refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
          rw [Complex.sub_re]
          change _ = |(i : ℝ) * s - (i' : ℝ) * s|
          rw [← sub_mul, abs_mul, abs_of_pos hs0]
        have h6 := mul_le_mul_of_nonneg_right h1 hs0.le
        have h7 := mul_lt_mul_of_pos_right hb2R hs0
        linarith
      · refine ENNReal.rpow_le_rpow ?_ (by positivity)
        have h1 := factor i (Jd d i) (Jd d (i + 1))
        rw [hJ] at h1
        refine le_trans (le_of_eq (lintegral_congr fun a => ?_)) h1
        rw [← ENNReal.rpow_mul]
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
      (f := Pd d) (g := fun a => ENNReal.ofReal (H a)) (hPm d).aemeasurable hHm
    refine le_trans h1 (mul_le_mul' ?_ ?_)
    · refine (ENNReal.rpow_le_rpow hsq (by positivity)).trans (le_of_eq ?_)
      rw [← ENNReal.prod_rpow_of_nonneg (by positivity), ← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun i _ => ?_
      have e1 : dz d i = d i := by simp only [hdz, dif_pos i.2, Fin.eta]
      rw [← ENNReal.rpow_mul, e1, ENNReal.ofReal_rpow_of_pos (by
        have := exp_pos (-κ * |(d i : ℝ)|)
        positivity)]
      congr 1
      simp only [hf0d]
      rw [mul_rpow (by positivity) (exp_pos _).le, ← exp_mul]
      have e2 : (1 / b : ℝ) * (1 / 2) = 1 / (2 * b) := by ring
      rw [e2]
      congr 2
      ring
    · refine (ENNReal.rpow_le_rpow hH2 (by positivity)).trans ?_
      have := ENNReal.rpow_le_rpow_of_exponent_le (x := ENNReal.ofReal 2) (y := 1 / 2) (z := 1)
        (ENNReal.one_le_ofReal.2 one_le_two) (by norm_num)
      rwa [ENNReal.rpow_one] at this
  have ey : cen x e s W k 0 = x + e * ((k * s : ℝ) : ℂ) := by
    unfold cen
    congr 2
    apply Complex.ext <;> simp
  set wt : (Fin k → ℤ) → ℝ := fun d => exp (κ' * ∑ i, |(d i : ℝ)|) with hwt
  set Gv : Ω → ℝ≥0∞ := fun a =>
    ∑' d : Fin k → ℤ, ENNReal.ofReal (wt d) * (Pd d a * ENNReal.ofReal (H a)) with hGv
  have hm : ∀ d, AEMeasurable (fun a => Pd d a * ENNReal.ofReal (H a)) P := fun d =>
    (hPm d).aemeasurable.mul hHm
  have hm' : ∀ d, AEMeasurable
      (fun a => ENNReal.ofReal (wt d) * (Pd d a * ENNReal.ofReal (H a))) P := fun d =>
    (hm d).const_mul _
  refine ⟨Gv, aemeasurable_series hm', ?_, ?_⟩
  swap
  · filter_upwards [hω.ae_nearest, hD0n, hD1n] with a hn h0 h1 l hl hlen
    rw [← ey] at hl hlen ⊢
    set y : ℂ := cen x e s W k 0 with hy
    set d0 : ℝ := if ∀ u ∈ nearest (ω a) x, dist x u ≤ s / 4 then min (D0 a) (s / 4) else D0 a
      with hd0
    set d1 : ℝ := if ∀ u ∈ nearest (ω a) y, dist y u ≤ s / 4 then min (D1 a) (s / 4) else D1 a
      with hd1
    have h0' : ∀ u ∈ nearest (ω a) x, dist x u ≤ d0 := by
      intro u hu
      rw [hd0]
      split
      · rename_i h
        exact le_min (h0 u hu) (h u hu)
      · exact h0 u hu
    have h1' : ∀ u ∈ nearest (ω a) y, dist y u ≤ d1 := by
      intro u hu
      rw [hd1]
      split
      · rename_i h
        exact le_min (h1 u hu) (h u hu)
      · exact h1 u hu
    have d0D : d0 ≤ D0 a := by
      rw [hd0]; split
      exacts [min_le_left _ _, le_rfl]
    have d1D : d1 ≤ D1 a := by
      rw [hd1]; split
      exacts [min_le_left _ _, le_rfl]
    obtain ⟨j, j0, jk, hj, hcut⟩ := decompose_cuts (W := W) (μ := μ) (B := B0) (k := k) (n := n)
      hE he hs0 hW0 hμ hB01 hk hl h0' h1'
    refine ⟨j, j0, jk, ?_, fun g0 g1 i hi1 hik => ?_⟩
    swap
    · have e0 : d0 < s / 2 := by
        rw [hd0, if_pos g0]
        exact (min_le_right _ _).trans_lt (by linarith)
      have e1 : d1 < s / 2 := by
        rw [hd1, if_pos g1]
        exact (min_le_right _ _).trans_lt (by linarith)
      have := hcut e0 e1 i hi1 hik
      rwa [hW] at this
    set d : Fin k → ℤ := fun m => j (m.1 + 1) - j m.1 with hd
    have hJj : ∀ i ≤ k, Jd d i = j i := by
      intro i hi
      have e1 : Jd d i = ∑ m ∈ Finset.range i, (j (m + 1) - j m) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmk : m < k := (Finset.mem_range.1 hm).trans_le hi
        simp only [hdz, dif_pos hmk, hd]
      rw [e1, Finset.sum_range_sub j, j0, sub_zero]
    have esum : ∑ i ∈ Finset.range k, |((j (i + 1) - j i : ℤ) : ℝ)| = ∑ i, |(d i : ℝ)| :=
      (Fin.sum_univ_eq_sum_range (fun i => |((j (i + 1) - j i : ℤ) : ℝ)|) k).symm
    refine le_trans ?_ (ENNReal.le_tsum d)
    have eP : Pd d a = ENNReal.ofReal (exp (∑ i ∈ Finset.range k,
        θ * X i (j i) (j (i + 1)) (ω a) / Q)) := by
      rw [exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hik := Finset.mem_range.1 hi
      rw [hJj i hik.le, hJj (i + 1) hik]
      try simp only [hFn]
    rw [eP, ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    try simp only [hH]
    try simp only [hwt]
    rw [← exp_add, ← exp_add, esum, add_comm]
    refine exp_le_exp.2 (add_le_add le_rfl ?_)
    rw [← Finset.sum_div, ← Finset.mul_sum, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hQ0.le
    rw [mul_assoc θ, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hθ0.le
    have : cst E μ (ω a) x y = pathLength l / μ := by rw [hlen]; rfl
    rw [this]
    have h5 := mul_le_mul_of_nonneg_left (add_le_add d0D d1D)
      (show (0 : ℝ) ≤ 9 * B0 + 1 by positivity)
    simp only [hX]
    linarith
  have term' : ∀ d : Fin k → ℤ,
      ∫⁻ a, ENNReal.ofReal (wt d) * (Pd d a * ENNReal.ofReal (H a)) ∂P
        ≤ (∏ i, ENNReal.ofReal (f (d i))) * ENNReal.ofReal 2 := by
    intro d
    rw [lintegral_const_mul'' _ (hm d)]
    refine (mul_le_mul' le_rfl (term d)).trans_eq ?_
    have e : ENNReal.ofReal (wt d) = ∏ i, ENNReal.ofReal (exp (κ' * |(d i : ℝ)|)) := by
      simp only [hwt]
      rw [Finset.mul_sum, exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
    rw [e, ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le, mul_comm]
  simp only [hGv]
  rw [lintegral_tsum hm']
  refine (ENNReal.tsum_le_tsum term').trans ?_
  have esum : ∑' d : Fin k → ℤ, (∏ i, ENNReal.ofReal (f (d i))) * ENNReal.ofReal 2
      = ENNReal.ofReal (Sf ^ k * 2) := by
    rw [ENNReal.tsum_mul_right, tsum_pi_prod (fun m => ENNReal.ofReal (f m)),
      ← ENNReal.ofReal_tsum_of_nonneg hf0 hfs, ← hSf, ← ENNReal.ofReal_pow hSf0,
      ← ENNReal.ofReal_mul (pow_nonneg hSf0 _)]
  rw [esum]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : Sf ^ k * 2 ≤ (2 * Sf) ^ k := by
    rw [mul_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hSf0 _)
    exact le_self_pow₀ one_le_two (by omega)
  exact h4.trans (pow_le_pow_left₀ (by positivity) (by linarith) k)

/-- **Statement (2.2).** -/
theorem exists_lower (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ) (hα : 0 < α)
    (hα3 : α ≤ 1 / 3) (μ : ℝ) (hμ : 1 ≤ μ) :
    ∃ θ C B : ℝ, 0 < θ ∧ 1 ≤ C ∧ 1 ≤ B ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (ω : Ω → Set ℂ), IsPoissonProcess P ω →
        ∀ L A : ℝ, Setting E μ P ω α L A → ∀ (x e : ℂ), ‖e‖ = 1 → ∀ (s : ℝ) (k : ℕ),
          1000000 ≤ s → Qs α L A s ≤ s / 1000000 → B * s ≤ L → 1 ≤ k →
            ∫⁻ a, ENNReal.ofReal (exp (θ * max (k * s - cst E μ (ω a) x (x + e * ((k * s : ℝ) : ℂ)))
                0 / Qs α L A s)) ∂P
              ≤ ENNReal.ofReal (C ^ k) := by
  obtain ⟨θ, κ, C, B, hθ, hκ, hC, hB, h⟩ := exists_lower_paths.{u} E hE α hα hα3 μ hμ
  refine ⟨θ, 2 * C, B, hθ, by linarith, hB,
    fun Ω _ P _ ω hω L A hS x e he s k hs hQs hsL hk => ?_⟩
  obtain ⟨Gv, hGm, hGi, hG⟩ := h Ω P ω hω L A hS x e he s k hs hQs hsL hk
  have key : ∀ᵐ a ∂P, ENNReal.ofReal (exp (θ * max (k * s
        - cst E μ (ω a) x (x + e * ((k * s : ℝ) : ℂ))) 0 / Qs α L A s)) ≤ 1 + Gv a := by
    filter_upwards [hω.ae_exists_shortest hE, hω.ae_nearest, hG] with a ha hn hg
    set y : ℂ := x + e * ((k * s : ℝ) : ℂ) with hy
    have := ha ∅ finite_empty (nearest (ω a) x) (nearest (ω a) y) (hn x).2
      (fun w hw => Or.inl hw.1) (fun w hw => Or.inl hw.1) (hn x).1 (hn y).1
    rw [union_empty] at this
    obtain ⟨l, hl, hlen⟩ := this
    rcases le_total (k * s - cst E μ (ω a) x y) 0 with hle | hle
    · rw [max_eq_right hle, mul_zero, zero_div, exp_zero, ENNReal.ofReal_one]
      exact le_self_add
    rw [max_eq_left hle]
    obtain ⟨j, -, -, hj, -⟩ := hg l hl hlen
    refine le_trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)) (hj.trans le_add_self)
    exact le_add_of_nonneg_right (mul_nonneg hκ.le (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  refine (lintegral_mono_ae key).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  refine (add_le_add le_rfl hGi).trans ?_
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (pow_nonneg hC0 _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 1 ≤ C ^ k := one_le_pow₀ hC
  have h2 : (2 : ℝ) ≤ 2 ^ k := le_self_pow₀ one_le_two (by omega)
  have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hC0 k)
  rw [mul_pow]
  linarith

end Ch2
end ProximityRoutesKPZ
