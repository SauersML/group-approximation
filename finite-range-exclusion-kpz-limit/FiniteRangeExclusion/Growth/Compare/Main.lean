/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Compare.BoxEnds
public import FiniteRangeExclusion.Growth.Rings.Rising

/-!
# The comparison of the two forms in the box

After a short time the form of the window moves is at most a constant times the form of the single
flips, up to a small multiple of the energies and an error that vanishes for large boxes.  This is
the statement `Comparison`.  The constant depends on the length of the windows, on a lower bound for
the two rates, on an upper bound for the rate of the window moves and on the small factor, but not
on the size of the box, the slopes or an upper bound for the rates.

* `window_le_flip`: the inequality, with all parameters.
* `comparison_of_corner`: the choice of the parameters.  The only hypothesis is that the fronts with
  height `0` at the site `0` have together the weight one.
-/

@[expose] public section

set_option autoImplicit false

open Filter Finset Topology
open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Growth.Compare

variable {N m : ℕ}

theorem flipForm_nonneg {a b : ℝ} {F G : Front → ℝ} (hF : Monotone F) (hG : Monotone G) :
    0 ≤ flipForm N a b F G :=
  Finset.sum_nonneg fun y _ ↦ tsum_nonneg fun h ↦ mul_nonneg (Front.boxWeight_nonneg N a b h)
    (mul_nonneg (flipDiff_nonneg hF y h) (flipDiff_nonneg hG y h))

theorem flipDiff_le_abs (y : ℤ) (F : Front → ℝ) (h : Front) :
    flipDiff y F h ≤ |F (h.flip y) - F h| := by
  unfold flipDiff Front.up Front.down
  split_ifs
  · rw [sub_self]
    exact abs_nonneg _
  · exact le_abs_self _
  · rw [abs_sub_comm]
    exact le_abs_self _
  · rw [sub_self]
    exact abs_nonneg _

theorem flipDiff_le_one {F : Front → ℝ} (h0 : ∀ h, 0 ≤ F h) (h1 : ∀ h, F h ≤ 1) (y : ℤ)
    (h : Front) : flipDiff y F h ≤ 1 := by
  unfold flipDiff
  linarith [h1 (h.up y), h0 (h.down y)]

/-- The terms of the form of the single flips are summable. -/
theorem summable_flipDiff {a b D D' : ℝ}
    (hw : Summable fun h : Front ↦ boxWeight N a b h * Real.exp (-|(h 0 : ℝ)|))
    {F G : Front → ℝ} (hF : Rising D F) (hG : Rising D' G) (y : Inner N) :
    Summable fun h ↦ boxWeight N a b h * (flipDiff y F h * flipDiff y G h) := by
  have h1 := (Sign.summable_flip hw y (Sign.summable_near' hw hF)).abs
  refine Summable.of_nonneg_of_le (fun h ↦ mul_nonneg (Front.boxWeight_nonneg N a b h)
    (mul_nonneg (flipDiff_nonneg hF.mono y h) (flipDiff_nonneg hG.mono y h))) (fun h ↦ ?_) h1
  rw [abs_mul, abs_of_nonneg (Front.boxWeight_nonneg N a b h)]
  refine mul_le_mul_of_nonneg_left ?_ (Front.boxWeight_nonneg N a b h)
  exact (mul_le_of_le_one_right (flipDiff_nonneg hF.mono y h)
    (flipDiff_le_one hG.nonneg hG.le_one y h)).trans (flipDiff_le_abs y F h)

/-- **The inequality with all parameters.**  Here `c` is a lower bound for the mean number of rings
of the clocks at single sites, and `K` bounds the good blocks. -/
theorem window_le_flip (hC : CornerMeanOne) (hN : 0 < N) (hm : 0 < m)
    {a b p q k δ c τ e D D' : ℝ} {K : ℕ} {B G : Front → ℝ} (hab : |a - b| ≤ 1 / 2)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k) (hpq : |p - q| ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hc : 0 < c) (hc1 : c ≤ 1) (hcp : c ≤ δ * p) (hcq : c ≤ δ * q) (hτ : 0 < τ) (he : 0 ≤ e)
    (hB : Rising D B) (hG : Rising D G) (hV : Rising D' ((boxRule N m a b p q k).semi δ G))
    (htail : SmallTail (Near (N := N)) (tidyRule N m hN a b p q k) (support N m) (Inside N)
      (wins N m) δ (fun n ↦ 2 ^ n) K (ENNReal.ofReal (τ ^ 2)))
    (hends : ∑ x, ∑' h, mass a b h * winSum (height (N := N)) (wins N m x) h (fun f ↦
      rest (Near (N := N)) (support N m) (tidyRule N m hN a b p q k) δ K
        (fun B ↦ ¬ Inside N B) (wins N m x) (fun g : TidyFront N ↦ G g.1) f) ≤
      ENNReal.ofReal e) :
    windowForm N m a b B ((boxRule N m a b p q k).semi δ G) ≤
      2 * (((m * 2 ^ m : ℕ) : ℝ) * ((m * 2 ^ m : ℕ) : ℝ) *
        ((K + (m ^ 2 + 4 * m) : ℕ) / c) ^ (m ^ 2 + 4 * m)) *
          flipForm N a b B ((boxRule N m a b p q k).semi δ G) +
      6 * τ * (((m * 2 ^ m : ℕ) : ℝ) * ((m * 2 ^ m : ℕ) : ℝ)) *
        (flipForm N a b B B + flipForm N a b G G) + 2 * ((m * 2 ^ m : ℕ) : ℝ) * e := by
  have hw := Sign.summable_exp hab (hC N a b hN).summable
  have hsemi : (tidyRule N m hN a b p q k).semi δ (fun g : TidyFront N ↦ G g.1) =
      fun h : TidyFront N ↦ (boxRule N m a b p q k).semi δ G h.1 :=
    funext fun h ↦ semi_tidyRule hN δ G h
  obtain ⟨V, hVdef⟩ : ∃ V, V = (boxRule N m a b p q k).semi δ G := ⟨_, rfl⟩
  rw [← hVdef] at hV hsemi ⊢
  have uB : UnitMono (height (N := N)) (fun h : TidyFront N ↦ B h.1) :=
    unitMono_box hB.mono hB.nonneg hB.le_one
  have uG : UnitMono (height (N := N)) (fun h : TidyFront N ↦ G h.1) :=
    unitMono_box hG.mono hG.nonneg hG.le_one
  have key := oneTime (adm := Inside N) (ν := mass a b) (isHeights_box hN)
    (isLocal_box hN hm a b hp hq hk) (wins N m) (innerSites N) δ c 2 τ (m ^ 2 + 4 * m) K
    (m * 2 ^ m) (m * 2 ^ m) (fun n ↦ 2 ^ n) (ENNReal.ofReal e) hδ hc hc1 zero_le_two hτ
    (wins_subset hN) (fun _ ↦ Inside.subset) (connects_box hN a b k hcp hcq)
    (fewFlips_box hN a b) (blockMeasure_box hN hm a b hp hq hk hpq) htail _ _ uB uG hends
  rw [hsemi] at key
  -- the three energies
  have E1 := energy_le hN a b hB.mono hV.mono (summable_flipDiff hw hB hV)
  have E2 := energy_le hN a b hB.mono hB.mono (summable_flipDiff hw hB hB)
  have E3 := energy_le hN a b hG.mono hG.mono (summable_flipDiff hw hG hG)
  have n1 : 0 ≤ flipForm N a b B V := flipForm_nonneg hB.mono hV.mono
  have n2 : 0 ≤ flipForm N a b B B := flipForm_nonneg hB.mono hB.mono
  have n3 : 0 ≤ flipForm N a b G G := flipForm_nonneg hG.mono hG.mono
  have hBb : Sign.Bdd B := ⟨1, fun h ↦ abs_le.2 ⟨by linarith [hB.nonneg h], hB.le_one h⟩⟩
  have W := windowForm_le (m := m) hN a b hB.mono hV.mono hBb fun x ↦
    Sign.summable_window hw x (Sign.summable_near' hw hV)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((m * 2 ^ m : ℕ) : ℝ) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact Nat.cast_nonneg _
  have hM' : ((m * 2 ^ m : ℕ) : ℝ≥0∞) = ENNReal.ofReal M := by rw [hM, ENNReal.ofReal_natCast]
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ((K + (m ^ 2 + 4 * m) : ℕ) / c) ^ (m ^ 2 + 4 * m) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    exact pow_nonneg (div_nonneg (Nat.cast_nonneg _) hc.le) _
  rw [hM', ← hQ] at key
  rw [← hM, ← hQ]
  have hx0 := (Real.exp_pos (δ * 2)).le
  -- everything in real numbers
  have R : ENNReal.ofReal (windowForm N m a b B V) ≤ ENNReal.ofReal (2 * (M * M * Q *
      flipForm N a b B V + τ * M * (M * flipForm N a b B B +
        M * Real.exp (δ * 2) * flipForm N a b G G) + M * e)) := by
    refine (W.trans (mul_le_mul' le_rfl (key.trans (add_le_add (add_le_add
      (mul_le_mul' le_rfl E1) (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl E2)
        (mul_le_mul' le_rfl E3)))) le_rfl)))).trans (le_of_eq ?_)
    have k1 : 0 ≤ M * M * Q * flipForm N a b B V :=
      mul_nonneg (mul_nonneg (mul_nonneg hM0 hM0) hQ0) n1
    have k2 : 0 ≤ M * flipForm N a b B B := mul_nonneg hM0 n2
    have k3 : 0 ≤ M * Real.exp (δ * 2) * flipForm N a b G G :=
      mul_nonneg (mul_nonneg hM0 hx0) n3
    have k4 : 0 ≤ τ * M := mul_nonneg hτ.le hM0
    have k5 : 0 ≤ τ * M * (M * flipForm N a b B B +
        M * Real.exp (δ * 2) * flipForm N a b G G) := mul_nonneg k4 (add_nonneg k2 k3)
    have k6 : 0 ≤ M * e := mul_nonneg hM0 he
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_add (add_nonneg k1 k5) k6,
      ENNReal.ofReal_add k1 k5, ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hM0 hM0) hQ0),
      ENNReal.ofReal_mul (mul_nonneg hM0 hM0), ENNReal.ofReal_mul hM0, ENNReal.ofReal_mul k4,
      ENNReal.ofReal_mul hτ.le, ENNReal.ofReal_add k2 k3, ENNReal.ofReal_mul hM0,
      ENNReal.ofReal_mul (mul_nonneg hM0 hx0), ENNReal.ofReal_mul hM0, ENNReal.ofReal_mul hM0,
      ENNReal.ofReal_ofNat]
  have hexp : Real.exp (δ * 2) ≤ 3 :=
    (Real.exp_le_exp.2 (by linarith : δ * 2 ≤ 1)).trans
      (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hreal : 2 * (M * M * Q * flipForm N a b B V + τ * M * (M * flipForm N a b B B +
      M * Real.exp (δ * 2) * flipForm N a b G G) + M * e) ≤
      2 * (M * M * Q) * flipForm N a b B V +
        6 * τ * (M * M) * (flipForm N a b B B + flipForm N a b G G) + 2 * M * e := by
    have r0 : 0 ≤ τ * (M * M) := mul_nonneg hτ.le (mul_nonneg hM0 hM0)
    have r1 : τ * (M * M) * (Real.exp (δ * 2) * flipForm N a b G G) ≤
        τ * (M * M) * (3 * flipForm N a b G G) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp n3) r0
    have r2 : 0 ≤ τ * (M * M) * flipForm N a b B B := mul_nonneg r0 n2
    linarith
  have hpos : 0 ≤ 2 * (M * M * Q) * flipForm N a b B V +
      6 * τ * (M * M) * (flipForm N a b B B + flipForm N a b G G) + 2 * M * e := by
    have r0 := mul_nonneg hM0 hM0
    exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg zero_le_two (mul_nonneg r0 hQ0)) n1)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hτ.le) r0) (add_nonneg n2 n3)))
      (mul_nonneg (mul_nonneg zero_le_two hM0) he)
  exact (ENNReal.ofReal_le_ofReal_iff hpos).1 (R.trans (ENNReal.ofReal_le_ofReal hreal))

/-! ### The choice of the parameters -/

/-- In a short time the clocks at single sites still ring often enough, whatever the rates. -/
theorem short_time {κ c₀ p q w : ℝ} (hκ : 0 ≤ κ) (hc : 0 < c₀) (hp : c₀ ≤ p) (hq : c₀ ≤ q)
    (hqp : q ≤ p + 1) (hw : 0 ≤ w) :
    κ * c₀ / (10 * c₀ + 6 + w) ≤ κ / (5 * (p + q) + w + 1) * p := by
  have h1 : 0 < 10 * c₀ + 6 + w := by linarith
  have h2 : 0 < 5 * (p + q) + w + 1 := by linarith
  rw [div_mul_eq_mul_div, div_le_div_iff₀ h1 h2]
  have h3 : c₀ * (5 * (p + q) + w + 1) ≤ p * (10 * c₀ + 6 + w) := by
    have h4 := mul_le_mul_of_nonneg_left hqp hc.le
    have h5 := mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ 6 + w)
    linarith
  calc κ * c₀ * (5 * (p + q) + w + 1) = κ * (c₀ * (5 * (p + q) + w + 1)) := by ring
    _ ≤ κ * (p * (10 * c₀ + 6 + w)) := mul_le_mul_of_nonneg_left h3 hκ
    _ = κ * p * (10 * c₀ + 6 + w) := by ring

/-- In a short time each site is touched rarely. -/
theorem site_bound (hN : 0 < N) (a b : ℝ) {p q k δ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k)
    (hδ : 0 ≤ δ) (h : δ * (5 * (p + q) + m * k) ≤ (1 / 16) ^ m) (v : Site N) :
    ∑ i, (if v ∈ support N m i then hits (tidyRule N m hN a b p q k) δ i else 0) ≤
      (1 / 16) ^ m := by
  lift p to ℝ≥0 using hp
  lift q to ℝ≥0 using hq
  lift k to ℝ≥0 using hk
  lift δ to ℝ≥0 using hδ
  refine (Quiet.sum_support_le (tidyRule N m hN a b p q k) a b p q k δ rfl v).trans
    (NNReal.coe_le_coe.1 ?_)
  push_cast
  exact h

/-- Windows without sites do nothing. -/
theorem windowForm_zero (a b : ℝ) (F G : Front → ℝ) : windowForm N 0 a b F G = 0 := by
  have h1 : ∀ (x : ℤ) (h : Front), windowMean 0 x G h = G h := by
    intro x h
    have h2 : ∀ σ : Equiv.Perm (Fin (0 + 1)), h.redraw x σ = h := fun σ ↦
      Front.ext_iff'.2 fun z ↦ Front.redraw_outside x σ h (by omega)
    have h3 : ((0 + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [windowMean, Finset.sum_congr rfl fun σ _ ↦ congrArg G (h2 σ), Finset.sum_const,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ h3
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  simp only [h1, sub_self, mul_zero, tsum_zero]

/-- **The comparison of the two forms**, from the fact that the corner is a probability. -/
theorem comparison_of_corner (hC : CornerMeanOne) : Comparison := by
  intro m c₀ k₁ ε hc₀ hk₁ hε
  rcases m.eq_zero_or_pos with rfl | hm
  · refine ⟨0, le_rfl, fun p q _ _ _ ↦ ⟨1 / 2, by norm_num, le_rfl, fun D e he ↦
      ⟨0, fun N _ a b k B G _ _ _ _ hB hG ↦ ?_⟩⟩⟩
    intro V
    have n2 : 0 ≤ flipForm N a b B B := flipForm_nonneg hB.mono hB.mono
    have n3 : 0 ≤ flipForm N a b G G := flipForm_nonneg hG.mono hG.mono
    have n4 := mul_nonneg hε.le (add_nonneg n2 n3)
    rw [windowForm_zero, zero_mul, zero_add]
    linarith
  -- the constants that depend neither on the rates nor on the box
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((m * 2 ^ m : ℕ) : ℝ) := ⟨_, rfl⟩
  have hM0 : 0 < M := by
    rw [hM]
    exact Nat.cast_pos.2 (Nat.mul_pos hm (pow_pos two_pos m))
  have hMM : 0 < 6 * (M * M) := mul_pos (by norm_num) (mul_pos hM0 hM0)
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = ε / (6 * (M * M)) := ⟨_, rfl⟩
  have hτ : 0 < τ := by
    rw [hτdef]
    exact div_pos hε hMM
  have hτε : 6 * τ * (M * M) = ε := by
    rw [hτdef]
    calc 6 * (ε / (6 * (M * M))) * (M * M) = ε / (6 * (M * M)) * (6 * (M * M)) := by ring
      _ = ε := div_mul_cancel₀ _ hMM.ne'
  obtain ⟨η, hη, htail⟩ := Quiet.smallTail_box.{0} m hm 1
  obtain ⟨K, hK⟩ := ((tendsto_order.1 hη).2 (Real.toNNReal (τ ^ 2))
    (Real.toNNReal_pos.2 (pow_pos hτ 2))).exists
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (1 / 16) ^ m := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    exact pow_pos (by norm_num) m
  have hκ1 : κ ≤ 1 / 16 := by
    rw [hκ]
    calc ((1 : ℝ) / 16) ^ m ≤ (1 / 16) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      _ = 1 / 16 := pow_one _
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = m * k₁ := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by
    rw [hw]
    exact mul_nonneg (Nat.cast_nonneg m) hk₁
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = κ * c₀ / (10 * c₀ + 6 + w) := ⟨_, rfl⟩
  have hden : 0 < 10 * c₀ + 6 + w := by linarith
  have hc0 : 0 < c := by
    rw [hc]
    exact div_pos (mul_pos hκ0 hc₀) hden
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one hden]
    have h1 := mul_le_mul_of_nonneg_right hκ1 hc₀.le
    linarith
  refine ⟨2 * (M * M * ((K + (m ^ 2 + 4 * m) : ℕ) / c) ^ (m ^ 2 + 4 * m)),
    mul_nonneg zero_le_two (mul_nonneg (mul_nonneg hM0.le hM0.le)
      (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hc0.le) _)), fun p q hp hq hpq ↦ ?_⟩
  -- the short time depends on the rates
  have hp0 : 0 ≤ p := hc₀.le.trans hp
  have hq0 : 0 ≤ q := hc₀.le.trans hq
  obtain ⟨hpq1, hpq2⟩ := abs_le.1 hpq
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = κ / (5 * (p + q) + w + 1) := ⟨_, rfl⟩
  have hd1 : 1 ≤ 5 * (p + q) + w + 1 := by linarith
  have hd0 : 0 < 5 * (p + q) + w + 1 := by linarith
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact div_pos hκ0 hd0
  have hδ1 : δ ≤ 1 / 2 := by
    rw [hδ]
    exact (div_le_self hκ0.le hd1).trans (by linarith)
  have hcp : c ≤ δ * p := by
    rw [hc, hδ]
    exact short_time hκ0.le hc₀ hp hq (by linarith) hw0
  have hcq : c ≤ δ * q := by
    rw [hc, hδ, add_comm p q]
    exact short_time hκ0.le hc₀ hq hp (by linarith) hw0
  refine ⟨δ, hδ0, hδ1, fun D e he ↦ ?_⟩
  -- the size of the box
  obtain ⟨D', hD'⟩ := keepsRising m (p + q + k₁) D 1
  have he' : 0 < e / (2 * M) := div_pos he (mul_pos two_pos hM0)
  obtain ⟨N₀, hN₀⟩ := ends_small hC hm D' (e / (2 * M)) he'
  refine ⟨N₀ + 1, fun N hN a b k B G ha hb hk hkk hB hG ↦ ?_⟩
  have hN0 : 0 < N := by omega
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have hab : |a - b| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hmk : (m : ℝ) * k ≤ w := by
    rw [hw]
    exact mul_le_mul_of_nonneg_left hkk (Nat.cast_nonneg m)
  have hsite : ∀ v : Site N, ∑ i, (if v ∈ support N m i then
      hits (tidyRule N m hN0 a b p q k) δ i else 0) ≤ (1 / 16) ^ m := by
    refine site_bound hN0 a b hp0 hq0 hk hδ0.le ?_
    rw [← hκ]
    calc δ * (5 * (p + q) + m * k) ≤ δ * (5 * (p + q) + w + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hδ0.le
      _ = κ := by
          rw [hδ]
          exact div_mul_cancel₀ _ hd0.ne'
  have hV : Rising D' ((boxRule N m a b p q k).semi δ G) :=
    (hD' N a b p q k δ B G hp0 (by linarith) hq0 (by linarith) hk (by linarith) hδ0.le
      (by linarith) hB hG).1
  have hends := hN₀ N hN0 (by omega) a b p q k δ K G hab hp0 hq0 hk hδ0.le hsite
    (unitMono_box hG.mono hG.nonneg hG.le_one) hV
  have ht : SmallTail (Near (N := N)) (tidyRule N m hN0 a b p q k) (support N m) (Inside N)
      (wins N m) δ (fun n ↦ 2 ^ n) K (ENNReal.ofReal (τ ^ 2)) := by
    intro v
    refine (htail N (tidyRule N m hN0 a b p q k) δ (Inside N) (fun n ↦ 2 ^ n) hN0 hsite
      (fun n ↦ ?_) K v).trans (ENNReal.coe_le_coe.2 hK.le)
    rw [ENNReal.coe_one, one_mul]
  have main := window_le_flip hC hN0 hm hab hp0 hq0 hk hpq hδ0.le hδ1 hc0 hc1 hcp hcq hτ he'.le
    hB hG hV ht hends
  have e1 : 2 * M * (e / (2 * M)) = e := mul_div_cancel₀ _ (mul_pos two_pos hM0).ne'
  rw [← hM, hτε, e1] at main
  exact main

end FiniteRangeExclusion.Growth.Compare
