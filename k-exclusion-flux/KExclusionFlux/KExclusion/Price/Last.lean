/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Cut
public import KExclusionFlux.KExclusion.Price.Detour
public import KExclusionFlux.KExclusion.Price.Found
public import KExclusionFlux.KExclusion.Price.Monge
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A contact is nearly a last contact

`HeightsArePrices.nearlyLast`: at a density where the flux has a corner, a contact with the
allowance `h` is at most `L ^ ε * exp (b * h)` times as likely as a last contact, up to a tiny term
(`NearlyLast`).  There are three hypotheses.

* Heights are least prices (`HeightsArePrices`).
* Best ways are cheap from the start.
* `ServesInside`: in some direction inside the cone a small saving is so cheap that a way through a
  short tube saves `M * h` with probability at least `exp (-1.05 * β * h)`, for `β` as small as we
  like, while two savings are much rarer.

*Proof.*  The best way from the border to the flat end passes a good slab
(`HeightsArePrices.exists_good_slab_le`).  Give the tube at the beginning of the slab new clocks.
With probability at least `exp (-1.05 * β * h) / 2` there is a cheap way through it, but there are
no two savings (`GoodSlab.exists_redraw`).  Then the time is a last contact
(`GoodSlab.exists_last_contact`).  There are only `L ^ ε` possible slabs.

This is Section 4 of the page `k-exclusion-is-rough-at-every-density-proof` of this repository, for
one time and one handicap.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

/-- For some direction inside the cone the inequalities of `Serves` hold with `β` as small as we
like. -/
def ServesInside (K p : ℝ) : Prop :=
  ∀ M b₀ : ℝ, 400 ≤ M → 0 < b₀ → ∃ v x β ρ θ h₀ : ℝ, coneLo (speed K) p < v ∧
    v < coneHi (speed K) K p ∧ 0 < x ∧ 0 < β ∧ β ≤ b₀ ∧ 0 < ρ ∧ 0 < θ ∧
      Serves (K - p) p M x β θ h₀ {v' | |v' - v| ≤ ρ}

/-! ### New clocks in the tube -/

/-- The clocks of the tube in its time, and all clocks at other times: there are some at each
time. -/
theorem exists_mem_along (z : ℤ) (m L : ℕ) (Y : ℤ) {w : ℝ} (hw : 1 ≤ w) (i : ℕ) :
    ∃ v : ℤ, (v, i) ∈ along z m L Y w := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = z + Y / L * ((i : ℝ) - m) := ⟨_, rfl⟩
  refine ⟨⌊s⌋, fun _ _ ↦ ?_⟩
  change |((⌊s⌋ : ℤ) : ℝ) - z - Y / L * ((i : ℝ) - m)| ≤ w
  have h1 := Int.floor_le s
  have h2 := Int.lt_floor_add_one s
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **One cheap way and no two savings.**  Given the clocks outside the tube of a good slab, this
has probability at least `exp (-1.05 * β * h) / 2` for new clocks in the tube. -/
theorem GoodSlab.exists_redraw {a b M x β θ h₀ h g r r' : ℝ} {V : Set ℝ} {t T L : ℕ} {u Y d : ℤ}
    {ω : Blocks} (hS : Serves a b M x β θ h₀ V) (hh : h₀ ≤ h) (hβh : 20 / 9 ≤ β * h)
    (hL : L = ⌈M * h / x⌉₊) (hY : (Y : ℝ) / L ∈ V)
    (hω : GoodSlab a b (typical a b) (tubeClocks u t L Y (θ * L)) t T L u Y d g r r'
      (ENNReal.ofReal (Real.exp (-(3 / 2 * (β * h))))) ω) :
    ENNReal.ofReal (Real.exp (-(21 / 20 * (β * h))) / 2) ≤
      blockLaw {ω' | price a b (along u t L Y (θ * L)) ω' t L u (u + Y) <
        typical a b L Y - M * h ∧ renewOn (tubeClocks u t L Y (θ * L)) ω ω' ∉
          TwoSavings a b (typical a b) (tubeClocks u t L Y (θ * L)) t L r r'} := by
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : Set Blocks, S₁ = {ω' | price a b (along u t L Y (θ * L)) ω' t L u
    (u + Y) < typical a b L Y - M * h} := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S₂ : Set Blocks, S₂ = {ω' | renewOn (tubeClocks u t L Y (θ * L)) ω ω' ∈
    TwoSavings a b (typical a b) (tubeClocks u t L Y (θ * L)) t L r r'} := ⟨_, rfl⟩
  have h1 : Real.exp (-(21 / 20 * (β * h))) ≤ blockLaw.real S₁ := by
    rw [hS₁]
    exact hS.one h hh L Y hL hY u t
  have h2 : blockLaw.real S₂ ≤ Real.exp (-(3 / 2 * (β * h))) := by
    rw [hS₂]
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hω.two
  have h3 : blockLaw.real S₁ ≤ blockLaw.real (S₁ \ S₂) + blockLaw.real S₂ :=
    (measureReal_mono (fun ω' h4 ↦ by
      by_cases h5 : ω' ∈ S₂
      · exact Or.inr h5
      · exact Or.inl ⟨h4, h5⟩) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have h4 : Real.exp (-(3 / 2 * (β * h))) ≤ Real.exp (-(21 / 20 * (β * h))) / 2 := by
    have h5 : 2 ≤ Real.exp (9 / 20 * (β * h)) := by
      have h6 := Real.add_one_le_exp (9 / 20 * (β * h))
      linarith
    have h6 : Real.exp (-(21 / 20 * (β * h))) =
        Real.exp (9 / 20 * (β * h)) * Real.exp (-(3 / 2 * (β * h))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h7 := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (-(3 / 2 * (β * h)))).le
    rw [h6]
    linarith
  have h5 : Real.exp (-(21 / 20 * (β * h))) / 2 ≤ blockLaw.real (S₁ \ S₂) := by linarith
  refine (ENNReal.ofReal_le_ofReal h5).trans ?_
  rw [ofReal_measureReal (measure_ne_top _ _)]
  refine measure_mono fun ω' h6 ↦ ?_
  have h7 := h6.1
  have h8 := h6.2
  rw [hS₁] at h7
  rw [hS₂] at h8
  exact ⟨h7, h8⟩

/-! ### A contact is nearly a last contact -/

theorem IsBorder.congr {K p : ℝ} {ω ω' : Blocks} {l z : ℤ} {c : ℝ} {k : ℕ}
    (h : ∀ e : ℤ × ℕ, e.2 < k → ω e = ω' e) (hz : IsBorder K p ω l c k z) :
    IsBorder K p ω' l c k z := by
  have h1 : ∀ x y : ℤ, price (K - p) p univ ω 0 k x y = price (K - p) p univ ω' 0 k x y :=
    fun x y ↦ price_congr_early (K - p) p x y fun e he ↦ h e (by omega)
  unfold IsBorder at hz ⊢
  rwa [h1, h1, h1, h1] at hz

variable {K : ℕ} {p : ℝ}

/-- **One time, one place, one handicap.**  If a best way from the border fails to pass a good slab
with probability at most `η`, then a contact is at most `n * 2 * exp (1.05 * β * h)` times as likely
as a last contact, up to `η`, where `n` bounds the number of possible slabs. -/
theorem blockLaw_contact_le_last (hp : p ∈ Ioo 0 (K : ℝ)) {M x β θ h₀ h o S R₀ : ℝ} {V : Set ℝ}
    {L T I J N T₀ k : ℕ} {l z Y : ℤ} {c : ℝ} {η n : ℝ≥0∞} (hS : Serves (K - p) p M x β θ h₀ V)
    (hh : h₀ ≤ h) (hβh : 20 / 9 ≤ β * h) (hM : 4 ≤ M) (hKh : (K : ℝ) + 2 ≤ 2 * h)
    (hL : L = ⌈M * h / x⌉₊) (hY : (Y : ℝ) / L ∈ V) (hLT : L ≤ T) (hθL : 1 ≤ θ * L) (hl : 0 ≤ l)
    (hline : ∀ d : ℤ, gap (speed K) K p (d / T) ≤ o → typical (K - p) p L Y +
      typical (K - p) p (T - L) (d - Y) ≤ typical (K - p) p T d + h / 4)
    (hJ : 2 * (M * h) ≤ J) (hN : k + I * T ≤ N) (hT₀ : T₀ ≤ N) (hS0 : 0 ≤ S) (hR₀ : 0 ≤ R₀)
    (hη : blockLaw {ω | ¬ HasGoodSlab K p M θ h (ENNReal.ofReal (Real.exp (-(3 / 2 * (β * h)))))
      L T Y o R₀ S k I N z ω} ≤ η)
    (hn : ENNReal.ofReal (I * ((2 * S + 1) * (2 * R₀ + 1))) ≤ n) :
    blockLaw {ω | IsBorder K p ω l c k z ∧ Contact K p ω l c N h k} ≤
      n * ENNReal.ofReal (2 * Real.exp (21 / 20 * (β * h))) *
        blockLaw {ω | IsBorder K p ω l c k z ∧ LastContact K p ω l c N T₀ J (I * T) k} +
          η * blockLaw {ω | IsBorder K p ω l c k z} := by
  classical
  obtain ⟨P, hP⟩ : ∃ P, P = ENNReal.ofReal (Real.exp (-(3 / 2 * (β * h)))) := ⟨_, rfl⟩
  rw [← hP] at hη
  obtain ⟨F', hF'⟩ : ∃ F' : Set Blocks, F' = {ω | IsBorder K p ω l c k z ∧
    LastContact K p ω l c N T₀ J (I * T) k} := ⟨_, rfl⟩
  rw [← hF']
  obtain ⟨g, hg⟩ : ∃ g, g = Real.exp (-(21 / 20 * (β * h))) / 2 := ⟨_, rfl⟩
  have hg0 : 0 < g := by
    rw [hg]
    positivity
  have hginv : g⁻¹ = 2 * Real.exp (21 / 20 * (β * h)) := by
    rw [hg, Real.exp_neg, inv_div, div_inv_eq_mul]
  -- the contact and a good slab, in one of finitely many positions
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℤ → ℤ → Set Blocks, ∀ i u d, E i u d = {ω | IsBorder K p ω l c k z ∧
      price (K - p) p univ ω 0 k 0 z + flat K p ω k (N - k) z ≤
        min (flat K p ω 0 N 0) (flat K p ω 0 N l + c) + h ∧ i < I ∧
      gap (speed K) K p (d / T) ≤ o ∧
      GoodSlab (K - p) p (typical (K - p) p) (tubeClocks u (k + i * T) L Y (θ * L))
        (k + i * T) T L u Y d (h / 4) ((M - 4) * h) (11 / 5 * (M * h)) P ω ∧
      price (K - p) p univ ω k (i * T) z u + (price (K - p) p univ ω (k + i * T) T u (u + d) +
        flat K p ω (k + i * T + T) (N - (k + i * T + T)) (u + d)) ≤
          flat K p ω k (N - k) z} := ⟨_, fun _ _ _ ↦ rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Finset (ℕ × ℤ × ℤ), A = Finset.range I ×ˢ
    (Finset.Icc (z - ⌊S⌋) (z + ⌊S⌋) ×ˢ Finset.Icc (-⌊R₀⌋) ⌊R₀⌋) := ⟨_, rfl⟩
  have hcard : (A.card : ℝ≥0∞) ≤ n := by
    refine le_trans ?_ hn
    have g1 := Int.floor_nonneg.2 hS0
    have g2 := Int.floor_nonneg.2 hR₀
    have g3 : ∀ q : ℤ, 0 ≤ q → ((q.toNat : ℕ) : ℝ) = (q : ℝ) := fun q hq ↦ by
      have g4 : ((q.toNat : ℤ) : ℝ) = (q : ℝ) :=
        congrArg (fun j : ℤ ↦ (j : ℝ)) (Int.toNat_of_nonneg hq)
      rwa [Int.cast_natCast] at g4
    have j1 := g3 (z + ⌊S⌋ + 1 - (z - ⌊S⌋)) (by omega)
    have j2 := g3 (⌊R₀⌋ + 1 - -⌊R₀⌋) (by omega)
    rw [← ENNReal.ofReal_natCast, hA, Finset.card_product, Finset.card_product, Finset.card_range,
      Int.card_Icc, Int.card_Icc, Nat.cast_mul, Nat.cast_mul, j1, j2]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg I))
    have g4 := Int.floor_le S
    have g5 := Int.floor_le R₀
    have g6 : (0 : ℝ) ≤ ⌊S⌋ := Int.cast_nonneg g1
    have g7 : (0 : ℝ) ≤ ⌊R₀⌋ := Int.cast_nonneg g2
    push_cast
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hsub : ∀ᵐ ω ∂blockLaw, ω ∈ {ω | IsBorder K p ω l c k z ∧ Contact K p ω l c N h k} →
      ω ∈ ({ω | IsBorder K p ω l c k z} ∩
        {ω | ¬ HasGoodSlab K p M θ h P L T Y o R₀ S k I N z ω}) ∪ ⋃ r ∈ A, E r.1 r.2.1 r.2.2 := by
    filter_upwards [ae_exchange (sub_pos.2 hp.2) hp.1] with ω hex hω
    obtain ⟨hz, z', hz', hc⟩ := hω
    obtain rfl := hz.unique hex hl hz'
    by_cases hgood : HasGoodSlab K p M θ h P L T Y o R₀ S k I N z ω
    · refine Or.inr ?_
      obtain ⟨i, hi, u, d, g1, g2, g3, g4, g5⟩ := hgood
      refine mem_iUnion₂.2 ⟨(i, u, d), ?_, ?_⟩
      · obtain ⟨j1, j2⟩ := abs_le.1 g1
        obtain ⟨j3, j4⟩ := abs_le.1 g2
        have j5 : z - u ≤ ⌊S⌋ := Int.le_floor.2 (by rw [Int.cast_sub]; linarith)
        have j6 : u - z ≤ ⌊S⌋ := Int.le_floor.2 (by rw [Int.cast_sub]; linarith)
        have j7 : -d ≤ ⌊R₀⌋ := Int.le_floor.2 (by rw [Int.cast_neg]; linarith)
        have j8 : d ≤ ⌊R₀⌋ := Int.le_floor.2 j4
        have j9 : u ∈ Finset.Icc (z - ⌊S⌋) (z + ⌊S⌋) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
        have j10 : d ∈ Finset.Icc (-⌊R₀⌋) ⌊R₀⌋ := Finset.mem_Icc.2 ⟨by omega, j8⟩
        rw [hA]
        exact Finset.mem_product.2 ⟨Finset.mem_range.2 hi, Finset.mem_product.2 ⟨j9, j10⟩⟩
      · rw [hE]
        exact ⟨hz, hc, hi, g3, g4, g5⟩
    · exact Or.inl ⟨hz, hgood⟩
  -- the border and the slabs are independent
  have hbad : blockLaw ({ω | IsBorder K p ω l c k z} ∩
      {ω | ¬ HasGoodSlab K p M θ h P L T Y o R₀ S k I N z ω}) ≤
        η * blockLaw {ω | IsBorder K p ω l c k z} := by
    have g0 : blockLaw ({ω | IsBorder K p ω l c k z} ∩
        {ω | ¬ HasGoodSlab K p M θ h P L T Y o R₀ S k I N z ω}) ≤
          blockLaw {ω | IsBorder K p ω l c k z} *
            blockLaw {ω | ¬ HasGoodSlab K p M θ h P L T Y o R₀ S k I N z ω} := by
      refine blockLaw_inter_le_mul {e : ℤ × ℕ | e.2 < k} (fun ω ω' g1 g2 ↦ IsBorder.congr g1 g2)
        fun ω ω' g1 g2 ↦ ?_
      have g3 : ¬ HasGoodSlab K p M θ h P L T Y o R₀ S k I N z ω := g2
      change ¬ HasGoodSlab K p M θ h P L T Y o R₀ S k I N z ω'
      exact fun g4 ↦ g3 (HasGoodSlab.congr hLT (fun e he ↦ (g1 e (not_lt.2 he)).symm) g4)
    rw [mul_comm η]
    exact g0.trans (mul_le_mul' le_rfl hη)
  -- new clocks in the tube of the slab
  have hnew : ∀ i u d, blockLaw (E i u d) ≤ ENNReal.ofReal g⁻¹ * blockLaw F' := by
    intro i u d
    have g0 : ENNReal.ofReal g * blockLaw (E i u d) ≤ blockLaw F' := by
      refine mul_blockLaw_le_of_renew (tubeClocks u (k + i * T) L Y (θ * L)) fun ω hω ↦ ?_
      rw [hE] at hω
      obtain ⟨hz, hc, hi, hd, hgood, hway⟩ := hω
      have g1 := hgood
      rw [hP] at g1
      have g2 := g1.exists_redraw hS hh hβh hL hY
      rw [← hg] at g2
      refine g2.trans (measure_mono fun ω' hω' ↦ ?_)
      have g3 : (i + 1) * T ≤ I * T := Nat.mul_le_mul_right T hi
      rw [Nat.succ_mul] at g3
      have g4 : k + i * T - k = i * T := Nat.add_sub_cancel_left _ _
      obtain ⟨j, hj, hj1, hj2⟩ := hgood.exists_last_contact (l := l) (z := z) (c := c) (N := N)
        (k := k) hp.1 hp.2 hM hKh hLT (Nat.le_add_right _ _)
        (by omega) mem_tubeClocks_time
        (A := along u (k + i * T) L Y (θ * L)) (fun e h1 h2 h3 ↦ ⟨⟨h2, h3.le, h1 h2 h3⟩, h3⟩)
        (exists_mem_along u (k + i * T) L Y hθL) (hline d hd) hz hc
        (by rw [g4]; exact hway) hω'.1 hω'.2
      rw [hF']
      refine ⟨IsBorder.congr (fun e he ↦ (renewOn_of_notMem (fun h1 ↦ ?_) ω ω').symm) hz, j, ?_,
        hj1, fun k' h1 h2 ↦ hj2 k' ?_ (h2.le.trans hT₀)⟩
      · have h2 := (mem_tubeClocks_time e h1).1
        omega
      · exact Nat.cast_le.1 (hj.trans hJ)
      · omega
    have g1 : ENNReal.ofReal g ≠ 0 := (ENNReal.ofReal_pos.2 hg0).ne'
    rw [ENNReal.ofReal_inv_of_pos hg0, mul_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl g1) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact g0
  calc blockLaw {ω | IsBorder K p ω l c k z ∧ Contact K p ω l c N h k} ≤
        blockLaw (({ω | IsBorder K p ω l c k z} ∩
          {ω | ¬ HasGoodSlab K p M θ h P L T Y o R₀ S k I N z ω}) ∪ ⋃ r ∈ A, E r.1 r.2.1 r.2.2) :=
        measure_mono_ae hsub
    _ ≤ η * blockLaw {ω | IsBorder K p ω l c k z} + ∑ r ∈ A, blockLaw (E r.1 r.2.1 r.2.2) :=
        (measure_union_le _ _).trans (add_le_add hbad
          (measure_biUnion_finset_le A fun r ↦ E r.1 r.2.1 r.2.2))
    _ ≤ η * blockLaw {ω | IsBorder K p ω l c k z} +
          A.card • (ENNReal.ofReal g⁻¹ * blockLaw F') :=
        add_le_add le_rfl (Finset.sum_le_card_nsmul _ _ _ fun r _ ↦ hnew r.1 r.2.1 r.2.2)
    _ ≤ η * blockLaw {ω | IsBorder K p ω l c k z} + n * (ENNReal.ofReal g⁻¹ * blockLaw F') := by
        rw [nsmul_eq_mul]
        exact add_le_add le_rfl (mul_le_mul_left hcard _)
    _ = n * ENNReal.ofReal (2 * Real.exp (21 / 20 * (β * h))) * blockLaw F' +
          η * blockLaw {ω | IsBorder K p ω l c k z} := by
        rw [hginv]
        ring

/-! ### Numbers -/

/-- The length of the tube, and the place where it ends. -/
theorem tube_sizes {M h x θ r v : ℝ} (hM : 0 < M) (hx : 0 < x) (hh : 1 ≤ h) (hθ : 0 < θ)
    (hr : 0 < r) (h1 : 1 / θ * x / M ≤ h) (h2 : x / (M * r) ≤ h) {Λ : ℕ} (hΛ : Λ = ⌈M * h / x⌉₊)
    {Y : ℤ} (hY : Y = ⌊v * Λ⌋) :
    (Λ : ℝ) ≤ (M / x + 1) * h ∧ (0 : ℝ) < Λ ∧ 1 ≤ θ * Λ ∧ |(Y : ℝ) / Λ - v| ≤ r := by
  have h0 : 0 < M * h / x := div_pos (mul_pos hM (one_pos.trans_le hh)) hx
  have h3 : M * h / x ≤ Λ := by
    rw [hΛ]
    exact Nat.le_ceil _
  have h4 : (Λ : ℝ) < M * h / x + 1 := by
    rw [hΛ]
    exact Nat.ceil_lt_add_one h0.le
  have h5 : (0 : ℝ) < Λ := h0.trans_le h3
  refine ⟨?_, h5, ?_, ?_⟩
  · have g1 : (M / x + 1) * h = M * h / x + h := by ring
    linarith
  · have g1 := (div_le_iff₀ hM).1 h1
    have g2 : 1 / θ * x ≤ M * h := by linarith
    have g3 := (le_div_iff₀ hx).2 g2
    have g4 := (div_le_iff₀ hθ).1 (g3.trans h3)
    linarith
  · have g1 : (Y : ℝ) ≤ v * Λ := by
      rw [hY]
      exact Int.floor_le _
    have g2 : v * Λ < Y + 1 := by
      rw [hY]
      exact Int.lt_floor_add_one _
    have g3 : 1 ≤ r * Λ := by
      have g4 := (div_le_iff₀ (mul_pos hM hr)).1 h2
      have g5 : x ≤ r * (M * h) := by linarith
      have g6 := (one_le_div hx).2 g5
      have g7 : r * (M * h) / x = r * (M * h / x) := by ring
      rw [g7] at g6
      exact g6.trans (mul_le_mul_of_nonneg_left h3 hr.le)
    have g4 : (Y : ℝ) / Λ - v = (Y - v * Λ) / Λ := by
      rw [sub_div, mul_div_assoc, div_self h5.ne', mul_one]
    rw [g4, abs_div, abs_of_pos h5, div_le_iff₀ h5]
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- How long a slab has to be. -/
theorem exists_slab_size (D : ℝ) {q o : ℝ} (hq : 0 ≤ q) (ho : 0 < o) :
    ∃ A₀ : ℝ, D * q ≤ A₀ ∧ 1 ≤ A₀ * o ∧ q ≤ A₀ := by
  refine ⟨max (D * q) (1 / o) + q, (le_max_left _ _).trans (le_add_of_nonneg_right hq), ?_,
    le_add_of_nonneg_left ((one_div_pos.2 ho).le.trans (le_max_right _ _))⟩
  rw [← div_le_iff₀ ho]
  exact (le_max_right _ _).trans (le_add_of_nonneg_right hq)

theorem quarter_le {q s h : ℝ} (hq : 0 < q) (h1 : s ≤ q * h) : 1 / (4 * q) * s ≤ h / 4 := by
  have h2 : 0 < 4 * q := by linarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h2]
  linarith

/-- The probability that a best way misses all good slabs is small. -/
theorem miss_error_le {A m : ℕ} {C c h X L q i : ℝ} (hL : 1 ≤ L) (hX : 0 < X) (hh : 1 ≤ h)
    (hc : 0 < c) (hLC : 2 * |C| ≤ L) (hXm : L ^ (A + 2) ≤ X ^ m) (hq : X ≤ q) (hi : X ≤ i)
    (hexp : 2 * X ^ m ≤ Real.exp (c * X)) :
    ENNReal.ofReal (C / q ^ m) + ENNReal.ofReal (Real.exp (-(c * h * i))) ≤
      ENNReal.ofReal (1 / L ^ (A + 1)) := by
  have hL0 : 0 < L := one_pos.trans_le hL
  have hLA : 0 < L ^ (A + 1) := pow_pos hL0 _
  have g1 : C / q ^ m ≤ 1 / L ^ (A + 1) / 2 := by
    have g2 : L ^ (A + 2) ≤ q ^ m := hXm.trans (pow_le_pow_left₀ hX.le hq m)
    have g3 : 0 < L ^ (A + 2) := pow_pos hL0 _
    have g4 : C / q ^ m ≤ |C| / L ^ (A + 2) :=
      (div_le_div_of_nonneg_right (le_abs_self C) (g3.le.trans g2)).trans
        (div_le_div_of_nonneg_left (abs_nonneg C) g3 g2)
    refine g4.trans ?_
    rw [div_le_iff₀ g3, pow_succ L (A + 1)]
    have g5 : 1 / L ^ (A + 1) * L ^ (A + 1) = 1 := div_mul_cancel₀ 1 hLA.ne'
    have g6 : 1 / L ^ (A + 1) / 2 * (L ^ (A + 1) * L) =
        1 / L ^ (A + 1) * L ^ (A + 1) * L / 2 := by ring
    rw [g6, g5]
    linarith
  have g2 : Real.exp (-(c * h * i)) ≤ 1 / L ^ (A + 1) / 2 := by
    have g4 : L ^ (A + 1) ≤ X ^ m := (pow_le_pow_right₀ hL (Nat.le_succ (A + 1))).trans hXm
    have g5 : c * X ≤ c * h * i := by
      have g6 : 1 * X ≤ h * i := mul_le_mul hh hi hX.le (zero_le_one.trans hh)
      have g7 := mul_le_mul_of_nonneg_left g6 hc.le
      linarith
    have g6 : 2 * L ^ (A + 1) ≤ Real.exp (c * h * i) := by
      have g7 := Real.exp_le_exp.2 g5
      linarith
    rw [Real.exp_neg, div_div, one_div, mul_comm (L ^ (A + 1)) 2]
    exact inv_anti₀ (mul_pos two_pos hLA) g6
  have g3 : 0 ≤ 1 / L ^ (A + 1) / 2 := (half_pos (one_div_pos.2 hLA)).le
  refine (add_le_add (ENNReal.ofReal_le_ofReal g1) (ENNReal.ofReal_le_ofReal g2)).trans_eq ?_
  rw [← ENNReal.ofReal_add g3 g3, add_halves]

/-- The number of slabs that are possible. -/
theorem last_slab_count_le {A₀ A' B' h X i q : ℝ} (hX : 1 ≤ X) (hh : 0 ≤ h) (hhX : h ≤ X)
    (hA₀ : 0 ≤ A₀) (hA' : 0 ≤ A') (hB' : 0 ≤ B') (hi : i ≤ 2 * X) (hq0 : 0 ≤ q)
    (hq : q ≤ 2 * (A₀ + 1) * X ^ 2)
    (hC : 2 * (2 * (2 * B' * (2 * (A₀ + 1)) + 1) * (2 * A' + 1)) ≤ X) :
    i * ((2 * (B' * q) + 1) * (2 * (A' * h) + 1)) * 2 ≤ X ^ 5 := by
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have h2 : 1 ≤ X ^ 2 := one_le_pow₀ hX
  have g1 : 2 * (B' * q) + 1 ≤ (2 * B' * (2 * (A₀ + 1)) + 1) * X ^ 2 := by
    have g2 := mul_le_mul_of_nonneg_left hq (mul_nonneg zero_le_two hB')
    linarith
  have g2 : 2 * (A' * h) + 1 ≤ (2 * A' + 1) * X := by
    have g3 := mul_le_mul_of_nonneg_left hhX (mul_nonneg zero_le_two hA')
    linarith
  have e1 : 0 ≤ 2 * (B' * q) + 1 := by positivity
  have e2 : 0 ≤ 2 * (A' * h) + 1 := by positivity
  have e3 : 0 ≤ (2 * B' * (2 * (A₀ + 1)) + 1) * X ^ 2 := by positivity
  have g3 := mul_le_mul g1 g2 e2 e3
  have g4 := mul_le_mul hi g3 (mul_nonneg e1 e2) (mul_nonneg zero_le_two hX0)
  have g5 := mul_le_mul_of_nonneg_right hC (pow_nonneg hX0 4)
  calc i * ((2 * (B' * q) + 1) * (2 * (A' * h) + 1)) * 2 ≤
        2 * X * ((2 * B' * (2 * (A₀ + 1)) + 1) * X ^ 2 * ((2 * A' + 1) * X)) * 2 :=
        mul_le_mul_of_nonneg_right g4 zero_le_two
    _ = 2 * (2 * (2 * B' * (2 * (A₀ + 1)) + 1) * (2 * A' + 1)) * X ^ 4 := by ring
    _ ≤ X * X ^ 4 := g5
    _ = X ^ 5 := by ring

/-! ### The sizes -/

/-- **At a corner of the flux a contact is nearly a last contact.** -/
theorem HeightsArePrices.nearlyLast (H : HeightsArePrices K p) (hp : p ∈ Ioo 0 (K : ℝ))
    (hcheap : ∀ e : ℝ, 0 < e → ∀ m : ℕ, ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ (k n : ℕ) (x : ℤ),
      blockLaw.real {ω | ∃ y : ℤ, (speed K p + 2 * e) * R ≤ price (K - p) p univ ω k R x y ∧
        price (K - p) p univ ω k R x y + flat K p ω (k + R) n y ≤
          flat K p ω k (R + n) x + e * R} ≤ C / (R : ℝ) ^ m)
    (hserve : ServesInside K p) : NearlyLast K p := by
  intro A b ε B hA1 hb hε
  have hf := shape_speed K
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 400 := ⟨_, rfl⟩
  have hM0 : 0 < M := by
    rw [hM]
    norm_num
  obtain ⟨v, x, β, ρ, θ, h₀, hv1, hv2, hx, hβ, hβb, hρ, hθ, hS⟩ := hserve M (b / 2) hM.ge
    (half_pos hb)
  -- directions close to `v` are in the cone
  obtain ⟨ρ', hρ'⟩ : ∃ ρ', ρ' = min ρ (min (v - coneLo (speed K) p) (coneHi (speed K) K p - v)) :=
    ⟨_, rfl⟩
  have hρ'0 : 0 < ρ' := by
    rw [hρ']
    exact lt_min hρ (lt_min (sub_pos.2 hv1) (sub_pos.2 hv2))
  have hρ'1 : ρ' ≤ ρ := by
    rw [hρ']
    exact min_le_left _ _
  have hρ'2 : ρ' ≤ v - coneLo (speed K) p := by
    rw [hρ']
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hρ'3 : ρ' ≤ coneHi (speed K) K p - v := by
    rw [hρ']
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hMx : 0 < M / x := div_pos hM0 hx
  -- a short detour costs little
  obtain ⟨o₁, D, ho₁, hD, hdet⟩ := exists_detour hf hp (η := 1 / (4 * (M / x + 1))) (by positivity)
  obtain ⟨o, ho⟩ : ∃ o, o = min o₁ 1 := ⟨_, rfl⟩
  have ho0 : 0 < o := by
    rw [ho]
    exact lt_min ho₁ one_pos
  have ho1 : o ≤ 1 := by
    rw [ho]
    exact min_le_right _ _
  have ho2 : o ≤ o₁ := by
    rw [ho]
    exact min_le_left _ _
  have hMx1 : 0 < M / x + 1 := by linarith
  obtain ⟨A₀, hA₀1, hA₀2, hA₀3⟩ := exists_slab_size D hMx1.le ho0
  have hA₀0 : 0 < A₀ := hMx1.trans_le hA₀3
  obtain ⟨A', B', c, h₁, hA', hB', hc, hh₁, hgood⟩ := H.exists_good_slab_le hp hcheap hS hM0 hx hβ
    hθ (v₀ := |v| + ρ) (o := o) (A₀ := A₀) (fun v' hv' ↦ by
      have g1 := abs_sub_abs_le_abs_sub v' v
      have g2 : |v' - v| ≤ ρ := hv'
      linarith) (by positivity) ho0 ho1 hA₀3 hA₀2
  -- the exponent for all sizes
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = min ε 1 / 8 := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by
    rw [hε']
    exact div_pos (lt_min hε one_pos) (by norm_num)
  have hε'1 : 8 * ε' ≤ ε := by
    rw [hε']
    linarith [min_le_left ε 1]
  have hε'2 : 8 * ε' ≤ 1 := by
    rw [hε']
    linarith [min_le_right ε 1]
  obtain ⟨m, hm⟩ := exists_nat_ge ((A + 2) / ε')
  have hm1 : (A : ℝ) + 2 ≤ ε' * m := by
    have g1 := (div_le_iff₀ hε'0).1 hm
    linarith
  obtain ⟨C, hC⟩ := hgood m
  obtain ⟨X₁, -, hX₁⟩ := exists_mul_pow_le_exp 2 hc m
  have hA'0 : 0 ≤ A' := zero_le_one.trans hA'
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 2 * (2 * (2 * B' * (2 * (A₀ + 1)) + 1) * (2 * A' + 1)) := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by
    rw [hG]
    positivity
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = G + 2 * (A₀ + 1) + 2 * M + 1 := ⟨_, rfl⟩
  refine ⟨max h₁ (max h₀ (max (20 / 9 / β) (max ((K : ℝ) + 2) (max (1 / θ * x / M)
    (x / (M * ρ')))))), ?_⟩
  -- how large `L` has to be
  have hX : Tendsto (fun L : ℕ ↦ (L : ℝ) ^ ε') atTop atTop :=
    (tendsto_rpow_atTop hε'0).comp tendsto_natCast_atTop_atTop
  have hlog : ∀ᶠ L : ℕ in atTop, B * Real.log L ≤ (L : ℝ) ^ ε' := by
    have g1 := ((isLittleO_log_rpow_atTop hε'0).const_mul_left B).bound one_pos
    filter_upwards [tendsto_natCast_atTop_atTop.eventually g1] with L hL
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) ε')] at hL
    exact (le_abs_self _).trans hL
  filter_upwards [hlog, hX.eventually_ge_atTop (max 1 (max X₁ C')), eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * |C|)] with
      L hLlog hLX hL1 hLC l hl N hN h hh hhB
  obtain ⟨X, hXL⟩ : ∃ X, X = (L : ℝ) ^ ε' := ⟨_, rfl⟩
  rw [← hXL] at hLlog hLX
  obtain ⟨hX1, hLX'⟩ := max_le_iff.1 hLX
  obtain ⟨hX2, hX3⟩ := max_le_iff.1 hLX'
  obtain ⟨hh1, hh'⟩ := max_le_iff.1 hh
  obtain ⟨hh2, hh''⟩ := max_le_iff.1 hh'
  obtain ⟨hh3, hh3'⟩ := max_le_iff.1 hh''
  obtain ⟨hh4, hh4'⟩ := max_le_iff.1 hh3'
  obtain ⟨hh5, hh6⟩ := max_le_iff.1 hh4'
  have hh1' : 1 ≤ h := hh₁.trans hh1
  have hh0 : 0 < h := by linarith
  have hhX : h ≤ X := hhB.trans hLlog
  have hX0 : 0 < X := by linarith
  have hLR : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL1
  have hLR0 : (0 : ℝ) < L := by linarith
  -- powers of `X`
  have hpow : ∀ j : ℕ, X ^ j = (L : ℝ) ^ (ε' * j) := fun j ↦ by
    rw [hXL, ← Real.rpow_natCast, ← Real.rpow_mul hLR0.le]
  have hX8 : X ^ 5 ≤ (L : ℝ) ^ ε := by
    rw [hpow]
    refine Real.rpow_le_rpow_of_exponent_le hLR ?_
    push_cast
    linarith
  have hX8' : X ^ 3 ≤ (L : ℝ) ^ A := by
    rw [hpow, ← Real.rpow_natCast (L : ℝ) A]
    refine Real.rpow_le_rpow_of_exponent_le hLR ?_
    have g1 : (1 : ℝ) ≤ A := Nat.one_le_cast.2 hA1
    push_cast
    linarith
  have hX35 : X ^ 3 ≤ X ^ 5 := pow_le_pow_right₀ hX1 (by norm_num)
  have hX25 : X ^ 2 ≤ X ^ 5 := pow_le_pow_right₀ hX1 (by norm_num)
  have hXm : (L : ℝ) ^ (A + 2) ≤ X ^ m := by
    rw [hpow, ← Real.rpow_natCast (L : ℝ) (A + 2)]
    refine Real.rpow_le_rpow_of_exponent_le hLR ?_
    push_cast
    exact hm1
  -- the tube
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = ⌈M * h / x⌉₊ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, Y = ⌊v * Λ⌋ := ⟨_, rfl⟩
  obtain ⟨hΛ2, hΛ0, hθΛ, hYv⟩ := tube_sizes hM0 hx hh1' hθ hρ'0 hh5 hh6 hΛ hY
  have hΛn : 1 ≤ Λ := Nat.cast_pos.1 hΛ0
  have hYV : (Y : ℝ) / Λ ∈ {v' | |v' - v| ≤ ρ} := hYv.trans hρ'1
  have hYc : (Y : ℝ) / Λ ∈ Icc (coneLo (speed K) p) (coneHi (speed K) K p) := by
    obtain ⟨g1, g2⟩ := abs_le.1 hYv
    exact ⟨by linarith, by linarith⟩
  -- the slabs
  obtain ⟨T, hT⟩ : ∃ T, T = ⌈A₀ * h⌉₊ := ⟨_, rfl⟩
  have hT1 : A₀ * h ≤ T := by
    rw [hT]
    exact Nat.le_ceil _
  have hT2 : (T : ℝ) ≤ (A₀ + 1) * h := by
    have g1 : (T : ℝ) < A₀ * h + 1 := by
      rw [hT]
      exact Nat.ceil_lt_add_one (by positivity)
    linarith
  have hDT : D * Λ ≤ T := by
    have g1 : D * Λ ≤ D * ((M / x + 1) * h) := mul_le_mul_of_nonneg_left hΛ2 (by linarith)
    have g2 : D * (M / x + 1) * h ≤ A₀ * h := mul_le_mul_of_nonneg_right hA₀1 hh0.le
    linarith
  have hΛT' : (Λ : ℝ) < T := by
    have g1 : 1 * (Λ : ℝ) < D * Λ := mul_lt_mul_of_pos_right hD hΛ0
    linarith
  have hΛT : Λ < T := Nat.cast_lt.1 hΛT'
  have hTn : 1 ≤ T := by omega
  -- a detour through the tube costs little
  have hline : ∀ d : ℤ, gap (speed K) K p (d / T) ≤ o → typical (K - p) p Λ Y +
      typical (K - p) p (T - Λ) (d - Y) ≤ typical (K - p) p T d + h / 4 := by
    intro d hd
    have g1 := hdet T Λ d Y hΛ0 hDT (hd.trans ho2) hYc
    have g2 := (gap_eq_zero_iff_mem hf hp).2 hYc
    rw [H.typical_eq hp hΛn, H.typical_eq hp hTn, H.typical_eq hp (show 1 ≤ T - Λ by omega), g2,
      Nat.cast_sub hΛT.le, Int.cast_sub]
    have g3 : 1 / (4 * (M / x + 1)) * Λ ≤ h / 4 := quarter_le hMx1 hΛ2
    linarith
  obtain ⟨I, hI⟩ : ∃ I, I = ⌈X⌉₊ := ⟨_, rfl⟩
  have hI1 : X ≤ I := by
    rw [hI]
    exact Nat.le_ceil _
  have hI2 : (I : ℝ) ≤ 2 * X := by
    have g1 : (I : ℝ) < X + 1 := by
      rw [hI]
      exact Nat.ceil_lt_add_one hX0.le
    linarith
  have hIn : 1 ≤ I := Nat.cast_pos.1 (hX0.trans_le hI1)
  have hIT : ((I * T : ℕ) : ℝ) ≤ 2 * (A₀ + 1) * X ^ 2 := by
    rw [Nat.cast_mul]
    have g1 : (T : ℝ) ≤ (A₀ + 1) * X := hT2.trans (mul_le_mul_of_nonneg_left hhX (by linarith))
    calc (I : ℝ) * T ≤ 2 * X * ((A₀ + 1) * X) :=
          mul_le_mul hI2 g1 (Nat.cast_nonneg T) (by linarith)
      _ = 2 * (A₀ + 1) * X ^ 2 := by ring
  have hC'1 : 2 * (A₀ + 1) ≤ C' := by linarith
  have hC'2 : 2 * M + 1 ≤ C' := by linarith
  have hC'3 : G ≤ C' := by linarith
  have hIT3 : ((I * T : ℕ) : ℝ) ≤ X ^ 3 := by
    have g1 : 2 * (A₀ + 1) * X ^ 2 ≤ X * X ^ 2 :=
      mul_le_mul_of_nonneg_right (hC'1.trans hX3) (by positivity)
    have g2 : X * X ^ 2 = X ^ 3 := by ring
    linarith
  obtain ⟨J, hJ⟩ : ∃ J, J = ⌈2 * (M * h)⌉₊ := ⟨_, rfl⟩
  have hJ1 : 2 * (M * h) ≤ J := by
    rw [hJ]
    exact Nat.le_ceil _
  have hJ2 : (J : ℝ) ≤ (L : ℝ) ^ ε := by
    have g1 : (J : ℝ) < 2 * (M * h) + 1 := by
      rw [hJ]
      exact Nat.ceil_lt_add_one (by positivity)
    have g2 : 2 * M * h ≤ 2 * M * X := mul_le_mul_of_nonneg_left hhX (by linarith)
    have g3 : (2 * M + 1) * X ≤ X * X := mul_le_mul_of_nonneg_right (hC'2.trans hX3) hX0.le
    have g4 : X * X = X ^ 2 := by ring
    linarith
  refine ⟨J, I * T, hJ2, by linarith, fun c' k z hk ↦ ?_⟩
  -- a best way hardly ever misses all good slabs
  have hNL : k + I * T ≤ N := by
    have g1 : ((I * T : ℕ) : ℝ) ≤ ((L ^ A : ℕ) : ℝ) := by
      rw [Nat.cast_pow]
      exact hIT3.trans hX8'
    have g2 := Nat.cast_le.1 g1
    omega
  have hη := hC h hh1 Λ T Y hΛ hYV hT k I N z hIn hNL
  have hR : X ≤ ((I * T : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact hI1.trans (le_mul_of_one_le_right (Nat.cast_nonneg I) (Nat.one_le_cast.2 hTn))
  have hηL := miss_error_le (A := A) hLR hX0 hh1' hc hLC hXm hR hI1 (hX₁ X hX2)
  have hIT0 : (0 : ℝ) ≤ ((I * T : ℕ) : ℝ) := Nat.cast_nonneg _
  have hS0 : 0 ≤ B' * ((I * T : ℕ) : ℝ) := mul_nonneg hB'.le hIT0
  have hR0 : 0 ≤ A' * h := mul_nonneg hA'0 hh0.le
  have hβh : 20 / 9 ≤ β * h := by
    have g1 := (div_le_iff₀ hβ).1 hh3
    linarith
  have hM4 : 4 ≤ M := by linarith
  have hKh : (K : ℝ) + 2 ≤ 2 * h := by linarith
  have key := blockLaw_contact_le_last (K := K) (p := p) (T₀ := L ^ A) (J := J) (l := (l : ℤ))
    (c := c') (z := z) (S := B' * (I * T : ℕ)) (R₀ := A' * h)
    (n := ENNReal.ofReal (I * ((2 * (B' * (I * T : ℕ)) + 1) * (2 * (A' * h) + 1)))) hp hS hh2
    hβh hM4 hKh hΛ hYV hΛT.le hθΛ (Int.natCast_nonneg l) hline hJ1 hNL (by omega) hS0 hR0
    (hη.trans hηL) le_rfl
  refine key.trans (add_le_add (mul_le_mul_left ?_ _) le_rfl)
  have hn0 : 0 ≤ (I : ℝ) * ((2 * (B' * (I * T : ℕ)) + 1) * (2 * (A' * h) + 1)) :=
    mul_nonneg (Nat.cast_nonneg I) (mul_nonneg (by linarith) (by linarith))
  rw [← ENNReal.ofReal_mul hn0]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the number of slabs
  have hnum : (I : ℝ) * ((2 * (B' * (I * T : ℕ)) + 1) * (2 * (A' * h) + 1)) * 2 ≤ (L : ℝ) ^ ε :=
    (last_slab_count_le hX1 hh0.le hhX hA₀0.le hA'0 hB'.le hI2 hIT0 hIT
      ((hG.symm.le.trans hC'3).trans hX3)).trans hX8
  have hexp : Real.exp (21 / 20 * (β * h)) ≤ Real.exp (b * h) := by
    refine Real.exp_le_exp.2 ?_
    have g1 := mul_le_mul_of_nonneg_right hβb hh0.le
    have g2 := mul_pos hb hh0
    linarith
  calc (I : ℝ) * ((2 * (B' * (I * T : ℕ)) + 1) * (2 * (A' * h) + 1)) *
        (2 * Real.exp (21 / 20 * (β * h))) =
      (I : ℝ) * ((2 * (B' * (I * T : ℕ)) + 1) * (2 * (A' * h) + 1)) * 2 *
        Real.exp (21 / 20 * (β * h)) := by ring
    _ ≤ (L : ℝ) ^ ε * Real.exp (b * h) :=
      mul_le_mul hnum hexp (Real.exp_pos _).le (Real.rpow_nonneg hLR0.le ε)

end KExclusionFlux.KExclusion.Price
