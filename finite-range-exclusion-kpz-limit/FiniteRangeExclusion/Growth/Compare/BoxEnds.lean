/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Compare.BoxForms
public import FiniteRangeExclusion.Growth.Compare.OneTime
public import FiniteRangeExclusion.Growth.Corner.BoxStatement
public import FiniteRangeExclusion.Growth.Quiet.Box
public import FiniteRangeExclusion.Growth.Sign.Near

/-!
# Blocks that reach an end of the box

The measure of the box is uniform on blocks of inner sites only.  A block around a window is either
such a block or contains an end of the box (`inside_block`), and the second happens with a
probability that is exponentially small in the size of the box.  The increment of a function over a
flip decays exponentially in the height at the site `0`, a little faster than the weight of the
fronts with this height can grow.  So all these blocks together contribute little
(`ends_small`), uniformly in the slopes and the rates.
-/

@[expose] public section

set_option autoImplicit false

open Filter Finset Topology
open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Growth.Compare

variable {N m : ℕ}

/-! ### The block is an interval -/

/-- A block around a window that contains no end of the box is a block of inner sites. -/
theorem inside_block (hN : 0 < N) (hm : 0 < m) (x : Place N m) (l : List (BoxClock N m))
    (h : ∀ v ∈ block (Near (N := N)) (support N m) (wins N m x) l, v.1 ≠ -(N : ℤ) ∧ v.1 ≠ N) :
    Inside N (block (Near (N := N)) (support N m) (wins N m x) l) := by
  classical
  have hx := place_bounds hN x
  -- all sites between the window and a site of the block are in the block
  have hconv : block (Near (N := N)) (support N m) (wins N m x) l ⊆
      (block (Near (N := N)) (support N m) (wins N m x) l).filter fun v ↦
        ∀ z : Site N, (x.1 < z.1 ∧ z.1 ≤ v.1) ∨ (v.1 ≤ z.1 ∧ z.1 ≤ x.1 + m) →
          z ∈ block (Near (N := N)) (support N m) (wins N m x) l := by
    refine block_subset (fun v hv ↦ ?_) fun u hu v huv hv ↦ ?_
    · have h1 := mem_sites.1 hv
      refine Finset.mem_filter.2 ⟨subset_block hv, fun z hz ↦ subset_block (mem_sites.2 ?_)⟩
      omega
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
      have h3 := block_step h1 huv hv
      refine Finset.mem_filter.2 ⟨h3, fun z hz ↦ ?_⟩
      by_cases h4 : z = v
      · rw [h4]
        exact h3
      · refine h2 z ?_
        have h5 : z.1 ≠ v.1 := fun h6 ↦ h4 (Subtype.ext h6)
        unfold Near at huv
        omega
  obtain ⟨B, hB⟩ : ∃ B, B = block (Near (N := N)) (support N m) (wins N m x) l := ⟨_, rfl⟩
  have hW : wins N m x ⊆ B := by
    rw [hB]
    exact subset_block
  rw [← hB] at h hconv ⊢
  have hne : B.Nonempty := ⟨⟨x.1 + 1, Finset.mem_Icc.2 (by omega)⟩,
    hW (mem_sites.2 (show x.1 < x.1 + 1 ∧ x.1 + 1 ≤ x.1 + (m : ℤ) by omega))⟩
  obtain ⟨v₀, h0, h1⟩ := B.exists_min_image (fun v ↦ v.1) hne
  obtain ⟨v₁, h2, h3⟩ := B.exists_max_image (fun v ↦ v.1) hne
  have b0 := h v₀ h0
  have b1 := h v₁ h2
  have s0 := site_bounds v₀
  have s1 := site_bounds v₁
  have h01 : v₀.1 ≤ v₁.1 := h1 v₁ h2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, v₁.1 = v₀.1 - 1 + n := ⟨(v₁.1 - v₀.1 + 1).toNat, by omega⟩
  refine ⟨v₀.1 - 1, n, by omega, by omega, by omega, ?_⟩
  ext z
  rw [mem_sites, ← hn]
  constructor
  · intro hz
    have h4 : v₀.1 ≤ z.1 := h1 z hz
    have h5 : z.1 ≤ v₁.1 := h3 z hz
    omega
  · intro hz
    by_cases h6 : z.1 ≤ x.1 + m
    · exact (Finset.mem_filter.1 (hconv h0)).2 z (Or.inr (by omega))
    · exact (Finset.mem_filter.1 (hconv h2)).2 z (Or.inl (by omega))

/-- The part of the increment that belongs to blocks with an end of the box. -/
theorem rest_end_le (hN : 0 < N) (hm : 0 < m) {a b p q k δ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hk : 0 ≤ k) (hδ : 0 ≤ δ) (hsite : ∀ v : Site N, ∑ i, (if v ∈ support N m i then
      hits (tidyRule N m hN a b p q k) δ i else 0) ≤ (1 / 16) ^ m) (K : ℕ)
    {G : TidyFront N → ℝ} (hG : UnitMono (height (N := N)) G) (x : Place N m)
    (e : Flip (height (N := N))) :
    rest (Near (N := N)) (support N m) (tidyRule N m hN a b p q k) δ K (fun B ↦ ¬ Inside N B)
        (wins N m x) G e ≤
      min ((2 * (1 / 16) ^ (N / 2) : ℝ≥0) : ℝ≥0∞)
        (e.jump ((tidyRule N m hN a b p q k).semi δ G)) := by
  refine le_min ?_ ?_
  · refine le_trans ?_ (Quiet.ringProb_end_le hN hm hsite x)
    rw [Quiet.ringProb_eq, rest, mean]
    refine Quiet.ringMean_mono fun l ↦ ?_
    split_ifs with h
    · have h1 : ∃ v ∈ block (Near (N := N)) (support N m) (sites N x.1 (x.1 + m)) l,
          v.1 = -(N : ℤ) ∨ v.1 = N := by
        by_contra h2
        exact h.1 (inside_block hN hm x l fun v hv ↦
          ⟨fun h3 ↦ h2 ⟨v, hv, Or.inl h3⟩, fun h3 ↦ h2 ⟨v, hv, Or.inr h3⟩⟩)
      exact (gap_le_one hG e l).trans (Quiet.ind_pos h1).ge
    · exact zero_le
  · rw [jump_semi (isLocal_box hN hm a b hp hq hk) hδ hG e, rest, mean, mean]
    refine Quiet.ringMean_mono fun l ↦ ?_
    split_ifs
    · exact le_rfl
    · exact zero_le

/-! ### The weight of all fronts, with a factor that decays in the height -/

theorem summable_exp_half : Summable fun u : ℤ ↦ Real.exp (-(|(u : ℝ)| / 2)) := by
  have h1 : Summable fun n : ℕ ↦ Real.exp ((n : ℝ) * (-(1 / 2))) :=
    Real.summable_exp_nat_mul_iff.2 (by norm_num)
  have h2 : ∀ n : ℕ, Real.exp (-(|((n : ℕ) : ℝ)| / 2)) = Real.exp ((n : ℝ) * (-(1 / 2))) := by
    intro n
    rw [abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    congr 1
    ring
  refine Summable.of_nat_of_neg ?_ ?_
  · refine h1.congr fun n ↦ ?_
    rw [Int.cast_natCast, h2]
  · refine h1.congr fun n ↦ ?_
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, h2]

/-- The fronts with height `0` at the site `0` have together the weight one. -/
theorem tsum_zero_le (hC : CornerMeanOne) (hN : 0 < N) (a b : ℝ) :
    ∑' g : {g : Front // g 0 = 0}, ENNReal.ofReal (boxWeight N a b g.1) ≤ 1 := by
  have h2 := hC N a b hN
  have h0 : ∀ h : Front, 0 ≤ if h 0 = 0 then boxWeight N a b h else 0 := by
    intro h
    split_ifs
    · exact Front.boxWeight_nonneg N a b h
    · exact le_rfl
  calc ∑' g : {g : Front // g 0 = 0}, ENNReal.ofReal (boxWeight N a b g.1)
      = ∑' g : {g : Front // g 0 = 0},
          ENNReal.ofReal (if g.1 0 = 0 then boxWeight N a b g.1 else 0) :=
        tsum_congr fun g ↦ by rw [if_pos g.2]
    _ ≤ ∑' h : Front, ENNReal.ofReal (if h 0 = 0 then boxWeight N a b h else 0) :=
        ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
          fun h : Front ↦ ENNReal.ofReal (if h 0 = 0 then boxWeight N a b h else 0)
    _ = 1 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg h0 h2.summable, h2.tsum_eq, ENNReal.ofReal_one]

/-- For slopes that differ by at most `1 / 2`, the weights times `exp (-3 / 4 * |height at 0|)` have
a sum that is bounded for all sizes of the box. -/
theorem tsum_weight_exp_le (hC : CornerMeanOne) (hN : 0 < N) {a b : ℝ} (hab : |a - b| ≤ 1 / 2) :
    ∑' h : Front, ENNReal.ofReal (boxWeight N a b h * Real.exp (-(3 / 4 * |(h 0 : ℝ)|))) ≤
      ∑' u : ℤ, ENNReal.ofReal (Real.exp (-(|(u : ℝ)| / 2))) := by
  have h3 : ∀ h : Front, h 0 = 2 * (h 0 / 2) := by
    intro h
    have e := Int.even_iff.1 h.2.1
    have e' : h 0 % 2 = 0 := e
    omega
  have hz : ∀ h : Front, (h.shift (-(h 0 / 2))) 0 = 0 := by
    intro h
    rw [Front.shift_apply]
    have e := h3 h
    omega
  obtain ⟨ψ, hψ1, hψ2⟩ : ∃ ψ : Front → ℤ × {g : Front // g 0 = 0},
      (∀ h, (ψ h).1 = h 0 / 2) ∧ ∀ h, (ψ h).2.1 = h.shift (-(h 0 / 2)) :=
    ⟨fun h ↦ (h 0 / 2, ⟨h.shift (-(h 0 / 2)), hz h⟩), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hinj : Function.Injective ψ := by
    intro h g hg
    have e1 : h 0 / 2 = g 0 / 2 := by rw [← hψ1, ← hψ1, hg]
    have e2 : h.shift (-(h 0 / 2)) = g.shift (-(g 0 / 2)) := by rw [← hψ2, ← hψ2, hg]
    rw [e1] at e2
    have e3 := congrArg (Front.shift (g 0 / 2)) e2
    rwa [Sign.Front.shift_shift, Sign.Front.shift_shift, neg_add_cancel, Sign.Front.shift_zero,
      Sign.Front.shift_zero] at e3
  -- one front
  have key : ∀ h : Front, boxWeight N a b h * Real.exp (-(3 / 4 * |(h 0 : ℝ)|)) ≤
      Real.exp (-(|((ψ h).1 : ℝ)| / 2)) * boxWeight N a b (ψ h).2.1 := by
    intro h
    rw [hψ1, hψ2]
    obtain ⟨u, hu⟩ : ∃ u, u = h 0 / 2 := ⟨_, rfl⟩
    have e1 : boxWeight N a b h =
        Real.exp (2 * u * (b - a)) * boxWeight N a b (h.shift (-(h 0 / 2))) := by
      rw [← Sign.boxWeight_shift, Sign.Front.shift_shift, ← hu, neg_add_cancel,
        Sign.Front.shift_zero]
    have e2 : (h 0 : ℝ) = 2 * u := by
      have e := h3 h
      rw [← hu] at e
      rw [e, Int.cast_mul, Int.cast_ofNat]
    have e3 : (2 * u * (b - a) : ℝ) + -(3 / 4 * |(2 * u : ℝ)|) ≤ -(|(u : ℝ)| / 2) := by
      have k1 : (2 * u * (b - a) : ℝ) ≤ |(2 * u : ℝ)| * |b - a| := by
        rw [← abs_mul]
        exact le_abs_self _
      have k2 : |b - a| ≤ 1 / 2 := by
        rw [abs_sub_comm]
        exact hab
      have k3 : |(2 * u : ℝ)| = 2 * |(u : ℝ)| := by
        rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have k4 := mul_le_mul_of_nonneg_left k2 (abs_nonneg (2 * u : ℝ))
      rw [k3] at k1 k4 ⊢
      linarith
    have e4 : boxWeight N a b h * Real.exp (-(3 / 4 * |(h 0 : ℝ)|)) =
        Real.exp (2 * u * (b - a) + -(3 / 4 * |(2 * u : ℝ)|)) *
          boxWeight N a b (h.shift (-(h 0 / 2))) := by
      rw [Real.exp_add, e1, e2]
      ring
    rw [e4, ← hu]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 e3) (Front.boxWeight_nonneg N a b _)
  calc ∑' h : Front, ENNReal.ofReal (boxWeight N a b h * Real.exp (-(3 / 4 * |(h 0 : ℝ)|)))
      ≤ ∑' h : Front, ENNReal.ofReal (Real.exp (-(|((ψ h).1 : ℝ)| / 2))) *
          ENNReal.ofReal (boxWeight N a b (ψ h).2.1) := by
        refine ENNReal.tsum_le_tsum fun h ↦ ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact ENNReal.ofReal_le_ofReal (key h)
    _ ≤ ∑' z : ℤ × {g : Front // g 0 = 0}, ENNReal.ofReal (Real.exp (-(|(z.1 : ℝ)| / 2))) *
          ENNReal.ofReal (boxWeight N a b z.2.1) :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj fun z : ℤ × {g : Front // g 0 = 0} ↦
          ENNReal.ofReal (Real.exp (-(|(z.1 : ℝ)| / 2))) * ENNReal.ofReal (boxWeight N a b z.2.1)
    _ = ∑' (u : ℤ) (g : {g : Front // g 0 = 0}), ENNReal.ofReal (Real.exp (-(|(u : ℝ)| / 2))) *
          ENNReal.ofReal (boxWeight N a b g.1) :=
        ENNReal.tsum_prod (f := fun (u : ℤ) (g : {g : Front // g 0 = 0}) ↦
          ENNReal.ofReal (Real.exp (-(|(u : ℝ)| / 2))) * ENNReal.ofReal (boxWeight N a b g.1))
    _ ≤ ∑' u : ℤ, ENNReal.ofReal (Real.exp (-(|(u : ℝ)| / 2))) := by
        refine ENNReal.tsum_le_tsum fun u ↦ ?_
        rw [ENNReal.tsum_mul_left]
        exact (mul_le_mul' le_rfl (tsum_zero_le hC hN a b)).trans (mul_one _).le

/-- A sum over the flips at inner sites, if the terms decay in the height at the site `0`. -/
theorem sum_flips_le (hC : CornerMeanOne) (hN : 0 < N) {a b : ℝ} (hab : |a - b| ≤ 1 / 2)
    {φ : Flip (height (N := N)) → ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (hφ : ∀ e : Flip (height (N := N)), φ e ≤
      ENNReal.ofReal (c * Real.exp (-(3 / 4 * |(e.lo.1 0 : ℝ)|)))) :
    ∑' e : Flip (height (N := N)), (if e.site ∈ innerSites N then mass a b e.lo * φ e else 0) ≤
      ENNReal.ofReal c * ((2 * N + 1 : ℕ) : ℝ≥0∞) *
        ∑' u : ℤ, ENNReal.ofReal (Real.exp (-(|(u : ℝ)| / 2))) := by
  have hcard : (Finset.univ : Finset (Site N)).card = 2 * N + 1 := by
    rw [Finset.card_univ, Fintype.card_coe, Int.card_Icc]
    omega
  have h1 : ∀ h : TidyFront N,
      mass a b h * ENNReal.ofReal (c * Real.exp (-(3 / 4 * |(h.1 0 : ℝ)|))) =
        ENNReal.ofReal c *
          ENNReal.ofReal (boxWeight N a b h.1 * Real.exp (-(3 / 4 * |(h.1 0 : ℝ)|))) := by
    intro h
    rw [mass, ENNReal.ofReal_mul hc, ENNReal.ofReal_mul (Front.boxWeight_nonneg N a b h.1),
      mul_left_comm]
  calc ∑' e : Flip (height (N := N)), (if e.site ∈ innerSites N then mass a b e.lo * φ e else 0)
      ≤ ∑' e : Flip (height (N := N)), mass a b e.lo *
          ENNReal.ofReal (c * Real.exp (-(3 / 4 * |(e.lo.1 0 : ℝ)|))) := by
        refine ENNReal.tsum_le_tsum fun e ↦ ?_
        split_ifs
        · exact mul_le_mul' le_rfl (hφ e)
        · exact zero_le
    _ ≤ ∑' z : Site N × TidyFront N, mass a b z.2 *
          ENNReal.ofReal (c * Real.exp (-(3 / 4 * |(z.2.1 0 : ℝ)|))) :=
        ENNReal.tsum_comp_le_tsum_of_injective (flip_injective (isHeights_box hN))
          fun z : Site N × TidyFront N ↦ mass a b z.2 *
            ENNReal.ofReal (c * Real.exp (-(3 / 4 * |(z.2.1 0 : ℝ)|)))
    _ = ∑' (_v : Site N) (h : TidyFront N), mass a b h *
          ENNReal.ofReal (c * Real.exp (-(3 / 4 * |(h.1 0 : ℝ)|))) :=
        ENNReal.tsum_prod (f := fun (_ : Site N) (h : TidyFront N) ↦ mass a b h *
          ENNReal.ofReal (c * Real.exp (-(3 / 4 * |(h.1 0 : ℝ)|))))
    _ = ((2 * N + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal c * ∑' h : TidyFront N,
          ENNReal.ofReal (boxWeight N a b h.1 * Real.exp (-(3 / 4 * |(h.1 0 : ℝ)|)))) := by
        rw [tsum_fintype, Finset.sum_const, hcard, nsmul_eq_mul]
        exact congrArg _ ((tsum_congr h1).trans ENNReal.tsum_mul_left)
    _ ≤ ((2 * N + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal c *
          ∑' u : ℤ, ENNReal.ofReal (Real.exp (-(|(u : ℝ)| / 2)))) := by
        refine mul_le_mul' le_rfl (mul_le_mul' le_rfl (le_trans ?_ (tsum_weight_exp_le hC hN hab)))
        exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective fun h : Front ↦
          ENNReal.ofReal (boxWeight N a b h * Real.exp (-(3 / 4 * |(h 0 : ℝ)|)))
    _ = ENNReal.ofReal c * ((2 * N + 1 : ℕ) : ℝ≥0∞) *
          ∑' u : ℤ, ENNReal.ofReal (Real.exp (-(|(u : ℝ)| / 2))) := by
        rw [← mul_assoc, mul_comm (((2 * N + 1 : ℕ) : ℝ≥0∞))]

/-! ### All blocks with an end of the box -/

/-- The increment of a rising function over a flip decays in the height at the site `0`. -/
theorem jump_rising_le {D : ℝ} {V : Front → ℝ} (hV : Rising D V) (e : Flip (height (N := N))) :
    V e.hi.1 - V e.lo.1 ≤ |D| * Real.exp 2 * Real.exp (-|(e.lo.1 0 : ℝ)|) := by
  have hD := le_abs_self D
  have h0 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp zero_le_two
  have hE := Real.exp_pos (-|(e.lo.1 0 : ℝ)|)
  by_cases h1 : 0 ≤ e.lo.1 0
  · have h2 : (0 : ℝ) ≤ e.lo.1 0 := by exact_mod_cast h1
    rw [abs_of_nonneg h2] at hE ⊢
    have h3 := hV.high e.lo.1
    have h4 := hV.le_one e.hi.1
    calc V e.hi.1 - V e.lo.1 ≤ D * Real.exp (-(e.lo.1 0 : ℝ)) := by linarith
      _ ≤ |D| * Real.exp (-(e.lo.1 0 : ℝ)) := mul_le_mul_of_nonneg_right hD hE.le
      _ ≤ |D| * Real.exp 2 * Real.exp (-(e.lo.1 0 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (abs_nonneg D) h0) hE.le
  · have h2 : (e.lo.1 0 : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 h1).le
    rw [abs_of_nonpos h2, neg_neg]
    have h3 := hV.low e.hi.1
    have h4 := hV.nonneg e.lo.1
    have h5 : e.hi.1 0 ≤ e.lo.1 0 + 2 := e.hi_le ⟨0, Finset.mem_Icc.2 (by omega)⟩
    have h6 : (e.hi.1 0 : ℝ) ≤ 2 + e.lo.1 0 := by
      have h7 : ((e.hi.1 0 : ℤ) : ℝ) ≤ ((e.lo.1 0 + 2 : ℤ) : ℝ) := Int.cast_le.2 h5
      push_cast at h7
      linarith
    calc V e.hi.1 - V e.lo.1 ≤ D * Real.exp (e.hi.1 0) := by linarith
      _ ≤ |D| * Real.exp (e.hi.1 0) := mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le
      _ ≤ |D| * Real.exp (2 + e.lo.1 0) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h6) (abs_nonneg D)
      _ = |D| * Real.exp 2 * Real.exp (e.lo.1 0) := by rw [Real.exp_add, mul_assoc]

/-- The smaller one of the two bounds for a block with an end. -/
theorem min_le_decay {D : ℝ} {V : Front → ℝ} (hV : Rising D V) (n : ℕ)
    (e : Flip (height (N := N))) :
    min ((2 * (1 / 16) ^ n : ℝ≥0) : ℝ≥0∞) (e.jump fun h : TidyFront N ↦ V h.1) ≤
      ENNReal.ofReal ((2 + |D| * Real.exp 2) * Real.exp (-((n : ℝ) / 4)) *
        Real.exp (-(3 / 4 * |(e.lo.1 0 : ℝ)|))) := by
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = |(e.lo.1 0 : ℝ)| := ⟨_, rfl⟩
  have hD0 : 0 ≤ |D| * Real.exp 2 := mul_nonneg (abs_nonneg D) (Real.exp_pos 2).le
  have h1 := jump_rising_le hV e
  rw [← hz] at h1 ⊢
  rw [mul_assoc (2 + |D| * Real.exp 2), ← Real.exp_add]
  have hE := Real.exp_pos (-((n : ℝ) / 4) + -(3 / 4 * z))
  by_cases h2 : (n : ℝ) ≤ z
  · refine (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 : Real.exp (-z) ≤ Real.exp (-((n : ℝ) / 4) + -(3 / 4 * z)) :=
      Real.exp_le_exp.2 (by linarith)
    calc V e.hi.1 - V e.lo.1 ≤ |D| * Real.exp 2 * Real.exp (-z) := h1
      _ ≤ |D| * Real.exp 2 * Real.exp (-((n : ℝ) / 4) + -(3 / 4 * z)) :=
          mul_le_mul_of_nonneg_left h3 hD0
      _ ≤ (2 + |D| * Real.exp 2) * Real.exp (-((n : ℝ) / 4) + -(3 / 4 * z)) :=
          mul_le_mul_of_nonneg_right (by linarith) hE.le
  · refine (min_le_left _ _).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : Real.exp (-(n : ℝ)) ≤ Real.exp (-((n : ℝ) / 4) + -(3 / 4 * z)) :=
      Real.exp_le_exp.2 (by linarith [not_le.1 h2])
    have h4 : ((1 : ℝ) / 16) ^ n ≤ Real.exp (-(n : ℝ)) := by
      have h5 : (1 : ℝ) / 16 ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
      have h6 : Real.exp (-(n : ℝ)) = Real.exp (-1) ^ n := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [h6]
      exact pow_le_pow_left₀ (by norm_num) h5 n
    calc (((2 * (1 / 16) ^ n : ℝ≥0)) : ℝ) = 2 * (1 / 16) ^ n := by simp
      _ ≤ 2 * Real.exp (-((n : ℝ) / 4) + -(3 / 4 * z)) := by linarith
      _ ≤ (2 + |D| * Real.exp 2) * Real.exp (-((n : ℝ) / 4) + -(3 / 4 * z)) :=
          mul_le_mul_of_nonneg_right (by linarith) hE.le

/-- A number that decays exponentially in the size of the box, times its number of sites. -/
theorem exists_size (Q e : ℝ) (hQ : 0 ≤ Q) (he : 0 < e) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    Q * (Real.exp (-(((N / 2 : ℕ) : ℝ) / 4)) * ((2 * N + 1 : ℕ) : ℝ)) ≤ e := by
  have hx : Tendsto (fun n : ℕ ↦ (n : ℝ) / 4) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have t1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hx
  have t0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hx
  have t := ((t1.const_mul 16).add (t0.const_mul 3)).const_mul Q
  have hlim : Q * (16 * 0 + 3 * 0) < e := by
    rw [mul_zero, mul_zero, add_zero, mul_zero]
    exact he
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((tendsto_order.1 t).2 e hlim)
  refine ⟨2 * n₀, fun N hN ↦ ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = N / 2 := ⟨_, rfl⟩
  have h1 : Q * (16 * (((n : ℝ) / 4) ^ 1 * Real.exp (-((n : ℝ) / 4))) +
      3 * (((n : ℝ) / 4) ^ 0 * Real.exp (-((n : ℝ) / 4)))) < e := hn₀ n (by omega)
  have h2 : ((2 * N + 1 : ℕ) : ℝ) ≤ 4 * n + 3 := by
    have h3 : 2 * N + 1 ≤ 4 * n + 3 := by omega
    exact_mod_cast h3
  rw [← hn]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) hQ) ((le_of_eq ?_).trans h1.le)
  ring

/-- **Blocks that reach an end of the box contribute little**, uniformly in the slopes and the
rates, if the box is large. -/
theorem ends_small (hC : CornerMeanOne) (hm : 0 < m) (D e : ℝ) (he : 0 < e) :
    ∃ N₀ : ℕ, ∀ (N : ℕ) (hN : 0 < N), N₀ ≤ N → ∀ (a b p q k δ : ℝ) (K : ℕ) (G : Front → ℝ),
      |a - b| ≤ 1 / 2 → 0 ≤ p → 0 ≤ q → 0 ≤ k → 0 ≤ δ →
      (∀ v : Site N, ∑ i, (if v ∈ support N m i then
        hits (tidyRule N m hN a b p q k) δ i else 0) ≤ (1 / 16) ^ m) →
      UnitMono (height (N := N)) (fun h : TidyFront N ↦ G h.1) →
      Rising D ((boxRule N m a b p q k).semi δ G) →
      ∑ x, ∑' h, mass a b h * winSum (height (N := N)) (wins N m x) h (fun f ↦
        rest (Near (N := N)) (support N m) (tidyRule N m hN a b p q k) δ K
          (fun B ↦ ¬ Inside N B) (wins N m x) (fun g : TidyFront N ↦ G g.1) f) ≤
        ENNReal.ofReal e := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ≥0∞, T = ∑' u : ℤ, ENNReal.ofReal (Real.exp (-(|(u : ℝ)| / 2))) :=
    ⟨_, rfl⟩
  have hT0 : T ≠ ∞ := by
    rw [hT]
    exact summable_exp_half.tsum_ofReal_ne_top
  have hD0 : 0 ≤ 2 + |D| * Real.exp 2 :=
    add_nonneg zero_le_two (mul_nonneg (abs_nonneg D) (Real.exp_pos 2).le)
  obtain ⟨N₀, hN₀⟩ := exists_size (((m * 2 ^ m : ℕ) : ℝ) * (2 + |D| * Real.exp 2) * T.toReal) e
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hD0) ENNReal.toReal_nonneg) he
  refine ⟨N₀, fun N hN hle a b p q k δ K G hab hp hq hk hδ hsite hG hV ↦ ?_⟩
  have hsemi : (tidyRule N m hN a b p q k).semi δ (fun g : TidyFront N ↦ G g.1) =
      fun h : TidyFront N ↦ (boxRule N m a b p q k).semi δ G h.1 :=
    funext fun h ↦ semi_tidyRule hN δ G h
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (2 + |D| * Real.exp 2) * Real.exp (-(((N / 2 : ℕ) : ℝ) / 4)) :=
    ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg hD0 (Real.exp_pos _).le
  have h1 : ∀ (x : Place N m) (f : Flip (height (N := N))),
      rest (Near (N := N)) (support N m) (tidyRule N m hN a b p q k) δ K
        (fun B ↦ ¬ Inside N B) (wins N m x) (fun g : TidyFront N ↦ G g.1) f ≤
        ENNReal.ofReal (c * Real.exp (-(3 / 4 * |(f.lo.1 0 : ℝ)|))) := by
    intro x f
    refine (rest_end_le hN hm hp hq hk hδ hsite K hG x f).trans ?_
    rw [hsemi, hc]
    exact min_le_decay hV (N / 2) f
  calc ∑ x, ∑' h, mass a b h * winSum (height (N := N)) (wins N m x) h (fun f ↦
        rest (Near (N := N)) (support N m) (tidyRule N m hN a b p q k) δ K
          (fun B ↦ ¬ Inside N B) (wins N m x) (fun g : TidyFront N ↦ G g.1) f)
      ≤ ∑ x, ∑' h, mass a b h * winSum (height (N := N)) (wins N m x) h (fun f ↦
          ENNReal.ofReal (c * Real.exp (-(3 / 4 * |(f.lo.1 0 : ℝ)|)))) :=
        Finset.sum_le_sum fun x _ ↦ ENNReal.tsum_le_tsum fun h ↦
          mul_le_mul' le_rfl (winSum_mono fun f _ _ ↦ h1 x f)
    _ ≤ ((m * 2 ^ m : ℕ) : ℝ≥0∞) * ∑' f : Flip (height (N := N)),
          (if f.site ∈ innerSites N then mass a b f.lo *
            ENNReal.ofReal (c * Real.exp (-(3 / 4 * |(f.lo.1 0 : ℝ)|))) else 0) :=
        sum_classes_le (fewFlips_box hN a b) (wins_subset hN) _
    _ ≤ ((m * 2 ^ m : ℕ) : ℝ≥0∞) * (ENNReal.ofReal c * ((2 * N + 1 : ℕ) : ℝ≥0∞) * T) := by
        rw [hT]
        exact mul_le_mul' le_rfl (sum_flips_le hC hN hab hc0 fun _ ↦ le_rfl)
    _ = ENNReal.ofReal (((m * 2 ^ m : ℕ) : ℝ) * (c * ((2 * N + 1 : ℕ) : ℝ) * T.toReal)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_mul (mul_nonneg hc0 (Nat.cast_nonneg _)), ENNReal.ofReal_mul hc0,
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hT0]
    _ ≤ ENNReal.ofReal e := by
        refine ENNReal.ofReal_le_ofReal ((le_of_eq ?_).trans (hN₀ N hle))
        rw [hc]
        ring

end FiniteRangeExclusion.Growth.Compare
