/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.CutData
public import FiniteRangeExclusion.Tasep.LimitL
public import FiniteRangeExclusion.Tasep.ProbLimit
public import FiniteRangeExclusion.Tasep.Identify

/-!
# TASEP with two sided data converges to the KPZ fixed point

The particle form of the theorem of Matetski, Quastel and Remenik at one time: for particle data
whose height converges to `h` on compact sets, with linear growth, the probability that finitely
many particles have passed given sites converges to Fredholm's series of the extended kernel.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Finset FiniteRangeExclusion.Growth
open scoped NNReal Topology

namespace FiniteRangeExclusion.Tasep

open Airy Donsker Fredholm

theorem standardBM_neg {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : StandardBM P B) : StandardBM P (fun s ω => -B s ω) :=
  ⟨hB.pre.neg, fun ω => (hB.continuous ω).neg, fun ω => by rw [hB.zero ω, neg_zero],
    fun s => (hB.measurable s).neg⟩

theorem le_run_tasep {N : ℕ} (l : List (Fin N)) :
    ∀ x : Fin N → ℤ, x ≤ (tasepRings N).run x l := by
  induction l with
  | nil => exact fun x => le_rfl
  | cons i l ih =>
    intro x
    refine le_trans (fun j => ?_) (ih _)
    simp only [tasepRings]
    split_ifs
    · rw [Function.update_apply]
      split_ifs with e
      · rw [e]; omega
      · exact le_rfl
    · exact le_rfl

theorem semi_congr_tasep {N : ℕ} {f g : (Fin N → ℤ) → ℝ} {y : Fin N → ℤ}
    (h : ∀ x, y ≤ x → f x = g x) (t : ℝ) :
    (tasepRings N).semi t f y = (tasepRings N).semi t g y := by
  unfold Rings.semi
  exact tsum_congr fun l => by rw [h _ (le_run_tasep l y)]

/-- A function with values near `g` along every member of an approximation converges to the limit
of `g`. -/
theorem tendsto_of_approx {α : Type*} {l : Filter α} {f : α → ℝ} {g : ℕ → α → ℝ}
    {D : ℕ → ℝ} {D₀ : ℝ} {e : ℕ → ℝ} (hg : ∀ᶠ n in atTop, Tendsto (g n) l (𝓝 (D n)))
    (hfg : ∀ᶠ n in atTop, ∀ᶠ i in l, |f i - g n i| ≤ e n) (hD : Tendsto D atTop (𝓝 D₀))
    (he : Tendsto e atTop (𝓝 0)) : Tendsto f l (𝓝 D₀) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 := Metric.tendsto_nhds.1 hD (ε / 3) (by positivity)
  have h2 := he.eventually_lt_const (show (0 : ℝ) < ε / 3 by positivity)
  obtain ⟨n, ⟨⟨a1, a2⟩, a3⟩, a4⟩ := (((hg.and hfg).and h1).and h2).exists
  filter_upwards [a2, Metric.tendsto_nhds.1 a1 (ε / 3) (by positivity)] with i b1 b2
  rw [Real.dist_eq] at a3 b2 ⊢
  have t1 := abs_sub_le (f i) (g n i) (D n)
  have t2 := abs_sub_le (f i) (D n) D₀
  linarith

section

variable {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {k : ℕ}

set_option maxHeartbeats 1600000 in
/-- **Two sided data, one time**, when the observed particles are ordered for every index. -/
theorem tendsto_front_prob_of_mono {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    {t₀ : ℝ} (ht₀ : 0 < t₀) {δ t : α → ℝ} (ht : ∀ i, 0 ≤ t i) (hδ : ∀ i, 0 < δ i)
    (h0 : Tendsto δ l (𝓝 0)) (htime : Tendsto (fun i => δ i ^ 3 * t i) l (𝓝 (2 * t₀)))
    {n : α → ℕ} {y : (i : α) → Fin (n i) → ℤ} (hy : ∀ i, StrictAnti (y i)) {c : α → ℤ}
    {j₀ : α → ℕ} (hj₀ : Tendsto (fun i => δ i ^ 2 * j₀ i) l atTop)
    {m : (i : α) → Fin (k + 1) → Fin (n i)} (hm : ∀ i, StrictMono (m i))
    {thr : α → Fin (k + 1) → ℤ} {x s : Fin (k + 1) → ℝ} (hx : StrictMono x)
    {h : ℝ → ℝ} (hh : Continuous h) {A : ℝ} (hA : ∀ z, |h z| ≤ A * (1 + |z|))
    (hprof : ∀ b : ℝ, ∀ e > 0, ∀ᶠ i in l, ∀ j : Fin (n i),
      |δ i ^ 2 * ((j : ℕ) - (j₀ i : ℝ))| ≤ b →
        |δ i * (y i j + 2 * (j : ℕ) - c i) - h (δ i ^ 2 * ((j : ℕ) - (j₀ i : ℝ)))| < e)
    (hgrow : ∀ᶠ i in l, ∀ j : Fin (n i),
      |δ i * (y i j + 2 * (j : ℕ) - c i)| ≤ A * (1 + |δ i ^ 2 * ((j : ℕ) - (j₀ i : ℝ))|))
    (hX : ∀ p, Tendsto (fun i => δ i ^ 2 * (t i / 4 - ((m i p : ℕ) - (j₀ i : ℝ)))) l
      (𝓝 (-x p)))
    (hs : ∀ p, Tendsto (fun i => δ i * (t i / 2 - 2 * (m i p : ℕ) + c i - thr i p)) l
      (𝓝 (s p))) :
    Tendsto (fun i => (tasepRings (n i)).semi (t i) (passed (m i) (thr i)) (y i)) l
      (𝓝 (fredholm (k + 1)
        (fun i u j u' => extKernel P W (fun z => -h z) t₀ (x i) u (x j) u') s)) := by
  obtain ⟨B, hB, eq⟩ := exists_standardBM_version hW
  have hA0 : 0 ≤ A := by
    have := (abs_nonneg _).trans (hA 0)
    simpa using this
  set κ : ℝ := (2 * t₀) ^ (1 / 3 : ℝ) with hκ
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos (by positivity) _
  set T : α → ℝ := fun i => t i ^ (1 / 3 : ℝ) with hT
  have hT3 : ∀ i, T i ^ 3 = t i := by
    intro i
    have := Real.rpow_inv_natCast_pow (ht i) (n := 3) three_ne_zero
    simpa only [hT, one_div, Nat.cast_ofNat] using this
  have hδT : Tendsto (fun i => δ i * T i) l (𝓝 κ) := by
    have := htime.rpow_const (p := (1 / 3 : ℝ)) (Or.inr (by norm_num))
    refine this.congr fun i => ?_
    rw [Real.mul_rpow (pow_nonneg (hδ i).le 3) (ht i)]
    have e := Real.pow_rpow_inv_natCast (hδ i).le (n := 3) three_ne_zero
    simp only [Nat.cast_ofNat] at e
    rw [one_div, e]
    simp only [hT, one_div]
  have hδinv : Tendsto (fun i => (δ i)⁻¹) l atTop :=
    (tendsto_nhdsWithin_iff.2 ⟨h0, .of_forall hδ⟩).inv_tendsto_nhdsGT_zero
  have hTtop : Tendsto T l atTop := by
    refine (hδinv.atTop_mul_pos hκ0 hδT).congr fun i => ?_
    rw [← mul_assoc, inv_mul_cancel₀ (hδ i).ne', one_mul]
  have hδt : Tendsto (fun i => δ i * t i) l atTop := by
    have := (hδinv.atTop_mul_atTop₀ hδinv).atTop_mul_pos (by positivity : 0 < 2 * t₀) htime
    refine this.congr fun i => ?_
    have := (hδ i).ne'
    field_simp
  have hδ2t : Tendsto (fun i => δ i ^ 2 * t i) l atTop := by
    have := hδinv.atTop_mul_pos (by positivity : 0 < 2 * t₀) htime
    refine this.congr fun i => ?_
    have := (hδ i).ne'
    field_simp
  -- constants
  set X : ℝ := ∑ p, |x p| with hXd
  set S' : ℝ := ∑ p, (|s p| + 1) with hSd
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS0 : 0 ≤ S' := Finset.sum_nonneg fun p _ => by positivity
  have hxX : ∀ p, |x p| ≤ X := fun p =>
    Finset.single_le_sum (f := fun p => |x p|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)
  have hsS : ∀ p, |s p| + 1 ≤ S' := fun p =>
    Finset.single_le_sum (f := fun p => |s p| + 1) (fun _ _ => by positivity) (Finset.mem_univ p)
  set K₀ : ℝ := A * (3 + X) + S' + 1 with hK₀
  have hK₀0 : 0 ≤ K₀ := by
    have : 0 ≤ A * (3 + X) := mul_nonneg hA0 (by linarith)
    linarith
  set A' : ℝ := 2 * K₀ / κ + 2 * A * κ with hA'
  have hA'0 : 0 ≤ A' := by
    have h1 : 0 ≤ 2 * K₀ / κ := div_nonneg (by linarith) hκ0.le
    have h2 : 0 ≤ 2 * A * κ := mul_nonneg (by linarith) hκ0.le
    linarith
  set last : Fin (k + 1) := Fin.last k with hlast
  set L : ℕ → ℝ≥0 := fun N => (N : ℝ≥0) + 1 with hL
  have hLr : ∀ N, (L N : ℝ) = (N : ℝ) + 1 := fun N => by simp [hL]
  set L' : ℕ → ℝ := fun N => ((N : ℝ) + 1 - X - 2) / (4 * κ ^ 2) with hL'
  have hL'top : Tendsto L' atTop atTop := by
    refine Tendsto.atTop_div_const (by positivity) ?_
    have := tendsto_natCast_atTop_atTop (R := ℝ)
    refine (tendsto_atTop_add_const_right atTop (1 - X - 2) this).congr fun N => ?_
    ring
  have hLtop : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun N => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  set J : ℕ → α → ℕ := fun N i => j₀ i - ⌈(L N : ℝ) / δ i ^ 2⌉₊ with hJ
  set M : ℕ → α → ℕ := fun N i => (m i last : ℕ) - J N i with hM
  -- the probability for the data cut at distance `L`
  set g : ℕ → α → ℝ := fun N i =>
    (cutRings (n i) (J N i)).semi (t i) (passed (m i) (thr i)) (y i) with hg
  have hg' : g = fun N i => (cutRings (n i) (J N i)).semi (t i) (passed (m i) (thr i)) (y i) :=
    rfl
  set D : ℕ → ℝ := fun N => fredholmDet ((Measure.count : Measure (Fin (k + 1))).prod volume)
    (Fredholm.cut {z : Fin (k + 1) × ℝ | s z.1 < z.2} (fun z z' =>
      (if x z.1 < x z'.1 then -heatKernel (x z'.1 - x z.1) z.2 z'.2 else 0)
        + frontMain P B (fun z => -h z) t₀ (x z.1) (x z'.1) (L N) z.2 z'.2)) with hD
  have hneg : ∀ z, |-h z| ≤ A * (1 + |z|) := fun z => by rw [abs_neg]; exact hA z
  have hDlim : Tendsto D atTop (𝓝 (fredholm (k + 1)
      (fun i u j u' => extKernel P W (fun z => -h z) t₀ (x i) u (x j) u') s)) :=
    tendsto_front_fredholm (P := P) (B := B) (W := W) hB eq ht₀ hx s (h := fun z => -h z)
      hh.neg hneg (L := L) (fun N => by simp only [hL]; positivity) hLtop
  -- facts along `l`
  have hδ1 : ∀ᶠ i in l, δ i ≤ 1 := h0.eventually_le_const one_pos
  have hXev : ∀ᶠ i in l, ∀ p,
      |δ i ^ 2 * (t i / 4 - ((m i p : ℕ) - (j₀ i : ℝ))) - -x p| ≤ 1 :=
    eventually_all.2 fun p => (Metric.tendsto_nhds.1 (hX p) 1 one_pos).mono fun i hi => by
      rw [Real.dist_eq] at hi
      exact hi.le
  have hsev : ∀ᶠ i in l, ∀ p,
      |δ i * (t i / 2 - 2 * (m i p : ℕ) + c i - thr i p) - s p| ≤ 1 :=
    eventually_all.2 fun p => (Metric.tendsto_nhds.1 (hs p) 1 one_pos).mono fun i hi => by
      rw [Real.dist_eq] at hi
      exact hi.le
  have hceil : ∀ N i, (L N : ℝ) / δ i ^ 2 ≤ ⌈(L N : ℝ) / δ i ^ 2⌉₊ ∧
      (⌈(L N : ℝ) / δ i ^ 2⌉₊ : ℝ) < (L N : ℝ) / δ i ^ 2 + 1 := fun N i =>
    ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (div_nonneg (L N).coe_nonneg (sq_nonneg _))⟩
  have hJev : ∀ N, ∀ᶠ i in l, (J N i : ℝ) = j₀ i - ⌈(L N : ℝ) / δ i ^ 2⌉₊ := by
    intro N
    filter_upwards [hj₀.eventually_ge_atTop ((L N : ℝ) + 1), hδ1] with i hi h1
    have hd := hδ i
    have hd2 : 0 < δ i ^ 2 := pow_pos hd 2
    have h2 : ⌈(L N : ℝ) / δ i ^ 2⌉₊ ≤ j₀ i := by
      refine Nat.ceil_le.2 ?_
      rw [div_le_iff₀ hd2, mul_comm]
      linarith
    simp only [hJ]
    exact Nat.cast_sub h2
  -- the cut is close
  have hclose : ∀ᶠ N in atTop, ∀ᶠ i in l,
      |(tasepRings (n i)).semi (t i) (passed (m i) (thr i)) (y i) - g N i|
        ≤ (k + 1 : ℕ) * (cutConst * Real.exp (-L' N)) := by
    filter_upwards [hL'top.eventually_ge_atTop (100 + 10 * A')] with N hN
    filter_upwards [hTtop.eventually_ge_atTop (100 + 10 * A' + 10 * L' N), hδ1, hXev, hsev,
      hgrow, hJev N, hδT.eventually_const_le (half_lt_self hκ0),
      hδT.eventually_le_const (show κ < 2 * κ by linarith)] with i a1 a2 a3 a4 a5 a6 a7 a8
    have hd := hδ i
    have hd2 : 0 < δ i ^ 2 := pow_pos hd 2
    have hT0 : 0 < T i := by
      have : 0 ≤ L' N := by linarith
      linarith
    have hJm : ∀ p, J N i + ⌈t i / 4 + L' N * T i ^ 2⌉₊ ≤ (m i p : ℕ) := by
      intro p
      have hL'0 : 0 ≤ L' N := by linarith
      have hz : 0 ≤ t i / 4 + L' N * T i ^ 2 :=
        add_nonneg (by have := ht i; linarith) (mul_nonneg hL'0 (sq_nonneg _))
      have h1 := Nat.ceil_lt_add_one hz
      have h2 := (abs_le.1 (a3 p)).2
      have h3 := (hceil N i).1
      have h4 := (abs_le.1 (hxX p)).1
      have h5 : L' N * T i ^ 2 * δ i ^ 2 ≤ (L N : ℝ) - X - 2 := by
        have e : L' N * T i ^ 2 * δ i ^ 2 = L' N * (δ i * T i) ^ 2 := by ring
        have e' : (L N : ℝ) - X - 2 = L' N * (4 * κ ^ 2) := by
          rw [hLr]
          simp only [hL']
          field_simp
        rw [e, e']
        refine mul_le_mul_of_nonneg_left ?_ hL'0
        have := pow_le_pow_left₀ (mul_nonneg hd.le hT0.le) a8 2
        linarith
      have key : (J N i : ℝ) + (t i / 4 + L' N * T i ^ 2 + 1) ≤ (m i p : ℕ) := by
        refine le_of_mul_le_mul_right ?_ hd2
        have h6 : (L N : ℝ) ≤ ⌈(L N : ℝ) / δ i ^ 2⌉₊ * δ i ^ 2 := by
          rwa [div_le_iff₀ hd2] at h3
        have h7 : δ i ^ 2 ≤ 1 := pow_le_one₀ hd.le a2
        rw [a6]
        nlinarith
      have : ((J N i + ⌈t i / 4 + L' N * T i ^ 2⌉₊ : ℕ) : ℝ) ≤ ((m i p : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    have main := data_cut_bounds (A := A') (B := 0) (L := L' N) (T := T i) (N := t i / 4)
      hA'0 le_rfl (by linarith) (by linarith) (J := J N i) (hy i) (m i) (thr i)
      (by
        rw [hT3, show t i - 4 * (t i / 4) = 0 by ring, abs_zero, zero_mul])
      hJm (fun p j hj _ => by
        set w : ℝ := (((m i p : ℕ) + 1 - (j : ℕ) : ℕ) : ℝ) - t i / 4 with hw
        have hjm : (j : ℕ) ≤ (m i p : ℕ) := hj
        have e1 : (((m i p : ℕ) + 1 - (j : ℕ) : ℕ) : ℝ) = (m i p : ℕ) + 1 - (j : ℕ) := by
          rw [Nat.cast_sub (by omega)]
          push_cast
          ring
        set a : ℝ := (y i j : ℝ) + 2 * (j : ℕ) - c i with ha
        set b : ℝ := t i / 2 - 2 * (m i p : ℕ) + c i - thr i p with hb
        have e2 : ((y i j + 2 * (j : ℕ) : ℤ) : ℝ) - ((y i (m i p) + 2 * (m i p : ℕ) : ℤ) : ℝ)
            - (((thr i p - y i (m i p) : ℤ) : ℝ) - 2 * (t i / 4) + 1) = a + b - 1 := by
          rw [ha, hb]
          push_cast
          ring
        rw [e2]
        have f1 : |δ i * a| ≤ A * (1 + |δ i ^ 2 * ((j : ℕ) - (j₀ i : ℝ))|) := a5 j
        have f2 : |δ i * b| ≤ |s p| + 1 := by
          have := abs_sub_abs_le_abs_sub (δ i * b) (s p)
          have := a4 p
          linarith
        have f3 : |δ i ^ 2 * ((j : ℕ) - (j₀ i : ℝ))| ≤ δ i ^ 2 * |w| + (X + 2) := by
          have g1 : δ i ^ 2 * ((j : ℕ) - (j₀ i : ℝ))
              = -(δ i ^ 2 * w) - (δ i ^ 2 * (t i / 4 - ((m i p : ℕ) - (j₀ i : ℝ))) - -x p)
                + x p + δ i ^ 2 := by
            rw [hw, e1]
            ring
          have g2 := abs_le.1 (a3 p)
          have g3 := abs_le.1 (hxX p)
          have g4 : δ i ^ 2 ≤ 1 := pow_le_one₀ hd.le a2
          have g5 := abs_le.1 (le_refl |δ i ^ 2 * w|)
          have g6 : |δ i ^ 2 * w| = δ i ^ 2 * |w| := by rw [abs_mul, abs_of_pos hd2]
          rw [g1, ← g6, abs_le]
          constructor <;> linarith [g2.1, g2.2, g3.1, g3.2, g5.1, g5.2]
        have f4 : δ i * |a + b - 1| ≤ K₀ + A * (δ i ^ 2 * |w|) := by
          have g1 : δ i * |a + b - 1| = |δ i * a + δ i * b - δ i| := by
            rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd]
            congr 1
            ring
          have g2 : |δ i * a + δ i * b - δ i| ≤ |δ i * a| + |δ i * b| + δ i := by
            refine (abs_sub _ _).trans ?_
            rw [abs_of_pos hd]
            exact add_le_add (abs_add_le _ _) le_rfl
          have g3 := mul_le_mul_of_nonneg_left f3 hA0
          have g4 := hsS p
          rw [g1]
          refine g2.trans ?_
          rw [hK₀]
          nlinarith
        have f5 : K₀ ≤ A' * (δ i * T i) := by
          have g1 : 2 * K₀ / κ * (κ / 2) = K₀ := by
            field_simp
          have g2 : 2 * K₀ / κ ≤ A' := by
            have : 0 ≤ 2 * A * κ := mul_nonneg (by linarith) hκ0.le
            linarith
          rw [← g1]
          exact mul_le_mul g2 a7 (by positivity) hA'0
        have f6 : A * (δ i * T i) ≤ A' := by
          have g1 : 0 ≤ 2 * K₀ / κ := div_nonneg (by linarith) hκ0.le
          have g2 := mul_le_mul_of_nonneg_left a8 hA0
          linarith
        have f7 : A * (δ i ^ 2 * |w|) ≤ δ i * (A' * (|w| / T i)) := by
          have g1 : A * (δ i ^ 2 * |w|) = (A * (δ i * T i)) * (δ i * (|w| / T i)) := by
            have := hT0.ne'
            field_simp
          have g2 : δ i * (A' * (|w| / T i)) = A' * (δ i * (|w| / T i)) := by ring
          rw [g1, g2]
          exact mul_le_mul_of_nonneg_right f6
            (mul_nonneg hd.le (div_nonneg (abs_nonneg _) hT0.le))
        refine le_of_mul_le_mul_left ?_ hd
        refine f4.trans ?_
        have e3 : δ i * (A' * (T i + |w| / T i)) = A' * (δ i * T i) + δ i * (A' * (|w| / T i)) := by
          ring
        rw [e3]
        exact add_le_add f5 f7)
    rw [hT3] at main
    rw [hg']
    dsimp only
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 main.1), sub_le_iff_le_add']
    exact main.2
  -- the limit of the cut system
  have hcut : ∀ᶠ N in atTop, Tendsto (g N) l (𝓝 (D N)) := by
    refine .of_forall fun N => ?_
    have hML : ∀ᶠ i in l, (∀ p, J N i ≤ (m i p : ℕ)) ∧ (J N i : ℝ) = j₀ i - ⌈(L N : ℝ) / δ i ^ 2⌉₊
        ∧ ∀ p, thr i p - y i (m i last) > 0 := by
      have hbig : ∀ᶠ i in l, ∀ p, J N i ≤ (m i p : ℕ) := by
        filter_upwards [hJev N, hXev, hδ1, hδ2t.eventually_ge_atTop (4 * (X + 2))]
          with i a1 a2 a3 a4 p
        have hd := hδ i
        have hd2 : 0 < δ i ^ 2 := pow_pos hd 2
        have h2 := (abs_le.1 (a2 p)).2
        have h3 := (hceil N i).1
        have h4 := (abs_le.1 (hxX p)).1
        have : (J N i : ℝ) ≤ (m i p : ℕ) := by
          refine le_of_mul_le_mul_right ?_ hd2
          have h6 : (L N : ℝ) ≤ ⌈(L N : ℝ) / δ i ^ 2⌉₊ * δ i ^ 2 := by
            rwa [div_le_iff₀ hd2] at h3
          have := (L N).coe_nonneg
          rw [a1]
          nlinarith
        exact_mod_cast this
      have hthr : ∀ᶠ i in l, ∀ p, thr i p - y i (m i last) > 0 := by
        refine eventually_all.2 fun p => ?_
        have h1 := hδt.eventually_ge_atTop (4 * (A * (3 + X) + |s p| + 2))
        filter_upwards [h1, h0.eventually_le_const (show (0 : ℝ) < 1 / (A + 1) by positivity),
          hδ1, hXev, hsev, hgrow, hδ2t.eventually_ge_atTop (4 * (X + 2))]
          with i a1 a2 a3 a4 a5 a6 a7
        have hd := hδ i
        have hd2 : 0 < δ i ^ 2 := pow_pos hd 2
        have hmm : (m i p : ℕ) ≤ (m i last : ℕ) := (hm i).monotone (Fin.le_last p)
        have hmm' : ((m i p : ℕ) : ℝ) ≤ (m i last : ℕ) := by exact_mod_cast hmm
        have g1 := abs_le.1 (a6 (m i last))
        have g2 := abs_le.1 (a4 last)
        have g3 := abs_le.1 (hxX last)
        have g4 := abs_le.1 (a5 p)
        have g5 : |δ i ^ 2 * ((m i last : ℕ) - (j₀ i : ℝ))| ≤ δ i ^ 2 * t i / 4 + (X + 2) := by
          have e : δ i ^ 2 * (t i / 4 - ((m i last : ℕ) - (j₀ i : ℝ)))
              = δ i ^ 2 * t i / 4 - δ i ^ 2 * ((m i last : ℕ) - (j₀ i : ℝ)) := by ring
          rw [e] at g2
          have : 0 ≤ δ i ^ 2 * t i := mul_nonneg hd2.le (ht i)
          rw [abs_le]
          constructor <;> linarith [g2.1, g2.2, g3.1, g3.2]
        have g6 : A * δ i ≤ 1 := by
          have h1 := mul_le_mul_of_nonneg_left a2 hA0
          refine h1.trans ?_
          rw [mul_one_div, div_le_one (by positivity)]
          linarith
        have g7 : A * (δ i ^ 2 * t i / 4) ≤ δ i * t i / 4 := by
          have e : A * (δ i ^ 2 * t i / 4) = (A * δ i) * (δ i * t i / 4) := by ring
          rw [e]
          exact mul_le_of_le_one_left (div_nonneg (mul_nonneg hd.le (ht i)) (by norm_num)) g6
        have g8 := mul_le_mul_of_nonneg_left g5 hA0
        have key : 0 < δ i * ((thr i p : ℝ) - y i (m i last)) := by
          have e : δ i * ((thr i p : ℝ) - y i (m i last))
              = δ i * t i / 2 - δ i * (t i / 2 - 2 * (m i p : ℕ) + c i - thr i p)
                - δ i * (y i (m i last) + 2 * (m i last : ℕ) - c i)
                + 2 * δ i * (((m i last : ℕ) : ℝ) - (m i p : ℕ)) := by ring
          have g9 : 0 ≤ 2 * δ i * (((m i last : ℕ) : ℝ) - (m i p : ℕ)) :=
            mul_nonneg (mul_nonneg two_pos.le hd.le) (sub_nonneg.2 hmm')
          have g10 := le_abs_self (s p)
          have g11 : 0 ≤ A * (3 + X) := mul_nonneg hA0 (by linarith)
          have g12 := abs_nonneg (s p)
          rw [e]
          nlinarith [g1.2, g4.2]
        have := pos_of_mul_pos_right key hd.le
        have : (y i (m i last) : ℝ) < thr i p := by linarith
        have : y i (m i last) < thr i p := by exact_mod_cast this
        omega
      filter_upwards [hbig, hJev N, hthr] with i a1 a2 a3
      exact ⟨a1, a2, a3⟩
    set Good : Set α := {i | (∀ p, J N i ≤ (m i p : ℕ))
      ∧ (J N i : ℝ) = j₀ i - ⌈(L N : ℝ) / δ i ^ 2⌉₊ ∧ ∀ p, thr i p - y i (m i last) > 0}
      with hGood
    have hGl : Good ∈ l := hML
    set l' : Filter Good := comap Subtype.val l with hl'
    have hmap : map Subtype.val l' = l := by
      rw [hl', Filter.map_comap_of_mem]
      rwa [Subtype.range_coe]
    have hval : Tendsto (Subtype.val : Good → α) l' l := tendsto_comap
    rw [← hmap, tendsto_map'_iff]
    -- the cut data
    have hlt : ∀ i : Good, J N i + M N i + 1 ≤ n i := by
      intro i
      have h1 := i.2.1 last
      have h2 := (m i last).isLt
      simp only [hM]
      omega
    set y' : (i : Good) → Fin (M N i + 1) → ℤ := fun i =>
      window (J N i) (M N i + 1) (by have := hlt i; omega) (y i) with hy'
    have hm'lt : ∀ (i : Good) p, (m i p : ℕ) - J N i < M N i + 1 := by
      intro i p
      have h1 : (m i p : ℕ) ≤ (m i last : ℕ) := (hm i).monotone (Fin.le_last p)
      simp only [hM]
      omega
    set m' : (i : Good) → Fin (k + 1) → Fin (M N i + 1) := fun i p =>
      ⟨(m i p : ℕ) - J N i, hm'lt i p⟩ with hm'
    have hm'm : ∀ i, StrictMono (m' i) := by
      intro i p q hpq
      have h1 : (m i p : ℕ) < (m i q : ℕ) := hm i hpq
      have h2 := i.2.1 p
      exact Fin.mk_lt_mk.2 (by omega)
    have hylast : ∀ i : Good, y' i (Fin.last (M N i)) = y i (m i last) := by
      intro i
      refine congrArg (y i) (Fin.ext ?_)
      have := i.2.1 last
      change M N i + J N i = (m i last : ℕ)
      simp only [hM]
      omega
    set a : Good → Fin (k + 1) → ℕ := fun i p => (thr i p - y i (m i last)).toNat with ha
    have haZ : ∀ (i : Good) p, ((a i p : ℕ) : ℤ) = thr i p - y i (m i last) := fun i p =>
      Int.toNat_of_nonneg (i.2.2.2 p).le
    set hp : ℝ → ℝ := fun z => h (z - (L N : ℝ)) with hhp
    have hhpc : Continuous hp := hh.comp (continuous_id.sub continuous_const)
    have hδv : Tendsto (fun i : Good => δ i) l' (𝓝 0) := h0.comp hval
    have hm'r : ∀ (i : Good) p, ((m' i p : ℕ) : ℝ) = (m i p : ℕ) - (J N i : ℝ) := fun i p =>
      Nat.cast_sub (i.2.1 p)
    have hXc : ∀ p, Tendsto (fun i : Good => δ i ^ 2 * (t i / 4 - (m' i p : ℕ))) l'
        (𝓝 (-x p - (L N : ℝ))) := by
      intro p
      have h1 := (hX p).comp hval
      have h2 : Tendsto (fun i : Good => δ i ^ 2 * (⌈(L N : ℝ) / δ i ^ 2⌉₊ : ℝ)) l'
          (𝓝 (L N : ℝ)) := by
        have h3 : Tendsto (fun i : Good => (L N : ℝ) + δ i ^ 2) l' (𝓝 (L N : ℝ)) := by
          have := (hδv.pow 2).const_add (L N : ℝ)
          simpa using this
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
          (fun i => ?_) (fun i => ?_)
        · have := (hceil N i).1
          rw [div_le_iff₀ (pow_pos (hδ i) 2)] at this
          exact this.trans_eq (mul_comm _ _)
        · have hd2 : 0 < δ (i : α) ^ 2 := pow_pos (hδ i) 2
          refine (mul_le_mul_of_nonneg_left (hceil N i).2.le hd2.le).trans_eq ?_
          rw [mul_add, mul_one, mul_div_cancel₀ _ hd2.ne']
      refine (h1.sub h2).congr fun i => ?_
      simp only [Function.comp]
      rw [hm'r, i.2.2.1]
      ring
    have hbs : ∀ p, Tendsto (fun i : Good => δ i * (t i / 2 - 2 * (m' i p : ℕ)
        - (y' i (Fin.last (M N i)) - (c i - 2 * J N i : ℤ))) - δ i * a i p) l' (𝓝 (s p)) := by
      intro p
      refine ((hs p).comp hval).congr fun i => ?_
      have e : ((a i p : ℕ) : ℝ) = (thr i p : ℝ) - y i (m i last) := by
        rw [← Int.cast_natCast (R := ℝ), haZ, Int.cast_sub]
      simp only [Function.comp]
      rw [hm'r, hylast, e]
      push_cast
      ring
    have hbt : ∀ p, Tendsto (fun i : Good => δ i * (t i / 2 - 2 * (m' i p : ℕ)
        - (y' i (Fin.last (M N i)) - (c i - 2 * J N i : ℤ)))) l' atTop := by
      intro p
      have h1 : Tendsto (fun i : Good => δ i * a i p + (s p - 1)) l' atTop := by
        refine tendsto_atTop_add_const_right _ _ ?_
        have h2 : ∀ᶠ i : Good in l', δ i * t i / 4 - (A * (3 + X) + |s p| + 2)
            ≤ δ i * a i p := by
          filter_upwards [hval.eventually (h0.eventually_le_const
              (show (0 : ℝ) < 1 / (A + 1) by positivity)),
            hval.eventually hδ1, hval.eventually hXev, hval.eventually hsev,
            hval.eventually hgrow,
            hval.eventually (hδ2t.eventually_ge_atTop (4 * (X + 2)))] with i a2 a3 a4 a5 a6 a7
          have hd := hδ i
          have hd2 : 0 < δ (i : α) ^ 2 := pow_pos hd 2
          have hmm : (m i p : ℕ) ≤ (m i last : ℕ) := (hm i).monotone (Fin.le_last p)
          have hmm' : ((m i p : ℕ) : ℝ) ≤ (m i last : ℕ) := by exact_mod_cast hmm
          have g1 := abs_le.1 (a6 (m i last))
          have g2 := abs_le.1 (a4 last)
          have g3 := abs_le.1 (hxX last)
          have g4 := abs_le.1 (a5 p)
          have g5 : |δ i ^ 2 * ((m i last : ℕ) - (j₀ i : ℝ))| ≤ δ i ^ 2 * t i / 4 + (X + 2) := by
            have e : δ i ^ 2 * (t i / 4 - ((m i last : ℕ) - (j₀ i : ℝ)))
                = δ i ^ 2 * t i / 4 - δ i ^ 2 * ((m i last : ℕ) - (j₀ i : ℝ)) := by ring
            rw [e] at g2
            have : 0 ≤ δ i ^ 2 * t i := mul_nonneg hd2.le (ht i)
            rw [abs_le]
            constructor <;> linarith [g2.1, g2.2, g3.1, g3.2]
          have g6 : A * δ i ≤ 1 := by
            have h1 := mul_le_mul_of_nonneg_left a2 hA0
            refine h1.trans ?_
            rw [mul_one_div, div_le_one (by positivity)]
            linarith
          have g7 : A * (δ i ^ 2 * t i / 4) ≤ δ i * t i / 4 := by
            have e : A * (δ i ^ 2 * t i / 4) = (A * δ i) * (δ i * t i / 4) := by ring
            rw [e]
            exact mul_le_of_le_one_left (div_nonneg (mul_nonneg hd.le (ht i)) (by norm_num)) g6
          have g8 := mul_le_mul_of_nonneg_left g5 hA0
          have e : δ i * ((a i p : ℕ) : ℝ)
              = δ i * t i / 2 - δ i * (t i / 2 - 2 * (m i p : ℕ) + c i - thr i p)
                - δ i * (y i (m i last) + 2 * (m i last : ℕ) - c i)
                + 2 * δ i * (((m i last : ℕ) : ℝ) - (m i p : ℕ)) := by
            have e1 : ((a i p : ℕ) : ℝ) = (thr i p : ℝ) - y i (m i last) := by
              rw [← Int.cast_natCast (R := ℝ), haZ, Int.cast_sub]
            rw [e1]
            ring
          have g9 : 0 ≤ 2 * δ i * (((m i last : ℕ) : ℝ) - (m i p : ℕ)) :=
            mul_nonneg (mul_nonneg two_pos.le hd.le) (sub_nonneg.2 hmm')
          have g10 := le_abs_self (s p)
          have g11 : 0 ≤ A * (3 + X) := mul_nonneg hA0 (by linarith)
          have g12 := abs_nonneg (s p)
          rw [e]
          nlinarith [g1.2, g4.2]
        refine tendsto_atTop_mono' l' h2 ?_
        refine tendsto_atTop_add_const_right _ _ ?_
        exact (hδt.comp hval).atTop_div_const (by norm_num)
      refine tendsto_atTop_mono' l' ?_ h1
      filter_upwards [Metric.tendsto_nhds.1 (hbs p) 1 one_pos] with i hi
      rw [Real.dist_eq] at hi
      have := (abs_lt.1 hi).1
      linarith
    have hyc : ∀ (i : Good) (j : ℕ), j ≤ M N i →
        ∃ j' : Fin (n i), (j' : ℕ) = j + J N i ∧ yNat (y' i) j = y i j' := by
      intro i j hj
      have h1 := hlt i
      refine ⟨⟨j + J N i, by omega⟩, rfl, ?_⟩
      unfold yNat
      refine congrArg (y i) (Fin.ext ?_)
      change min j (M N i) + J N i = j + J N i
      rw [min_eq_left hj]
    have hMtop : Tendsto (fun i : Good => δ i ^ 2 * M N i) l' atTop := by
      have h1 : Tendsto (fun i : Good => δ i ^ 2 * t i / 4
          - δ i ^ 2 * (t i / 4 - (m' i last : ℕ))) l' atTop := by
        refine Tendsto.atTop_add ((hδ2t.comp hval).atTop_div_const (by norm_num)) ?_
          (C := -(-x last - (L N : ℝ)))
        exact (hXc last).neg
      refine h1.congr fun i => ?_
      have e : ((m' i last : ℕ) : ℝ) = (M N i : ℕ) := rfl
      rw [e]
      ring
    have hpos : ∀ (i : Good) (j : ℕ),
        δ i ^ 2 * (((j + J N i : ℕ) : ℝ) - (j₀ i : ℝ))
          = δ i ^ 2 * j - δ i ^ 2 * (⌈(L N : ℝ) / δ i ^ 2⌉₊ : ℝ) := by
      intro i j
      rw [Nat.cast_add, i.2.2.1]
      ring
    have hceil2 : ∀ i : Good,
        (L N : ℝ) ≤ δ i ^ 2 * (⌈(L N : ℝ) / δ i ^ 2⌉₊ : ℝ)
          ∧ δ i ^ 2 * (⌈(L N : ℝ) / δ i ^ 2⌉₊ : ℝ) ≤ (L N : ℝ) + δ i ^ 2 := by
      intro i
      have hd2 : 0 < δ (i : α) ^ 2 := pow_pos (hδ i) 2
      constructor
      · have := (hceil N i).1
        rw [div_le_iff₀ hd2] at this
        exact this.trans_eq (mul_comm _ _)
      · refine (mul_le_mul_of_nonneg_left (hceil N i).2.le hd2.le).trans_eq ?_
        rw [mul_add, mul_one, mul_div_cancel₀ _ hd2.ne']
    have hyp : ∀ b : ℝ, ∀ e > 0, ∀ᶠ i : Good in l', ∀ j : ℕ, δ i ^ 2 * j ≤ b →
        |δ i * (yNat (y' i) j + 2 * j - (c i - 2 * J N i : ℤ)) - hp (δ i ^ 2 * j)| < e := by
      intro b e he
      set R : ℝ := |b| + (L N : ℝ) + 2 with hR
      have huc := (isCompact_Icc (a := -R) (b := R)).uniformContinuousOn_of_continuous
        hh.continuousOn
      obtain ⟨d, hd0, hd⟩ := Metric.uniformContinuousOn_iff.1 huc (e / 2) (by positivity)
      have hsq : Tendsto (fun i : Good => δ i ^ 2) l' (𝓝 0) := by
        simpa using hδv.pow 2
      filter_upwards [hval.eventually (hprof R (e / 2) (by positivity)), hval.eventually hδ1,
        hsq.eventually_lt_const hd0, hMtop.eventually_gt_atTop b] with i a1 a2 a3 a4 j hj
      have hd2 : 0 < δ (i : α) ^ 2 := pow_pos (hδ i) 2
      have hjM : j ≤ M N i := by
        have : δ i ^ 2 * j < δ i ^ 2 * M N i := lt_of_le_of_lt hj a4
        exact_mod_cast (lt_of_mul_lt_mul_left this hd2.le).le
      obtain ⟨j', ej, ey⟩ := hyc i j hjM
      set z : ℝ := δ i ^ 2 * (((j' : ℕ) : ℝ) - (j₀ i : ℝ)) with hz
      set z' : ℝ := δ i ^ 2 * j - (L N : ℝ) with hz'
      have hzz : z = δ i ^ 2 * j - δ i ^ 2 * (⌈(L N : ℝ) / δ i ^ 2⌉₊ : ℝ) := by
        rw [hz, ej, hpos]
      have c2 := hceil2 i
      have hj0 : 0 ≤ δ i ^ 2 * j := mul_nonneg hd2.le (Nat.cast_nonneg j)
      have hsq1 : δ i ^ 2 ≤ 1 := pow_le_one₀ (hδ i).le a2
      have hbb := le_abs_self b
      have hL0 := (L N).coe_nonneg
      have m1 : z ∈ Icc (-R) R := ⟨by linarith [c2.2], by linarith [c2.1, abs_nonneg b]⟩
      have m2 : z' ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
      have dz : dist z z' < d := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [c2.1, c2.2]
      have u1 := hd z m1 z' m2 dz
      rw [Real.dist_eq] at u1
      have u2 := a1 j' (abs_le.2 m1)
      have ev : δ i * (yNat (y' i) j + 2 * j - (c i - 2 * J N i : ℤ))
          = δ i * (y i j' + 2 * (j' : ℕ) - c i) := by
        rw [ey, ej]
        push_cast
        ring
      have ehp : hp (δ i ^ 2 * j) = h z' := rfl
      rw [ev, ehp]
      have t1 := abs_sub_le (δ i * (y i j' + 2 * (j' : ℕ) - c i)) (h z) (h z')
      linarith
    have hyb : ∀ᶠ i : Good in l', ∀ j ≤ M N i,
        |δ i * (yNat (y' i) j + 2 * j - (c i - 2 * J N i : ℤ))|
          ≤ A * ((L N : ℝ) + 2) * (1 + δ i ^ 2 * j) := by
      filter_upwards [hval.eventually hgrow, hval.eventually hδ1] with i a1 a2 j hj
      have hd2 : 0 < δ (i : α) ^ 2 := pow_pos (hδ i) 2
      obtain ⟨j', ej, ey⟩ := hyc i j hj
      have ev : δ i * (yNat (y' i) j + 2 * j - (c i - 2 * J N i : ℤ))
          = δ i * (y i j' + 2 * (j' : ℕ) - c i) := by
        rw [ey, ej]
        push_cast
        ring
      rw [ev]
      refine (a1 j').trans ?_
      have hzz : δ i ^ 2 * (((j' : ℕ) : ℝ) - (j₀ i : ℝ))
          = δ i ^ 2 * j - δ i ^ 2 * (⌈(L N : ℝ) / δ i ^ 2⌉₊ : ℝ) := by
        rw [ej, hpos]
      have c2 := hceil2 i
      have hj0 : 0 ≤ δ i ^ 2 * j := mul_nonneg hd2.le (Nat.cast_nonneg j)
      have hsq1 : δ i ^ 2 ≤ 1 := pow_le_one₀ (hδ i).le a2
      have hL0 := (L N).coe_nonneg
      have m1 : |δ i ^ 2 * (((j' : ℕ) : ℝ) - (j₀ i : ℝ))| ≤ δ i ^ 2 * j + ((L N : ℝ) + 1) := by
        rw [hzz, abs_le]
        constructor <;> linarith [c2.1, c2.2]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hA0
      nlinarith [mul_nonneg hL0 hj0]
    have key := tendsto_tasep_prob (l := l') (k := k + 1) (T := t₀) (C := A * ((L N : ℝ) + 2))
      ht₀ (mul_nonneg hA0 (by have := (L N).coe_nonneg; linarith))
      (δ := fun i : Good => δ i) (t := fun i : Good => t i) (fun i => ht i)
      (c := fun i : Good => c i - 2 * J N i) (n := fun i : Good => M N i) (y := y')
      (fun i => strictAnti_window _ (hy i)) (m := m') hm'm (a := a)
      (X := fun p => -x p - (L N : ℝ)) (s := s)
      (fun p q hpq => by have := hx hpq; linarith) (fun i => hδ i) hδv (htime.comp hval)
      hXc hbs hbt (h := hp) hhpc hyp hyb (standardBM_neg hB)
    have elim : Fredholm.cut {z : Fin (k + 1) × ℝ | s z.1 < z.2}
          (limitKernel P (fun s ω => -B s ω) t₀ hp fun p => -x p - (L N : ℝ))
        = Fredholm.cut {z : Fin (k + 1) × ℝ | s z.1 < z.2} (fun z z' =>
          (if x z.1 < x z'.1 then -heatKernel (x z'.1 - x z.1) z.2 z'.2 else 0)
            + frontMain P B (fun z => -h z) t₀ (x z.1) (x z'.1) (L N) z.2 z'.2) := by
      congr 1
      funext z z'
      have hXa : StrictAnti fun p => -x p - (L N : ℝ) := fun p q hpq => by
        have := hx hpq
        linarith
      rw [limitKernel_eq (standardBM_neg hB) ht₀ hp hXa]
      have c1 : -(-x z.1 - (L N : ℝ)) = x z.1 + L N := by ring
      have c2 : -(-x z'.1 - (L N : ℝ)) = x z'.1 + L N := by ring
      have c3 : x z'.1 + (L N : ℝ) - (x z.1 + L N) = x z'.1 - x z.1 := by ring
      rw [c1, c2, c3]
      congr 1
      · exact if_congr (add_lt_add_iff_right _) rfl rfl
      unfold frontMain
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      have e1 : (fun s ω => -(-B s ω)) = B := by
        funext s ω
        rw [neg_neg]
      have e2 : (fun z => -hp z) = fun y => -h (y - (L N : ℝ)) := rfl
      have e3 : -(x z.1 + (L N : ℝ)) = -x z.1 - L N := by ring
      dsimp only
      rw [e1, e2, e3, sKernel_eq_S ht₀,
        hitKernel_eq_scatterInf (P := P) (W := B) (B := B) (ae_of_all _ fun _ _ => rfl) ht₀]
      have e4 : (fun (y : ℝ≥0) (p : ℝ) => S t₀ (x z'.1 + (L N : ℝ) - y) (z'.2 - p))
          = fun (y : ℝ≥0) (p : ℝ) => S t₀ (x z'.1 - ((y : ℝ) - L N)) (z'.2 - p) := by
        funext y p
        rw [show x z'.1 + (L N : ℝ) - y = x z'.1 - ((y : ℝ) - L N) by ring]
      rw [e4]
    rw [elim] at key
    refine key.congr fun i => ?_
    -- the event for the cut system
    have ev : ∀ x' : Fin (M N i + 1) → ℤ, y' i ≤ x' →
        (if ∀ j : Fin (M N i + 1),
            y' i (Fin.last (M N i)) + levelFun (m' i) (a i) j ≤ x' j then (1 : ℝ) else 0)
          = passed (m' i) (thr i) x' := by
      intro x' hx'
      unfold passed
      refine if_congr ⟨fun H p => ?_, fun H j => ?_⟩ rfl rfl
      · have := H (m' i p)
        rw [levelFun_apply (m' i) (a i) (hm'm i).injective, hylast, haZ] at this
        omega
      by_cases hj : ∃ p, m' i p = j
      · obtain ⟨p, rfl⟩ := hj
        rw [levelFun_apply (m' i) (a i) (hm'm i).injective, hylast, haZ]
        have := H p
        omega
      have e0 : levelFun (m' i) (a i) j = 0 := by
        unfold levelFun
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [if_neg]
        exact fun e => hj ⟨p, Fin.ext e⟩
      rw [e0, Nat.cast_zero, add_zero]
      have h1 : y' i (Fin.last (M N i)) ≤ y' i j :=
        (strictAnti_window _ (hy i)).antitone (Fin.le_last j)
      exact h1.trans (hx' j)
    have ew : passed (m i) (thr i)
        = fun x => passed (m' i) (thr i) (window (J N i) (M N i + 1)
            (by have := hlt i; omega) x) := by
      funext x
      unfold passed
      have e : ∀ p, window (J N i) (M N i + 1) (by have := hlt i; omega) x (m' i p)
          = x (m i p) := by
        intro p
        refine congrArg x (Fin.ext ?_)
        have := i.2.1 p
        change (m i p : ℕ) - J N i + J N i = (m i p : ℕ)
        omega
      simp only [e]
    simp only [Function.comp, hg']
    rw [semi_congr_tasep ev, ew, semi_window _ (abs_passed_le _ _),
      ← semi_tasep_eq_cut (strictAnti_window _ (hy i))]
  have he0 : Tendsto (fun N => (k + 1 : ℕ) * (cutConst * Real.exp (-L' N))) atTop (𝓝 0) := by
    have := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hL'top).const_mul cutConst).const_mul
      ((k + 1 : ℕ) : ℝ)
    simpa using this
  exact tendsto_of_approx hcut hclose hDlim he0

/-- **Matetski-Quastel-Remenik at one time, particle form**, for two sided data. -/
theorem tendsto_front_prob {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    {t₀ : ℝ} (ht₀ : 0 < t₀) {δ t : α → ℝ} (ht : ∀ i, 0 ≤ t i) (hδ : ∀ i, 0 < δ i)
    (h0 : Tendsto δ l (𝓝 0)) (htime : Tendsto (fun i => δ i ^ 3 * t i) l (𝓝 (2 * t₀)))
    {n : α → ℕ} {y : (i : α) → Fin (n i) → ℤ} (hy : ∀ i, StrictAnti (y i)) {c : α → ℤ}
    {j₀ : α → ℕ} (hj₀ : Tendsto (fun i => δ i ^ 2 * j₀ i) l atTop)
    {m : (i : α) → Fin (k + 1) → Fin (n i)} (hm : ∀ᶠ i in l, StrictMono (m i))
    {thr : α → Fin (k + 1) → ℤ} {x s : Fin (k + 1) → ℝ} (hx : StrictMono x)
    {h : ℝ → ℝ} (hh : Continuous h) {A : ℝ} (hA : ∀ z, |h z| ≤ A * (1 + |z|))
    (hprof : ∀ b : ℝ, ∀ e > 0, ∀ᶠ i in l, ∀ j : Fin (n i),
      |δ i ^ 2 * ((j : ℕ) - (j₀ i : ℝ))| ≤ b →
        |δ i * (y i j + 2 * (j : ℕ) - c i) - h (δ i ^ 2 * ((j : ℕ) - (j₀ i : ℝ)))| < e)
    (hgrow : ∀ᶠ i in l, ∀ j : Fin (n i),
      |δ i * (y i j + 2 * (j : ℕ) - c i)| ≤ A * (1 + |δ i ^ 2 * ((j : ℕ) - (j₀ i : ℝ))|))
    (hX : ∀ p, Tendsto (fun i => δ i ^ 2 * (t i / 4 - ((m i p : ℕ) - (j₀ i : ℝ)))) l
      (𝓝 (-x p)))
    (hs : ∀ p, Tendsto (fun i => δ i * (t i / 2 - 2 * (m i p : ℕ) + c i - thr i p)) l
      (𝓝 (s p))) :
    Tendsto (fun i => (tasepRings (n i)).semi (t i) (passed (m i) (thr i)) (y i)) l
      (𝓝 (fredholm (k + 1)
        (fun i u j u' => extKernel P W (fun z => -h z) t₀ (x i) u (x j) u') s)) := by
  set Good : Set α := {i | StrictMono (m i)} with hGood
  have hGl : Good ∈ l := hm
  set l' : Filter Good := comap Subtype.val l with hl'
  have hmap : map Subtype.val l' = l := by
    rw [hl', Filter.map_comap_of_mem]
    rwa [Subtype.range_coe]
  have hval : Tendsto (Subtype.val : Good → α) l' l := tendsto_comap
  rw [← hmap, tendsto_map'_iff]
  exact tendsto_front_prob_of_mono (α := Good) (l := l') hW ht₀ (δ := fun i => δ i)
    (t := fun i => t i) (fun i => ht i) (fun i => hδ i) (h0.comp hval) (htime.comp hval)
    (n := fun i => n i) (y := fun i => y i) (fun i => hy i) (c := fun i => c i)
    (j₀ := fun i => j₀ i) (hj₀.comp hval) (m := fun i => m i) (fun i => i.2)
    (thr := fun i => thr i) hx hh hA (fun b e he => hval.eventually (hprof b e he))
    (hval.eventually hgrow) (fun p => (hX p).comp hval) (fun p => (hs p).comp hval)

end

end FiniteRangeExclusion.Tasep
