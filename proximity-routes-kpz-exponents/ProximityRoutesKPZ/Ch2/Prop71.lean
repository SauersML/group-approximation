/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.Prop33
public import ProximityRoutesKPZ.Ch2.Records
public import ProximityRoutesKPZ.Ch2.Tube
public import ProximityRoutesKPZ.Ch2.Nondeg
public import ProximityRoutesKPZ.Ch2.Prop71Local

/-!
# Proposition 7.1: the fluctuations of route lengths grow at least like `n ^ (1/20)`

The proof is a covariance estimate. For each place `z` of a grid, the corridor at `z` is drawn
again, and `f_z` is the centred indicator that the new points form a highway there. The route from
`0` to `n` becomes much shorter when the highway lies along a piece of the route, and hardly longer
otherwise. So the sum of the covariances of the length with the `f_z` is of order `-n`, while the
`f_z` of far places are orthogonal, so the variance of the length is at least of order `n ^ (1/10)`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric ProbabilityTheory Filter Real
open scoped Nat ENNReal Topology

namespace ProximityRoutesKPZ
namespace P71

open Ch2 (Rq IsRecord recordScales)

variable {E : Set ℂ → ℂ → ℂ → Prop}

/-! ### Routes as lists -/

lemma poly_time : ∀ (g : List ℂ) (i : ℕ) (h : i < g.length), poly g (time g i) = g[i]
  | [], i, h => by simp at h
  | [a], i, h => by
    obtain rfl : i = 0 := by simpa using h
    rfl
  | a :: b :: l, 0, _ => by rw [time_zero, poly_zero]; rfl
  | a :: b :: l, i + 1, h => by
    have h' : i < (b :: l).length := by simpa using h
    have ih := poly_time (b :: l) i h'
    change _ = (b :: l)[i]
    rw [time_cons, poly]
    split_ifs with h1
    · have t0 : time (b :: l) i = 0 := le_antisymm (by linarith) (time_nonneg _ _)
      rw [t0, poly_zero] at ih
      rw [t0, add_zero, ← ih]
      rcases eq_or_ne (dist a b) 0 with h0 | h0
      · rw [h0, div_zero, AffineMap.lineMap_apply_zero]
        exact dist_eq_zero.1 h0
      · rw [div_self h0, AffineMap.lineMap_apply_one]
    · rw [add_sub_cancel_left]
      exact ih

lemma curve_time (g : List ℂ) (i : ℕ) (h : i < g.length) : curve g (time g i) = g[i] := by
  rw [curve, max_eq_left (time_nonneg _ _), poly_time g i h]

lemma time_le_length (g : List ℂ) (i : ℕ) (h : i < g.length) : time g i ≤ pathLength g := by
  rw [pathLength_split g i h]
  exact le_add_of_nonneg_right (pathLength_nonneg _)

lemma time_mono (g : List ℂ) {i j : ℕ} (hij : i ≤ j) (hj : j < g.length) :
    time g i ≤ time g j := by
  have h := time_le_length (g.take (j + 1)) i (by rw [List.length_take]; omega)
  have e : time (g.take (j + 1)) i = time g i := by
    unfold time
    rw [List.take_take, min_eq_left (by omega)]
  rw [e] at h
  exact h

lemma take_last (g : List ℂ) (i : ℕ) (h : i < g.length) : (g.take (i + 1)).getLast? = some g[i] := by
  rw [List.take_succ_eq_append_getElem h, List.getLast?_concat]

lemma take_head (g : List ℂ) (i : ℕ) : (g.take (i + 1)).head? = g.head? := by
  cases g <;> rfl

lemma drop_head (g : List ℂ) (i : ℕ) (h : i < g.length) : (g.drop i).head? = some g[i] := by
  rw [List.head?_drop, List.getElem?_eq_getElem h]

lemma drop_last (g : List ℂ) (i : ℕ) (h : i < g.length) : (g.drop i).getLast? = g.getLast? := by
  rw [List.getLast?_drop, if_neg (not_le.2 h)]

/-! ### Redrawing near one place -/

lemma nearest_swap {a V K : Set ℂ} {y s : ℂ} {R : ℝ} (hs : s ∈ nearest a y)
    (hsub : (nearest a y).Subsingleton) (hsR : dist y s < R) (hK : ∀ p ∈ K, R < dist y p)
    (hout : ∀ p, p ∉ K → (p ∈ V ↔ p ∈ a)) : nearest V y = {s} := by
  have nK : ∀ p, dist y p < R → p ∉ K := fun p h hp => lt_irrefl _ (h.trans (hK p hp))
  have sV : s ∈ V := (hout s (nK s hsR)).2 hs.1
  have sn : s ∈ nearest V y := by
    refine ⟨sV, fun v hv => ?_⟩
    by_cases hvK : v ∈ K
    · have := hK v hvK
      linarith
    · exact hs.2 v ((hout v hvK).1 hv)
  refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 sn)
  have h1 : dist y x ≤ dist y s := hx.2 s sV
  have xK : x ∉ K := nK x (h1.trans_lt hsR)
  exact hsub ⟨(hout x xK).1 hx.1, fun v hv => h1.trans (hs.2 v hv)⟩ hs

/-- The good event and the highway event give a site. -/
lemma site_of (hE : IsNetworkRule E) {r : ℕ} (L : Large r) {a V : Law.Config} {z : ℂ} {h : ℕ → ℂ}
    (hout : ∀ p, p ∉ corridor z r → (p ∈ V.1 ↔ p ∈ a.1))
    (near : ∀ i ≤ 2 * r, dist (h i) (place z r i) < tol r)
    (inside : V.1 ∩ corridor z r = h '' Iic (2 * r)) (hG : V ∈ Gset z r) :
    Site E a.1 V.1 z r (Nr r) (mr r) (Dr r) h := by
  have D0 := L.D
  have r1 := L.r1
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have pr4 := L.pr_ge
  have Dp : Dr r ≤ pr r := (le_self_pow₀ (by linarith) (by norm_num)).trans pr4
  have p0 : (20000 : ℝ) ≤ pr r := by linarith
  have prr := L.psmall
  have Dr100 := L.Dsmall
  obtain ⟨⟨hd, hc⟩, hch⟩ := hG
  have dense : ∀ q, dist q z ≤ 10 * r → ∃ v ∈ a.1, v ∉ corridor z r ∧ dist v q < Dr r / 4 := by
    intro q hq
    have hn : 10 * r / (Dr r / 16) + 1 ≤ (nd r : ℝ) := by
      have e : 10 * (r : ℝ) / (Dr r / 16) = 160 * r / Dr r := by
        rw [div_div_eq_mul_div]; ring
      have e2 : 200 * (r : ℝ) / Dr r = 160 * r / Dr r + 40 * r / Dr r := by ring
      have : 1 ≤ 40 * (r : ℝ) / Dr r := by
        rw [le_div_iff₀ (by linarith)]
        linarith
      have := Nat.le_ceil (200 * (r : ℝ) / Dr r)
      unfold nd
      linarith
    obtain ⟨k, hk, hkq⟩ := exists_gp (s := Dr r / 16) (by linarith) hn hq
    obtain ⟨v, hv⟩ := nonempty_of_ncard_ne_zero (hd k hk)
    refine ⟨v, (hout v hv.2.2).1 hv.1, hv.2.2, ?_⟩
    have := dist_triangle_right v q (gp (Dr r / 16) z k)
    have := mem_ball.1 hv.2.1
    linarith
  have nochain : ∀ c, dist c z ≤ 2 * r →
      ¬ WChain V.1 (h '' Iic (2 * r)) (6 * Dr r) c ((2 * (mr r : ℝ) + 5) * (6 * Dr r)) (mr r) := by
    rintro c hcz ⟨y, b, hinj, hy, h0, hb, hbi, hbd, hanti⟩
    refine hch ?_
    change WChain V.1 (V.1 ∩ corridor z r) (6 * Dr r) z (3 * r) (mr r)
    rw [inside]
    refine ⟨y, b, hinj, hy, ?_, hb, hbi, hbd, hanti⟩
    have := dist_triangle z c (y 0)
    rw [dist_comm z c] at this
    change dist c (y 0) ≤ pr r at h0
    linarith
  have count : ∀ c, dist c z ≤ 2 * r →
      (V.1 ∩ closedBall c ((2 * (mr r : ℝ) + 5) * (6 * Dr r))).ncard ≤ Nr r := by
    intro c hcz
    change (V.1 ∩ closedBall c (pr r)).ncard ≤ Nr r
    have hn : 3 * r / pr r + 1 ≤ (nc r : ℝ) := by
      unfold nc
      push_cast
      have := Nat.le_ceil (3 * (r : ℝ) / pr r)
      linarith
    obtain ⟨k, hk, hkc⟩ := exists_gp (s := pr r) (by linarith) hn
      (show dist c z ≤ 3 * r by linarith)
    set A := V.1 ∩ (closedBall (gp (pr r) z k) (3 * pr r) \ corridor z r) with hA
    set x : ℝ := 2 * (c.re - z.re) + r with hx
    set I : Finset ℤ := Finset.Icc ⌈x - 2 * pr r - 2⌉ ⌊x + 2 * pr r + 2⌋ with hI
    set B : Set ℂ := (fun j : ℤ => h j.toNat) '' (I : Set ℤ) with hB
    have Afin : A.Finite := by
      refine (V.2 (‖gp (pr r) z k‖ + 3 * pr r)).subset fun v hv =>
        ⟨hv.1, mem_closedBall_zero_iff.2 ?_⟩
      have := mem_closedBall.1 hv.2.1
      rw [dist_eq_norm] at this
      have := norm_le_norm_add_norm_sub' v (gp (pr r) z k)
      linarith
    have Bfin : B.Finite := I.finite_toSet.image _
    have sub : V.1 ∩ closedBall c (pr r) ⊆ A ∪ B := by
      intro v hv
      by_cases hK : v ∈ corridor z r
      swap
      · refine Or.inl ⟨hv.1, mem_closedBall.2 ?_, hK⟩
        have := dist_triangle v c (gp (pr r) z k)
        have := mem_closedBall.1 hv.2
        linarith
      have : v ∈ h '' Iic (2 * r) := by rw [← inside]; exact ⟨hv.1, hK⟩
      obtain ⟨i, hi, rfl⟩ := this
      refine Or.inr ⟨(i : ℤ), ?_, by simp⟩
      have h1 := near i hi
      have h2 := mem_closedBall.1 hv.2
      have h3 := dist_triangle (place z r i) (h i) c
      rw [dist_comm (place z r i) (h i)] at h3
      have h4 : |(place z r i - c).re| ≤ pr r + 1 := by
        rw [dist_eq_norm (place z r i) c] at h3
        have := Complex.abs_re_le_norm (place z r i - c)
        have := tol_le r
        linarith
      have e : (place z r i - c).re = ((i : ℝ) - x) / 2 := by
        simp [place, hx, Complex.sub_re, Complex.add_re]
        ring
      rw [e, abs_le] at h4
      rw [hI, Finset.coe_Icc, mem_Icc, Int.ceil_le, Int.le_floor]
      push_cast
      constructor <;> linarith [h4.1, h4.2]
    have cardB : B.ncard ≤ ⌈9 * pr r⌉₊ := by
      refine (ncard_image_le I.finite_toSet).trans ?_
      rw [ncard_coe_finset, hI, Int.card_Icc, Int.toNat_le]
      have h1 := Int.floor_le (x + 2 * pr r + 2)
      have h2 := Int.le_ceil (x - 2 * pr r - 2)
      have h3 := Nat.le_ceil (9 * pr r)
      have : ((⌊x + 2 * pr r + 2⌋ + 1 - ⌈x - 2 * pr r - 2⌉ : ℤ) : ℝ) ≤ (⌈9 * pr r⌉₊ : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    refine (ncard_le_ncard sub (Afin.union Bfin)).trans ((ncard_union_le _ _).trans ?_)
    exact Nat.add_le_add (hc k hk) cardB
  exact ⟨hE, by linarith, Dr100, prr, near, inside, hout, dense, fun R => V.2 R, nochain, count⟩

/-! ### Moving the space -/

lemma expNorm_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {P : Measure α} {f : α → β}
    (hf : Measurable f) {F : β → ℝ} (hF : Measurable F) :
    Ch2.expNorm P (fun a => F (f a)) = Ch2.expNorm (P.map f) F := by
  have m : ∀ c : ℝ, Measurable fun b => Real.exp (|F b| / c) := fun c =>
    Real.measurable_exp.comp ((measurable_norm.comp hF).div_const c)
  unfold Ch2.expNorm
  congr 1
  ext c
  constructor
  · intro h
    refine ⟨h.pos, hF.aestronglyMeasurable, ?_, ?_⟩
    · exact (integrable_map_measure (m c).aestronglyMeasurable hf.aemeasurable).2 h.integrable
    · rw [integral_map hf.aemeasurable (m c).aestronglyMeasurable]
      exact h.le_two
  · intro h
    refine ⟨h.pos, (hF.comp hf).aestronglyMeasurable, ?_, ?_⟩
    · exact (integrable_map_measure (m c).aestronglyMeasurable hf.aemeasurable).1 h.integrable
    · have := h.le_two
      rwa [integral_map hf.aemeasurable (m c).aestronglyMeasurable] at this

/-- The second moment is at most twice the square of the norm. -/
lemma integral_sq_le_of_expBound {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {X : α → ℝ} {c : ℝ} (h : Ch2.ExpBound P X c) :
    Integrable (fun a => X a ^ 2) P ∧ ∫ a, X a ^ 2 ∂P ≤ 2 * c ^ 2 := by
  have c0 := h.pos
  have le : ∀ a, X a ^ 2 ≤ 2 * c ^ 2 * (Real.exp (|X a| / c) - 1) := by
    intro a
    have t := Real.quadratic_le_exp_of_nonneg (show 0 ≤ |X a| / c from
      div_nonneg (abs_nonneg _) c0.le)
    have u : 0 ≤ |X a| / c := div_nonneg (abs_nonneg _) c0.le
    have e : X a ^ 2 = 2 * c ^ 2 * ((|X a| / c) ^ 2 / 2) := by
      rw [div_pow, sq_abs]
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have i : Integrable (fun a => 2 * c ^ 2 * (Real.exp (|X a| / c) - 1)) P :=
    (h.integrable.sub (integrable_const 1)).const_mul _
  have i2 : Integrable (fun a => X a ^ 2) P := by
    refine i.mono' (h.meas.pow 2) (ae_of_all _ fun a => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le a
  refine ⟨i2, (integral_mono i2 i le).trans ?_⟩
  rw [integral_const_mul, integral_sub h.integrable (integrable_const 1)]
  have := h.le_two
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  have : 0 ≤ 2 * c ^ 2 := by positivity
  nlinarith

/-! ### The main estimate -/

/-- The corner of the square of a place. -/
noncomputable def zc (r M : ℕ) (q : ℤ × ℤ) : ℂ := gp ((r : ℝ) / M) 0 q + ((r : ℝ) / 2 : ℝ)

/-- The square of a point. -/
noncomputable def cell (s : ℝ) (p : ℂ) : ℤ × ℤ := (⌊p.re / s⌋, ⌊p.im / s⌋)

lemma floor_close {s x : ℝ} (hs : 0 < s) : |x - s * ⌊x / s⌋| ≤ s := by
  have f1 := Int.floor_le (x / s)
  have f2 := Int.lt_floor_add_one (x / s)
  rw [le_div_iff₀ hs] at f1
  rw [div_lt_iff₀ hs] at f2
  rw [abs_le]
  constructor <;> linarith

lemma cell_close {s : ℝ} (hs : 0 < s) (p : ℂ) : dist p (gp s 0 (cell s p)) ≤ 2 * s := by
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have a := floor_close (x := p.re) hs
  have b := floor_close (x := p.im) hs
  have e1 : (p - gp s 0 (cell s p)).re = p.re - s * ⌊p.re / s⌋ := by
    simp [gp, cell, Complex.sub_re]
  have e2 : (p - gp s 0 (cell s p)).im = p.im - s * ⌊p.im / s⌋ := by
    simp [gp, cell, Complex.sub_im]
  rw [e1, e2]
  linarith

lemma int_le_of_mul {s x : ℝ} {k : ℤ} {K : ℕ} (hs : 0 < s) (h : s * |(k : ℝ)| ≤ x)
    (hK : x / s ≤ K) : k ∈ Finset.Icc (-(K : ℤ)) K := by
  have : |(k : ℝ)| ≤ K := by
    refine le_trans ?_ hK
    rw [le_div_iff₀ hs, mul_comm]
    exact h
  rw [abs_le] at this
  rw [Finset.mem_Icc]
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

lemma sub_dist (s : ℝ) (p q : ℤ × ℤ) (hs : 0 ≤ s) :
    s * |((p.1 - q.1 : ℤ) : ℝ)| ≤ dist (gp s 0 p) (gp s 0 q) ∧
      s * |((p.2 - q.2 : ℤ) : ℝ)| ≤ dist (gp s 0 p) (gp s 0 q) := by
  rw [dist_eq_norm]
  constructor
  · refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
    have : (gp s 0 p - gp s 0 q).re = s * ((p.1 - q.1 : ℤ) : ℝ) := by
      simp [gp, Complex.sub_re]
      ring
    rw [this, abs_mul, abs_of_nonneg hs]
  · refine le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _)
    have : (gp s 0 p - gp s 0 q).im = s * ((p.2 - q.2 : ℤ) : ℝ) := by
      simp [gp, Complex.sub_im]
      ring
    rw [this, abs_mul, abs_of_nonneg hs]

lemma dist_zc (r M : ℕ) (p q : ℤ × ℤ) :
    dist (zc r M p) (zc r M q) = dist (gp ((r : ℝ) / M) 0 p) (gp ((r : ℝ) / M) 0 q) :=
  dist_add_right _ _ _

universe u

set_option maxHeartbeats 4000000 in
/-- **Proposition 7.1**, on the space of configurations. -/
theorem prop71_canon (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) :
    ∃ μ : ℝ, 1 < μ ∧ ∀ (Q : Measure Law.Config) [IsProbabilityMeasure Q],
      IsPoissonProcess Q (fun V : Law.Config => V.1) →
        Tendsto (fun n : ℕ => Ch2.qdev E μ Q (fun V : Law.Config => V.1) n / n) atTop (𝓝 0) ∧
        (∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, 1 ≤ s → s ≤ t →
          Rq (fun n : ℕ => Ch2.qdev E μ Q (fun V : Law.Config => V.1) n) (1 / 100) t
            ≤ C * (t / s) ^ (7 / 10 : ℝ)
              * Rq (fun n : ℕ => Ch2.qdev E μ Q (fun V : Law.Config => V.1) n) (1 / 100) s) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
          c * (n : ℝ) ^ (1 / 20 : ℝ) ≤ Ch2.qdev E μ Q (fun V : Law.Config => V.1) n := by
  have α0 : (0 : ℝ) < 1 / 100 := by norm_num
  have α3 : (1 / 100 : ℝ) ≤ 1 / 3 := by norm_num
  obtain ⟨μ, hμ1, hbase⟩ := Ch2.exists_ratio.{0} E hE (1 / 100) α0 α3
  refine ⟨μ, hμ1, fun Q _ hQ => ?_⟩
  obtain ⟨hq0, Cr, hCr, hratio⟩ := hbase Law.Config Q _ hQ
  refine ⟨hq0, ⟨Cr, hCr, hratio⟩, ?_⟩
  set q : ℕ → ℝ := fun n => Ch2.qdev E μ Q (fun V : Law.Config => V.1) n with hq
  have hμ : 1 ≤ μ := hμ1.le
  have μ0 : 0 < μ := one_pos.trans hμ1
  have μ1 : 0 < μ - 1 := by linarith
  -- the constants
  set M : ℕ := ⌈48 * μ / (μ - 1)⌉₊ + 3 with hM
  have M3 : (3 : ℝ) ≤ M := by
    rw [hM]; push_cast
    linarith [show (0 : ℝ) ≤ (⌈48 * μ / (μ - 1)⌉₊ : ℝ) from Nat.cast_nonneg _]
  have M0 : (0 : ℝ) < M := by linarith
  have M0' : 0 < M := by exact_mod_cast M0
  have Mμ : 48 * μ ≤ (μ - 1) * M := by
    have h1 := Nat.le_ceil (48 * μ / (μ - 1))
    have h2 : 48 * μ / (μ - 1) ≤ M := by
      rw [hM]; push_cast; linarith
    rw [div_le_iff₀ μ1] at h2
    linarith
  set ε : ℝ := 1 / (400 * (M : ℝ) ^ 2) with hε
  have ε0 : 0 < ε := by positivity
  have ε1 : ε ≤ 1 / 3600 := by
    rw [hε]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    nlinarith
  set δ : ℝ := min ((μ - 1) / (12 * μ)) ε with hδ
  have δ0 : 0 < δ := lt_min (div_pos μ1 (by linarith)) ε0
  have δε : δ ≤ ε := min_le_right _ _
  have δ2 : δ ≤ 1 / 2 := by linarith
  have δμ : 3 * μ * δ ≤ (μ - 1) / 4 := by
    have h : δ ≤ (μ - 1) / (12 * μ) := min_le_left _ _
    rw [le_div_iff₀ (by linarith)] at h
    linarith
  set δ' : ℝ := ε / 2 with hδ'
  have δ'0 : 0 < δ' := by positivity
  set C1 : ℝ := (8 * (M : ℝ) + 3) ^ 2 with hC1
  have C10 : 0 < C1 := by positivity
  set CM : ℝ := 3 * μ * C1 with hCM
  have CM0 : 0 < CM := by positivity
  set c0 : ℝ := (μ - 1) / 128 with hc0
  have c00 : 0 < c0 := by positivity
  set R : ℕ := ⌈41 * μ * M⌉₊ + 1 with hR
  set J : ℕ := 400 * M ^ 2 * (2 * R + 1) ^ 2 with hJ
  have cw0 : 0 < cw M := by unfold cw; positivity
  -- the shape
  obtain ⟨Cs, cs, rs, hCs, hcs, hshape⟩ := Ch2.exists_shape.{0} E hE (1 / 100) α0 α3 μ hμ
    Law.Config Q _ hQ ⟨Cr, hCr, hratio⟩ 3 (by norm_num)
  set β : ℕ → ℝ := fun r => 36 * μ ^ 2 / r + (36 * μ ^ 2 / r
    + Cs * Real.exp (-cs * (r : ℝ) ^ (1 / 5 : ℝ))) + 1800000 / r with hβ
  have β0 : Tendsto β atTop (𝓝 0) := by
    have a : ∀ k : ℝ, Tendsto (fun r : ℕ => k / r) atTop (𝓝 0) := fun k =>
      tendsto_const_div_atTop_nhds_zero_nat k
    have b : Tendsto (fun r : ℕ => Real.exp (-cs * (r : ℝ) ^ (1 / 5 : ℝ))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      refine Tendsto.const_mul_atTop_of_neg (by linarith) ?_
      exact (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have := ((a (36 * μ ^ 2)).add ((a (36 * μ ^ 2)).add (b.const_mul Cs))).add (a 1800000)
    simpa [hβ] using this
  -- the choice of the scale
  have ev : ∀ᶠ r : ℕ in atTop, Large r ∧ rs ≤ (r : ℝ) ∧ (r : ℝ) ^ (9 / 10 : ℝ) ≤ δ * r ∧
      6 * μ * Dr r + Dr r / 2 + 2 + loss r ≤ (μ - 1) * r / 4 ∧ 2 * Dr r / r ≤ ε ∧
      loss r / r ≤ c0 / CM ∧ β r ≤ cw M ^ J := by
    have t1 := tendsto_log_pow 1
    have tl := tendsto_loss
    have th : Tendsto (fun r : ℕ => (r : ℝ) ^ (1 / 10 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have tall : Tendsto (fun r : ℕ => (6 * μ + 1 / 2) * (Dr r ^ 1 / r) + 2 / r + loss r / r)
        atTop (𝓝 0) := by
      have := ((t1.const_mul (6 * μ + 1 / 2)).add
        (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))).add tl
      simpa using this
    filter_upwards [eventually_large, tendsto_natCast_atTop_atTop.eventually_ge_atTop rs,
      th.eventually_ge_atTop (1 / δ), tall.eventually_le_const (show 0 < (μ - 1) / 4 by positivity),
      t1.eventually_le_const (show 0 < ε / 2 by positivity),
      tl.eventually_le_const (div_pos c00 CM0),
      β0.eventually_le_const (pow_pos cw0 J)] with r L h1 h2 h3 h4 h5 h6
    have r0 : (0 : ℝ) < r := by linarith [L.r1]
    refine ⟨L, h1, ?_, ?_, ?_, h5, h6⟩
    · have e : (r : ℝ) ^ (9 / 10 : ℝ) * (r : ℝ) ^ (1 / 10 : ℝ) = r := by
        rw [← Real.rpow_add r0]; norm_num
      have h7 : 1 ≤ δ * (r : ℝ) ^ (1 / 10 : ℝ) := by
        rw [div_le_iff₀ δ0] at h2; linarith
      calc (r : ℝ) ^ (9 / 10 : ℝ) ≤ (r : ℝ) ^ (9 / 10 : ℝ) * (δ * (r : ℝ) ^ (1 / 10 : ℝ)) :=
            le_mul_of_one_le_right (Real.rpow_nonneg r0.le _) h7
        _ = δ * r := by rw [mul_left_comm, e]
    · have e : (6 * μ + 1 / 2) * (Dr r ^ 1 / r) + 2 / r + loss r / r
          = (6 * μ * Dr r + Dr r / 2 + 2 + loss r) / r := by
        rw [pow_one]; ring
      rw [e, div_le_iff₀ r0] at h3
      linarith
    · rw [pow_one] at h4
      rw [mul_div_assoc]
      linarith
  obtain ⟨r, L, hrs, h9, hbig, hD, hloss, hβr⟩ := ev.exists
  obtain ⟨p, p0, hp⟩ := Sset_prob hQ r
  have D0 := L.D
  have D00 : 0 < Dr r := by linarith
  have r1 := L.r1
  have r0 : (0 : ℝ) < r := by linarith
  have Dr100 := L.Dsmall
  have rμ : (r : ℝ) ≤ μ * r := le_mul_of_one_le_left r0.le hμ
  have loss0 : 0 ≤ loss r := by unfold loss; positivity
  set σ : ℝ := (r : ℝ) / M with hσ
  have σ0 : 0 < σ := div_pos r0 M0
  have Mσ : (M : ℝ) * σ = r := by rw [hσ]; field_simp
  have σ3 : 3 * σ ≤ r := by
    rw [← Mσ]; exact mul_le_mul_of_nonneg_right M3 σ0.le
  have σ48 : 2 * (6 * σ * μ) ≤ (μ - 1) * r / 4 := by
    have := mul_le_mul_of_nonneg_right Mμ σ0.le
    rw [mul_assoc (μ - 1), Mσ] at this
    linarith
  -- the bad places
  have hsh : ∀ z : ℂ, Q {V : Law.Config | ¬ ∀ u ∈ V.1, ∀ v ∈ V.1, dist u z ≤ 3 * r →
      dist v z ≤ 3 * r → |Ch2.cst E μ V.1 u v - dist u v| ≤ (r : ℝ) ^ (9 / 10 : ℝ)}
        ≤ ENNReal.ofReal (Cs * Real.exp (-cs * (r : ℝ) ^ (1 / 5 : ℝ))) := fun z =>
    hshape r hrs z
  choose bs bsm bsd bsin bsQ using fun z : ℂ =>
    exists_badShape hQ hE hμ δ0.le δ2 L h9 z (hsh z)
  set Gz : ℂ → Set Law.Config := fun z => Sset z r ∩ Gset z r with hGz
  have Gzm : ∀ z, MeasurableSet (Gz z) := fun z =>
    (measurableSet_Sset z r).inter (measurableSet_Gset hQ z r)
  set Fz : ℂ → Set Law.Config := fun z => Sset z r ∩ (Gset z r)ᶜ with hFz
  have Fzm : ∀ z, MeasurableSet (Fz z) := fun z =>
    (measurableSet_Sset z r).inter (measurableSet_Gset hQ z r).compl
  have corr : ∀ z : ℂ, corridor z r ⊆ closedBall z (20 * r) := fun z v hv =>
    mem_closedBall.2 ((dist_centre_of_mem_corridor hv).trans (by linarith))
  have big : ∀ z : ℂ, closedBall z (20 * r) ⊆ closedBall z (20 * μ * r) := fun z =>
    closedBall_subset_closedBall (by linarith)
  have dS : ∀ z, Dep (closedBall z (20 * r)) (· ∈ Sset z r) := fun z =>
    (dep_Sset z r).mono (corr z)
  have dGz : ∀ z, Dep (closedBall z (20 * r)) (· ∈ Gz z) := by
    intro z V W e
    have a : (V ∈ Sset z r) = (W ∈ Sset z r) := dS z V W e
    have b : (V ∈ Gset z r) = (W ∈ Gset z r) := dep_Gset z L V W e
    change (V ∈ Sset z r ∧ V ∈ Gset z r) = (W ∈ Sset z r ∧ W ∈ Gset z r)
    rw [a, b]
  have dFz : ∀ z, Dep (closedBall z (20 * r)) (· ∈ Fz z) := by
    intro z V W e
    have a : (V ∈ Sset z r) = (W ∈ Sset z r) := dS z V W e
    have b : (V ∈ Gset z r) = (W ∈ Gset z r) := dep_Gset z L V W e
    change (V ∈ Sset z r ∧ ¬ V ∈ Gset z r) = (W ∈ Sset z r ∧ ¬ W ∈ Gset z r)
    rw [a, b]
  set ν : ℂ → Law.Config → ℝ := fun z a => share Q (corridor z r) (Fz z) a with hν
  have νm : ∀ z, Measurable (ν z) := fun z =>
    measurable_share hQ (measurableSet_corridor z r) (Fzm z)
  -- the share of the good fillings
  have shS : ∀ z a, share Q (corridor z r) (Gz z) a + ν z a = p := by
    intro z a
    have i1 := integrable_ind_swap hQ (measurableSet_corridor z r) (Gzm z) a
    have i2 := integrable_ind_swap hQ (measurableSet_corridor z r) (Fzm z) a
    change (∫ b, _ ∂Q) + (∫ b, _ ∂Q) = p
    rw [← integral_add i1 i2]
    have e : ∀ b : Law.Config,
        (Gz z).indicator (fun _ => (1 : ℝ)) (swap (corridor z r) (b, a))
          + (Fz z).indicator (fun _ => (1 : ℝ)) (swap (corridor z r) (b, a))
          = (Sset z r).indicator (fun _ => (1 : ℝ)) b := by
      intro b
      have es : (swap (corridor z r) (b, a) ∈ Sset z r) = (b ∈ Sset z r) :=
        (dep_Sset z r).swap_in subset_rfl b a
      classical
      simp only [indicator_apply, hGz, hFz, mem_inter_iff, mem_compl_iff, es]
      by_cases h1 : b ∈ Sset z r
      · by_cases h2 : swap (corridor z r) (b, a) ∈ Gset z r <;> simp [h1, h2]
      · simp [h1]
    rw [integral_congr_ae (ae_of_all _ e), integral_indicator_const _ (measurableSet_Sset z r),
      smul_eq_mul, mul_one, measureReal_def, hp z, ENNReal.toReal_ofReal p0.le]
  have νQ : ∀ z, Q {a | p / 2 < ν z a} ≤ ENNReal.ofReal (1800000 / r) := by
    intro z
    have i : Integrable (ν z) Q := by
      refine Integrable.of_bound (C := 1) (νm z).aestronglyMeasurable (ae_of_all _ fun a => ?_)
      have := share_mem hQ (measurableSet_corridor z r) (Fzm z) a
      rw [Real.norm_of_nonneg this.1]
      exact this.2
    have iF : Integrable ((Fz z).indicator fun _ => (1 : ℝ)) Q :=
      (integrable_const (1 : ℝ)).indicator (Fzm z)
    have e : ∫ a, ν z a ∂Q = (Q (Fz z)).toReal := by
      have := integral_split hQ (measurableSet_corridor z r) iF
      rw [integral_indicator_const _ (Fzm z), smul_eq_mul, mul_one, measureReal_def] at this
      exact this.symm
    have le : (Q (Fz z)).toReal ≤ p * (900000 / r) := by
      have h := prob_bad hQ L z
      rw [hp z, ← ENNReal.ofReal_mul p0.le] at h
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
    have mk := mul_meas_ge_le_integral_of_nonneg (μ := Q) (f := ν z)
      (ae_of_all _ fun a => (share_mem hQ (measurableSet_corridor z r) (Fzm z) a).1) i (p / 2)
    rw [e] at mk
    have : Q.real {a | p / 2 ≤ ν z a} ≤ 1800000 / r := by
      refine le_of_mul_le_mul_left (mk.trans (le.trans (le_of_eq ?_))) (half_pos p0)
      ring
    refine (measure_mono (show {a | p / 2 < ν z a} ⊆ {a | p / 2 ≤ ν z a} from
      fun a (ha : p / 2 < ν z a) => ha.le)).trans ?_
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal this
  set bad : ℤ × ℤ → Set Law.Config := fun k =>
    (Grid12 (zc r M k) μ r)ᶜ ∪ bs (zc r M k) ∪ {a | p / 2 < ν (zc r M k) a} with hbad
  have badm : ∀ k, MeasurableSet (bad k) := fun k =>
    ((measurableSet_Grid12 _ _ _).compl.union (bsm _)).union
      (measurableSet_lt measurable_const (νm _))
  have badd : ∀ k, Dep (closedBall (zc r M k) (20 * μ * r)) (· ∈ bad k) := by
    intro k V W e
    set z := zc r M k with hz
    have g : (V ∈ Grid12 z μ r) = (W ∈ Grid12 z μ r) := by
      refine propext (forall₂_congr fun j hj => ?_)
      rw [dep_inter (A := ball (gp (Dr r / 16) z j) (Dr r / 16)) (fun v hv => ?_) e]
      refine mem_closedBall.2 ?_
      have D0' : 0 < Dr r := D00
      rw [box, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hj
      have one : ∀ i : ℤ, -(ng μ r : ℤ) ≤ i → i ≤ ng μ r →
          |Dr r / 16 * (i : ℝ)| ≤ Dr r / 16 * ng μ r := by
        intro i h1 h2
        rw [abs_mul, abs_of_nonneg (by linarith)]
        refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (by linarith)
        · exact_mod_cast h1
        · exact_mod_cast h2
      have hn : (ng μ r : ℝ) ≤ 208 * μ * r / Dr r + 2 := by
        unfold ng
        push_cast
        have := (Nat.ceil_lt_add_one (show 0 ≤ 208 * μ * r / Dr r by
          exact div_nonneg (by positivity) D0'.le)).le
        linarith
      have h3 : Dr r / 16 * (ng μ r : ℝ) ≤ Dr r / 16 * (208 * μ * r / Dr r + 2) :=
        mul_le_mul_of_nonneg_left hn (by linarith)
      have e3 : Dr r / 16 * (208 * μ * r / Dr r + 2) = 13 * (μ * r) + Dr r / 8 := by
        field_simp
        ring
      have h4 : dist (gp (Dr r / 16) z j) z ≤ 3 / 2 * (Dr r / 16 * ng μ r) := by
        have e4 : gp (Dr r / 16) z j - z = ⟨Dr r / 16 * j.1, Dr r / 16 * j.2⟩ := by
          rw [gp, add_sub_cancel_left]
        rw [dist_eq_norm, e4]
        have a := one j.1 hj.1.1 hj.1.2
        have b := one j.2 hj.2.1 hj.2.2
        have n0' : 0 ≤ Dr r / 16 * (ng μ r : ℝ) :=
          mul_nonneg (by linarith) (Nat.cast_nonneg _)
        have a2 : (Dr r / 16 * (j.1 : ℝ)) ^ 2 ≤ (Dr r / 16 * ng μ r) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) a 2
        have b2 : (Dr r / 16 * (j.2 : ℝ)) ^ 2 ≤ (Dr r / 16 * ng μ r) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) b 2
        rw [Complex.norm_def, Real.sqrt_le_left (by positivity), Complex.normSq_apply]
        change (Dr r / 16 * (j.1 : ℝ)) * (Dr r / 16 * (j.1 : ℝ))
          + (Dr r / 16 * (j.2 : ℝ)) * (Dr r / 16 * (j.2 : ℝ)) ≤ _
        nlinarith only [a2, b2, sq_nonneg (Dr r / 16 * (ng μ r : ℝ))]
      have := dist_triangle v (gp (Dr r / 16) z j) z
      have := mem_ball.1 hv
      linarith
    have s : (V ∈ bs z) = (W ∈ bs z) := bsd z V W e
    have n : ν z V = ν z W := by
      have dr := dep_resid (Q := Q) (U := corridor z r) (dFz z) (corr z)
      have h1 := dr.mono (big z) V W e
      have h2 : (V ∈ Fz z) = (W ∈ Fz z) := (dFz z).mono (big z) V W e
      have h3 : (Fz z).indicator (fun _ => (1 : ℝ)) V = (Fz z).indicator (fun _ => (1 : ℝ)) W := by
        classical
        simp only [indicator_apply, h2]
      change share Q (corridor z r) (Fz z) V = share Q (corridor z r) (Fz z) W
      unfold resid at h1
      linarith
    change ((¬ V ∈ Grid12 z μ r ∨ V ∈ bs z) ∨ p / 2 < ν z V)
      = ((¬ W ∈ Grid12 z μ r ∨ W ∈ bs z) ∨ p / 2 < ν z W)
    rw [g, s, n]
  have badQ : ∀ k, Q (bad k) ≤ ENNReal.ofReal (cw M ^ J) := by
    intro k
    refine (measure_union_le _ _).trans ((add_le_add (measure_union_le _ _) le_rfl).trans ?_)
    refine (add_le_add (add_le_add (prob_Grid12 hQ hμ L _) (bsQ _)) (νQ _)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hβr
  have hind : ∀ T : Finset (ℤ × ℤ), (T : Set (ℤ × ℤ)).Pairwise (fun a b => ¬ Grid.Near R a b) →
      Q (⋂ k ∈ T, bad k) ≤ ENNReal.ofReal (cw M ^ J) ^ T.card := by
    intro T hT
    have far : (T : Set (ℤ × ℤ)).Pairwise fun a b => Disjoint
        (closedBall (zc r M a) (20 * μ * r)) (closedBall (zc r M b) (20 * μ * r)) := by
      intro a ha b hb hab
      refine closedBall_disjoint_closedBall ?_
      have h : ¬ Grid.Near R a b := hT ha hb hab
      have R41 : 41 * (μ * r) ≤ σ * R := by
        have h1 := Nat.le_ceil (41 * μ * M)
        have h2 : 41 * μ * M ≤ (R : ℝ) := by rw [hR]; push_cast; linarith
        have := mul_le_mul_of_nonneg_left h2 σ0.le
        have e : σ * (41 * μ * M) = 41 * (μ * (M * σ)) := by ring
        rw [e, Mσ] at this
        exact this
      have key : σ * R ≤ dist (zc r M a) (zc r M b) := by
        rw [dist_zc]
        have sd := sub_dist σ a b σ0.le
        unfold Grid.Near at h
        rw [not_and_or, not_le, not_le] at h
        rcases h with h | h
        · refine le_trans (mul_le_mul_of_nonneg_left ?_ σ0.le) sd.1
          exact_mod_cast h.le
        · refine le_trans (mul_le_mul_of_nonneg_left ?_ σ0.le) sd.2
          exact_mod_cast h.le
      have : 0 < μ * r := mul_pos μ0 r0
      linarith
    rw [measure_biInter_dep hQ (fun k => closedBall (zc r M k) (20 * μ * r))
      (fun _ => measurableSet_closedBall) bad badm badd T far]
    exact Finset.prod_le_pow_card _ _ _ fun k _ => badQ k
  -- the routes
  have hTm : ∀ n : ℕ, Measurable fun V : Law.Config => Rate.T E V.1 0 ((n : ℝ) : ℂ) := fun n =>
    Rate.measurable_T hQ hE 0 _
  obtain ⟨Cd, hCd, hdev⟩ := Ch2.exists_expBound_dev.{0}
  obtain ⟨ct, Ct, Bt, hct, hCt, hBt, htube⟩ := Ch2.exists_tube.{0} E hE (1 / 100) α0 α3 μ hμ
  set C2 : ℝ := μ ^ 2 * (4 * Cd ^ 2 + 2) + 1 with hC2
  have C20 : 1 ≤ C2 := by
    have : 0 ≤ μ ^ 2 * (4 * Cd ^ 2 + 2) := by positivity
    linarith
  set η : ℝ := 1 / (32 * (C2 + 2)) with hη
  have η0 : 0 < η := by positivity
  set Rq1 : ℝ := Rq q (1 / 100) 1 with hRq1
  have Rq10 : 0 < Rq1 := by
    have := Ch2.rpow_le_Rq (q := q) (α := 1 / 100) (t := 1) zero_le_one
    rw [Real.one_rpow] at this
    linarith
  set K : ℝ := Cr * Rq1 * Bt ^ (7 / 10 : ℝ) with hK
  have Bt0 : 0 < Bt := one_pos.trans_le hBt
  have K0 : 0 < K := by
    have := Real.rpow_pos_of_pos Bt0 (7 / 10 : ℝ)
    positivity
  set c : ℝ := (p * c0 / 2) ^ 2 / (99 * μ * M ^ 2 * (60 * M + 1) ^ 2) with hc
  have c0' : 0 < c := by
    have : 0 < (p * c0 / 2) ^ 2 := pow_pos (by positivity) 2
    positivity
  refine ⟨Real.sqrt (c / (2 * μ ^ 2)), Real.sqrt_pos.2 (div_pos c0' (by positivity)), ?_⟩
  -- the conditions on `n`
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have tlog : ∀ k : ℕ, Tendsto (fun n : ℕ => Real.log n ^ k / n) atTop (𝓝 0) := by
    intro k
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp cast
    refine h.congr fun n => ?_
    simp [Function.comp_apply]
  have tpow : ∀ a : ℝ, 0 < a → Tendsto (fun n : ℕ => (n : ℝ) ^ a) atTop atTop := fun a ha =>
    (tendsto_rpow_atTop ha).comp cast
  have e1 : ∀ᶠ n : ℕ in atTop, (1000000 : ℝ) ≤ n ∧ 1 ≤ Real.log n ∧
      Real.log n / n ≤ δ' / 4 ∧ Real.log n / n ≤ 1 / 8 ∧ Real.log n / n ≤ 1 / (2 * M) ∧
      Real.log n ^ 2 / n ≤ 1 / (112000 * M ^ 2 * r) ∧ 800 * M ^ 2 * r ≤ (n : ℝ) ∧
      32 * (r : ℝ) ≤ n := by
    have t1 := tlog 1
    filter_upwards [cast.eventually_ge_atTop 1000000,
      (Real.tendsto_log_atTop.comp cast).eventually_ge_atTop 1,
      t1.eventually_le_const (show 0 < δ' / 4 by positivity),
      t1.eventually_le_const (show (0 : ℝ) < 1 / 8 by norm_num),
      t1.eventually_le_const (show (0 : ℝ) < 1 / (2 * M) by positivity),
      (tlog 2).eventually_le_const (show (0 : ℝ) < 1 / (112000 * M ^ 2 * r) by positivity),
      cast.eventually_ge_atTop (800 * M ^ 2 * r), cast.eventually_ge_atTop (32 * r)]
      with n h1 h2 h3 h4 h5 h6 h7 h8
    rw [pow_one] at h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have e2 : ∀ᶠ n : ℕ in atTop, (r : ℝ) ≤ (n : ℝ) ^ (9 / 10 : ℝ) ∧
      1000000 * K ≤ (n : ℝ) ^ (3 / 10 : ℝ) ∧ Real.sqrt K ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by
    filter_upwards [(tpow (9 / 10) (by norm_num)).eventually_ge_atTop r,
      (tpow (3 / 10) (by norm_num)).eventually_ge_atTop (1000000 * K),
      (tpow (1 / 100) (by norm_num)).eventually_ge_atTop (Real.sqrt K)] with n h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have e3 : ∀ᶠ n : ℕ in atTop, q n / n ≤ η * δ' ∧
      Ct * Real.exp (-ct * ((n : ℝ) ^ (1 / 25 : ℝ)) ^ 2) ≤ η ∧
      Real.exp (-(π * Real.log n ^ 2)) ≤ η := by
    have a : Tendsto (fun n : ℕ => Ct * Real.exp (-ct * ((n : ℝ) ^ (1 / 25 : ℝ)) ^ 2))
        atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ => Real.exp (-ct * ((n : ℝ) ^ (1 / 25 : ℝ)) ^ 2))
          atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) ?_)
        exact (tendsto_pow_atTop two_ne_zero).comp (tpow _ (by norm_num))
      simpa using this.const_mul Ct
    have b : Tendsto (fun n : ℕ => Real.exp (-(π * Real.log n ^ 2))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop pi_pos ?_)
      exact (tendsto_pow_atTop two_ne_zero).comp (Real.tendsto_log_atTop.comp cast)
    filter_upwards [hq0.eventually_le_const (show 0 < η * δ' by positivity),
      a.eventually_le_const η0, b.eventually_le_const η0] with n h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have e4 : ∀ᶠ n : ℕ in atTop,
      Q (Wbad bad M ⌊(n : ℝ) / (4 * r)⌋₊ ⌊3 * μ * n⌋₊ n) ≤ ENNReal.ofReal η := by
    set a : ℝ := (2 : ℝ) ^ ((4 * (r : ℝ))⁻¹) with ha
    have a1 : 1 < a := Real.one_lt_rpow one_lt_two (inv_pos.2 (by positivity))
    have t := tendsto_pow_const_div_const_pow_of_one_lt 3 a1
    have t' := t.const_mul ((3 * μ + 1) * 9 * (cw M ^ J)⁻¹ * 2)
    rw [mul_zero] at t'
    filter_upwards [t'.eventually_le_const η0, eventually_ge_atTop 1] with n h1 h2
    refine (measure_Wbad bad M R hind M0' _ _ _).trans (ENNReal.ofReal_le_ofReal (le_trans ?_ h1))
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast h2
    have h3 : (⌊3 * μ * n⌋₊ : ℝ) + 1 ≤ (3 * μ + 1) * n := by
      have := Nat.floor_le (show 0 ≤ 3 * μ * n by positivity)
      linarith
    have h4 : (2 * (n : ℝ) + 1) ^ 2 ≤ 9 * n ^ 2 := by
      have : 2 * (n : ℝ) + 1 ≤ 3 * n := by linarith
      have := pow_le_pow_left₀ (by positivity) this 2
      linarith
    have h5 : ((1 : ℝ) / 2) ^ ⌊(n : ℝ) / (4 * r)⌋₊ ≤ 2 / a ^ n := by
      have f := Nat.lt_floor_add_one ((n : ℝ) / (4 * r))
      have an : a ^ n = (2 : ℝ) ^ ((n : ℝ) / (4 * r)) := by
        rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, inv_mul_eq_div]
      rw [le_div_iff₀ (pow_pos (one_pos.trans a1) n), an, ← Real.rpow_natCast, one_div,
        Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, ← Real.rpow_add two_pos]
      refine (Real.rpow_le_rpow_of_exponent_le one_le_two (?_ : _ ≤ (1 : ℝ))).trans_eq
        (Real.rpow_one 2)
      linarith
    have inv0 : 0 ≤ (cw M ^ J)⁻¹ := inv_nonneg.2 (pow_nonneg cw0.le _)
    have key : ((⌊3 * μ * n⌋₊ : ℝ) + 1) * (2 * n + 1) ^ 2
        * ((cw M ^ J)⁻¹ * (1 / 2) ^ ⌊(n : ℝ) / (4 * r)⌋₊)
        ≤ ((3 * μ + 1) * n) * (9 * n ^ 2) * ((cw M ^ J)⁻¹ * (2 / a ^ n)) :=
      mul_le_mul (mul_le_mul h3 h4 (sq_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left h5 inv0) (mul_nonneg inv0 (by positivity)) (by positivity)
    refine key.trans_eq ?_
    ring
  filter_upwards [e1, e2, e3, e4] with n ⟨n6, l1, lδ, l8, lM, l2, nM, n32⟩
    ⟨nr, nK, nK'⟩ ⟨nq, ntail, nlog⟩ nW
  have n0 : (0 : ℝ) < n := by linarith
  have n1 : (1 : ℝ) ≤ n := by linarith
  set ℓ : ℝ := Real.log n with hℓ
  rw [div_le_iff₀ n0] at lδ l8 lM l2
  have ℓn : ℓ ≤ (n : ℝ) / 8 := by linarith
  set Rn : ℝ := ℓ + 30 * r with hRn
  set t : ℂ := ((n : ℝ) : ℂ) with ht
  set T : Law.Config → ℝ := fun V => Rate.T E V.1 0 t with hT
  have Tm : Measurable T := hTm n
  have T0 : ∀ V, 0 ≤ T V := fun V => Rate.T_nonneg _ _
  -- moments
  have eb := hdev Law.Config Q _ hQ E hE μ hμ n n1
  have sq := integral_sq_le_of_expBound eb
  set τ : Law.Config → ℝ := fun V => Ch2.tau E μ (fun V : Law.Config => V.1) n V with hτ
  have Tτ : ∀ V, T V = μ * τ V := by
    intro V
    change Rate.T E V.1 0 t = μ * (Rate.T E V.1 0 t / μ)
    field_simp
  have τm : Measurable τ := Ch2.measurable_tau hQ hE μ n
  have le2 : ∀ V, T V ^ 2 ≤ μ ^ 2 * (2 * (τ V - n) ^ 2 + 2 * n ^ 2) := by
    intro V
    rw [Tτ, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have key : ∀ x y : ℝ, x ^ 2 ≤ 2 * (x - y) ^ 2 + 2 * y ^ 2 := fun x y => by
      nlinarith only [sq_nonneg (x - 2 * y)]
    exact key _ _
  have i2 : Integrable (fun V => μ ^ 2 * (2 * (τ V - n) ^ 2 + 2 * n ^ 2)) Q :=
    ((sq.1.const_mul 2).add (integrable_const _)).const_mul _
  have iT2 : Integrable (fun V => T V ^ 2) Q := by
    refine i2.mono' (Tm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun V => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le2 V
  have T2 : ∫ V, T V ^ 2 ∂Q ≤ C2 * n ^ 2 := by
    refine (integral_mono iT2 i2 le2).trans ?_
    rw [integral_const_mul, integral_add (sq.1.const_mul 2) (integrable_const _),
      integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have h1 := mul_le_mul_of_nonneg_left sq.2 (show 0 ≤ μ ^ 2 * 2 by positivity)
    have h2 : C2 * (n : ℝ) ^ 2 = μ ^ 2 * 2 * (2 * (Cd * n) ^ 2) + μ ^ 2 * (2 * n ^ 2)
        + n ^ 2 := by rw [hC2]; ring
    have := sq_nonneg (n : ℝ)
    rw [h2]
    linarith
  have LpT : MemLp T 2 Q := (memLp_two_iff_integrable_sq Tm.aestronglyMeasurable).2 iT2
  have iT : Integrable T Q := LpT.integrable one_le_two
  -- the tube
  set Lt : ℝ := Bt * n with hLt
  have Lt1 : 1 ≤ Lt := one_le_mul_of_one_le_of_one_le hBt n1
  set A : ℝ := Rq q (1 / 100) Lt with hA
  have set' : Ch2.Setting E μ Q (fun V : Law.Config => V.1) (1 / 100) Lt A :=
    Ch2.setting_Rq Lt1
  set Qn : ℝ := Ch2.Qs (1 / 100) Lt A n with hQn
  have Lt0 : 0 < Lt := one_pos.trans_le Lt1
  have nLt : (n : ℝ) ≤ Lt := le_mul_of_one_le_left n0.le hBt
  have Qn0 : 0 < Qn := by
    have h1 := Ch2.rpow_le_Rq (q := q) (α := 1 / 100) (t := Lt) Lt0.le
    have h2 := Real.rpow_pos_of_pos Lt0 (1 / 100 : ℝ)
    exact mul_pos (Real.rpow_pos_of_pos (div_pos n0 Lt0) _) (h2.trans_le h1)
  have QnK : Qn ≤ K * (n : ℝ) ^ (7 / 10 : ℝ) := by
    have h1 := hratio 1 Lt le_rfl Lt1
    rw [div_one] at h1
    have h2 : ((n : ℝ) / Lt) ^ (1 / 100 : ℝ) ≤ 1 :=
      Real.rpow_le_one (div_nonneg n0.le Lt0.le) ((div_le_one Lt0).2 nLt) (by norm_num)
    have h3 : 0 ≤ A := (Real.rpow_nonneg Lt0.le _).trans (Ch2.rpow_le_Rq Lt0.le)
    have h4 : Qn ≤ A := by
      refine (mul_le_mul_of_nonneg_right h2 h3).trans_eq (one_mul _)
    refine h4.trans (h1.trans_eq ?_)
    rw [hK, hRq1, hLt, Real.mul_rpow Bt0.le n0.le]
    ring
  have Qsmall : Qn ≤ (n : ℝ) / 1000000 := by
    have e : (n : ℝ) ^ (3 / 10 : ℝ) * (n : ℝ) ^ (7 / 10 : ℝ) = n := by
      rw [← Real.rpow_add n0]; norm_num
    have := mul_le_mul_of_nonneg_right nK (Real.rpow_nonneg n0.le (7 / 10 : ℝ))
    rw [e] at this
    linarith
  set H : ℝ := (n : ℝ) ^ (1 / 25 : ℝ) with hH
  have HW : H * Real.sqrt (n * Qn) ≤ (n : ℝ) ^ (9 / 10 : ℝ) := by
    have h1 : Real.sqrt (n * Qn) ≤ Real.sqrt K * (n : ℝ) ^ (17 / 20 : ℝ) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt K0.le, ← Real.rpow_natCast ((n : ℝ) ^ (17 / 20 : ℝ)) 2,
        ← Real.rpow_mul n0.le]
      have e : (n : ℝ) ^ ((17 / 20 : ℝ) * (2 : ℕ)) = n * (n : ℝ) ^ (7 / 10 : ℝ) := by
        rw [show (17 / 20 : ℝ) * (2 : ℕ) = 1 + 7 / 10 by norm_num, Real.rpow_add n0,
          Real.rpow_one]
      rw [e, mul_left_comm]
      exact mul_le_mul_of_nonneg_left QnK n0.le
    have e : H * (n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (17 / 20 : ℝ) = (n : ℝ) ^ (9 / 10 : ℝ) := by
      rw [hH, ← Real.rpow_add n0, ← Real.rpow_add n0]; norm_num
    have H0 : 0 ≤ H := Real.rpow_nonneg n0.le _
    calc H * Real.sqrt (n * Qn) ≤ H * (Real.sqrt K * (n : ℝ) ^ (17 / 20 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 H0
      _ ≤ H * ((n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (17 / 20 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right nK'
            (Real.rpow_nonneg n0.le _)) H0
      _ = _ := by rw [← mul_assoc, e]
  have n9 : (n : ℝ) ^ (9 / 10 : ℝ) ≤ n := by
    have := Real.rpow_le_rpow_of_exponent_le n1 (show (9 / 10 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have HQ : H ≤ n / Real.sqrt (n * Qn) := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 (mul_pos n0 Qn0))]
    exact HW.trans n9
  set Tub : Set Law.Config := {a | ∃ z z' : ℂ, dist z 0 ≤ Real.sqrt (n * Qn) ∧
      dist z' (0 + 1 * ((n : ℝ) : ℂ)) ≤ Real.sqrt (n * Qn) ∧
      (nearest a.1 z).Subsingleton ∧ (nearest a.1 z').Subsingleton ∧
      ∃ l, Connects E a.1 (nearest a.1 z) (nearest a.1 z') l ∧
        pathLength l ≤ Rate.T E a.1 z z' + 1 ∧
        ∃ y ∈ l, H * Real.sqrt (n * Qn) < |((starRingEnd ℂ) 1 * (y - 0)).im|} with hTub
  have TubQ : Q Tub ≤ ENNReal.ofReal η := by
    have := htube Law.Config Q (fun V : Law.Config => V.1) hQ Lt A set' 0 1 (by simp) n n6
      Qsmall le_rfl H (Real.rpow_nonneg n0.le _) HQ
    exact this.trans (ENNReal.ofReal_le_ofReal ntail)
  -- the ends
  set Ends : Set Law.Config := {V | (V.1 ∩ ball 0 ℓ).ncard ≠ 0 ∧ (V.1 ∩ ball t ℓ).ncard ≠ 0}
    with hEnds
  have Endsm : MeasurableSet Ends := by
    have a := measurableSet_count (A := ball (0 : ℂ) ℓ) measurableSet_ball isBounded_ball {0}ᶜ
    have b := measurableSet_count (A := ball t ℓ) measurableSet_ball isBounded_ball {0}ᶜ
    exact a.inter b
  have ℓ0 : 0 ≤ ℓ := by linarith
  have EndsQ : Q Endsᶜ ≤ ENNReal.ofReal η + ENNReal.ofReal η := by
    have one : ∀ y : ℂ, Q {V : Law.Config | (V.1 ∩ ball y ℓ).ncard = 0} ≤ ENNReal.ofReal η := by
      intro y
      rw [measure_void hQ (A := ball y ℓ) measurableSet_ball isBounded_ball,
        volume_ball_toReal y ℓ0, ENNReal.toReal_ofReal (mul_nonneg pi_pos.le (sq_nonneg _))]
      exact ENNReal.ofReal_le_ofReal nlog
    have sub : Endsᶜ ⊆ {V : Law.Config | (V.1 ∩ ball 0 ℓ).ncard = 0}
        ∪ {V : Law.Config | (V.1 ∩ ball t ℓ).ncard = 0} := by
      intro V hV
      by_cases h : (V.1 ∩ ball 0 ℓ).ncard = 0
      · exact Or.inl h
      · exact Or.inr (by
          by_contra h'
          exact hV ⟨h, h'⟩)
    exact (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add (one 0) (one t)))
  -- the length
  set Long : Set Law.Config := {a | δ' * n < |τ a - n|} with hLong
  have LongQ : Q Long ≤ ENNReal.ofReal η := by
    have i : Integrable (fun a => |τ a - n|) Q := eb.integrable_self.abs
    have qd : ∫ a, |τ a - n| ∂Q ≤ q n := eb.integral_abs_le_expNorm
    have mk := mul_meas_ge_le_integral_of_nonneg (μ := Q) (f := fun a => |τ a - n|)
      (ae_of_all _ fun a => abs_nonneg _) i (δ' * n)
    have : Q.real {a | δ' * n ≤ |τ a - n|} ≤ η := by
      rw [div_le_iff₀ n0] at nq
      refine le_of_mul_le_mul_left (mk.trans (qd.trans (nq.trans_eq ?_))) (mul_pos δ'0 n0)
      ring
    refine (measure_mono (show Long ⊆ {a | δ' * n ≤ |τ a - n|} from
      fun a (ha : δ' * n < |τ a - n|) => ha.le)).trans ?_
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal this
  -- the nice configurations
  set Nice : Set Law.Config := {a | (∀ y : ℂ, (nearest a.1 y).Nonempty) ∧
    (nearest a.1 0).Subsingleton ∧ (nearest a.1 t).Subsingleton ∧
    ∃ l, Connects E a.1 (nearest a.1 0) (nearest a.1 t) l ∧ pathLength l = T a} with hNice
  have NiceQ : Q Niceᶜ = 0 := by
    refine ae_iff.1 ?_
    filter_upwards [hQ.ae_exists_shortest hE, hQ.ae_nearest, Rate.ae_nearest_unique hQ 0,
      Rate.ae_nearest_unique hQ t] with a h1 h2 h3 h4
    refine ⟨fun y => (h2 y).1, h3, h4, ?_⟩
    have := h1 ∅ finite_empty (nearest a.1 0) (nearest a.1 t) (h2 0).2
      (fun w hw => Or.inl hw.1) (fun w hw => Or.inl hw.1) (h2 0).1 (h2 t).1
    rwa [union_empty] at this
  set N0 : ℕ := ⌊(n : ℝ) / (4 * r)⌋₊ with hN0
  set N1 : ℕ := ⌊3 * μ * n⌋₊ with hN1
  set Bad0 : Set Law.Config := Niceᶜ ∪ Endsᶜ ∪ Long ∪ Wbad bad M N0 N1 n ∪ Tub with hBad0
  set Bs : Set Law.Config := toMeasurable Q Bad0 with hBs
  have Bsm : MeasurableSet Bs := measurableSet_toMeasurable _ _
  set b : ℝ := Q.real Bs with hb
  have b0 : 0 ≤ b := measureReal_nonneg
  have bη : b ≤ 5 * η := by
    have : Q Bs ≤ ENNReal.ofReal (5 * η) := by
      rw [hBs, measure_toMeasurable, hBad0]
      have e : ENNReal.ofReal (5 * η) = 0 + (ENNReal.ofReal η + ENNReal.ofReal η)
          + ENNReal.ofReal η + ENNReal.ofReal η + ENNReal.ofReal η := by
        rw [zero_add, ← ENNReal.ofReal_add η0.le η0.le, ← ENNReal.ofReal_add (by positivity)
          η0.le, ← ENNReal.ofReal_add (by positivity) η0.le,
          ← ENNReal.ofReal_add (by positivity) η0.le]
        congr 1; ring
      rw [e]
      refine (measure_union_le _ _).trans (add_le_add ?_ TubQ)
      refine (measure_union_le _ _).trans (add_le_add ?_ nW)
      refine (measure_union_le _ _).trans (add_le_add ?_ LongQ)
      exact (measure_union_le _ _).trans (add_le_add NiceQ.le EndsQ)
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) this
  -- the places
  set K1 : ℕ := ⌈4 * μ * n / σ⌉₊ with hK1
  set K2 : ℕ := ⌈3 * (n : ℝ) ^ (9 / 10 : ℝ) / σ⌉₊ with hK2
  set Z : Finset (ℤ × ℤ) := (Finset.Icc (-(K1 : ℤ)) K1 ×ˢ Finset.Icc (-(K2 : ℤ)) K2).filter
    fun k => Rn ≤ ‖zc r M k‖ ∧ Rn ≤ ‖zc r M k - t‖ with hZ
  set U : ℤ × ℤ → Set ℂ := fun k => corridor (zc r M k) r with hU
  set G : ℤ × ℤ → Set Law.Config := fun k => Gz (zc r M k) with hG
  have Um : ∀ k, MeasurableSet (U k) := fun k => measurableSet_corridor _ _
  have Gm : ∀ k, MeasurableSet (G k) := fun k => Gzm _
  -- the corridors of the places are far from the ends
  have farU : ∀ k ∈ Z, ∀ v ∈ U k, ℓ + 28 * r < dist 0 v ∧ ℓ + 28 * r < dist t v := by
    intro k hk v hv
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hk
    have d := dist_centre_of_mem_corridor hv
    rw [← dist_zero_right] at h1
    rw [← dist_eq_norm] at h2
    have t1 := dist_triangle (zc r M k) v 0
    have t2 := dist_triangle (zc r M k) v t
    rw [dist_comm (zc r M k) v, dist_comm v 0] at t1
    rw [dist_comm (zc r M k) v, dist_comm v t] at t2
    constructor <;> linarith
  set I : ℤ × ℤ → Law.Config → ℝ := fun k a =>
    ∫ b, (G k).indicator (fun _ => (1 : ℝ)) (swap (U k) (b, a)) * (T (swap (U k) (b, a)) - T a) ∂Q
    with hI
  set F : Law.Config → ℝ := Ends.indicator fun _ => (1 : ℝ) with hF
  have Fm : Measurable F := measurable_const.indicator Endsm
  have Fb : ∀ a, ‖F a‖ ≤ 1 := fun a => by
    rw [Real.norm_of_nonneg (ind_le _ _).1]
    exact (ind_le _ _).2
  have FT : Integrable (fun a => T a * F a) Q :=
    iT.mul_bdd Fm.aestronglyMeasurable (ae_of_all _ Fb)
  have Fswap : ∀ k ∈ Z, ∀ a b : Law.Config, F (swap (U k) (b, a)) = F a := by
    intro k hk a b
    have key : ∀ y : ℂ, (∀ v ∈ U k, ℓ < dist y v) →
        (swap (U k) (b, a)).1 ∩ ball y ℓ = a.1 ∩ ball y ℓ := by
      intro y hy
      refine Law.mix_inter_of_disjoint (disjoint_left.2 fun v hv hvU => ?_)
      have := hy v hvU
      rw [dist_comm] at this
      exact lt_irrefl _ ((mem_ball.1 hv).trans this)
    have k0 := key 0 fun v hv => by linarith [(farU k hk v hv).1]
    have kt := key t fun v hv => by linarith [(farU k hk v hv).2]
    have : (swap (U k) (b, a) ∈ Ends) = (a ∈ Ends) := by
      change (_ ∧ _) = (_ ∧ _)
      rw [k0, kt]
    classical
    simp only [hF, indicator_apply, this]
  have cov : ∀ k ∈ Z, Integrable (fun a => F a * I k a) Q ∧
      ∫ a, T a * F a * resid Q (U k) (G k) a ∂Q = ∫ a, F a * I k a ∂Q := by
    intro k hk
    have h := integral_mul_resid hQ (Um k) (Gm k) FT
    have e : ∀ a, ∫ b, (G k).indicator (fun _ => (1 : ℝ)) (swap (U k) (b, a))
        * (T (swap (U k) (b, a)) * F (swap (U k) (b, a)) - T a * F a) ∂Q = F a * I k a := by
      intro a
      rw [hI]
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun b => ?_)
      dsimp only
      rw [Fswap k hk a b]
      ring
    exact ⟨h.1.congr (ae_of_all _ e), h.2.trans (integral_congr_ae (ae_of_all _ e))⟩
  -- the bound for the sum of the changes
  classical
  set B : Law.Config → ℝ := fun a =>
    if a ∈ Bs then p * loss r * C1 * (T a / r + 1) else -(p * c0 * n) with hBdef
  have main : ∀ᵐ a ∂Q, ∑ k ∈ Z, F a * I k a ≤ B a := by
    have sec : ∀ᵐ a ∂Q, ∀ k ∈ Z, Integrable (fun b => T (swap (U k) (b, a))) Q := by
      rw [eventually_all_finset]
      intro k _
      exact ((preserving hQ (Um k)).integrable_comp_of_integrable iT).prod_left_ae
    have nice : ∀ᵐ a ∂Q, a ∈ Nice := ae_iff.2 NiceQ
    filter_upwards [sec, nice] with a hsec ha
    by_cases hEa : a ∈ Ends
    swap
    · have F0 : F a = 0 := indicator_of_notMem hEa _
      have nb : a ∈ Bs := subset_toMeasurable Q Bad0 (Or.inl (Or.inl (Or.inl (Or.inr hEa))))
      rw [hBdef]
      dsimp only
      rw [if_pos nb]
      simp only [F0, zero_mul, Finset.sum_const_zero]
      have := T0 a
      positivity
    have F1 : F a = 1 := indicator_of_mem hEa _
    obtain ⟨hne, sub0, subt, g, gc, glen⟩ := ha
    obtain ⟨s0, hs0, ghead⟩ := gc.head
    obtain ⟨t0, ht0, glast⟩ := gc.last
    -- the ends of the route
    have endnear : ∀ y x : ℂ, x ∈ nearest a.1 y → (a.1 ∩ ball y ℓ).ncard ≠ 0 → dist y x < ℓ := by
      intro y x hx hy
      obtain ⟨v, hv⟩ := nonempty_of_ncard_ne_zero hy
      have h1 := hx.2 v hv.1
      have h2 := mem_ball.1 hv.2
      rw [dist_comm] at h2
      exact h1.trans_lt h2
    have s0ℓ : dist 0 s0 < ℓ := endnear 0 s0 hs0 hEa.1
    have t0ℓ : dist t t0 < ℓ := endnear t t0 ht0 hEa.2
    set Cl : Finset (ℤ × ℤ) := Z.filter fun k => ∃ v ∈ g, Close (zc r M k) r (Dr r) v with hCl
    -- the redrawn configuration
    have redraw : ∀ k ∈ Z, ∀ b : Law.Config, swap (U k) (b, a) ∈ G k →
        ∃ h : ℕ → ℂ,
          Site E a.1 (swap (U k) (b, a)).1 (zc r M k) r (Nr r) (mr r) (Dr r) h ∧
          ¬ Close (zc r M k) r (Dr r) s0 ∧ ¬ Close (zc r M k) r (Dr r) t0 ∧
          ∀ l : List ℂ, l.IsChain (E (swap (U k) (b, a)).1) →
            (∀ v ∈ l, v ∈ (swap (U k) (b, a)).1) → l.head? = some s0 → l.getLast? = some t0 →
            T (swap (U k) (b, a)) ≤ pathLength l := by
      intro k hk b hb
      set V := swap (U k) (b, a) with hV
      have hout : ∀ v, v ∉ corridor (zc r M k) r → (v ∈ V.1 ↔ v ∈ a.1) := by
        intro v hv
        change v ∈ b.1 ∩ U k ∨ v ∈ a.1 \ U k ↔ v ∈ a.1
        exact ⟨fun h => h.elim (fun h => (hv h.2).elim) fun h => h.1, fun h => Or.inr ⟨h, hv⟩⟩
      obtain ⟨h, near, inside⟩ := exists_highway hb.1
      have S := site_of hE L hout near inside hb.2
      have notclose : ∀ y x : ℂ, dist y x < ℓ → (∀ v ∈ U k, ℓ + 28 * r < dist y v) →
          ¬ Close (zc r M k) r (Dr r) x := by
        rintro y x hx hy ⟨i, hi, hxi⟩
        have pl : place (zc r M k) r i ∈ U k :=
          mem_corridor.2 ⟨i, hi, by rw [dist_self]; exact zero_le_one⟩
        have h1 := hy _ pl
        have h2 := dist_triangle y x (place (zc r M k) r i)
        linarith
      have n0' := notclose 0 s0 s0ℓ fun v hv => (farU k hk v hv).1
      have nt' := notclose t t0 t0ℓ fun v hv => (farU k hk v hv).2
      have e0 : nearest V.1 0 = {s0} := nearest_swap hs0 sub0 (R := ℓ + 28 * r)
        (by linarith) (fun v hv => (farU k hk v hv).1) hout
      have et : nearest V.1 t = {t0} := nearest_swap ht0 subt (R := ℓ + 28 * r)
        (by linarith) (fun v hv => (farU k hk v hv).2) hout
      refine ⟨h, S, n0', nt', fun l h1 h2 h3 h4 => ?_⟩
      have := routeDist_le (connects_singleton (E := E) h2 h1 h3 h4)
      change routeDist E V.1 (nearest V.1 0) (nearest V.1 t) ≤ pathLength l
      rwa [e0, et]
    -- the length changes little
    have small : ∀ k ∈ Z, ∀ b : Law.Config, swap (U k) (b, a) ∈ G k →
        T (swap (U k) (b, a)) - T a ≤ if k ∈ Cl then loss r else 0 := by
      intro k hk b hb
      obtain ⟨h, S, ns, nt, le⟩ := redraw k hk b hb
      by_cases hcl : k ∈ Cl
      · rw [if_pos hcl]
        obtain ⟨-, v, hv, hclose⟩ := Finset.mem_filter.1 hcl
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
        have c1 : (g.take (i + 1)).IsChain (E a.1) := gc.chain.take _
        have c2 : (g.drop i).reverse.IsChain (E a.1) := by
          rw [List.isChain_reverse]
          exact (gc.chain.drop i).imp fun _ _ h => Rate.adj_symm hE h
        obtain ⟨l, h1, h2, h3, h4, h5⟩ := S.through c1
          (fun v hv => gc.mem v (List.mem_of_mem_take hv)) ((take_head g i).trans ghead)
          (take_last g i hi) c2
          (fun v hv => gc.mem v (List.mem_of_mem_drop (List.mem_reverse.1 hv)))
          (by rw [List.head?_reverse, drop_last g i hi]; exact glast)
          (by rw [List.getLast?_reverse]; exact drop_head g i hi) ns hclose nt hclose
        have := le l h1 h2 h3 h4
        have sp := pathLength_split g i hi
        change _ = pathLength (g.take (i + 1)) + _ at sp
        rw [Rate.pathLength_reverse, dist_self] at h5
        unfold loss
        linarith
      · rw [if_neg hcl]
        have far : ∀ v ∈ g, ¬ Close (zc r M k) r (Dr r) v := fun v hv h =>
          hcl (Finset.mem_filter.2 ⟨hk, v, hv, h⟩)
        have chain : g.IsChain (E (swap (U k) (b, a)).1) :=
          gc.chain.imp_of_mem_imp fun u v hu _ huv =>
            S.survive huv (S.far_of_not_close (far u hu))
        have mem : ∀ v ∈ g, v ∈ (swap (U k) (b, a)).1 := by
          intro v hv
          refine (S.outside v fun hK => ?_).2 (gc.mem v hv)
          have := S.far_of_not_close (far v hv) v hK
          rw [dist_self] at this
          linarith
        have := le g chain mem ghead glast
        linarith
    have Iint : ∀ k ∈ Z, Integrable (fun b => (G k).indicator (fun _ => (1 : ℝ))
        (swap (U k) (b, a)) * (T (swap (U k) (b, a)) - T a)) Q := by
      intro k hk
      refine ((hsec k hk).sub (integrable_const (T a))).bdd_mul (c := 1) ?_
        (ae_of_all _ fun b => ?_)
      · exact ((measurable_const.indicator (Gm k)).comp
          ((preserving hQ (Um k)).measurable.comp measurable_prodMk_right)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (ind_le _ _).1]
        exact (ind_le _ _).2
    have Ile : ∀ k ∈ Z, ∀ X : ℝ,
        (∀ b : Law.Config, swap (U k) (b, a) ∈ G k → T (swap (U k) (b, a)) - T a ≤ X) →
        I k a ≤ share Q (U k) (G k) a * X := by
      intro k hk X hX
      have i := integrable_ind_swap hQ (Um k) (Gm k) a
      unfold share
      rw [← integral_mul_const]
      refine integral_mono (Iint k hk) (i.mul_const X) fun b => ?_
      dsimp only
      by_cases h : swap (U k) (b, a) ∈ G k
      · rw [indicator_of_mem h, one_mul, one_mul]
        exact hX b h
      · rw [indicator_of_notMem h, zero_mul, zero_mul]
    have shp : ∀ k, 0 ≤ share Q (U k) (G k) a ∧ share Q (U k) (G k) a ≤ p := by
      intro k
      refine ⟨(share_mem hQ (Um k) (Gm k) a).1, ?_⟩
      have h1 := shS (zc r M k) a
      have h2 : 0 ≤ ν (zc r M k) a := (share_mem hQ (measurableSet_corridor _ r) (Fzm _) a).1
      change share Q (corridor (zc r M k) r) (Gz (zc r M k)) a ≤ p
      linarith
    have Iclose : ∀ k ∈ Z, I k a ≤ if k ∈ Cl then p * loss r else 0 := by
      intro k hk
      refine (Ile k hk _ (small k hk)).trans ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_right (shp k).2 loss0
      · rw [mul_zero]
    -- the number of places near the route
    have len2 : 2 ≤ g.length ∨ g.length = 1 := by
      have : g ≠ [] := by
        intro h
        rw [h] at ghead
        simp at ghead
      have := List.length_pos_iff.2 this
      omega
    have count : (Cl.card : ℝ) ≤ (T a / r + 1) * C1 := by
      set cj : ℕ → ℤ × ℤ := fun j => cell σ (curve g (j * r)) with hcj
      set W : Finset (ℤ × ℤ) := (Finset.range (⌊T a / r⌋₊ + 1) ×ˢ box (4 * M)).image
        fun x => cj x.1 + x.2 with hW
      have sub : Cl ⊆ W := by
        intro k hk
        obtain ⟨-, v, hv, i, hi, hvi⟩ := Finset.mem_filter.1 hk
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hv
        set τm' := time g m with hτm
        have τ0 : 0 ≤ τm' := time_nonneg _ _
        have τL : τm' ≤ T a := glen ▸ time_le_length g m hm
        set j : ℕ := ⌊τm' / r⌋₊ with hj
        have j1 : (j : ℝ) * r ≤ τm' := by
          have := Nat.floor_le (div_nonneg τ0 r0.le)
          rwa [le_div_iff₀ r0] at this
        have j2 : τm' ≤ j * r + r := by
          have := (Nat.lt_floor_add_one (τm' / r)).le
          rw [div_le_iff₀ r0] at this
          linarith
        have d1 : dist g[m] (curve g (j * r)) ≤ r := by
          rw [← curve_time g m hm, ← hτm]
          refine (dist_curve_le g _ _).trans ?_
          rw [abs_of_nonneg (by linarith)]
          linarith
        have d2 : dist (zc r M k) g[m] ≤ r := by
          have h1 := dist_triangle (zc r M k) (place (zc r M k) r i) g[m]
          rw [dist_comm (place (zc r M k) r i)] at h1
          have h2 := dist_place_centre (zc r M k) hi
          rw [dist_comm] at h2
          rw [dist_comm (g[m]) (place (zc r M k) r i)] at h1
          rw [dist_comm (place (zc r M k) r i) (g[m])] at h1
          linarith
        have d3 : dist (gp σ 0 k) (zc r M k) = r / 2 := by
          rw [zc, ← hσ, dist_eq_norm, sub_add_cancel_left, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
        have d4 := cell_close σ0 (curve g (j * r))
        have d5 : dist (gp σ 0 k) (gp σ 0 (cj j)) ≤ 4 * r := by
          have h1 := dist_triangle4 (gp σ 0 k) (zc r M k) g[m] (curve g (j * r))
          have h2 := dist_triangle (gp σ 0 k) (curve g (j * r)) (gp σ 0 (cj j))
          change dist _ (gp σ 0 (cj j)) ≤ 2 * σ at d4
          linarith
        have sd := sub_dist σ k (cj j) σ0.le
        have four : (4 : ℝ) * r / σ ≤ (4 * M : ℕ) := by
          push_cast
          rw [div_le_iff₀ σ0, mul_assoc, Mσ]
        have a1 := int_le_of_mul (x := 4 * r) σ0 (sd.1.trans d5) four
        have a2 := int_le_of_mul (x := 4 * r) σ0 (sd.2.trans d5) four
        refine Finset.mem_image.2 ⟨(j, k - cj j), Finset.mem_product.2
          ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_mono (by gcongr))),
            Finset.mem_product.2 ⟨a1, a2⟩⟩, add_sub_cancel _ _⟩
      have h1 : Cl.card ≤ (⌊T a / r⌋₊ + 1) * (2 * (4 * M) + 1) ^ 2 := by
        refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans (le_of_eq ?_))
        rw [Finset.card_product, Finset.card_range, card_box]
      have h2 : (Cl.card : ℝ) ≤ ((⌊T a / r⌋₊ : ℝ) + 1) * (2 * (4 * M) + 1) ^ 2 := by
        exact_mod_cast h1
      refine h2.trans (mul_le_mul ?_ ?_ (sq_nonneg _) ?_)
      · have := Nat.floor_le (div_nonneg (T0 a) r0.le)
        linarith
      · rw [hC1]
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      · have := div_nonneg (T0 a) r0.le
        linarith
    have sumle : ∀ Ch : Finset (ℤ × ℤ), Ch ⊆ Z →
        (∀ k ∈ Ch, I k a ≤ -(p * ((μ - 1) * r / 8))) →
        ∑ k ∈ Z, F a * I k a
          ≤ p * loss r * Cl.card - p * ((μ - 1) * r / 8) * Ch.card := by
      intro Ch hCh hI'
      have each : ∀ k ∈ Z, I k a ≤ (if k ∈ Cl then p * loss r else 0)
          - (if k ∈ Ch then p * ((μ - 1) * r / 8) else 0) := by
        intro k hk
        by_cases h : k ∈ Ch
        · rw [if_pos h]
          have := hI' k h
          have : 0 ≤ if k ∈ Cl then p * loss r else 0 := by
            split_ifs
            · exact mul_nonneg p0.le loss0
            · exact le_rfl
          linarith
        · rw [if_neg h, sub_zero]
          exact Iclose k hk
      simp only [F1, one_mul]
      refine (Finset.sum_le_sum each).trans (le_of_eq ?_)
      rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
        Finset.inter_eq_right.2 (show Cl ⊆ Z from Finset.filter_subset _ _),
        Finset.inter_eq_right.2 hCh, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
        nsmul_eq_mul]
      ring
    rw [hBdef]
    dsimp only
    split_ifs with hBa
    · refine (sumle ∅ (Finset.empty_subset _) (by simp)).trans ?_
      rw [Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero]
      refine (mul_le_mul_of_nonneg_left count (mul_nonneg p0.le loss0)).trans (le_of_eq ?_)
      ring
    -- the good configurations
    have good : a ∉ Bad0 := fun h => hBa (subset_toMeasurable Q Bad0 h)
    have nLong : |τ a - n| ≤ δ' * n := not_lt.1 fun h =>
      good (Or.inl (Or.inl (Or.inr h)))
    have nW' : a ∉ Wbad bad M N0 N1 n := fun h => good (Or.inl (Or.inr h))
    have nTub : a ∉ Tub := fun h => good (Or.inr h)
    have Ta : T a ≤ μ * (n + δ' * n) := by
      rw [Tτ]
      refine mul_le_mul_of_nonneg_left ?_ μ0.le
      have := (abs_le.1 nLong).2
      linarith
    have δ'1 : δ' ≤ 1 := by linarith
    have Ta2 : T a ≤ 2 * μ * n := by
      refine Ta.trans ?_
      have : δ' * n ≤ 1 * n := mul_le_mul_of_nonneg_right δ'1 n0.le
      have := mul_le_mul_of_nonneg_left this μ0.le
      linarith
    -- the route stays in the tube
    have im : ∀ v ∈ g, |v.im| ≤ (n : ℝ) ^ (9 / 10 : ℝ) := by
      intro v hv
      by_contra h
      rw [not_le] at h
      refine nTub ⟨0, t, by rw [dist_self]; positivity, ?_, sub0, subt, g, gc, ?_, v, hv, ?_⟩
      · rw [zero_add, one_mul, ← ht, dist_self]; positivity
      · change pathLength g ≤ T a + 1
        linarith
      · rw [map_one, one_mul, sub_zero]
        exact HW.trans_lt h
    have s0n : ‖s0‖ < ℓ := by rwa [dist_zero_left] at s0ℓ
    -- cutting the route
    have gne : ∃ x l, g = x :: l := by
      cases g with
      | nil => simp at ghead
      | cons x l => exact ⟨x, l, rfl⟩
    have γ0 : curve g 0 = s0 := by
      obtain ⟨x, l, e⟩ := gne
      rw [e] at ghead ⊢
      rw [curve_zero]
      simpa using ghead
    have γL : curve g (T a) = t0 := by rw [← glen]; exact curve_end g t0 glast
    obtain ⟨N, s, s00, srange, sstep, ssep, send⟩ :=
      exists_cut (γ := curve g) (dist_curve_le g) (L := T a) (r := r) r0 (T0 a)
    set u : ℕ → ℤ × ℤ := fun k => cell σ (curve g (s k)) with hu
    have uinj : ∀ j < N, ∀ k < N, u j = u k → j = k := by
      intro j hj k hk h
      by_contra hne'
      have h1 := ssep j hj.le k hk.le hne'
      have h2 := cell_close σ0 (curve g (s j))
      have h3 := cell_close σ0 (curve g (s k))
      change cell σ (curve g (s j)) = cell σ (curve g (s k)) at h
      rw [h] at h2
      have := dist_triangle_right (curve g (s j)) (curve g (s k)) (gp σ 0 (cell σ (curve g (s k))))
      have h5 : 5 * σ ≤ r := by
        have : (48 : ℝ) ≤ M := by
          have : 48 * μ ≤ μ * M := Mμ.trans (mul_le_mul_of_nonneg_right (by linarith) M0.le)
          rw [mul_comm] at this
          exact le_of_mul_le_mul_left this μ0
        rw [← Mσ]
        exact mul_le_mul_of_nonneg_right (by linarith) σ0.le
      linarith
    have sN := srange N le_rfl
    have Nr' : (N : ℝ) * r ≤ s N := by
      have : ∀ k ≤ N, (k : ℝ) * r ≤ s k := by
        intro k
        induction k with
        | zero => intro _; rw [s00]; simp
        | succ k ih =>
          intro hk
          have := (sstep k hk).1
          have := ih (by omega)
          push_cast
          linarith
      exact this N le_rfl
    have reach : (n : ℝ) - 2 * ℓ - r ≤ (curve g (s N)).re - s0.re := by
      have h1 : |(curve g (s N) - t0).re| ≤ r := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [← dist_eq_norm, dist_comm, ← γL]
        exact send
      have h2 : |(t0 - t).re| ≤ ℓ := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [← dist_eq_norm, dist_comm]
        exact t0ℓ.le
      have h3 := (Complex.re_le_norm s0).trans s0n.le
      rw [Complex.sub_re] at h1 h2
      have e : t.re = n := by simp [ht]
      rw [e] at h2
      have := (abs_le.1 h1).1
      have := (abs_le.1 h2).1
      linarith
    have Nlow : (n : ℝ) / 2 ≤ N * r := by
      have h1 : (curve g (s N)).re - s0.re ≤ N * r := by
        have : ∀ k ≤ N, dist (curve g 0) (curve g (s k)) ≤ k * r := by
          intro k
          induction k with
          | zero => intro _; rw [s00]; simp
          | succ k ih =>
            intro hk
            have h1 := (sstep k hk).2
            have h2 := ih (by omega)
            have := dist_triangle (curve g 0) (curve g (s k)) (curve g (s (k + 1)))
            rw [dist_comm (curve g (s k))] at this
            push_cast
            linarith
        have h := this N le_rfl
        rw [γ0, dist_comm, dist_eq_norm] at h
        rw [← Complex.sub_re]
        exact (Complex.re_le_norm _).trans h
      linarith
    have NN0 : N0 ≤ N := by
      refine Nat.floor_le_of_le ?_
      rw [div_le_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ N * r := by positivity
      linarith
    have NN1 : N ≤ N1 := by
      refine Nat.le_floor ?_
      have h1 : (N : ℝ) ≤ N * r := le_mul_of_one_le_right (Nat.cast_nonneg _) r1
      have h2 : (0 : ℝ) ≤ μ * n := by positivity
      linarith
    have N00 : 0 < N := by
      have : (0 : ℝ) < N * r := by linarith
      have : (0 : ℝ) < N := pos_of_mul_pos_left this r0.le
      exact_mod_cast this
    have glen2 : 2 ≤ g.length := by
      rcases len2 with h | h
      · exact h
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 h
      have : T a = 0 := by rw [← glen, hx]; rfl
      have h1 : (1 : ℝ) ≤ N := by exact_mod_cast N00
      have := mul_le_mul_of_nonneg_right h1 r0.le
      linarith [sN.2]
    -- the number of bad pieces
    set Bk : Finset ℕ := (Finset.range N).filter fun k => a ∈ bad (u k) with hBk
    have Bsmall : Bk.card < N / (400 * M ^ 2) + 1 := by
      by_contra hc'
      rw [not_lt] at hc'
      refine nW' ?_
      refine mem_iUnion₂.2 ⟨N, Finset.mem_Icc.2 ⟨NN0, NN1⟩, ?_⟩
      have u0 : u 0 ∈ box n := by
        have e : u 0 = cell σ s0 := by rw [hu]; dsimp only; rw [s00, γ0]
        have nM : ℓ / σ + 1 ≤ n := by
          have h1 : ℓ / σ ≤ M * ℓ := by
            rw [div_le_iff₀ σ0]
            have : (M : ℝ) * ℓ * σ = ℓ * r := by rw [← Mσ]; ring
            rw [this]
            exact le_mul_of_one_le_right ℓ0 r1
          have h2 : (M : ℝ) * ℓ ≤ n / 2 := by
            have := mul_le_mul_of_nonneg_left lM M0.le
            have e : (M : ℝ) * (1 / (2 * M) * n) = n / 2 := by field_simp
            linarith
          linarith
        have one : ∀ x : ℝ, |x| ≤ ℓ → ⌊x / σ⌋ ∈ Finset.Icc (-(n : ℤ)) n := by
          intro x hx
          have f1 := Int.floor_le (x / σ)
          have f2 := Int.lt_floor_add_one (x / σ)
          have h : |x / σ| ≤ ℓ / σ := by
            rw [abs_div, abs_of_pos σ0]
            exact div_le_div_of_nonneg_right hx σ0.le
          rw [abs_le] at h
          rw [Finset.mem_Icc]
          constructor
          · have : -(n : ℝ) ≤ ⌊x / σ⌋ := by linarith
            exact_mod_cast this
          · have : (⌊x / σ⌋ : ℝ) ≤ n := by linarith
            exact_mod_cast this
        rw [e]
        exact Finset.mem_product.2 ⟨one _ ((Complex.abs_re_le_norm _).trans s0n.le),
          one _ ((Complex.abs_im_le_norm _).trans s0n.le)⟩
      refine mem_iUnion₂.2 ⟨u 0, u0, ?_⟩
      set w : Fin N → ℤ × ℤ := fun i => u (i + 1) - u i with hw
      have wbox : w ∈ Fintype.piFinset (fun _ : Fin N => box (M + 1)) := by
        refine Fintype.mem_piFinset.2 fun i => ?_
        have step := (sstep i i.2).2
        have one : ∀ x y : ℝ, |x - y| ≤ r → ⌊x / σ⌋ - ⌊y / σ⌋
            ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ)) (M + 1 : ℕ) := by
          intro x y h
          have f1 := Int.floor_le (x / σ)
          have f2 := Int.lt_floor_add_one (x / σ)
          have g1 := Int.floor_le (y / σ)
          have g2 := Int.lt_floor_add_one (y / σ)
          have d : |x / σ - y / σ| ≤ M := by
            rw [← sub_div, abs_div, abs_of_pos σ0, div_le_iff₀ σ0, Mσ]
            exact h
          rw [abs_le] at d
          rw [Finset.mem_Icc]
          constructor
          · have : -(((M + 1 : ℕ) : ℤ) : ℝ) ≤ ((⌊x / σ⌋ - ⌊y / σ⌋ : ℤ) : ℝ) := by
              push_cast; linarith
            exact_mod_cast this
          · have : ((⌊x / σ⌋ - ⌊y / σ⌋ : ℤ) : ℝ) ≤ (((M + 1 : ℕ) : ℤ) : ℝ) := by
              push_cast; linarith
            exact_mod_cast this
        rw [dist_eq_norm] at step
        refine Finset.mem_product.2 ⟨one _ _ ?_, one _ _ ?_⟩
        · rw [← Complex.sub_re]
          exact (Complex.abs_re_le_norm _).trans step.le
        · rw [← Complex.sub_im]
          exact (Complex.abs_im_le_norm _).trans step.le
      refine mem_iUnion₂.2 ⟨w, wbox, ?_⟩
      have we : ∀ k ≤ N, walk (u 0, w) k = u k := fun k hk => walk_steps u hk
      refine ⟨fun j hj k hk h => ?_, Bk, Finset.filter_subset _ _, by omega, fun k hk => ?_⟩
      · rw [we j hj.le, we k hk.le] at h
        exact uinj j hj k hk h
      · obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
        rw [we k (Finset.mem_range.1 hk1).le]
        exact hk2
    have BkN : (Bk.card : ℝ) ≤ ε * N := by
      have h1 : Bk.card * (400 * M ^ 2) ≤ N :=
        (Nat.le_div_iff_mul_le (by positivity)).1 (Nat.lt_succ_iff.1 Bsmall)
      have h2 : (Bk.card : ℝ) * (400 * M ^ 2) ≤ N := by exact_mod_cast h1
      rw [hε, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      exact h2
    -- a good piece
    have piece : ∀ k < N, a ∉ bad (u k) → ∃ i j : ℕ, ∃ hi : i < g.length, ∃ hj : j < g.length,
        i ≤ j ∧ dist g[i] (curve g (s k)) ≤ Dr r ∧ dist g[j] (curve g (s (k + 1))) ≤ Dr r ∧
        dist g[i] (zc r M (u k)) ≤ 3 * r ∧ dist g[j] (zc r M (u k)) ≤ 3 * r ∧
        time g j - time g i ≤ s (k + 1) - s k ∧
        μ * dist g[i] g[j] - δ * μ * r ≤ time g j - time g i := by
      intro k hk hgood
      set z := zc r M (u k) with hz
      simp only [hbad, mem_union, not_or] at hgood
      obtain ⟨⟨hgr, hbs⟩, -⟩ := hgood
      have dense := dense_of_Grid12 hμ L (not_not.1 hgr)
      have nb : ¬ BadW E μ δ r z (near' a.1 z μ r) := fun h => hbs (bsin z a h)
      have cz : dist (curve g (s k)) z ≤ r := by
        have h1 := cell_close σ0 (curve g (s k))
        have h2 : dist (gp σ 0 (u k)) z = r / 2 := by
          rw [hz, zc, ← hσ, dist_eq_norm, sub_add_cancel_left, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
        have h3 := dist_triangle (curve g (s k)) (gp σ 0 (u k)) z
        have h4 : 4 * σ ≤ r := by
          have : (48 : ℝ) ≤ M := by
            have : 48 * μ ≤ μ * M := Mμ.trans (mul_le_mul_of_nonneg_right (by linarith) M0.le)
            rw [mul_comm] at this
            exact le_of_mul_le_mul_left this μ0
          rw [← Mσ]
          exact mul_le_mul_of_nonneg_right (by linarith) σ0.le
        change dist _ (gp σ 0 (u k)) ≤ 2 * σ at h1
        linarith
      have step := sstep k hk
      have cz' : dist (curve g (s (k + 1))) z ≤ 2 * r := by
        have := dist_triangle (curve g (s (k + 1))) (curve g (s k)) z
        linarith [step.2]
      have edge : ∀ τ, 0 ≤ τ → τ ≤ T a → dist (curve g τ) z ≤ 2 * r →
          ∃ i, ∃ h : i + 1 < g.length, time g i ≤ τ ∧ τ ≤ time g (i + 1) ∧
            time g (i + 1) - time g i ≤ Dr r ∧ dist (curve g τ) (g[i]'(by omega)) ≤ Dr r ∧
            dist (curve g τ) (g[i + 1]) ≤ Dr r := by
        intro τ τ0 τL τz
        obtain ⟨i, hi, h1, h2, h3, h4⟩ := exists_edge g τ glen2 τ0 (glen.symm ▸ τL)
        have cp : curve g τ = poly g τ := by rw [curve, max_eq_left τ0]
        rw [← cp] at h4
        have E1 : E a.1 (g[i]'(by omega)) (g[i + 1]) := List.IsChain.getElem gc.chain i hi
        have short : dist (g[i]'(by omega)) (g[i + 1]) < Dr r := by
          refine short_of_seg hE D00 dense h4 ?_ E1
          have : 2 * (r : ℝ) ≤ 2 * μ * r := by linarith
          linarith
        have a1 : dist (curve g τ) (g[i + 1]) ≤ dist (g[i]'(by omega)) (g[i + 1]) :=
          mem_closedBall.1 ((convex_closedBall (g[i + 1]) _).segment_subset
            (mem_closedBall.2 le_rfl) (mem_closedBall_self dist_nonneg) h4)
        have a2 : dist (curve g τ) (g[i]'(by omega)) ≤ dist (g[i]'(by omega)) (g[i + 1]) := by
          exact mem_closedBall.1 ((convex_closedBall (g[i]'(by omega)) _).segment_subset
            (mem_closedBall_self dist_nonneg) (mem_closedBall'.2 le_rfl) h4)
        exact ⟨i, hi, h1, h2, by linarith, by linarith, by linarith⟩
      have sk := srange k hk.le
      have sk' := srange (k + 1) hk
      obtain ⟨i, hi, i1, i2, i3, -, i5⟩ := edge (s k) sk.1 sk.2 (by linarith)
      obtain ⟨j, hj, j1, j2, j3, j4, -⟩ := edge (s (k + 1)) sk'.1 sk'.2 cz'
      have jl : j < g.length := by omega
      have ti : time g (i + 1) ≤ s k + Dr r := by linarith
      have tj : s (k + 1) - Dr r ≤ time g j := by linarith
      have rD : 2 * Dr r < r := by linarith
      have ij : i + 1 ≤ j := by
        by_contra h
        have := time_mono g (i := j) (j := i + 1) (by omega) hi
        linarith [step.1]
      have di : dist (g[i + 1]) (curve g (s k)) ≤ Dr r := by rw [dist_comm]; exact i5
      have dj : dist (g[j]'jl) (curve g (s (k + 1))) ≤ Dr r := by rw [dist_comm]; exact j4
      have xz : dist (g[i + 1]) z ≤ 3 * r := by
        have := dist_triangle (g[i + 1]) (curve g (s k)) z
        linarith
      have yz : dist (g[j]'jl) z ≤ 3 * r := by
        have := dist_triangle (g[j]'jl) (curve g (s (k + 1))) z
        linarith
      have tl : time g j - time g (i + 1) ≤ s (k + 1) - s k := by linarith
      refine ⟨i + 1, j, hi, jl, ij, di, dj, xz, yz, tl, ?_⟩
      set l := (g.take (j + 1)).drop (i + 1) with hl
      have lj : j < (g.take (j + 1)).length := by rw [List.length_take]; omega
      have li : i + 1 < (g.take (j + 1)).length := by rw [List.length_take]; omega
      have len : pathLength l = time g j - time g (i + 1) := by
        have h := pathLength_split (g.take (j + 1)) (i + 1) li
        have e : time (g.take (j + 1)) (i + 1) = time g (i + 1) := by
          unfold time
          rw [List.take_take, min_eq_left (by omega)]
        rw [e] at h
        change time g j = time g (i + 1) + pathLength l at h
        linarith
      have h3 : l.head? = some (g[i + 1]) := by
        rw [hl, drop_head _ _ li, List.getElem_take]
      have h4 : l.getLast? = some (g[j]'jl) := by
        rw [hl, drop_last _ _ li, take_last g j jl]
      have := lower_of_good hE hμ δ0.le nb ((gc.chain.take (j + 1)).drop (i + 1))
        (fun v hv => gc.mem v (List.mem_of_mem_take (List.mem_of_mem_drop hv))) h3 h4 xz yz
      rw [len] at this
      exact this
    -- the lengths of the pieces
    have hsum : μ * ((N : ℝ) - Bk.card) * (r - (2 * Dr r + δ * r)) + Bk.card * r ≤ T a := by
      have each : ∀ k ∈ Finset.range N,
          (if k ∈ Bk then (r : ℝ) else μ * (r - (2 * Dr r + δ * r))) ≤ s (k + 1) - s k := by
        intro k hk
        have hk' := Finset.mem_range.1 hk
        split_ifs with h
        · linarith [(sstep k hk').1]
        have gk : a ∉ bad (u k) := fun h' => h (Finset.mem_filter.2 ⟨hk, h'⟩)
        obtain ⟨i, j, hi, hj, -, di, dj, -, -, tl, low⟩ := piece k hk' gk
        have d : (r : ℝ) - 2 * Dr r ≤ dist g[i] g[j] := by
          have h1 := dist_triangle4 (curve g (s (k + 1))) g[j] g[i] (curve g (s k))
          rw [(sstep k hk').2, dist_comm (curve g (s (k + 1))) g[j], dist_comm g[j] g[i]] at h1
          linarith
        have := mul_le_mul_of_nonneg_left d μ0.le
        have e : μ * (r - (2 * Dr r + δ * r)) = μ * (r - 2 * Dr r) - δ * μ * r := by ring
        linarith
      have h := Finset.sum_le_sum each
      rw [Finset.sum_range_sub, s00, sub_zero, Finset.sum_ite, Finset.sum_const,
        Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at h
      have f1 : (Finset.range N).filter (fun k => k ∈ Bk) = Bk := by
        rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (Finset.filter_subset _ _)]
      have f2 : (((Finset.range N).filter fun k => k ∉ Bk).card : ℝ) = N - Bk.card := by
        have := Finset.card_filter_add_card_filter_not (s := Finset.range N) (fun k => k ∈ Bk)
        rw [f1, Finset.card_range] at this
        have : ((Bk.card : ℕ) : ℝ)
            + (((Finset.range N).filter fun k => k ∉ Bk).card : ℝ) = N := by exact_mod_cast this
        linarith
      rw [f1, f2] at h
      have e : μ * ((N : ℝ) - Bk.card) * (r - (2 * Dr r + δ * r))
          = (N - Bk.card) * (μ * (r - (2 * Dr r + δ * r))) := by ring
      linarith [sN.2]
    set c' : ℕ → ℂ := fun k => curve g (s (k + 1)) - curve g (s k) with hc'
    have cn : ∀ k < N, ‖c' k‖ = r := fun k hk => by
      rw [hc', ← dist_eq_norm]; exact (sstep k hk).2
    set X : ℝ := n - 2 * ℓ with hX
    have Xn : (n : ℝ) / 2 ≤ X := by linarith
    have fwd : X / (2 * r) ≤ (((Finset.range N \ Bk).filter
        fun k => r - (c' k).re ≤ r / (M : ℝ) ^ 2).card : ℝ) := by
      have hre : X - 3 * r ≤ ∑ k ∈ Finset.range N, (c' k).re := by
        have e : ∑ k ∈ Finset.range N, (c' k).re
            = (curve g (s N)).re - (curve g (s 0)).re := by
          rw [← Finset.sum_range_sub (fun k => (curve g (s k)).re)]
          exact Finset.sum_congr rfl fun k _ => Complex.sub_re _ _
        rw [e, s00, γ0]
        linarith
      have hL : T a ≤ μ * X * (1 + 2 * δ') := by
        refine Ta.trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ μ0.le
        have h1 : ℓ * (1 + 2 * δ') ≤ ℓ * 2 := mul_le_mul_of_nonneg_left (by linarith) ℓ0
        have e : X * (1 + 2 * δ') = n + 2 * (δ' * n) - 2 * (ℓ * (1 + 2 * δ')) := by
          rw [hX]; ring
        linarith
      refine count_good (n := N) (c := c') (B := Bk) (X := X) (r := r) (μ := μ) (L := T a)
        (a := 2 * Dr r + δ * r) (ε := ε) (δ := 2 * δ') (M := M) hμ (by linarith) r0
        (fun k hk => (cn k hk).le) hre hL (Finset.filter_subset _ _) BkN hsum
        (add_nonneg (mul_nonneg zero_le_two D00.le) (mul_nonneg δ0.le r0.le))
        ε0.le (by positivity) ?_ ?_
      · have e : (2 * Dr r + δ * r) / r = 2 * Dr r / r + δ := by
          rw [add_div, mul_div_cancel_right₀ _ r0.ne']
        have e2 : 1 / (100 * (M : ℝ) ^ 2) = 4 * ε := by rw [hε]; field_simp; ring
        rw [e, e2, hδ']
        linarith
      · linarith
    -- the chosen places
    set Fw := (Finset.range N \ Bk).filter fun k => r - (c' k).re ≤ r / (M : ℝ) ^ 2 with hFw
    set Ch : Finset ℕ := Fw.filter fun k =>
      Rn ≤ ‖zc r M (u k)‖ ∧ Rn ≤ ‖zc r M (u k) - t‖ with hCh
    have FwN : ∀ k ∈ Fw, k < N ∧ a ∉ bad (u k) ∧ r - (c' k).re ≤ r / (M : ℝ) ^ 2 := by
      intro k hk
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
      obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 h1
      exact ⟨Finset.mem_range.1 h3, fun h => h4 (Finset.mem_filter.2 ⟨h3, h⟩), h2⟩
    have Chcard : (n : ℝ) / (8 * r) ≤ Ch.card := by
      set Kc : ℕ := ⌈(Rn + 2 * r) / σ⌉₊ + 1 with hKc
      set o : ℤ × ℤ := (⌊(n : ℝ) / σ⌋, 0) with ho
      set W : Finset (ℤ × ℤ) := box Kc ∪ (box Kc).image (fun d => o + d) with hW
      have Rn0 : 0 ≤ Rn := by positivity
      have Kc1 : (Rn + 2 * r) / σ ≤ Kc := by
        rw [hKc]; push_cast
        linarith [Nat.le_ceil ((Rn + 2 * r) / σ)]
      have sub : Fw \ Ch ⊆ Fw.filter fun k => u k ∈ W := by
        intro k hk
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hk
        refine Finset.mem_filter.2 ⟨h1, ?_⟩
        have h3 : ¬ (Rn ≤ ‖zc r M (u k)‖ ∧ Rn ≤ ‖zc r M (u k) - t‖) := fun h =>
          h2 (Finset.mem_filter.2 ⟨h1, h⟩)
        have d3 : dist (gp σ 0 (u k)) (zc r M (u k)) = r / 2 := by
          rw [zc, ← hσ, dist_eq_norm, sub_add_cancel_left, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
        rw [not_and_or, not_le, not_le] at h3
        rcases h3 with h | h
        · refine Finset.mem_union_left _ ?_
          rw [← dist_zero_right] at h
          have d : dist (gp σ 0 (u k)) (gp σ 0 0) ≤ Rn + 2 * r := by
            have e : gp σ 0 0 = 0 := by
              refine Complex.ext ?_ ?_ <;> simp [gp]
            rw [e]
            have := dist_triangle (gp σ 0 (u k)) (zc r M (u k)) 0
            linarith
          have sd := sub_dist σ (u k) 0 σ0.le
          simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at sd
          exact Finset.mem_product.2 ⟨int_le_of_mul σ0 (sd.1.trans d) Kc1,
            int_le_of_mul σ0 (sd.2.trans d) Kc1⟩
        · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨u k - o, ?_,
            add_sub_cancel _ _⟩)
          rw [← dist_eq_norm] at h
          have d : dist (gp σ 0 (u k)) (gp σ 0 o) ≤ Rn + 2 * r := by
            have h1' := dist_triangle4 (gp σ 0 (u k)) (zc r M (u k)) t (gp σ 0 o)
            have h2' : dist t (gp σ 0 o) ≤ σ := by
              have e : t - gp σ 0 o = (((n : ℝ) - σ * ⌊(n : ℝ) / σ⌋ : ℝ) : ℂ) := by
                refine Complex.ext ?_ ?_ <;> simp [gp, ho, ht]
              rw [dist_eq_norm, e, Complex.norm_real, Real.norm_eq_abs]
              exact floor_close σ0
            linarith
          have sd := sub_dist σ (u k) o σ0.le
          exact Finset.mem_product.2 ⟨int_le_of_mul σ0 (sd.1.trans d) Kc1,
            int_le_of_mul σ0 (sd.2.trans d) Kc1⟩
      have few : (Fw \ Ch).card ≤ 2 * (2 * Kc + 1) ^ 2 := by
        refine (Finset.card_le_card sub).trans ?_
        have h1 : (Fw.filter fun k => u k ∈ W).card ≤ W.card := by
          refine Finset.card_le_card_of_injOn u (fun k hk => (Finset.mem_filter.1 hk).2)
            fun j hj k hk h => ?_
          exact uinj j (FwN j (Finset.mem_filter.1 hj).1).1 k
            (FwN k (Finset.mem_filter.1 hk).1).1 h
        refine h1.trans ((Finset.card_union_le _ _).trans ?_)
        have := Finset.card_image_le (s := box Kc) (f := fun d => o + d)
        rw [card_box] at this ⊢
        omega
      have fewR : ((Fw \ Ch).card : ℝ) ≤ n / (8 * r) := by
        have h1 : ((Fw \ Ch).card : ℝ) ≤ 2 * (2 * Kc + 1) ^ 2 := by exact_mod_cast few
        have h2 : (Kc : ℝ) ≤ (Rn + 2 * r) / σ + 2 := by
          rw [hKc]; push_cast
          linarith [(Nat.ceil_lt_add_one (show 0 ≤ (Rn + 2 * r) / σ by positivity)).le]
        have h3 : (Rn + 2 * r) / σ ≤ M * ℓ + 32 * M := by
          rw [div_le_iff₀ σ0]
          have e : (M * ℓ + 32 * M) * σ = ℓ * r + 32 * r := by rw [← Mσ]; ring
          rw [e, hRn]
          have := le_mul_of_one_le_right ℓ0 r1
          linarith
        have h4 : (2 * (Kc : ℝ) + 1) ≤ 81 * M * ℓ := by
          have h5 : (M : ℝ) ≤ M * ℓ := le_mul_of_one_le_right M0.le l1
          linarith
        have h6 : 2 * (2 * (Kc : ℝ) + 1) ^ 2 ≤ 14000 * M ^ 2 * ℓ ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) h4 2
          have e : (81 * M * ℓ) ^ 2 = 6561 * ((M : ℝ) ^ 2 * ℓ ^ 2) := by ring
          have : 0 ≤ (M : ℝ) ^ 2 * ℓ ^ 2 := by positivity
          linarith
        refine h1.trans (h6.trans ?_)
        rw [le_div_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left l2 (show (0 : ℝ) ≤ 112000 * M ^ 2 * r by positivity)
        have e : (112000 * M ^ 2 * r : ℝ) * (1 / (112000 * M ^ 2 * r) * n) = n := by field_simp
        linarith
      have tot : (Fw.card : ℝ) = (Fw \ Ch).card + Ch.card := by
        exact_mod_cast (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _ : Ch ⊆ Fw)).symm
      have h1 : (n : ℝ) / (4 * r) ≤ Fw.card := by
        refine le_trans ?_ fwd
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_right Xn (show (0 : ℝ) ≤ 4 * r by positivity)
        linarith
      have e : (n : ℝ) / (4 * r) = n / (8 * r) + n / (8 * r) := by field_simp; ring
      linarith
    have chosen : ∀ k ∈ Ch, u k ∈ Z ∧ I (u k) a ≤ -(p * ((μ - 1) * r / 8)) := by
      intro k hk
      obtain ⟨hkF, far⟩ := Finset.mem_filter.1 hk
      obtain ⟨hkN, hgood, hfw⟩ := FwN k hkF
      set z := zc r M (u k) with hz
      have uZ : u k ∈ Z := by
        refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ?_, far⟩
        have sk := srange k hkN.le
        have nγ : ‖curve g (s k)‖ ≤ 3 * μ * n := by
          have h1 := dist_curve_le g 0 (s k)
          rw [γ0, zero_sub, abs_neg, abs_of_nonneg sk.1] at h1
          have h2 := dist_triangle (curve g (s k)) s0 0
          rw [dist_comm _ s0, dist_zero_right, dist_zero_right] at h2
          have h3 : (n : ℝ) ≤ μ * n := le_mul_of_one_le_left n0.le hμ
          linarith [sk.2]
        have imγ : |(curve g (s k)).im| ≤ (n : ℝ) ^ (9 / 10 : ℝ) := by
          obtain ⟨i, hi, -, -, -, h4⟩ := exists_edge g (s k) glen2 sk.1 (glen.symm ▸ sk.2)
          have cp : curve g (s k) = poly g (s k) := by rw [curve, max_eq_left sk.1]
          rw [← cp] at h4
          have cv : Convex ℝ {w : ℂ | |w.im| ≤ (n : ℝ) ^ (9 / 10 : ℝ)} := by
            have e : {w : ℂ | |w.im| ≤ (n : ℝ) ^ (9 / 10 : ℝ)}
                = Complex.imLm ⁻¹' Icc (-(n : ℝ) ^ (9 / 10 : ℝ)) ((n : ℝ) ^ (9 / 10 : ℝ)) := by
              ext w
              simp [abs_le]
            rw [e]
            exact (convex_Icc _ _).linear_preimage _
          exact cv.segment_subset (im _ (List.getElem_mem _)) (im _ (List.getElem_mem _)) h4
        have f1 := floor_close (x := (curve g (s k)).re) σ0
        have f2 := floor_close (x := (curve g (s k)).im) σ0
        have one : ∀ (x : ℝ) (m : ℤ), |x - σ * m| ≤ σ → σ * |(m : ℝ)| ≤ |x| + σ := by
          intro x m h
          have h1 := abs_sub_abs_le_abs_sub (σ * m) x
          rw [abs_sub_comm] at h1
          rw [abs_mul, abs_of_pos σ0] at h1
          linarith
        have σn : σ ≤ μ * n := by
          have h1 : (n : ℝ) ≤ μ * n := le_mul_of_one_le_left n0.le hμ
          linarith
        constructor
        · refine int_le_of_mul (x := 4 * μ * n) σ0 ?_ (Nat.le_ceil _)
          have := one _ _ f1
          have := (Complex.abs_re_le_norm _).trans nγ
          change σ * |((⌊(curve g (s k)).re / σ⌋ : ℤ) : ℝ)| ≤ _
          linarith
        · refine int_le_of_mul (x := 3 * (n : ℝ) ^ (9 / 10 : ℝ)) σ0 ?_ (Nat.le_ceil _)
          have := one _ _ f2
          have : σ ≤ (n : ℝ) ^ (9 / 10 : ℝ) := le_trans (by linarith) nr
          change σ * |((⌊(curve g (s k)).im / σ⌋ : ℤ) : ℝ)| ≤ _
          linarith
      refine ⟨uZ, ?_⟩
      obtain ⟨i, j, hi, hj, ij, di, dj, xz, yz, -, low⟩ := piece k hkN hgood
      have hg' := hgood
      simp only [hbad, mem_union, not_or] at hg'
      obtain ⟨⟨hgr, hbs⟩, hν'⟩ := hg'
      have dense := dense_of_Grid12 hμ L (not_not.1 hgr)
      have nb : ¬ BadW E μ δ r z (near' a.1 z μ r) := fun h => hbs (bsin z a h)
      have νp : ν z a ≤ p / 2 := not_lt.1 hν'
      -- the change of the length
      have gain : ∀ b : Law.Config, swap (U (u k)) (b, a) ∈ G (u k) →
          T (swap (U (u k)) (b, a)) - T a ≤ -((μ - 1) * r / 4) := by
        intro b hb
        obtain ⟨h, S, ns, nt, le⟩ := redraw (u k) uZ b hb
        change Site E a.1 _ z r _ _ _ h at S
        change ¬ Close z r (Dr r) s0 at ns
        change ¬ Close z r (Dr r) t0 at nt
        have pz : ∀ m ≤ 2 * r, dist (place z r m) z ≤ 10 * r := fun m hm =>
          (dist_place_centre z hm).trans (by linarith)
        obtain ⟨u1, u1a, -, u1d⟩ := S.dense (place z r 0) (pz 0 (by omega))
        obtain ⟨u2, u2a, -, u2d⟩ := S.dense (place z r (2 * r)) (pz _ le_rfl)
        have u1z : dist u1 z ≤ 3 * r := by
          have := dist_triangle u1 (place z r 0) z
          have := dist_place_centre z (show 0 ≤ 2 * r by omega)
          linarith
        have u2z : dist u2 z ≤ 3 * r := by
          have := dist_triangle u2 (place z r (2 * r)) z
          have := dist_place_centre z (le_refl (2 * r))
          linarith
        have xa : g[i] ∈ a.1 := gc.mem _ (List.getElem_mem _)
        have ya : g[j] ∈ a.1 := gc.mem _ (List.getElem_mem _)
        have afin : ∀ R : ℝ, (a.1 ∩ closedBall 0 R).Finite := fun R => a.2 R
        obtain ⟨l1, c1, m1, h1, e1, len1⟩ :=
          upper_of_good hE hμ δ2 L afin dense nb xa u1a xz u1z
        obtain ⟨l2, c2, m2, h2, e2, len2'⟩ :=
          upper_of_good hE hμ δ2 L afin dense nb ya u2a yz u2z
        -- the two routes to the ends of the highway
        obtain ⟨g1, k1, k2, k3, k4, k5⟩ := glue (gc.chain.take (i + 1)) c1
          ((take_head g i).trans ghead) (take_last g i hi) h1 e1
        have rev : (g.drop j).reverse.IsChain (E a.1) := by
          rw [List.isChain_reverse]
          exact (gc.chain.drop j).imp fun _ _ h => Rate.adj_symm hE h
        obtain ⟨g2, q1, q2, q3, q4, q5⟩ := glue rev c2
          (show (g.drop j).reverse.head? = some t0 by
            rw [List.head?_reverse, drop_last g j hj]; exact glast)
          (show (g.drop j).reverse.getLast? = some g[j] by
            rw [List.getLast?_reverse]; exact drop_head g j hj) h2 e2
        have close1 : Close z r (Dr r) u1 := ⟨0, by omega, by linarith⟩
        have close2 : Close z r (Dr r) u2 := ⟨2 * r, le_rfl, by linarith⟩
        have w1 : ∀ v ∈ g1, v ∈ a.1 := fun v hv => (k2 v hv).elim
          (fun h => gc.mem v (List.mem_of_mem_take h)) (m1 v)
        have w2 : ∀ v ∈ g2, v ∈ a.1 := fun v hv => (q2 v hv).elim
          (fun h => gc.mem v (List.mem_of_mem_drop (List.mem_reverse.1 h))) (m2 v)
        obtain ⟨l, t1, t2, t3, t4, t5⟩ :=
          S.through k1 w1 k3 k4 q1 w2 q3 q4 ns close1 nt close2
        have Tle := le l t1 t2 t3 t4
        have sp := pathLength_split g j hj
        rw [Rate.pathLength_reverse] at q5
        change pathLength g1 = time g i + pathLength l1 at k5
        have pp : place z r 0 = z - ((r / 2 : ℝ) : ℂ) := by
          unfold place; push_cast; ring
        have pp2 : place z r (2 * r) = z + ((r / 2 : ℝ) : ℂ) := by
          unfold place; push_cast; ring
        have d12 : dist (place z r 0) (place z r (2 * r)) = r := by
          rw [dist_place]
          push_cast
          rw [show (0 : ℝ) - 2 * r = -(2 * r) by ring, abs_neg, abs_of_nonneg (by positivity)]
          ring
        have u12 : dist u1 u2 ≤ r + Dr r / 2 := by
          have := dist_triangle4 u1 (place z r 0) (place z r (2 * r)) u2
          rw [dist_comm (place z r (2 * r))] at this
          linarith
        have u12' : (r : ℝ) - Dr r / 2 ≤ dist u1 u2 := by
          have := dist_triangle4 (place z r 0) u1 u2 (place z r (2 * r))
          rw [dist_comm (place z r 0) u1] at this
          linarith
        -- the positions of the ends of the piece
        have center : dist (curve g (s k)) (place z r 0) ≤ 2 * σ := by
          have e : place z r 0 = gp σ 0 (u k) := by
            rw [pp, hz, zc, ← hσ, add_sub_cancel_right]
          rw [e]
          exact cell_close σ0 _
        have forward : dist (c' k) (r : ℂ) ≤ 2 * σ := by
          have nk := cn k hkN
          have sqn : ‖c' k - r‖ ^ 2 = 2 * r * (r - (c' k).re) := by
            have h1 : ‖c' k‖ ^ 2 = r ^ 2 := by rw [nk]
            rw [Complex.sq_norm, Complex.normSq_apply] at h1 ⊢
            simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
              sub_zero]
            linear_combination h1
          have h2 : ‖c' k - r‖ ^ 2 ≤ (2 * σ) ^ 2 := by
            rw [sqn]
            have h3 := mul_le_mul_of_nonneg_left hfw (show (0 : ℝ) ≤ 2 * r by positivity)
            have e : 2 * (r : ℝ) * (r / (M : ℝ) ^ 2) = 2 * σ ^ 2 := by
              rw [hσ]; field_simp
            have := sq_nonneg σ
            rw [e] at h3
            nlinarith only [h3, this]
          rw [dist_eq_norm]
          exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
        have center2 : dist (curve g (s (k + 1))) (place z r (2 * r)) ≤ 4 * σ := by
          have e : curve g (s (k + 1)) - place z r (2 * r)
              = (curve g (s k) - place z r 0) + (c' k - r) := by
            rw [pp, pp2, hc']
            push_cast
            ring
          rw [dist_eq_norm, e]
          refine (norm_add_le _ _).trans ?_
          rw [← dist_eq_norm, ← dist_eq_norm]
          linarith
        have x1 : dist g[i] u1 ≤ Dr r + 2 * σ + Dr r / 4 := by
          have := dist_triangle4 g[i] (curve g (s k)) (place z r 0) u1
          rw [dist_comm (place z r 0) u1] at this
          linarith
        have y2 : dist g[j] u2 ≤ Dr r + 4 * σ + Dr r / 4 := by
          have := dist_triangle4 g[j] (curve g (s (k + 1))) (place z r (2 * r)) u2
          rw [dist_comm (place z r (2 * r)) u2] at this
          linarith
        have xy : dist u1 u2 - dist g[i] u1 - dist g[j] u2 ≤ dist g[i] g[j] := by
          have := dist_triangle4 u1 g[i] g[j] u2
          rw [dist_comm u1 g[i]] at this
          linarith
        have m1' := mul_le_mul_of_nonneg_left (add_le_add x1 y2) μ0.le
        have m2' := mul_le_mul_of_nonneg_left xy μ0.le
        have m3 := mul_le_mul_of_nonneg_left u12' μ0.le
        have m4 : 3 * μ * δ * r ≤ (μ - 1) / 4 * r := mul_le_mul_of_nonneg_right δμ r0.le
        have m5 : 0 ≤ μ * Dr r := mul_nonneg μ0.le D00.le
        change _ ≤ pathLength g1 + pathLength g2 + dist u1 u2 + 12 * Dr r + 1
          + 12 * Dr r * Nr r at t5
        have hloss : loss r = 1 + 12 * Dr r + 12 * Dr r * Nr r := rfl
        change pathLength g = time g j + pathLength (g.drop j) at sp
        linear_combination (norm := (ring_nf; linarith)) 0
      have := (Ile (u k) uZ _ gain).trans (show share Q (U (u k)) (G (u k)) a
          * -((μ - 1) * r / 4) ≤ -(p * ((μ - 1) * r / 8)) by
        have h1 := shS z a
        change share Q (U (u k)) (G (u k)) a + ν z a = p at h1
        have h2 : p / 2 ≤ share Q (U (u k)) (G (u k)) a := by linarith
        have h3 : 0 ≤ (μ - 1) * r / 4 := by positivity
        have := mul_le_mul_of_nonneg_right h2 h3
        linarith)
      exact this
    -- the sum
    have inj : Set.InjOn u Ch := fun j hj k hk h =>
      uinj j (FwN j (Finset.mem_filter.1 hj).1).1 k (FwN k (Finset.mem_filter.1 hk).1).1 h
    have total := sumle (Ch.image u)
      (fun q hq => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hq
        exact (chosen k hk).1)
      (fun q hq => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hq
        exact (chosen k hk).2)
    rw [Finset.card_image_of_injOn inj] at total
    refine total.trans ?_
    have cl : (Cl.card : ℝ) ≤ CM * n / r := by
      refine count.trans ?_
      have h1 : T a / r + 1 ≤ 3 * μ * n / r := by
        rw [div_add_one r0.ne']
        refine div_le_div_of_nonneg_right ?_ r0.le
        have : (n : ℝ) ≤ μ * n := le_mul_of_one_le_left n0.le hμ
        linarith
      have := mul_le_mul_of_nonneg_right h1 C10.le
      refine this.trans_eq ?_
      rw [hCM]; ring
    have t1 := mul_le_mul_of_nonneg_left cl (mul_nonneg p0.le loss0)
    have t2 := mul_le_mul_of_nonneg_left Chcard
      (show 0 ≤ p * ((μ - 1) * r / 8) from mul_nonneg p0.le (by positivity))
    have t3 : p * loss r * (CM * n / r) ≤ p * n * c0 := by
      have e : p * loss r * (CM * n / r) = p * n * (loss r / r * CM) := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := mul_le_mul_of_nonneg_right hloss CM0.le
      rwa [div_mul_cancel₀ _ CM0.ne'] at this
    have t4 : p * ((μ - 1) * r / 8) * (n / (8 * r)) = 2 * (p * n * c0) := by
      rw [hc0]; field_simp; ring
    linarith
  -- integrating
  have Bint : Integrable B Q := by
    have i1 : Integrable (fun a => p * loss r * C1 * (T a / r + 1)) Q :=
      ((iT.div_const _).add (integrable_const 1)).const_mul _
    have : B = fun a => Bs.indicator (fun a => p * loss r * C1 * (T a / r + 1)) a
        + Bsᶜ.indicator (fun _ => -(p * c0 * n)) a := by
      funext a
      rw [hBdef]
      dsimp only
      split_ifs with h
      · rw [indicator_of_mem h, indicator_of_notMem (by simpa using h), add_zero]
      · rw [indicator_of_notMem h, indicator_of_mem (by simpa using h), zero_add]
    rw [this]
    exact (i1.indicator Bsm).add ((integrable_const _).indicator Bsm.compl)
  have TB : ∫ a in Bs, T a ∂Q ≤ 3 * C2 * n * b + n / 3 := by
    set lam : ℝ := 3 * C2 * n with hlam
    have lam0 : 0 < lam := by positivity
    have le : ∀ a, T a ≤ lam + T a ^ 2 / lam := by
      intro a
      have e : lam + T a ^ 2 / lam - T a = ((T a - lam / 2) ^ 2 + 3 / 4 * lam ^ 2) / lam := by
        field_simp
        ring
      have : 0 ≤ ((T a - lam / 2) ^ 2 + 3 / 4 * lam ^ 2) / lam := by positivity
      linarith
    have i1 : Integrable (fun a => T a ^ 2 / lam) Q := iT2.div_const _
    refine (setIntegral_mono_on iT.integrableOn ((integrable_const lam).add i1).integrableOn Bsm
      fun a _ => le a).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const lam).integrableOn i1.integrableOn, setIntegral_const,
      smul_eq_mul, ← hb, mul_comm b]
    refine add_le_add le_rfl ?_
    refine (setIntegral_le_integral i1 (ae_of_all _ fun a => by positivity)).trans ?_
    rw [integral_div]
    refine (div_le_div_of_nonneg_right T2 lam0.le).trans_eq ?_
    rw [hlam]; field_simp
  have intB : ∫ a, B a ∂Q ≤ -(p * c0 * n / 2) := by
    have e : ∫ a, B a ∂Q = p * loss r * C1 * ((∫ a in Bs, T a ∂Q) / r + b)
        - p * c0 * n * (1 - b) := by
      have h1 : ∫ a in Bs, B a ∂Q = p * loss r * C1 * ((∫ a in Bs, T a ∂Q) / r + b) := by
        have : ∫ a in Bs, B a ∂Q = ∫ a in Bs, p * loss r * C1 * (T a / r + 1) ∂Q :=
          setIntegral_congr_fun Bsm fun a ha => if_pos ha
        rw [this, integral_const_mul, integral_add (iT.div_const _).integrableOn
          (integrable_const 1).integrableOn, integral_div, setIntegral_const, smul_eq_mul,
          mul_one, ← hb]
      have h2 : ∫ a in Bsᶜ, B a ∂Q = -(p * c0 * n * (1 - b)) := by
        have : ∫ a in Bsᶜ, B a ∂Q = ∫ _ in Bsᶜ, -(p * c0 * n) ∂Q :=
          setIntegral_congr_fun Bsm.compl fun a ha => if_neg ha
        rw [this, setIntegral_const, smul_eq_mul, probReal_compl_eq_one_sub Bsm, ← hb]
        ring
      rw [← integral_add_compl Bsm Bint, h1, h2]
      ring
    rw [e]
    have lr : p * loss r * C1 ≤ p * c0 * r / (3 * μ) := by
      have h1 := mul_le_mul_of_nonneg_right hloss (show 0 ≤ p * C1 * r by positivity)
      have e1 : loss r / r * (p * C1 * r) = p * loss r * C1 := by field_simp
      have e2 : c0 / CM * (p * C1 * r) = p * c0 * r / (3 * μ) := by
        rw [hCM]; field_simp
      linarith
    set J' : ℝ := ∫ a in Bs, T a ∂Q with hJ'
    have J0 : 0 ≤ J' := setIntegral_nonneg Bsm fun a _ => T0 a
    have s0' : 0 ≤ J' / r + b := add_nonneg (div_nonneg J0 r0.le) b0
    have h1 := mul_le_mul_of_nonneg_right lr s0'
    have e2 : p * c0 * r / (3 * μ) * (J' / r + b) = p * c0 * ((J' + r * b) / (3 * μ)) := by
      field_simp
    have h2 : (J' + r * b) / (3 * μ) ≤ (J' + n * b) / 3 := by
      have rn : (r : ℝ) * b ≤ n * b := mul_le_mul_of_nonneg_right (by linarith) b0
      have nb0 : 0 ≤ (n : ℝ) * b := mul_nonneg n0.le b0
      refine (div_le_div_of_nonneg_right (add_le_add le_rfl rn) (by positivity)).trans ?_
      exact div_le_div_of_nonneg_left (add_nonneg J0 nb0) (by norm_num) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ p * c0 by positivity)
    have h4 : (J' + n * b) / 3 - n * (1 - b) ≤ -(n / 2) := by
      have bc : (C2 + 2) * b ≤ 5 / 32 := by
        have := mul_le_mul_of_nonneg_left bη (show 0 ≤ C2 + 2 by linarith)
        have e : (C2 + 2) * (5 * η) = 5 / 32 := by rw [hη]; field_simp
        linarith
      have := mul_le_mul_of_nonneg_left bc n0.le
      have nb0 : 0 ≤ (n : ℝ) * b := mul_nonneg n0.le b0
      have TB' : J' ≤ 3 * C2 * n * b + n / 3 := TB
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ p * c0 by positivity)
    linarith
  -- the covariances
  set S : Law.Config → ℝ := fun a => ∑ k ∈ Z, F a * resid Q (U k) (G k) a with hS
  have rm : ∀ k, Measurable (resid Q (U k) (G k)) := fun k => measurable_resid hQ (Um k) (Gm k)
  have rb : ∀ k a, ‖resid Q (U k) (G k) a‖ ≤ 1 := fun k a => by
    rw [Real.norm_eq_abs]; exact abs_resid hQ (Um k) (Gm k) a
  have Sm : Measurable S := Finset.measurable_sum _ fun k _ => Fm.mul (rm k)
  have LpS : MemLp S 2 Q := by
    refine MemLp.of_bound Sm.aestronglyMeasurable (Z.card : ℝ) (ae_of_all _ fun a => ?_)
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 fun k _ => ?_).trans_eq (by simp)
    rw [norm_mul]
    exact mul_le_one₀ (Fb a) (norm_nonneg _) (rb k a)
  have iFr : ∀ k, Integrable (fun a => F a * resid Q (U k) (G k) a) Q := fun k =>
    ((integrable_const (1 : ℝ)).indicator Endsm).mul_bdd (rm k).aestronglyMeasurable
      (ae_of_all _ (rb k))
  have S0 : ∫ a, S a ∂Q = 0 := by
    rw [hS, integral_finsetSum _ fun k _ => iFr k]
    refine Finset.sum_eq_zero fun k hk => ?_
    refine integral_resid_mul hQ (Um k) (Gm k) ((integrable_const (1 : ℝ)).indicator Endsm)
      (B := ball 0 ℓ ∪ ball t ℓ) (fun V W e => ?_) (disjoint_left.2 fun v hv hvU => ?_)
    · have h1 := dep_inter (subset_union_left : ball (0 : ℂ) ℓ ⊆ ball 0 ℓ ∪ ball t ℓ) e
      have h2 := dep_inter (subset_union_right : ball t ℓ ⊆ ball 0 ℓ ∪ ball t ℓ) e
      have : (V ∈ Ends) = (W ∈ Ends) := by
        change (_ ∧ _) = (_ ∧ _)
        rw [h1, h2]
      change Ends.indicator (fun _ => (1 : ℝ)) V = Ends.indicator (fun _ => (1 : ℝ)) W
      simp only [indicator_apply, this]
    · have := farU k hk v hvU
      rcases hv with hv | hv
      · rw [mem_ball, dist_comm] at hv
        linarith [this.1]
      · rw [mem_ball, dist_comm] at hv
        linarith [this.2]
  have covS : ∫ a, T a * S a ∂Q = ∫ a, ∑ k ∈ Z, F a * I k a ∂Q := by
    have i : ∀ k ∈ Z, Integrable (fun a => T a * F a * resid Q (U k) (G k) a) Q := fun k _ =>
      FT.mul_bdd (rm k).aestronglyMeasurable (ae_of_all _ (rb k))
    have e : ∀ a, T a * S a = ∑ k ∈ Z, T a * F a * resid Q (U k) (G k) a := fun a => by
      rw [hS]
      dsimp only
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [integral_congr_ae (ae_of_all _ e), integral_finsetSum _ i,
      integral_finsetSum _ fun k hk => (cov k hk).1]
    exact Finset.sum_congr rfl fun k hk => (cov k hk).2
  have neg : ∫ a, T a * S a ∂Q ≤ -(p * c0 * n / 2) := by
    rw [covS]
    exact (integral_mono_ae (integrable_finsetSum _ fun k hk => (cov k hk).1) Bint main).trans intB
  -- the second moment of the sum
  have S2 : ∫ a, S a ^ 2 ∂Q ≤ Z.card * (60 * M + 1) ^ 2 := by
    have irr : ∀ k l, Integrable (fun a => resid Q (U k) (G k) a * resid Q (U l) (G l) a) Q := by
      intro k l
      refine Integrable.of_bound ((rm k).mul (rm l)).aestronglyMeasurable 1
        (ae_of_all _ fun a => ?_)
      rw [norm_mul]
      exact mul_le_one₀ (rb k a) (norm_nonneg _) (rb l a)
    set S' : Law.Config → ℝ := fun a => ∑ k ∈ Z, resid Q (U k) (G k) a with hS'
    have e2 : ∀ a, S' a ^ 2
        = ∑ k ∈ Z, ∑ l ∈ Z, resid Q (U k) (G k) a * resid Q (U l) (G l) a := fun a => by
      rw [hS', pow_two, Finset.sum_mul_sum]
    have iS' : Integrable (fun a => S' a ^ 2) Q := by
      simp only [e2]
      exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => irr k l
    have le : ∀ a, S a ^ 2 ≤ S' a ^ 2 := by
      intro a
      have e : S a = F a * S' a := by rw [hS, hS']; dsimp only; rw [Finset.mul_sum]
      rw [e, mul_pow]
      refine mul_le_of_le_one_left (sq_nonneg _) ?_
      have := ind_le Ends a
      exact pow_le_one₀ this.1 this.2
    refine (integral_mono LpS.integrable_sq iS' le).trans ?_
    rw [integral_congr_ae (ae_of_all _ e2),
      integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => irr k l]
    have row : ∀ k ∈ Z, ∫ a, ∑ l ∈ Z, resid Q (U k) (G k) a * resid Q (U l) (G l) a ∂Q
        ≤ (60 * (M : ℝ) + 1) ^ 2 := by
      intro k _
      rw [integral_finsetSum _ fun l _ => irr k l]
      have each : ∀ l ∈ Z, ∫ a, resid Q (U k) (G k) a * resid Q (U l) (G l) a ∂Q
          ≤ if l ∈ (box (30 * M)).image (fun d => k + d) then (1 : ℝ) else 0 := by
        intro l _
        split_ifs with h
        · refine (integral_mono (irr k l) (integrable_const (1 : ℝ)) fun a => ?_).trans_eq
            (by simp)
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_one₀ (abs_resid hQ (Um k) (Gm k) a) (abs_nonneg _)
            (abs_resid hQ (Um l) (Gm l) a)
        refine le_of_eq ?_
        have far : 30 * (r : ℝ) ≤ dist (zc r M k) (zc r M l) := by
          rw [dist_zc]
          have sd := sub_dist σ k l σ0.le
          have e : σ * ((30 * M : ℕ) : ℝ) = 30 * r := by push_cast; rw [← Mσ]; ring
          rw [← e]
          by_contra hc'
          rw [not_le] at hc'
          refine h (Finset.mem_image.2 ⟨l - k, ?_, add_sub_cancel _ _⟩)
          have one : ∀ m m' : ℤ, σ * |((m - m' : ℤ) : ℝ)| < σ * ((30 * M : ℕ) : ℝ) →
              m' - m ∈ Finset.Icc (-((30 * M : ℕ) : ℤ)) (30 * M : ℕ) := by
            intro m m' hm
            have h1 := lt_of_mul_lt_mul_left hm σ0.le
            have h2 : |m - m'| < ((30 * M : ℕ) : ℤ) := by exact_mod_cast h1
            rw [abs_lt] at h2
            rw [Finset.mem_Icc]
            constructor <;> omega
          exact Finset.mem_product.2 ⟨one _ _ (sd.1.trans_lt hc'), one _ _ (sd.2.trans_lt hc')⟩
        refine integral_resid_mul hQ (Um l) (Gm l)
          (Integrable.of_bound (rm k).aestronglyMeasurable 1 (ae_of_all _ (rb k)))
          (B := closedBall (zc r M k) (20 * r))
          (dep_resid (dGz (zc r M k)) (corr (zc r M k)))
          (disjoint_left.2 fun v hv hvU => ?_)
        have h1 := mem_closedBall.1 hv
        have h2 := dist_centre_of_mem_corridor (show v ∈ corridor (zc r M l) r from hvU)
        have := dist_triangle (zc r M k) v (zc r M l)
        rw [dist_comm (zc r M k) v] at this
        linarith
      refine (Finset.sum_le_sum each).trans ?_
      rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h1 : (Z ∩ (box (30 * M)).image (fun d => k + d)).card ≤ (2 * (30 * M) + 1) ^ 2 := by
        refine (Finset.card_le_card Finset.inter_subset_right).trans
          (Finset.card_image_le.trans (card_box _).le)
      have e : (2 * (30 * M) + 1) ^ 2 = (60 * M + 1) ^ 2 := by ring
      rw [e] at h1
      exact_mod_cast h1
    refine (Finset.sum_le_card_nsmul _ _ _ row).trans_eq ?_
    rw [nsmul_eq_mul]
  have Zcard : (Z.card : ℝ) ≤ 99 * μ * M ^ 2 * (n : ℝ) ^ (19 / 10 : ℝ) := by
    have h1 : Z.card ≤ (2 * K1 + 1) * (2 * K2 + 1) := by
      refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
      rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
      congr 1 <;> omega
    have h2 : (Z.card : ℝ) ≤ (2 * K1 + 1) * (2 * K2 + 1) := by exact_mod_cast h1
    have n9' : 1 ≤ (n : ℝ) ^ (9 / 10 : ℝ) := Real.one_le_rpow n1 (by norm_num)
    have inv : ∀ x : ℝ, 0 ≤ x → x / σ ≤ M * x := by
      intro x hx
      rw [div_le_iff₀ σ0]
      have e : M * x * σ = x * r := by rw [← Mσ]; ring
      rw [e]
      exact le_mul_of_one_le_right hx r1
    have μn : 1 ≤ μ * n := one_le_mul_of_one_le_of_one_le hμ n1
    have a1 : (2 * (K1 : ℝ) + 1) ≤ 11 * M * (μ * n) := by
      have h3 : (K1 : ℝ) ≤ 4 * μ * n / σ + 1 :=
        (Nat.ceil_lt_add_one (div_nonneg (by positivity) σ0.le)).le
      have h4 := inv (4 * μ * n) (by positivity)
      have h5 : 1 ≤ M * (μ * n) := one_le_mul_of_one_le_of_one_le (by linarith) μn
      linarith
    have a2 : (2 * (K2 : ℝ) + 1) ≤ 9 * M * (n : ℝ) ^ (9 / 10 : ℝ) := by
      have h3 : (K2 : ℝ) ≤ 3 * (n : ℝ) ^ (9 / 10 : ℝ) / σ + 1 :=
        (Nat.ceil_lt_add_one (div_nonneg (by positivity) σ0.le)).le
      have h4 := inv (3 * (n : ℝ) ^ (9 / 10 : ℝ)) (by positivity)
      have h5 : 1 ≤ M * (n : ℝ) ^ (9 / 10 : ℝ) := one_le_mul_of_one_le_of_one_le (by linarith) n9'
      linarith
    refine h2.trans ((mul_le_mul a1 a2 (by positivity) (by positivity)).trans_eq ?_)
    have e : (n : ℝ) ^ (19 / 10 : ℝ) = n * (n : ℝ) ^ (9 / 10 : ℝ) := by
      rw [show (19 / 10 : ℝ) = 1 + 9 / 10 by norm_num, Real.rpow_add n0, Real.rpow_one]
    rw [e]; ring
  have CS := sq_integral_mul_le LpT LpS S0
  have var : variance T Q ≤ μ ^ 2 * ∫ a, (τ a - n) ^ 2 ∂Q := by
    have h1 : variance T Q = variance (fun a => T a - μ * n) Q :=
      (variance_sub_const Tm.aestronglyMeasurable _).symm
    have m : AEStronglyMeasurable (fun a => T a - μ * n) Q :=
      (Tm.sub_const _).aestronglyMeasurable
    rw [h1, ← integral_const_mul]
    refine (variance_le_expectation_sq m).trans (le_of_eq ?_)
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    change (T a - μ * n) ^ 2 = μ ^ 2 * (τ a - n) ^ 2
    rw [Tτ]; ring
  have qsq : ∫ a, (τ a - n) ^ 2 ∂Q ≤ 2 * q n ^ 2 := by
    have key : ∀ d : ℝ, Ch2.ExpBound Q (fun a => τ a - n) d → ∫ a, (τ a - n) ^ 2 ∂Q ≤ 2 * d ^ 2 :=
      fun d h => (integral_sq_le_of_expBound h).2
    have qe : q n = Ch2.expNorm Q (fun a => τ a - n) := rfl
    by_cases h0 : 0 < Ch2.expNorm Q (fun a => τ a - n)
    · rw [qe]
      exact key _ (eb.expBound_expNorm h0)
    have q0 : Ch2.expNorm Q (fun a => τ a - n) = 0 :=
      le_antisymm (not_lt.1 h0) Ch2.expNorm_nonneg
    rw [qe, q0, zero_pow two_ne_zero, mul_zero]
    refine le_of_forall_pos_le_add fun e he => ?_
    have se : 0 < Real.sqrt (e / 2) := Real.sqrt_pos.2 (by positivity)
    have ne : {d : ℝ | Ch2.ExpBound Q (fun a => τ a - n) d}.Nonempty := ⟨_, eb⟩
    obtain ⟨d, hd, hlt⟩ := exists_lt_of_csInf_lt ne
      (show sInf {d : ℝ | Ch2.ExpBound Q (fun a => τ a - n) d} < Real.sqrt (e / 2) by
        change Ch2.expNorm Q (fun a => τ a - n) < _
        rw [q0]; exact se)
    have h1 := key d hd
    have h2 := pow_le_pow_left₀ hd.pos.le hlt.le 2
    rw [Real.sq_sqrt (by positivity)] at h2
    linarith
  have q0 : 0 ≤ q n := Ch2.expNorm_nonneg
  have vq : variance T Q ≤ μ ^ 2 * (2 * q n ^ 2) :=
    var.trans (mul_le_mul_of_nonneg_left qsq (sq_nonneg _))
  have big2 : (p * c0 / 2) ^ 2 * n ^ 2
      ≤ μ ^ 2 * (2 * q n ^ 2) * (99 * μ * M ^ 2 * (60 * M + 1) ^ 2 * (n : ℝ) ^ (19 / 10 : ℝ)) := by
    have h1 : (p * c0 * n / 2) ^ 2 ≤ (∫ a, T a * S a ∂Q) ^ 2 := by
      have h2 : p * c0 * n / 2 ≤ -(∫ a, T a * S a ∂Q) := by linarith
      have := pow_le_pow_left₀ (by positivity) h2 2
      rwa [neg_sq] at this
    have h3 : ∫ a, S a ^ 2 ∂Q
        ≤ 99 * μ * M ^ 2 * (60 * M + 1) ^ 2 * (n : ℝ) ^ (19 / 10 : ℝ) := by
      refine S2.trans ((mul_le_mul_of_nonneg_right Zcard (sq_nonneg _)).trans_eq ?_)
      ring
    have e : (p * c0 / 2) ^ 2 * (n : ℝ) ^ 2 = (p * c0 * n / 2) ^ 2 := by ring
    rw [e]
    exact h1.trans (CS.trans (mul_le_mul vq h3 (integral_nonneg fun a => sq_nonneg _)
      (by positivity)))
  -- conclusion
  have n19 : (n : ℝ) ^ 2 = (n : ℝ) ^ (19 / 10 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add n0, ← Real.rpow_natCast]; norm_num
  have fin : c / (2 * μ ^ 2) * (n : ℝ) ^ (1 / 10 : ℝ) ≤ q n ^ 2 := by
    have P0 : 0 < (n : ℝ) ^ (19 / 10 : ℝ) := Real.rpow_pos_of_pos n0 _
    set D' : ℝ := 99 * μ * M ^ 2 * (60 * M + 1) ^ 2 with hD'
    have D'0 : 0 < D' := by positivity
    have h1 : (p * c0 / 2) ^ 2 * (n : ℝ) ^ (1 / 10 : ℝ) ≤ μ ^ 2 * (2 * q n ^ 2) * D' := by
      refine le_of_mul_le_mul_right ?_ P0
      have e1 : (p * c0 / 2) ^ 2 * (n : ℝ) ^ (1 / 10 : ℝ) * (n : ℝ) ^ (19 / 10 : ℝ)
          = (p * c0 / 2) ^ 2 * n ^ 2 := by rw [n19]; ring
      rw [e1]
      refine big2.trans_eq ?_
      ring
    have e : c / (2 * μ ^ 2) * (n : ℝ) ^ (1 / 10 : ℝ)
        = (p * c0 / 2) ^ 2 * (n : ℝ) ^ (1 / 10 : ℝ) / (2 * μ ^ 2 * D') := by
      rw [hc]; field_simp
    rw [e, div_le_iff₀ (by positivity)]
    refine h1.trans_eq ?_
    ring
  have e : (n : ℝ) ^ (1 / 20 : ℝ) = Real.sqrt ((n : ℝ) ^ (1 / 10 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul n0.le]
    norm_num
  rw [e, ← Real.sqrt_mul (div_nonneg c0'.le (by positivity))]
  exact Real.sqrt_le_iff.2 ⟨q0, fin⟩

/-- **Proposition 7.1.** -/
theorem exists_qdev_lower (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) :
    ∃ μ : ℝ, 1 < μ ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : Ω → Set ℂ), IsPoissonProcess P ω →
        Tendsto (fun n : ℕ => Ch2.qdev E μ P ω n / n) atTop (𝓝 0) ∧
        (∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, 1 ≤ s → s ≤ t →
          Rq (fun n : ℕ => Ch2.qdev E μ P ω n) (1 / 100) t
            ≤ C * (t / s) ^ (7 / 10 : ℝ) * Rq (fun n : ℕ => Ch2.qdev E μ P ω n) (1 / 100) s) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (1 / 20 : ℝ) ≤ Ch2.qdev E μ P ω n := by
  obtain ⟨μ, hμ, h⟩ := prop71_canon E hE
  refine ⟨μ, hμ, fun Ω _ P _ ω hω => ?_⟩
  have hm := Law.measurable_conf hω
  have : IsProbabilityMeasure (P.map (Law.conf hω)) := (Measure.isProbabilityMeasure_map_iff
    hm.aemeasurable).2 inferInstance
  have hQ := isPoisson_canon hω
  have e : (fun n : ℕ => Ch2.qdev E μ P ω n)
      = fun n : ℕ => Ch2.qdev E μ (P.map (Law.conf hω)) (fun V : Law.Config => V.1) n := by
    funext n
    exact expNorm_map (P := P) hm
      (F := fun V : Law.Config => Ch2.tau E μ (fun V : Law.Config => V.1) n V - n)
      ((Ch2.measurable_tau hQ hE μ n).sub_const _)
  have e' : ∀ n : ℕ, Ch2.qdev E μ P ω n
      = Ch2.qdev E μ (P.map (Law.conf hω)) (fun V : Law.Config => V.1) n := fun n => congrFun e n
  have := h (P.map (Law.conf hω)) hQ
  simp only [e, e']
  exact this

/-- **Corollary 7.2**: there are many record scales. The limit `q(n) / n → 0` fixes `μ`: it is
the same constant as in Proposition 7.1. -/
theorem exists_many_records (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) :
    ∃ μ : ℝ, 1 < μ ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : Ω → Set ℂ), IsPoissonProcess P ω →
        Tendsto (fun n : ℕ => Ch2.qdev E μ P ω n / n) atTop (𝓝 0) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ h : ℝ in atTop,
          c * log h ≤ (Ch2.recordScales (fun n : ℕ => Ch2.qdev E μ P ω n) (1 / 100)
              ⌈100 * logb 2 h⌉₊ ⌊4000 * logb 2 h⌋₊).card ∧
          ∀ L : ℕ, Ch2.IsRecord (fun n : ℕ => Ch2.qdev E μ P ω n) (1 / 100) L → h ^ 100 ≤ (L : ℝ) →
            h ^ 4 ≤ Rq (fun n : ℕ => Ch2.qdev E μ P ω n) (1 / 100) L := by
  obtain ⟨μ, hμ, h⟩ := exists_qdev_lower.{u} E hE
  refine ⟨μ, hμ, fun Ω _ P _ ω hω => ?_⟩
  obtain ⟨h0, ⟨C, hC, hup⟩, c, hc, hlow⟩ := h Ω P ω hω
  exact ⟨h0, Ch2.many_records hc hC hlow hup⟩

/-- The lower half of the growth of `R`: it holds for every sequence `q`. -/
lemma rpow_le_Rq_div (q : ℕ → ℝ) {α s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (t / s) ^ α ≤ Rq q α t / Rq q α s := by
  have ht : 0 < t := hs.trans_le hst
  have hsa : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  rw [le_div_iff₀ (Ch2.Rq_pos hs), Real.div_rpow ht.le hs.le]
  unfold Ch2.Rq
  rw [← mul_assoc, div_mul_cancel₀ _ hsa.ne']
  exact mul_le_mul_of_nonneg_left (Ch2.Mq_mono hst) (Real.rpow_nonneg ht.le α)

/-- **Proposition 3(c) of the paper** (Propositions 3.3 and 7.1 and Corollary 7.2 of chapter 2),
with `α = 1 / 100`, all for one `μ`. -/
theorem exists_record_facts (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) :
    ∃ μ : ℝ, 1 < μ ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : Ω → Set ℂ), IsPoissonProcess P ω →
        let q : ℕ → ℝ := fun n => Ch2.qdev E μ P ω n
        Tendsto (fun n : ℕ => q n / n) atTop (𝓝 0) ∧
        (∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, 1 ≤ s → s ≤ t →
          (t / s) ^ (1 / 100 : ℝ) ≤ Rq q (1 / 100) t / Rq q (1 / 100) s ∧
          Rq q (1 / 100) t / Rq q (1 / 100) s ≤ C * (t / s) ^ (7 / 10 : ℝ)) ∧
        (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (1 / 20 : ℝ) ≤ q n) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ h : ℝ in atTop,
          c * log h ≤ (Ch2.recordScales q (1 / 100)
              ⌈100 * logb 2 h⌉₊ ⌊4000 * logb 2 h⌋₊).card ∧
          ∀ L : ℕ, Ch2.IsRecord q (1 / 100) L → h ^ 100 ≤ (L : ℝ) →
            h ^ 4 ≤ Rq q (1 / 100) L := by
  obtain ⟨μ, hμ, h⟩ := exists_qdev_lower.{u} E hE
  refine ⟨μ, hμ, fun Ω _ P _ ω hω => ?_⟩
  obtain ⟨h0, ⟨C, hC, hup⟩, c, hc, hlow⟩ := h Ω P ω hω
  intro q
  refine ⟨h0, ⟨C, hC, fun s t hs hst => ?_⟩, ⟨c, hc, hlow⟩, Ch2.many_records hc hC hlow hup⟩
  have hs0 : 0 < s := one_pos.trans_le hs
  refine ⟨rpow_le_Rq_div q hs0 hst, ?_⟩
  rw [div_le_iff₀ (Ch2.Rq_pos hs0)]
  exact hup s t hs hst

end P71
end ProximityRoutesKPZ
