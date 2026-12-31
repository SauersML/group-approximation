/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Connections
public import ProximityRoutesKPZ.Ch2.Shape

/-!
# Chapter 2, Lemma 4.2, item 2: the shape in the cut map

Any two points of the cut map in a disc of radius `C₁ r` are joined at a cost of at most their
distance plus `C r^(0.96)`. In the middle of the strip a shortest route of the network stays
close to the segment between its ends, hence inside the strip. The ways to the middle are paid for
by Lemma 6.2 of chapter 1.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Cut
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

variable {E : Set ℂ → ℂ → ℂ → Prop} {V : Set ℂ} {μ α : ℝ}

/-! ### Routes close to their chord -/

/-- A point of a thin ellipse is close to the segment between the foci. -/
lemma exists_near_segment {u v w : ℂ} {D δ : ℝ} (hD : dist u v ≤ D)
    (h : dist u w + dist w v ≤ dist u v + δ) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      dist w (u + (t : ℂ) * (v - u)) ^ 2 ≤ δ * (2 * D + δ) / 4 := by
  set a : ℝ := dist u w with ha
  set b : ℝ := dist w v with hb
  have a0 : 0 ≤ a := dist_nonneg
  have b0 : 0 ≤ b := dist_nonneg
  have tri : dist u v ≤ a + b := dist_triangle u w v
  have d0 : 0 ≤ dist u v := dist_nonneg
  have δ0 : 0 ≤ δ := by linarith
  have rhs : 0 ≤ δ * (2 * D + δ) / 4 := by
    have : 0 ≤ D := d0.trans hD
    positivity
  rcases eq_or_lt_of_le (add_nonneg a0 b0) with h0 | h0
  · have a00 : a = 0 := by linarith
    have e : u = w := dist_eq_zero.1 (ha ▸ a00)
    refine ⟨0, le_rfl, zero_le_one, ?_⟩
    rw [Complex.ofReal_zero, zero_mul, add_zero, e, dist_self]
    simpa using rhs
  set t : ℝ := a / (a + b) with ht
  have t0 : 0 ≤ t := div_nonneg a0 h0.le
  have t1 : t ≤ 1 := (div_le_one h0).2 (by linarith)
  refine ⟨t, t0, t1, ?_⟩
  have hsq : ∀ x y : ℂ, dist x y ^ 2
      = (x.re - y.re) * (x.re - y.re) + (x.im - y.im) * (x.im - y.im) := by
    intro x y
    rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im]
  have key : dist w (u + (t : ℂ) * (v - u)) ^ 2
      = (1 - t) * a ^ 2 + t * b ^ 2 - t * (1 - t) * dist u v ^ 2 := by
    rw [ha, hb, hsq, hsq, hsq, hsq]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have e : (1 - t) * a ^ 2 + t * b ^ 2 - t * (1 - t) * dist u v ^ 2
      = a * b * ((a + b) ^ 2 - dist u v ^ 2) / (a + b) ^ 2 := by
    rw [ht]
    have := h0.ne'
    field_simp
    ring
  rw [key, e, div_le_iff₀ (pow_pos h0 2)]
  have h1 : 0 ≤ (a + b) ^ 2 - dist u v ^ 2 := by
    have := pow_le_pow_left₀ d0 tri 2
    linarith
  have h2 : (a + b) ^ 2 - dist u v ^ 2 ≤ δ * (2 * D + δ) := by
    have h3 := pow_le_pow_left₀ (add_nonneg a0 b0) h 2
    have h4 := mul_le_mul_of_nonneg_left hD δ0
    linarith [show (dist u v + δ) ^ 2 = dist u v ^ 2 + 2 * (δ * dist u v) + δ ^ 2 by ring,
      show δ * (2 * D + δ) = 2 * (δ * D) + δ ^ 2 by ring]
  have h5 : a * b ≤ (a + b) ^ 2 / 4 := by
    have := sq_nonneg (a - b)
    linarith [show (a + b) ^ 2 = (a - b) ^ 2 + 4 * (a * b) by ring]
  refine (mul_le_mul h5 h2 h1 (by positivity)).trans_eq ?_
  ring

/-- Hence it lies in the strip if the foci are deep inside. -/
lemma re_mem_of_ellipse {u v w : ℂ} {D δ s n : ℝ} (hs : 0 ≤ s) (hD : dist u v ≤ D)
    (h : dist u w + dist w v ≤ dist u v + δ) (hsize : δ * (2 * D + δ) / 4 ≤ s ^ 2)
    (hu : s ≤ u.re) (hu' : u.re ≤ n - s) (hv : s ≤ v.re) (hv' : v.re ≤ n - s) :
    0 ≤ w.re ∧ w.re ≤ n := by
  obtain ⟨t, t0, t1, ht⟩ := exists_near_segment hD h
  set p : ℂ := u + (t : ℂ) * (v - u) with hp
  have hd : dist w p ≤ s :=
    (pow_le_pow_iff_left₀ dist_nonneg hs two_ne_zero).1 (ht.trans hsize)
  have h1 : |w.re - p.re| ≤ s := by
    rw [dist_eq_norm] at hd
    exact (Complex.sub_re w p ▸ Complex.abs_re_le_norm (w - p)).trans hd
  have pre : p.re = (1 - t) * u.re + t * v.re := by
    simp only [hp, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have t1' : 0 ≤ 1 - t := by linarith
  have l1 := mul_le_mul_of_nonneg_left hu t1'
  have l2 := mul_le_mul_of_nonneg_left hv t0
  have l3 := mul_le_mul_of_nonneg_left hu' t1'
  have l4 := mul_le_mul_of_nonneg_left hv' t0
  have e1 : (1 - t) * s + t * s = s := by ring
  have e2 : (1 - t) * (n - s) + t * (n - s) = n - s := by ring
  have h2 := abs_le.1 h1
  constructor <;> linarith [h2.1, h2.2]

/-! ### From routes of the network to walks of the cut map -/

lemma walk_of_route {M : Map} (h : Valid M) : ∀ (l : List ℂ) (x y : ℂ),
    l.IsChain (OnEdge M) → (∀ w ∈ l, w ∈ strip M) → l.head? = some x → l.getLast? = some y →
      Walk M x y l ∧ cost M l = pathLength l / M.μ := by
  intro l
  induction l with
  | nil => intro x y _ _ hx; simp at hx
  | cons a r ih =>
    intro x y chain mem hx hy
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    cases r with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hy
      subst hy
      refine ⟨⟨List.isChain_singleton _, rfl, rfl⟩, ?_⟩
      simp [cost, pathLength]
    | cons b r =>
      have c := List.isChain_cons_cons.1 chain
      obtain ⟨w, e⟩ := ih b y c.2 (fun w hw => mem w (List.mem_cons_of_mem _ hw)) rfl
        (by rwa [List.getLast?_cons_cons] at hy)
      have st : Step M a b := ⟨mem a List.mem_cons_self,
        mem b (List.mem_cons_of_mem _ List.mem_cons_self), Or.inl c.1⟩
      refine ⟨⟨List.isChain_cons_cons.2 ⟨st, w.chain⟩, rfl, hy⟩, ?_⟩
      classical
      have e1 : stepCost M a b = dist a b / M.μ := by
        unfold stepCost
        rw [if_pos c.1]
      simp only [cost, pathLength, e, e1]
      ring

lemma onEdge_of_route {M : Map} {l : List ℂ} {a b : ℂ} (hl : Connects M.E M.V {a} {b} l)
    (hab : a ≠ b) : OnEdge M a a := by
  obtain ⟨x, hx, head⟩ := hl.head
  obtain ⟨y, hy, last⟩ := hl.last
  rw [mem_singleton_iff] at hx hy
  subst hx hy
  rcases l with _ | ⟨c, _ | ⟨d, r⟩⟩
  · simp at head
  · simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at head last
    exact absurd (head.symm.trans last) hab
  · simp only [List.head?_cons, Option.some.injEq] at head
    subst head
    exact ⟨c, d, hl.mem c List.mem_cons_self,
      hl.mem d (List.mem_cons_of_mem _ List.mem_cons_self), (List.isChain_cons_cons.1 hl.chain).1,
      left_mem_segment ℝ c d, left_mem_segment ℝ c d⟩

/-- A shortest route between two vertices deep inside the strip is a walk of the cut map. -/
lemma cheap_inside {n K r C1 C3 δ s : ℝ} {u v : ℂ} {x0 : ℂ} {l : List ℂ}
    (hval : Valid ⟨E, V, n, μ, K⟩) (hC1 : 0 ≤ C1) (hr : 0 ≤ r)
    (hu : u ∈ V) (hv : v ∈ V) (du : dist u x0 ≤ C1 * r) (dv : dist v x0 ≤ C1 * r)
    (hδ : 0 ≤ δ) (hδr : δ ≤ r) (hs : 0 ≤ s)
    (hC3 : μ * (2 * C1 + 1) * r + C1 * r ≤ C3 * r)
    (hsize : 3 * δ * (2 * (2 * C1 * r) + 3 * δ) / 4 ≤ s ^ 2)
    (hur : s ≤ u.re) (hur' : u.re ≤ n - s) (hvr : s ≤ v.re) (hvr' : v.re ≤ n - s)
    (hshape : ∀ a ∈ V, ∀ b ∈ V, dist a x0 ≤ C3 * r → dist b x0 ≤ C3 * r →
      |cst E μ V a b - dist a b| ≤ δ)
    (hl : Connects E V {u} {v} l) (hlen : pathLength l = routeDist E V {u} {v}) :
    Cheap ⟨E, V, n, μ, K⟩ u v (dist u v + δ) := by
  have hμ : 1 ≤ μ := hval.one_le_μ
  have hμ0 : 0 < μ := one_pos.trans_le hμ
  have cst_eq : ∀ a ∈ V, ∀ b ∈ V, cst E μ V a b = routeDist E V {a} {b} / μ := by
    intro a ha b hb
    change routeDist E V (nearest V a) (nearest V b) / μ = _
    rw [nearest_self ha, nearest_self hb]
  have duv : dist u v ≤ 2 * C1 * r := by
    have := dist_triangle u x0 v
    rw [dist_comm x0 v] at this
    linarith
  have hC13 : C1 * r ≤ C3 * r := by
    have : 0 ≤ μ * (2 * C1 + 1) * r := by positivity
    linarith
  have base := (abs_le.1 (hshape u hu v hv (du.trans hC13) (dv.trans hC13))).2
  rw [cst_eq u hu v hv, ← hlen] at base
  have len : pathLength l ≤ μ * (dist u v + δ) := by
    rw [mul_comm, ← div_le_iff₀ hμ0]
    linarith
  have head : l.head? = some u := by
    obtain ⟨x, hx, h⟩ := hl.head
    rwa [mem_singleton_iff.1 hx] at h
  have last : l.getLast? = some v := by
    obtain ⟨x, hx, h⟩ := hl.last
    rwa [mem_singleton_iff.1 hx] at h
  have inside : ∀ w ∈ l, w ∈ strip ⟨E, V, n, μ, K⟩ := by
    intro w hw
    have hwV := hl.mem w hw
    have dw : dist u w ≤ μ * (dist u v + δ) :=
      (dist_le_pathLength_of_mem l u w head hw).trans len
    have dwx : dist w x0 ≤ C3 * r := by
      have h1 := dist_triangle w u x0
      rw [dist_comm w u] at h1
      have h2 : μ * (dist u v + δ) ≤ μ * ((2 * C1 + 1) * r) :=
        mul_le_mul_of_nonneg_left (by linarith) hμ0.le
      linarith [show μ * ((2 * C1 + 1) * r) = μ * (2 * C1 + 1) * r by ring]
    obtain ⟨pre, suf, e⟩ := List.append_of_mem hw
    have e' : l = (pre ++ [w]) ++ suf := by rw [e]; simp
    have plast : (pre ++ [w]).getLast? = some w := by simp
    have split : pathLength l = pathLength (pre ++ [w]) + pathLength (w :: suf) := by
      conv_lhs => rw [e']
      exact pathLength_append _ _ w plast
    have c1 : Connects E V {u} {w} (pre ++ [w]) := by
      refine ⟨fun z hz => hl.mem z ?_, ?_, ⟨u, rfl, ?_⟩, ⟨w, rfl, plast⟩⟩
      · rw [e']
        exact List.mem_append_left _ hz
      · have := hl.chain
        rw [e'] at this
        exact (List.isChain_append.1 this).1
      · have := head
        rw [e', List.head?_append_of_ne_nil _ (by simp)] at this
        exact this
    have c2 : Connects E V {w} {v} (w :: suf) := by
      refine ⟨fun z hz => hl.mem z ?_, ?_, ⟨w, rfl, rfl⟩, ⟨v, rfl, ?_⟩⟩
      · rw [e]
        exact List.mem_append_right _ hz
      · have := hl.chain
        rw [e] at this
        exact (List.isChain_append.1 this).2.1
      · have := last
        rw [e, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at this
        exact this
    have l1 := (abs_le.1 (hshape u hu w hwV (du.trans hC13) dwx)).1
    have l2 := (abs_le.1 (hshape w hwV v hv dwx (dv.trans hC13))).1
    rw [cst_eq u hu w hwV] at l1
    rw [cst_eq w hwV v hv] at l2
    have r1 := div_le_div_of_nonneg_right (routeDist_le c1) hμ0.le
    have r2 := div_le_div_of_nonneg_right (routeDist_le c2) hμ0.le
    have tot : pathLength (pre ++ [w]) / μ + pathLength (w :: suf) / μ ≤ dist u v + δ := by
      rw [← add_div, ← split]
      linarith
    have ell : dist u w + dist w v ≤ dist u v + 3 * δ := by linarith
    exact re_mem_of_ellipse hs duv ell hsize hur hur' hvr hvr'
  have chain : l.IsChain (OnEdge ⟨E, V, n, μ, K⟩) :=
    hl.chain.imp_of_mem_imp fun p q hp hq hpq =>
      ⟨p, q, hl.mem p hp, hl.mem q hq, hpq, left_mem_segment ℝ p q, right_mem_segment ℝ p q⟩
  obtain ⟨w, ec⟩ := walk_of_route hval l u v chain inside head last
  refine ⟨⟨l, w⟩, (d_le_cost hval w).trans ?_⟩
  rw [ec]
  change pathLength l / μ ≤ dist u v + δ
  rw [div_le_iff₀ hμ0, mul_comm]
  exact len

/-! ### Cells and places -/

/-- A cell with its centre in the strip, next to a point of the strip. -/
lemma exists_strip_cell {N : ℕ} (hN : 1 ≤ N) {u : ℂ} (h0 : 0 ≤ u.re) (h1 : u.re ≤ N) :
    ∃ q : ℤ × ℤ, 0 ≤ (xc q).re ∧ (xc q).re ≤ N ∧ dist u (xc q) ≤ 1 ∧
      |(q.1 : ℝ) - u.re| ≤ 2 ∧ |(q.2 : ℝ) - u.im| ≤ 2 := by
  set k : ℤ := min ⌊u.re⌋ (N - 1) with hk
  have hk0 : 0 ≤ k := le_min (Int.floor_nonneg.2 h0) (by omega)
  have hkN : k ≤ (N : ℤ) - 1 := min_le_right _ _
  have hk0' : (0 : ℝ) ≤ k := by exact_mod_cast hk0
  have hkN' : (k : ℝ) ≤ N - 1 := by exact_mod_cast hkN
  have d1 : (k : ℝ) ≤ u.re :=
    le_trans (by exact_mod_cast min_le_left ⌊u.re⌋ ((N : ℤ) - 1)) (Int.floor_le _)
  have d2 : u.re ≤ k + 1 := by
    rcases le_total ⌊u.re⌋ ((N : ℤ) - 1) with h | h
    · rw [hk, min_eq_left h]
      exact (Int.lt_floor_add_one _).le
    · rw [hk, min_eq_right h]
      push_cast
      linarith
  have m1 := Int.floor_le u.im
  have m2 := Int.lt_floor_add_one u.im
  have are : |u.re - ((k : ℝ) + 1 / 2)| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have aim : |u.im - ((⌊u.im⌋ : ℝ) + 1 / 2)| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨(k, ⌊u.im⌋), ?_, ?_, ?_, ?_, ?_⟩
  · change (0 : ℝ) ≤ (k : ℝ) + 1 / 2
    linarith
  · change (k : ℝ) + 1 / 2 ≤ N
    linarith
  · rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |u.re - ((k : ℝ) + 1 / 2)| + |u.im - ((⌊u.im⌋ : ℝ) + 1 / 2)| ≤ 1
    linarith
  · exact abs_le.2 ⟨by linarith, by linarith⟩
  · exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A cell near a point of the disc is one of the box. -/
lemma mem_box {m : ℕ} {q : ℤ × ℤ} {u x0 : ℂ} {D : ℝ} (hq1 : |(q.1 : ℝ) - u.re| ≤ 2)
    (hq2 : |(q.2 : ℝ) - u.im| ≤ 2) (hu : dist u x0 ≤ D) (hD : D + 4 ≤ m) :
    ∃ i ∈ sqr m, q = cellAt x0 i := by
  refine ⟨(q.1 - ⌊x0.re⌋, q.2 - ⌊x0.im⌋), ?_, by simp [cellAt]⟩
  rw [dist_eq_norm] at hu
  have hr := abs_le.1 ((Complex.sub_re u x0 ▸ Complex.abs_re_le_norm (u - x0)).trans hu)
  have hi := abs_le.1 ((Complex.sub_im u x0 ▸ Complex.abs_im_le_norm (u - x0)).trans hu)
  have key : ∀ (k : ℤ) (a b : ℝ), |(k : ℝ) - a| ≤ 2 → -D ≤ a - b → a - b ≤ D →
      -(m : ℤ) ≤ k - ⌊b⌋ ∧ k - ⌊b⌋ ≤ m := by
    intro k a b h1 h2 h3
    have h4 := abs_le.1 h1
    have h5 := Int.floor_le b
    have h6 := Int.lt_floor_add_one b
    have l : -(m : ℝ) ≤ ((k - ⌊b⌋ : ℤ) : ℝ) := by push_cast; linarith [h4.1]
    have r : ((k - ⌊b⌋ : ℤ) : ℝ) ≤ m := by push_cast; linarith [h4.2]
    exact ⟨by exact_mod_cast l, by exact_mod_cast r⟩
  have k1 := key q.1 u.re x0.re hq1 hr.1 hr.2
  have k2 := key q.2 u.im x0.im hq2 hi.1 hi.2
  simp only [sqr, Finset.mem_product, Finset.mem_Icc]
  exact ⟨k1, k2⟩

/-! ### The lemma -/

set_option maxHeartbeats 1600000 in
/-- **Lemma 4.2, item 2.** -/
theorem exists_shape_cut (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ)
    (hα : 0 < α) (hα3 : α ≤ 1 / 3) (μ : ℝ) (hμ : 1 ≤ μ) (K : ℝ) (hK : 1 ≤ K)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ω : Ω → Set ℂ)
    (hω : IsPoissonProcess P ω)
    (hr : ∃ Cr : ℝ, 0 < Cr ∧ ∀ s t : ℝ, 1 ≤ s → s ≤ t →
      Rq (fun n : ℕ => qdev E μ P ω n) α t
        ≤ Cr * (t / s) ^ (7 / 10 : ℝ) * Rq (fun n : ℕ => qdev E μ P ω n) α s)
    (C1 : ℝ) (hC1 : 1 ≤ C1) :
    ∃ A C c r0 : ℝ, 0 < A ∧ 0 < C ∧ 0 < c ∧ ∀ r : ℝ, r0 ≤ r → ∀ x0 : ℂ, ∀ N : ℕ,
      r / C1 ≤ N →
        P {a | ¬ ∀ u v, OnMap ⟨E, ω a, N, μ, K⟩ u → OnMap ⟨E, ω a, N, μ, K⟩ v →
            dist u x0 ≤ C1 * r → dist v x0 ≤ C1 * r →
              Cheap ⟨E, ω a, N, μ, K⟩ u v (dist u v + A * r ^ (24 / 25 : ℝ))}
          ≤ ENNReal.ofReal (C * exp (-c * r ^ (1 / 30 : ℝ))) := by
  have hμ0 : 0 < μ := one_pos.trans_le hμ
  have hC10 : 0 < C1 := one_pos.trans_le hC1
  set C3 : ℝ := μ * (4 * C1 + 1) + 2 * C1 with hC3
  have hC31 : 1 ≤ C3 := by
    have : 0 ≤ μ * (4 * C1 + 1) := by positivity
    linarith
  obtain ⟨Cs, cs, rs, hCs, hcs, hshape⟩ :=
    exists_shape.{u} E hE α hα hα3 μ hμ Ω P ω hω hr C3 hC31
  obtain ⟨K2, Cc, cc, h0, hK2, hCc, hcc, hconn⟩ := exists_connections.{u} K hK
  set c' : ℝ := min cs (min cc 1) with hc'
  have hc'0 : 0 < c' := lt_min hcs (lt_min hcc one_pos)
  set D : ℝ := 1681 * 81 * C1 ^ 2 + Cs + Cc * (9 * C1) ^ 4 with hD
  have hD0 : 0 < D := by positivity
  have big : ∀ᶠ r : ℝ in atTop, 1 ≤ r ∧ rs ≤ r ∧ h0 ≤ r ^ (24 / 25 : ℝ) ∧
      10 ≤ r ^ (1 / 10 : ℝ) ∧ 20 * r ^ (1 / 10 : ℝ) ≤ r ^ (24 / 25 : ℝ) ∧
      12 * C1 ≤ r ^ (1 / 50 : ℝ) ∧
      10 * C1 * r ^ (24 / 25 : ℝ) ≤ r ∧
      (r ^ (1 / 30 : ℝ)) ^ (120 : ℝ) * exp (-(c' / 2) * r ^ (1 / 30 : ℝ)) ≤ 1 := by
    have p : ∀ e : ℝ, 0 < e → ∀ B : ℝ, ∀ᶠ r : ℝ in atTop, B ≤ r ^ e := fun e he B =>
      (tendsto_rpow_atTop he).eventually_ge_atTop B
    have h3 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 120 (c' / 2) (half_pos hc'0)).comp
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 30 by norm_num))
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop rs,
      p (24 / 25) (by norm_num) h0, p (1 / 10) (by norm_num) 10,
      p (43 / 50) (by norm_num) 20, p (1 / 50) (by norm_num) (12 * C1),
      p (1 / 25) (by norm_num) (10 * C1), h3.eventually_le_const one_pos] with r h1 h2 h4 h5 h6 h7
      h8 h9
    have r0 : 0 < r := one_pos.trans_le h1
    refine ⟨h1, h2, h4, h5, ?_, h7, ?_, h9⟩
    · have e : r ^ (24 / 25 : ℝ) = r ^ (43 / 50 : ℝ) * r ^ (1 / 10 : ℝ) := by
        rw [← rpow_add r0]; norm_num
      rw [e]
      exact mul_le_mul_of_nonneg_right h6 (rpow_nonneg r0.le _)
    · have e : r = r ^ (1 / 25 : ℝ) * r ^ (24 / 25 : ℝ) := by
        rw [← rpow_add r0]; norm_num
      calc 10 * C1 * r ^ (24 / 25 : ℝ)
          ≤ r ^ (1 / 25 : ℝ) * r ^ (24 / 25 : ℝ) :=
            mul_le_mul_of_nonneg_right h8 (rpow_nonneg r0.le _)
        _ = r := e.symm
  obtain ⟨r0, hr0⟩ := eventually_atTop.1 big
  refine ⟨10 * K2 + 7, D, c' / 2, r0, by positivity, hD0, half_pos hc'0,
    fun r hrr x0 N hN => ?_⟩
  obtain ⟨hr1, hrs, hh0, hσ10, hσs, h12, hsr, hexp⟩ := hr0 r hrr
  have hr00 : 0 < r := one_pos.trans_le hr1
  set s : ℝ := r ^ (24 / 25 : ℝ) with hs
  set σ : ℝ := r ^ (1 / 10 : ℝ) with hσ
  set δ : ℝ := r ^ (9 / 10 : ℝ) with hδ
  have hs0 : 0 ≤ s := rpow_nonneg hr00.le _
  have hδ0 : 0 ≤ δ := rpow_nonneg hr00.le _
  have hδr : δ ≤ r := by
    have := rpow_le_rpow_of_exponent_le hr1 (show (9 / 10 : ℝ) ≤ 1 by norm_num)
    rwa [rpow_one] at this
  have hσ1 : 1 ≤ σ := by linarith
  have hsσ : 20 * σ ≤ s := hσs
  have hδs : δ ≤ s := rpow_le_rpow_of_exponent_le hr1 (by norm_num)
  have h10s : 10 * s ≤ r / C1 := by
    rw [le_div_iff₀ hC10]
    linarith [show 10 * s * C1 = 10 * C1 * s by ring]
  have hsN : 10 * s ≤ N := h10s.trans hN
  have hsr' : 10 * s ≤ r := h10s.trans (div_le_self hr00.le hC1)
  have hN1 : 1 ≤ N := by
    have h1 : (0 : ℝ) < N := by linarith
    exact_mod_cast h1
  have hC1r : 1 * r ≤ C1 * r := mul_le_mul_of_nonneg_right hC1 hr00.le
  set m : ℕ := ⌈3 * C1 * r⌉₊ + 10 with hm
  have hmlo : 3 * C1 * r + 10 ≤ m := by
    have := Nat.le_ceil (3 * C1 * r)
    rw [hm]; push_cast; linarith
  have hmhi : (2 * m + 1 : ℝ) ≤ 9 * C1 * r := by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ 3 * C1 * r by positivity)).le
    have h2 : (m : ℝ) = (⌈3 * C1 * r⌉₊ : ℝ) + 10 := by rw [hm]; push_cast; ring
    have h3 : 100 ≤ C1 * r := by
      have h4 : (10 : ℝ) * 10 ≤ r := by
        have h5 : σ * 10 ≤ s := by linarith
        have h6 : (10 : ℝ) * 10 ≤ σ * 10 := by linarith
        linarith
      linarith
    linarith [show 9 * C1 * r = 9 * (C1 * r) by ring, show 3 * C1 * r = 3 * (C1 * r) by ring]
  clear_value m s σ δ
  -- the three bad events
  set B1 : Set Ω := {a | ¬ AllOcc (ω a) x0 m σ} with hB1
  set B2 : Set Ω := {a | ¬ ∀ u ∈ ω a, ∀ v ∈ ω a, dist u x0 ≤ C3 * r → dist v x0 ≤ C3 * r →
    |cst E μ (ω a) u v - dist u v| ≤ δ} with hB2
  set B3 : Set Ω := ⋃ p ∈ sqr m ×ˢ sqr m,
    {a | (0 ≤ (xc (cellAt x0 p.1)).re ∧ (xc (cellAt x0 p.1)).re ≤ N) ∧
      (0 ≤ (xc (cellAt x0 p.2)).re ∧ (xc (cellAt x0 p.2)).re ≤ N) ∧
      ¬ ∀ u u', OnMap ⟨E, ω a, N, μ, K⟩ u → dist u (xc (cellAt x0 p.1)) ≤ 1 →
        OnMap ⟨E, ω a, N, μ, K⟩ u' → dist u' (xc (cellAt x0 p.2)) ≤ 1 →
        Cheap ⟨E, ω a, N, μ, K⟩ u u'
          (K2 * (dist (xc (cellAt x0 p.1)) (xc (cellAt x0 p.2)) + s))} with hB3
  set e : ℝ := exp (-c' * r ^ (1 / 30 : ℝ)) with he
  have he0 : 0 ≤ e := (exp_pos _).le
  have expo : ∀ (c : ℝ) (t : ℝ), c' ≤ c → r ^ (1 / 30 : ℝ) ≤ t → exp (-c * t) ≤ e := by
    intro c t h1 h2
    rw [he, neg_mul, neg_mul]
    exact exp_le_exp.2 (neg_le_neg (mul_le_mul h1 h2 (rpow_nonneg hr00.le _)
      (hc'0.le.trans h1)))
  have P1 : P B1 ≤ ENNReal.ofReal (1681 * 81 * C1 ^ 2 * r ^ 2 * e) := by
    refine (measure_not_allOcc hω x0 m hσ1).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := pow_le_pow_left₀ (by positivity) hmhi 2
    have h2 : exp (-σ ^ 2) ≤ e := by
      have := expo 1 (σ ^ 2) ((min_le_right _ _).trans (min_le_right _ _)) (by
        rw [hσ, ← rpow_natCast, ← rpow_mul hr00.le]
        exact rpow_le_rpow_of_exponent_le hr1 (by norm_num))
      rwa [neg_one_mul] at this
    refine (mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
      (by positivity)).trans_eq ?_
    ring
  have P2 : P B2 ≤ ENNReal.ofReal (Cs * e) := by
    rw [hB2, hδ]
    refine (hshape r hrs x0).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hCs.le))
    exact expo cs _ (min_le_left _ _) (rpow_le_rpow_of_exponent_le hr1 (by norm_num))
  have P3 : P B3 ≤ ENNReal.ofReal (Cc * (9 * C1) ^ 4 * r ^ 4 * e) := by
    have one : ∀ p : (ℤ × ℤ) × (ℤ × ℤ),
        P {a | (0 ≤ (xc (cellAt x0 p.1)).re ∧ (xc (cellAt x0 p.1)).re ≤ N) ∧
          (0 ≤ (xc (cellAt x0 p.2)).re ∧ (xc (cellAt x0 p.2)).re ≤ N) ∧
          ¬ ∀ u u', OnMap ⟨E, ω a, N, μ, K⟩ u → dist u (xc (cellAt x0 p.1)) ≤ 1 →
            OnMap ⟨E, ω a, N, μ, K⟩ u' → dist u' (xc (cellAt x0 p.2)) ≤ 1 →
            Cheap ⟨E, ω a, N, μ, K⟩ u u'
              (K2 * (dist (xc (cellAt x0 p.1)) (xc (cellAt x0 p.2)) + s))}
          ≤ ENNReal.ofReal (Cc * e) := by
      intro p
      by_cases hp : (0 ≤ (xc (cellAt x0 p.1)).re ∧ (xc (cellAt x0 p.1)).re ≤ N) ∧
          (0 ≤ (xc (cellAt x0 p.2)).re ∧ (xc (cellAt x0 p.2)).re ≤ N)
      swap
      · refine le_of_eq_of_le (measure_mono_null (t := ∅) (fun a ha => ?_) measure_empty) bot_le
        exact hp ⟨ha.1, ha.2.1⟩
      refine (measure_mono (t := {a | ¬ ∀ u u', OnMap ⟨E, ω a, N, μ, K⟩ u →
        dist u (xc (cellAt x0 p.1)) ≤ 1 → OnMap ⟨E, ω a, N, μ, K⟩ u' →
        dist u' (xc (cellAt x0 p.2)) ≤ 1 → Cheap ⟨E, ω a, N, μ, K⟩ u u'
          (K2 * (dist (xc (cellAt x0 p.1)) (xc (cellAt x0 p.2)) + s))})
        fun a ha => ha.2.2).trans ?_
      refine (hconn Ω P ω hω E hE N μ (Nat.cast_nonneg _) hμ _ _ hp.1 hp.2 s hh0).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hCc.le))
      refine expo cc _ ((min_le_right _ _).trans (min_le_left _ _)) ?_
      rw [hs, ← rpow_mul hr00.le]
      exact rpow_le_rpow_of_exponent_le hr1 (by norm_num)
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _
      fun p _ => one p).trans ?_)
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : (((sqr m ×ˢ sqr m).card : ℕ) : ℝ) ≤ (9 * C1) ^ 4 * r ^ 4 := by
      rw [Finset.card_product, card_sqr]
      push_cast
      have h2 := pow_le_pow_left₀ (by positivity) hmhi 4
      have e1 : (2 * (m : ℝ) + 1) ^ 2 * (2 * m + 1) ^ 2 = (2 * m + 1) ^ 4 := by ring
      rw [e1]
      exact h2.trans_eq (by ring)
    refine (mul_le_mul_of_nonneg_right hcard (mul_nonneg hCc.le he0)).trans_eq ?_
    ring
  have total : P (B1 ∪ B2 ∪ B3) ≤ ENNReal.ofReal (D * exp (-(c' / 2) * r ^ (1 / 30 : ℝ))) := by
    refine (measure_union_le _ _).trans ?_
    refine (add_le_add ((measure_union_le _ _).trans (add_le_add P1 P2)) P3).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have r4 : (r ^ (1 / 30 : ℝ)) ^ (120 : ℝ) = r ^ 4 := by
      rw [← rpow_mul hr00.le, ← rpow_natCast]
      norm_num
    rw [r4] at hexp
    set e2 : ℝ := exp (-(c' / 2) * r ^ (1 / 30 : ℝ)) with he2
    have e20 : 0 ≤ e2 := (exp_pos _).le
    have ee : e = e2 * e2 := by
      rw [he, he2, ← exp_add]; congr 1; ring
    have r24 : r ^ 2 ≤ r ^ 4 := pow_le_pow_right₀ hr1 (by norm_num)
    have r04 : 1 ≤ r ^ 4 := one_le_pow₀ hr1
    have key : r ^ 4 * e ≤ e2 := by
      rw [ee, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hexp e20).trans_eq (one_mul _)
    have k2 : r ^ 2 * e ≤ e2 := (mul_le_mul_of_nonneg_right r24 he0).trans key
    have k0 : e ≤ e2 := (le_mul_of_one_le_left he0 r04).trans key
    have t1 := mul_le_mul_of_nonneg_left k2 (show 0 ≤ 1681 * 81 * C1 ^ 2 by positivity)
    have t2 := mul_le_mul_of_nonneg_left k0 hCs.le
    have t3 := mul_le_mul_of_nonneg_left key (show 0 ≤ Cc * (9 * C1) ^ 4 by positivity)
    rw [hD]
    linarith
  -- on the good event
  have good : ∀ᵐ a ∂P, a ∉ B1 ∪ B2 ∪ B3 → ∀ u v, OnMap ⟨E, ω a, N, μ, K⟩ u →
      OnMap ⟨E, ω a, N, μ, K⟩ v → dist u x0 ≤ C1 * r → dist v x0 ≤ C1 * r →
        Cheap ⟨E, ω a, N, μ, K⟩ u v (dist u v + (10 * K2 + 7) * s) := by
    filter_upwards [hω.ae_exists_shortest hE] with a hsh hbad u v hu hv du dv
    simp only [mem_union, not_or] at hbad
    obtain ⟨⟨g1, g2⟩, g3⟩ := hbad
    have hocc : AllOcc (ω a) x0 m σ := not_not.1 g1
    have hshp := not_not.1 g2
    have hval : Valid ⟨E, ω a, N, μ, K⟩ := ⟨hμ, hK, Nat.cast_nonneg _⟩
    have route : ∀ y z : ℂ, y ∈ ω a → z ∈ ω a → ∃ l, Connects E (ω a) {y} {z} l ∧
        pathLength l = routeDist E (ω a) {y} {z} := by
      intro y z hy hz
      have := hsh ∅ finite_empty {y} {z} (finite_singleton _) (by simpa using hy)
        (by simpa using hz) (singleton_nonempty _) (singleton_nonempty _)
      rwa [union_empty] at this
    have fill : ∀ y : ℂ, dist y x0 + 2 ≤ m → ∃ z ∈ ω a, dist z y < 3 / 2 * σ := by
      intro y hy
      obtain ⟨t, ht, hyt⟩ := exists_cell (n := m) (w := y) (x := x0) hy
      exact (hocc t ht).fill (by linarith) (w := y) (by linarith)
    -- a vertex in the middle of the strip near a point of the map
    have middle : ∀ w : ℂ, OnMap ⟨E, ω a, N, μ, K⟩ w → dist w x0 ≤ C1 * r →
        ∃ z : ℂ, z ∈ ω a ∧ OnMap ⟨E, ω a, N, μ, K⟩ z ∧ s ≤ z.re ∧ z.re ≤ N - s ∧
          dist w z ≤ 3 * s ∧ dist z x0 ≤ 2 * C1 * r := by
      intro w hw dw
      have w0 : 0 ≤ w.re := hw.1.1
      have wN : w.re ≤ N := hw.1.2
      set x : ℝ := max (2 * s) (min ((N : ℝ) - 2 * s) w.re) with hx
      have x1 : 2 * s ≤ x := le_max_left _ _
      have x2 : x ≤ N - 2 * s := max_le (by linarith) (min_le_left _ _)
      have x3 : |x - w.re| ≤ 2 * s := by
        refine abs_le.2 ⟨?_, ?_⟩
        · have : min ((N : ℝ) - 2 * s) w.re ≤ x := le_max_right _ _
          rcases le_total ((N : ℝ) - 2 * s) w.re with h | h
          · rw [min_eq_left h] at this
            linarith
          · rw [min_eq_right h] at this
            linarith
        · have : x ≤ max (2 * s) w.re := max_le_max le_rfl (min_le_right _ _)
          have : max (2 * s) w.re ≤ w.re + 2 * s := max_le (by linarith) (by linarith)
          linarith
      set p : ℂ := ⟨x, w.im⟩ with hp
      have wp : dist w p ≤ 2 * s := by
        have e1 : w - p = ((w.re - x : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [hp]
        rw [dist_eq_norm, e1, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        exact x3
      have px : dist p x0 ≤ C1 * r + 2 * s := by
        have := dist_triangle p w x0
        rw [dist_comm p w] at this
        linarith
      have box : ∀ y : ℂ, dist y p ≤ 5 * σ → dist y x0 + 2 ≤ m := by
        intro y hy
        have := dist_triangle y p x0
        linarith [show 3 * C1 * r = 3 * (C1 * r) by ring]
      obtain ⟨z, hz, zp⟩ := fill p (box p (by rw [dist_self]; linarith))
      set p' : ℂ := p + ((5 * σ : ℝ) : ℂ) * Complex.I with hp'
      have pp' : dist p' p = 5 * σ := by
        rw [dist_eq_norm, hp', add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      obtain ⟨z', hz', zp'⟩ := fill p' (box p' pp'.le)
      have zz' : z ≠ z' := by
        intro h
        have := dist_triangle p' z' p
        rw [← h] at this zp'
        rw [dist_comm p' z] at this
        linarith
      obtain ⟨l, hl, -⟩ := route z z' hz hz'
      have zre : |z.re - x| ≤ 3 / 2 * σ := by
        have h1 := Complex.abs_re_le_norm (z - p)
        rw [Complex.sub_re, ← dist_eq_norm] at h1
        exact h1.trans zp.le
      have zre' := abs_le.1 zre
      have zs : s ≤ z.re := by linarith [zre'.1]
      have zN : z.re ≤ N - s := by linarith [zre'.2]
      have edge : OnEdge ⟨E, ω a, N, μ, K⟩ z z :=
        onEdge_of_route (M := ⟨E, ω a, N, μ, K⟩) hl zz'
      have zmap : OnMap ⟨E, ω a, N, μ, K⟩ z := by
        refine ⟨⟨?_, ?_⟩, Or.inl edge⟩
        · exact hs0.trans zs
        · change z.re ≤ (N : ℝ)
          linarith
      refine ⟨z, hz, zmap, zs, zN, ?_, ?_⟩
      · have h1 := dist_triangle w p z
        rw [dist_comm p z] at h1
        linarith
      · have h1 := dist_triangle z p x0
        linarith
    obtain ⟨u1, hu1, mu1, us, uN, uu1, ux⟩ := middle u hu du
    obtain ⟨v1, hv1, mv1, vs, vN, vv1, vx⟩ := middle v hv dv
    -- the two ways to the middle
    have leg : ∀ y z : ℂ, OnMap ⟨E, ω a, N, μ, K⟩ y → OnMap ⟨E, ω a, N, μ, K⟩ z →
        dist y x0 ≤ 2 * C1 * r → dist z x0 ≤ 2 * C1 * r → dist y z ≤ 3 * s →
          Cheap ⟨E, ω a, N, μ, K⟩ y z (5 * K2 * s) := by
      intro y z hy hz dy dz dyz
      obtain ⟨q, q0, qN, yq, q1, q2⟩ := exists_strip_cell hN1 hy.1.1 hy.1.2
      obtain ⟨q', q0', qN', zq, q1', q2'⟩ := exists_strip_cell hN1 hz.1.1 hz.1.2
      have hD4 : 2 * C1 * r + 4 ≤ m := by
        linarith [show 3 * C1 * r = 3 * (C1 * r) by ring,
          show 2 * C1 * r = 2 * (C1 * r) by ring]
      obtain ⟨i, hi, ei⟩ := mem_box q1 q2 dy hD4
      obtain ⟨i', hi', ei'⟩ := mem_box q1' q2' dz hD4
      have all : ∀ u u', OnMap ⟨E, ω a, N, μ, K⟩ u → dist u (xc (cellAt x0 i)) ≤ 1 →
          OnMap ⟨E, ω a, N, μ, K⟩ u' → dist u' (xc (cellAt x0 i')) ≤ 1 →
          Cheap ⟨E, ω a, N, μ, K⟩ u u'
            (K2 * (dist (xc (cellAt x0 i)) (xc (cellAt x0 i')) + s)) := by
        by_contra hcon
        refine g3 (mem_iUnion₂.2 ⟨(i, i'), Finset.mem_product.2 ⟨hi, hi'⟩, ?_⟩)
        rw [ei] at q0 qN
        rw [ei'] at q0' qN'
        exact ⟨⟨q0, qN⟩, ⟨q0', qN'⟩, hcon⟩
      rw [ei] at yq
      rw [ei'] at zq
      refine (all y z hy yq hz zq).mono ?_
      have h1 := dist_triangle4 (xc (cellAt x0 i)) y z (xc (cellAt x0 i'))
      rw [dist_comm (xc (cellAt x0 i)) y] at h1
      have h2 : dist (xc (cellAt x0 i)) (xc (cellAt x0 i')) + s ≤ 5 * s := by linarith
      exact (mul_le_mul_of_nonneg_left h2 hK2.le).trans_eq (by ring)
    have h2C : C1 * r ≤ 2 * C1 * r := by
      have := mul_nonneg hC10.le hr00.le
      linarith [show 2 * C1 * r = 2 * (C1 * r) by ring]
    have l1 := leg u u1 hu mu1 (du.trans h2C) ux uu1
    have l3 := leg v1 v mv1 hv vx (dv.trans h2C) (by rwa [dist_comm])
    obtain ⟨l, hl, hlen⟩ := route u1 v1 hu1 hv1
    have l2 : Cheap ⟨E, ω a, N, μ, K⟩ u1 v1 (dist u1 v1 + δ) := by
      refine cheap_inside (C1 := 2 * C1) (C3 := C3) (s := s) (x0 := x0) (r := r) hval
        (by positivity) hr00.le hu1 hv1 ux vx hδ0 hδr hs0 (le_of_eq ?_) ?_ us uN vs vN
        hshp hl hlen
      · rw [hC3]; ring
      · have h1 : 3 * δ * (2 * (2 * (2 * C1) * r) + 3 * δ) / 4 ≤ 12 * C1 * r * δ := by
          have h2 : 3 * δ ≤ 3 * (C1 * r) := by linarith
          have h3 := mul_le_mul_of_nonneg_left (show 2 * (2 * (2 * C1) * r) + 3 * δ
            ≤ 16 * (C1 * r) from by
              linarith [show 2 * (2 * (2 * C1) * r) = 8 * (C1 * r) by ring])
            (show 0 ≤ 3 * δ by linarith)
          linarith [show 3 * δ * (16 * (C1 * r)) / 4 = 12 * C1 * r * δ by ring]
        refine h1.trans ?_
        have e2 : s ^ 2 = r ^ (1 / 50 : ℝ) * (r * δ) := by
          have e3 : r * δ = r ^ (19 / 10 : ℝ) := by
            rw [hδ]
            conv_lhs => arg 1; rw [← rpow_one r]
            rw [← rpow_add hr00]
            norm_num
          rw [e3, ← rpow_add hr00, hs, ← rpow_natCast, ← rpow_mul hr00.le]
          norm_num
        rw [e2]
        have h4 := mul_le_mul_of_nonneg_right h12 (mul_nonneg hr00.le hδ0)
        linarith [show 12 * C1 * r * δ = 12 * C1 * (r * δ) by ring]
    refine ((l1.trans hval l2).trans hval l3).mono ?_
    have h1 := dist_triangle4 u1 u v v1
    rw [dist_comm u1 u] at h1
    have e1 : (10 * K2 + 7) * s = 5 * K2 * s + 5 * K2 * s + 7 * s := by ring
    linarith
  refine le_trans (measure_mono_ae ?_) total
  filter_upwards [good] with a ha hfail
  by_contra hcon
  exact hfail (ha hcon)

end Ch2
end ProximityRoutesKPZ
