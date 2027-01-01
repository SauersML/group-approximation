/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.Lemma51
public import ProximityRoutesKPZ.Mix
public import ProximityRoutesKPZ.Shift
public import ProximityRoutesKPZ.CutMeas
public import ProximityRoutesKPZ.Law

/-!
# Chapter 2, §5: tools for walks which cross the strip

Cutting a walk at the faces, the lower bound for its cost, short connections between all places of
a box, moving a walk into a wider map, and the law of the cost across the strip.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Cut
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

variable {E : Set ℂ → ℂ → ℂ → Prop} {V W : Set ℂ} {μ α : ℝ} {M : Map}

/-! ### Cutting walks at the faces -/

lemma walk_getD {x y : ℂ} {l : List ℂ} (w : Walk M x y l) :
    l.getD 0 0 = x ∧ l.getD (l.length - 1) 0 = y ∧ 0 < l.length := by
  have l0 : l ≠ [] := by
    intro h
    have := w.head
    rw [h] at this
    simp at this
  have pos := List.length_pos_of_ne_nil l0
  have h1 := w.head
  have h2 := w.last
  rw [List.head?_eq_getElem?] at h1
  rw [List.getLast?_eq_getElem?] at h2
  refine ⟨?_, ?_, pos⟩
  · rw [List.getD_eq_getElem?_getD, h1, Option.getD_some]
  · rw [List.getD_eq_getElem?_getD, h2, Option.getD_some]

/-- A walk can be cut at each of its points. -/
lemma walk_split_at (hval : Valid M) {x y : ℂ} {l : List ℂ} (w : Walk M x y l) {i : ℕ}
    (hi : i < l.length) :
    Walk M x (l.getD i 0) (l.take (i + 1)) ∧ Walk M (l.getD i 0) y (l.drop i) ∧
      cost M (l.take (i + 1)) + cost M (l.drop i) = cost M l ∧
      0 ≤ cost M (l.take (i + 1)) ∧ 0 ≤ cost M (l.drop i) := by
  obtain ⟨h0, h1, pos⟩ := walk_getD w
  have a := seg_walk w (Nat.zero_le i) hi
  have b := seg_walk w (show i ≤ l.length - 1 by omega) (show l.length - 1 < l.length by omega)
  have e : l.take (l.length - 1 + 1) = l := List.take_of_length_le (by omega)
  rw [e] at b
  rw [List.drop_zero, h0] at a
  rw [h1] at b
  have c0 : cost M (l.take (0 + 1)) = 0 := by
    have e1 : l.take (0 + 1) = [l[0]] := by
      have := List.take_succ_eq_append_getElem (l := l) (i := 0) pos
      simpa using this
    rw [e1]
    rfl
  refine ⟨a.1, b.1, ?_, cost_nonneg hval _, cost_nonneg hval _⟩
  rw [b.2]
  ring

/-- The points of a walk are not far from its start. -/
lemma dist_start_le (hval : Valid M) {x y : ℂ} {l : List ℂ} (w : Walk M x y l) {p : ℂ}
    (hp : p ∈ l) : dist x p ≤ M.μ * cost M l := by
  have μ0 : 0 < M.μ := one_pos.trans_le hval.one_le_μ
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hp
  obtain ⟨a, -, c, -, c2⟩ := walk_split_at hval w hi
  have gp : l.getD i 0 = p := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, e]
  rw [gp] at a
  have := dist_le_cost hval _ _ _ a.head a.last
  rw [div_le_iff₀ μ0, mul_comm] at this
  exact this.trans (mul_le_mul_of_nonneg_left (by linarith) μ0.le)

/-- A walk until it first reaches the right face. -/
lemma first_right (hval : Valid M) (hn : M.n ≠ 0) {x y : ℂ} {l : List ℂ} (w : Walk M x y l)
    (hyn : y.re = M.n) (hx : x.re ≠ M.n) :
    ∃ f m r, Walk M x f m ∧ Walk M f y r ∧ cost M m + cost M r = cost M l ∧ f.re = M.n ∧
      (∀ p ∈ m, p ∈ l) ∧ On M.E M.V f f ∧
      m.IsChain (fun p q => Step M p q ∧ (On M.E M.V p q ∨ (p.re = 0 ∧ q.re = 0))) := by
  classical
  obtain ⟨h0, h1, pos⟩ := walk_getD w
  have ex : ∃ i, i < l.length ∧ (l.getD i 0).re = M.n :=
    ⟨l.length - 1, by omega, by rw [h1]; exact hyn⟩
  set i := Nat.find ex with hi
  obtain ⟨il, fr⟩ := Nat.find_spec ex
  rw [← hi] at il fr
  have i0 : i ≠ 0 := by
    intro h
    rw [h, h0] at fr
    exact hx fr
  have before : ∀ k < i, (l.getD k 0).re ≠ M.n := by
    intro k hk h
    exact Nat.find_min ex hk ⟨by omega, h⟩
  obtain ⟨a, b, c, -, -⟩ := walk_split_at hval w il
  have gd : ∀ k (h : k < l.length), l.getD k 0 = l[k] := by
    intro k h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  have chain : (l.take (i + 1)).IsChain
      (fun p q => Step M p q ∧ (On M.E M.V p q ∨ (p.re = 0 ∧ q.re = 0))) := by
    rw [List.isChain_iff_getElem]
    intro k hk
    have hk' : k < i ∧ k + 1 < l.length := by
      rw [List.length_take] at hk
      omega
    simp only [List.getElem_take]
    have st := w.chain.getElem k hk'.2
    refine ⟨st, ?_⟩
    obtain ⟨-, -, h | ⟨e, face⟩⟩ := st
    · exact Or.inl h
    rcases face with face | face
    · exact Or.inr ⟨face, e ▸ face⟩
    · exact absurd face (gd k (by omega) ▸ before k hk'.1)
  refine ⟨l.getD i 0, l.take (i + 1), l.drop i, a, b, c, fr,
    fun p hp => List.mem_of_mem_take hp, ?_, chain⟩
  have last := chain.getElem (i - 1) (by rw [List.length_take]; omega)
  simp only [List.getElem_take] at last
  have e1 : l[i - 1 + 1]'(by omega) = l.getD i 0 := by
    rw [gd i il]
    congr 1
    omega
  rw [e1] at last
  rcases last.2 with h | ⟨-, h⟩
  · exact On.right h
  · exact absurd (fr.symm.trans h) hn

/-- A walk from its last point on the left face. -/
lemma last_left (hval : Valid M) (hn : M.n ≠ 0) {x y : ℂ} {l : List ℂ} (w : Walk M x y l)
    (hx : x.re = 0) (hy : y.re ≠ 0) :
    ∃ z pre post, l = pre ++ z :: post ∧ z.re = 0 ∧ (∀ p ∈ post, p.re ≠ 0) ∧
      Walk M z y (z :: post) ∧ cost M (z :: post) ≤ cost M l ∧ On M.E M.V z z ∧
      (z :: post).IsChain
        (fun p q => Step M p q ∧ (On M.E M.V p q ∨ (p.re = M.n ∧ q.re = M.n))) := by
  classical
  obtain ⟨h0, h1, pos⟩ := walk_getD w
  have gd : ∀ k (h : k < l.length), l.getD k 0 = l[k] := by
    intro k h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  set N := l.length - 1 with hN
  set i := Nat.findGreatest (fun i => (l.getD i 0).re = 0) N with hi
  have zr : (l.getD i 0).re = 0 :=
    Nat.findGreatest_spec (P := fun i => (l.getD i 0).re = 0) (Nat.zero_le N) (by rw [h0]; exact hx)
  have iN : i ≤ N := Nat.findGreatest_le N
  have after : ∀ k, i < k → k ≤ N → (l.getD k 0).re ≠ 0 := fun k hk hkN =>
    Nat.findGreatest_is_greatest hk hkN
  have il : i < l.length := by omega
  have iN' : i < N := by
    rcases eq_or_lt_of_le iN with h | h
    · rw [h, h1] at zr
      exact absurd zr hy
    · exact h
  obtain ⟨-, b, c, c1, -⟩ := walk_split_at hval w il
  have dr : l.drop i = l.getD i 0 :: l.drop (i + 1) := by
    rw [gd i il]
    exact List.drop_eq_getElem_cons il
  have split : l = l.take i ++ l.getD i 0 :: l.drop (i + 1) := by
    rw [← dr, List.take_append_drop]
  have post : ∀ p ∈ l.drop (i + 1), p.re ≠ 0 := by
    intro p hp
    obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 hp
    rw [List.getElem_drop] at e
    have hk' : i + 1 + k < l.length := by
      rw [List.length_drop] at hk
      omega
    rw [← e, ← gd _ hk']
    exact after _ (by omega) (by omega)
  have chain : (l.drop i).IsChain
      (fun p q => Step M p q ∧ (On M.E M.V p q ∨ (p.re = M.n ∧ q.re = M.n))) := by
    rw [List.isChain_iff_getElem]
    intro k hk
    have hk' : i + k + 1 < l.length := by
      rw [List.length_drop] at hk
      omega
    simp only [List.getElem_drop]
    have st := w.chain.getElem (i + k) hk'
    refine ⟨st, ?_⟩
    obtain ⟨-, -, h | ⟨e, face⟩⟩ := st
    · exact Or.inl h
    rcases face with face | face
    · exact absurd (e.symm.trans face) (gd _ hk' ▸ after (i + k + 1) (by omega) (by omega))
    · exact Or.inr ⟨face, e ▸ face⟩
  rw [dr] at chain b c
  refine ⟨l.getD i 0, l.take i, l.drop (i + 1), split, zr, post, b, by linarith, ?_, chain⟩
  have len : 0 + 1 < (l.getD i 0 :: l.drop (i + 1)).length := by
    rw [List.length_cons, List.length_drop]
    omega
  have first := chain.getElem 0 len
  rcases first.2 with h | ⟨h, -⟩
  · exact On.left h
  · exact absurd (zr.symm.trans h).symm hn

/-- **A walk across the strip costs at least about its width.** -/
lemma cross_lower (hE : IsNetworkRule E) {K C1 ρ : ℝ} {n : ℕ} {o x y : ℂ} {l : List ℂ}
    (hval : Valid ⟨E, V, n, μ, K⟩) (hn : 1 ≤ n) (hGP : GeneralPosition V) (hC1 : 1 ≤ C1)
    (hb : Big C1 ρ) (hL : Low E V μ C1 o ρ) (w : Walk ⟨E, V, n, μ, K⟩ x y l) (hx : x.re = 0)
    (hy : y.re = n) (near : ∀ p ∈ l, dist p o ≤ C1 * ρ) :
    n - ρ ^ (24 / 25 : ℝ) ≤ cost ⟨E, V, n, μ, K⟩ l := by
  set M : Map := ⟨E, V, n, μ, K⟩ with hM
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn' : M.n ≠ 0 := n0.ne'
  obtain ⟨f, m, r, w1, -, c, fr, sub, ff, chain1⟩ := first_right hval hn' w hy
    (by rw [hx]; exact n0.ne)
  obtain ⟨z, pre, post, split, zr, -, w2, c2, zz, chain2⟩ := last_left hval hn' w1 hx
    (by rw [fr]; exact n0.ne')
  have memm : ∀ p ∈ z :: post, p ∈ m := fun p hp => by
    rw [split]
    exact List.mem_append_right _ hp
  have both : (z :: post).IsChain (On E V) := by
    have h1 : (z :: post).IsChain
        (fun p q => Step M p q ∧ (On M.E M.V p q ∨ (p.re = 0 ∧ q.re = 0))) := by
      rw [split] at chain1
      exact chain1.right_of_append
    rw [List.isChain_iff_getElem] at h1 chain2 ⊢
    intro k hk
    rcases (h1 k hk).2 with h | ⟨a, -⟩
    · exact h
    rcases (chain2 k hk).2 with h | ⟨b, -⟩
    · exact h
    exact absurd (a.symm.trans b) n0.ne
  have strips : ∀ p ∈ z :: post, p ∈ strip M := by
    intro p hp
    obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 hp
    rcases k with _ | k
    · rw [List.getElem_cons_zero] at e
      subst e
      exact ⟨zr.ge, zr.le.trans (Nat.cast_nonneg _)⟩
    · have := (w2.chain.getElem k hk).2.1
      rwa [e] at this
  have cst_eq := (walk_of_route hval _ _ _ both strips w2.head w2.last).2
  have hμ : 1 ≤ μ := hval.one_le_μ
  have zm : z ∈ l := sub z (memm z List.mem_cons_self)
  have fm : f ∈ l := sub f (memm f (List.mem_of_getLast? w2.last))
  have L := hL.lower hGP hE hμ hb hC1 both w2.head w2.last zz ff (near z zm) (near f fm)
  have d : (n : ℝ) ≤ dist z f := by
    have := Complex.re_le_norm (f - z)
    rw [Complex.sub_re, fr, zr, sub_zero] at this
    rwa [dist_comm, dist_eq_norm]
  have r0 : 0 ≤ cost M r := cost_nonneg hval r
  change cost M (z :: post) = pathLength (z :: post) / μ at cst_eq
  linarith

/-- A walk to the right face which is nearly the cheapest. -/
lemma exists_near_opt (hval : Valid M) (hc : Connected M) {o : ℂ} (ho : OnMap M o) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ y l, Walk M o y l ∧ y.re = M.n ∧ cost M l < toRight M o + ε := by
  have zero : (⟨M.n, 0⟩ : ℂ) ∈ strip M := ⟨hval.n_nonneg, le_rfl⟩
  have ne : (d M o '' {y | y ∈ strip M ∧ y.re = M.n}).Nonempty := ⟨_, _, ⟨zero, rfl⟩, rfl⟩
  obtain ⟨_, ⟨y, ⟨ys, ye⟩, rfl⟩, lt⟩ := exists_lt_of_csInf_lt ne
    (show sInf (d M o '' {y | y ∈ strip M ∧ y.re = M.n}) < toRight M o + ε / 2 from
      lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨l, hl, lt'⟩ := exists_walk_lt (hc o y ho ⟨ys, Or.inr (Or.inr ye)⟩) (half_pos hε)
  exact ⟨y, l, hl, ye, by linarith⟩

/-! ### Short connections between all places of a box -/

/-- Any two places of the box are joined at a cost of the order of their distance. -/
def Conn (M : Map) (K2 : ℝ) (m : ℕ) (h : ℝ) : Prop :=
  ∀ i ∈ sqr m, ∀ j ∈ sqr m, xc (cellAt 0 i) ∈ strip M → xc (cellAt 0 j) ∈ strip M →
    ∀ u u', OnMap M u → dist u (xc (cellAt 0 i)) ≤ 1 → OnMap M u' →
      dist u' (xc (cellAt 0 j)) ≤ 1 →
        Cheap M u u' (K2 * (dist (xc (cellAt 0 i)) (xc (cellAt 0 j)) + h))

lemma Conn.cheap {E : Set ℂ → ℂ → ℂ → Prop} {V : Set ℂ} {N m : ℕ} {μ K K2 h : ℝ}
    (hc : Conn ⟨E, V, N, μ, K⟩ K2 m h) (hN : 1 ≤ N) (hK2 : 0 ≤ K2) {u u' : ℂ}
    (hu : OnMap ⟨E, V, N, μ, K⟩ u) (hu' : OnMap ⟨E, V, N, μ, K⟩ u') (du : dist u 0 + 4 ≤ m)
    (du' : dist u' 0 + 4 ≤ m) : Cheap ⟨E, V, N, μ, K⟩ u u' (K2 * (dist u u' + 2 + h)) := by
  obtain ⟨q, q0, qN, uq, q1, q2⟩ := exists_strip_cell hN hu.1.1 hu.1.2
  obtain ⟨q', q0', qN', uq', q1', q2'⟩ := exists_strip_cell hN hu'.1.1 hu'.1.2
  obtain ⟨i, hi, ei⟩ := mem_box (x0 := 0) q1 q2 le_rfl du
  obtain ⟨j, hj, ej⟩ := mem_box (x0 := 0) q1' q2' le_rfl du'
  subst ei ej
  refine (hc i hi j hj ⟨q0, qN⟩ ⟨q0', qN'⟩ u u' hu uq hu' uq').mono
    (mul_le_mul_of_nonneg_left ?_ hK2)
  have := dist_triangle4 (xc (cellAt 0 i)) u u' (xc (cellAt 0 j))
  rw [dist_comm (xc (cellAt 0 i)) u] at this
  linarith

lemma exists_conn (K : ℝ) (hK : 1 ≤ K) : ∃ K2 C c h0 : ℝ, 0 < K2 ∧ 0 < C ∧ 0 < c ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ω : Ω → Set ℂ),
      IsPoissonProcess P ω → ∀ E, IsNetworkRule E → ∀ (N : ℕ) (μ : ℝ), 1 ≤ μ → ∀ (m : ℕ),
        ∀ h ≥ h0, P {a | ¬ Conn ⟨E, ω a, N, μ, K⟩ K2 m h}
          ≤ ENNReal.ofReal ((2 * m + 1) ^ 4 * (C * exp (-c * h ^ (1 / 25 : ℝ)))) := by
  obtain ⟨K2, C, c, h0, hK2, hC, hc, hconn⟩ := exists_connections.{u} K hK
  refine ⟨K2, C, c, h0, hK2, hC, hc, fun Ω _ P _ ω hω E hE N μ hμ m h hh => ?_⟩
  set e : ℝ := C * exp (-c * h ^ (1 / 25 : ℝ)) with he
  have e0 : 0 ≤ e := mul_nonneg hC.le (exp_pos _).le
  set B : (ℤ × ℤ) × (ℤ × ℤ) → Set Ω := fun p =>
    {a | xc (cellAt 0 p.1) ∈ strip ⟨E, ∅, N, μ, K⟩ ∧ xc (cellAt 0 p.2) ∈ strip ⟨E, ∅, N, μ, K⟩ ∧
      ¬ ∀ u u', OnMap ⟨E, ω a, N, μ, K⟩ u → dist u (xc (cellAt 0 p.1)) ≤ 1 →
        OnMap ⟨E, ω a, N, μ, K⟩ u' → dist u' (xc (cellAt 0 p.2)) ≤ 1 →
          Cheap ⟨E, ω a, N, μ, K⟩ u u'
            (K2 * (dist (xc (cellAt 0 p.1)) (xc (cellAt 0 p.2)) + h))} with hB
  have one : ∀ p, P (B p) ≤ ENNReal.ofReal e := by
    intro p
    by_cases hp : xc (cellAt 0 p.1) ∈ strip ⟨E, ∅, N, μ, K⟩ ∧
        xc (cellAt 0 p.2) ∈ strip ⟨E, ∅, N, μ, K⟩
    swap
    · refine le_of_eq_of_le (measure_mono_null (t := ∅) (fun a ha => ?_) measure_empty) bot_le
      exact hp ⟨ha.1, ha.2.1⟩
    refine le_trans (measure_mono fun a ha => ?_)
      (hconn Ω P ω hω E hE N μ (Nat.cast_nonneg _) hμ _ _ hp.1 hp.2 h hh)
    exact ha.2.2
  have sub : {a | ¬ Conn ⟨E, ω a, N, μ, K⟩ K2 m h} ⊆ ⋃ p ∈ sqr m ×ˢ sqr m, B p := by
    intro a ha
    by_contra hcon
    refine ha fun i hi j hj si sj u u' hu du hu' du' => ?_
    by_contra hno
    refine hcon (mem_iUnion₂.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩, si, sj, fun H => ?_⟩)
    exact hno (H u u' hu du hu' du')
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun p _ => one p).trans ?_))
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [Finset.card_product, card_sqr]
  push_cast
  ring

/-! ### Moving walks into another map -/

/-- The points within `23 σ` of a point lie in the region where the two configurations agree. -/
lemma on_transfer (hE : IsNetworkRule E) {c : ℂ} {m : ℕ} {σ : ℝ} (hσ : 10 ≤ σ)
    (hocc : AllOcc V c m σ) {R : Set ℂ} (hVW : V ∩ R = W ∩ R) {p q : ℂ} (h : On E V p q)
    (hp : dist p c + 2 ≤ m) (hR : ∀ z : ℂ, dist z p ≤ 23 * σ → z ∈ R) : On E W p q := by
  obtain ⟨a, b, ha, hb, e, pa, qa⟩ := h
  obtain ⟨i, hi, pxc⟩ := exists_cell (n := m) (w := p) (x := c) hp
  set t := xc (cellAt c i) with ht
  have occ := hocc i hi
  obtain ⟨na, nb⟩ := occ.near hσ hE e pa pxc
  have ballR : ∀ z ∈ ball t (22 * σ), z ∈ R := by
    intro z hz
    refine hR z ?_
    have := dist_triangle z t p
    rw [dist_comm t p] at this
    linarith [mem_ball.1 hz]
  have agree : V ∩ ball t (22 * σ) = W ∩ ball t (22 * σ) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(hVW ▸ ⟨h1, ballR z h2⟩ : z ∈ W ∩ R).1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(hVW.symm ▸ ⟨h1, ballR z h2⟩ : z ∈ V ∩ R).1, h2⟩
  have mem : ∀ z ∈ V, dist z t ≤ 7 * σ → z ∈ W := by
    intro z hz d
    have : z ∈ V ∩ ball t (22 * σ) := ⟨hz, mem_ball.2 (by linarith)⟩
    rw [agree] at this
    exact this.1
  exact ⟨a, b, mem a ha na, mem b hb nb, adj_of_agree hE hσ occ agree e pa pxc, pa, qa⟩

lemma transfer_list {M N : Map} (φ : ℂ → ℂ) : ∀ (l : List ℂ) (x y : ℂ),
    l.IsChain (fun p q => Step N (φ p) (φ q) ∧ stepCost N (φ p) (φ q) ≤ stepCost M p q) →
      l.head? = some x → l.getLast? = some y →
        Walk N (φ x) (φ y) (l.map φ) ∧ cost N (l.map φ) ≤ cost M l := by
  intro l
  induction l with
  | nil => intro x y _ hx; simp at hx
  | cons a t ih =>
    intro x y chain hx hy
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hy
      subst hy
      exact ⟨⟨List.isChain_singleton _, rfl, rfl⟩, le_rfl⟩
    | cons b t =>
      have c := List.isChain_cons_cons.1 chain
      rw [List.getLast?_cons_cons] at hy
      obtain ⟨w, le⟩ := ih b y c.2 rfl hy
      refine ⟨⟨?_, rfl, ?_⟩, ?_⟩
      · exact List.isChain_cons_cons.2 ⟨c.1.1, w.chain⟩
      · rw [List.map_cons, List.map_cons, List.getLast?_cons_cons]
        exact w.last
      · exact add_le_add c.1.2 le

/-! ### The law of the cost across the strip -/

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ω : Ω → Set ℂ}

/-- The cost across the strip from `x`, in its measurable form. -/
noncomputable def acr (E : Set ℂ → ℂ → ℂ → Prop) (μ K : ℝ) (n : ℕ) (x : ℂ) (V : Set ℂ) : ℝ :=
  level ⟨E, V, n, μ, K⟩ (rightFace n) x 0

lemma measurable_acr (h : IsPoissonProcess P ω) (hE : IsNetworkRule E) {K : ℝ} (hμ : 1 ≤ μ)
    (hK : 1 ≤ K) (n : ℕ) {x : ℂ} (hx : x.re = 0) : Measurable fun a => acr E μ K n x (ω a) := by
  have hv : Valid ⟨E, ∅, n, μ, K⟩ := ⟨hμ, hK, Nat.cast_nonneg _⟩
  exact measurable_level ⟨h.locallyFinite, h.measurable_count⟩ hE hv (isClosed_rightFace _)
    measurable_id measurable_const measurable_const
    fun _ => ⟨hx.ge, hx.le.trans (Nat.cast_nonneg _)⟩

lemma acr_eq {K : ℝ} (hμ : 1 ≤ μ) (hK : 1 ≤ K) {n : ℕ} {x : ℂ} (hx : x.re = 0)
    (hc : Connected ⟨E, V, n, μ, K⟩) : acr E μ K n x V = toRight ⟨E, V, n, μ, K⟩ x := by
  have valid : Valid ⟨E, V, n, μ, K⟩ := ⟨hμ, hK, Nat.cast_nonneg _⟩
  exact level_right valid fun y ys ye =>
    hc x y ⟨⟨hx.ge, hx.le.trans (Nat.cast_nonneg _)⟩, Or.inr (Or.inl hx)⟩
      ⟨ys, Or.inr (Or.inr ye)⟩

/-- All processes and all sources on the left face give the same law. -/
lemma lintegral_acr {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {ω' : Ω' → Set ℂ} (h : IsPoissonProcess P ω)
    (h' : IsPoissonProcess P' ω') (hE : IsNetworkRule E) {K : ℝ} (hμ : 1 ≤ μ) (hK : 1 ≤ K)
    (n : ℕ) {x : ℂ} (hx : x.re = 0) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ a, F (acr E μ K n x (ω' a)) ∂P' = ∫⁻ a, F (acr E μ K n 0 (ω a)) ∂P := by
  have hv : Valid ⟨E, ∅, n, μ, K⟩ := ⟨hμ, hK, Nat.cast_nonneg _⟩
  have face : 0 ≤ x.re ∧ x.re ≤ n := ⟨hx.ge, hx.le.trans (Nat.cast_nonneg _)⟩
  -- the same process
  have same : ∫⁻ a, F (acr E μ K n x (ω a)) ∂P = ∫⁻ a, F (acr E μ K n 0 (ω a)) ∂P := by
    have e1 : ∀ z : ℂ, z.re = 0 → ∫⁻ a, F (acr E μ K n z (ω a)) ∂P
        = ∫⁻ a, F (toRight ⟨E, ω a, n, μ, K⟩ z) ∂P := by
      intro z hz
      refine lintegral_congr_ae ?_
      filter_upwards [ae_connected h hE hv] with a conn
      rw [acr_eq hμ hK hz conn]
    rw [e1 x hx, e1 0 Complex.zero_re]
    have := lintegral_toRight_shift h hE hv (o := 0) (v := x) Complex.zero_re hx F hF
    rwa [zero_add] at this
  rw [← same]
  -- another process
  set G : Law.Config → ℝ := fun V => level ⟨E, V.1, n, μ, K⟩ (rightFace n) x 0 with hG
  have Gm : Measurable G :=
    measurable_level (ω := fun V : Law.Config => V.1) Law.randomPoints hE hv
      (isClosed_rightFace n) measurable_id measurable_const measurable_const fun _ => face
  have m : Measurable fun V => F (G V) := hF.comp Gm
  change ∫⁻ a, F (G (Law.conf h' a)) ∂P' = ∫⁻ a, F (G (Law.conf h a)) ∂P
  rw [← lintegral_map m (Law.measurable_conf h'), ← lintegral_map m (Law.measurable_conf h),
    Law.map_conf_eq h' h]

end Ch2
end ProximityRoutesKPZ
