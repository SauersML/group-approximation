/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.Cor52

/-!
# Walks of the cut map and routes of the network

Vertices near the ends of a walk along the edges, a walk from the left face made out of a walk
along the edges, and the parts of a walk across the strip.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Cut
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

variable {E : Set ℂ → ℂ → ℂ → Prop} {V : Set ℂ} {μ K : ℝ}

/-- Vertices near the two ends of a walk along the edges, which are joined by a route no longer
than the walk. -/
lemma walk_vertices (hV : GeneralPosition V) (hE : IsNetworkRule E) {c : ℂ} {m : ℕ} {σ : ℝ}
    (hσ : 10 ≤ σ) (hocc : AllOcc V c m σ) {l : List ℂ} {x y : ℂ} (chain : l.IsChain (On E V))
    (hx : l.head? = some x) (hy : l.getLast? = some y) (hyy : On E V y y) (hxm : dist x c + 2 ≤ m)
    (hym : dist y c + 2 ≤ m) :
    ∃ v w : ℂ, v ∈ V ∧ w ∈ V ∧ On E V x v ∧ On E V w y ∧ dist v x ≤ 8 * σ ∧
      dist w y ≤ 8 * σ ∧ routeDist E V {v} {w} ≤ pathLength l := by
  have len0 : 0 ≤ pathLength l :=
    le_trans dist_nonneg (dist_le_pathLength_of_mem l x x hx (List.mem_of_head? hx))
  rcases lift_walk hV hE l x y chain hx hy hyy with h | ⟨a, b, c', d, v, w, r, ha, hb, e1, x1,
      hc, hd, e2, y2, hv, hw, hr, hlen⟩
  · obtain ⟨a, b, ha, hb, e, xa, ya⟩ := h
    have h1 := (short_edge hE hσ hocc e xa hxm).1
    have h2 := (short_edge hE hσ hocc e ya hym).1
    have conn : Connects E V {a} {a} [a] :=
      ⟨fun z hz => (List.mem_singleton.1 hz) ▸ ha, List.isChain_singleton _, ⟨a, rfl, rfl⟩,
        ⟨a, rfl, rfl⟩⟩
    refine ⟨a, a, ha, ha, ⟨a, b, ha, hb, e, xa, left_mem_segment ℝ a b⟩,
      ⟨a, b, ha, hb, e, left_mem_segment ℝ a b, ya⟩, h1, h2, (routeDist_le conn).trans ?_⟩
    simpa [pathLength] using len0
  have hvV : v ∈ V := by
    rcases hv with rfl | rfl
    exacts [ha, hb]
  have hwV : w ∈ V := by
    rcases hw with rfl | rfl
    exacts [hc, hd]
  have xv : dist v x ≤ 8 * σ := by
    have := short_edge hE hσ hocc e1 x1 hxm
    rcases hv with rfl | rfl
    exacts [this.1, this.2]
  have yw : dist w y ≤ 8 * σ := by
    have := short_edge hE hσ hocc e2 y2 hym
    rcases hw with rfl | rfl
    exacts [this.1, this.2]
  have onv : On E V x v := by
    refine ⟨a, b, ha, hb, e1, x1, ?_⟩
    rcases hv with rfl | rfl
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  have onw : On E V w y := by
    refine ⟨c', d, hc, hd, e2, ?_, y2⟩
    rcases hw with rfl | rfl
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  refine ⟨v, w, hvV, hwV, onv, onw, xv, yw, (routeDist_le hr).trans ?_⟩
  linarith [dist_nonneg (x := x) (y := v), dist_nonneg (x := w) (y := y)]

/-- A step along an edge costs its length divided by `μ`. -/
lemma Cheap.edge {M : Map} (h : Valid M) {p q : ℂ} (hp : p ∈ strip M) (hq : q ∈ strip M)
    (on : OnEdge M p q) : Cheap M p q (dist p q / M.μ) := by
  have w := walk_step (M := M) (p := p) (q := q) ⟨hp, hq, Or.inl on⟩
  refine ⟨⟨_, w⟩, (d_le_cost h w).trans (le_of_eq ?_)⟩
  simp only [cost, add_zero, stepCost, if_pos on]

/-- From any point of the left face, along a walk of edges which starts to the left of the strip
and ends to the right of it. -/
lemma face_walk (hE : IsNetworkRule E) {n : ℕ} (hval : Valid ⟨E, V, n, μ, K⟩) (hn : 1 ≤ n)
    {m : ℕ} {σ B : ℝ} (hσ : 10 ≤ σ) (hocc : AllOcc V 0 m σ) {l : List ℂ} {p q s : ℂ}
    (chain : l.IsChain (On E V)) (hp : l.head? = some p) (hq : l.getLast? = some q)
    (hpre : p.re ≤ 0) (hqre : (n : ℝ) ≤ q.re) (hs : s.re = 0)
    (near : ∀ z ∈ l, dist z 0 + 2 ≤ m) (hB : ∀ z ∈ l, z.re ≤ 0 → dist z p ≤ B) :
    ∃ f : ℂ, f ∈ strip ⟨E, V, n, μ, K⟩ ∧ f.re = n ∧
      Cheap ⟨E, V, n, μ, K⟩ s f (K * (dist s p + B + 8 * σ) + pathLength l / μ) := by
  set M : Map := ⟨E, V, n, μ, K⟩ with hM
  have μ0 : 0 < μ := one_pos.trans_le hval.one_le_μ
  have K0 : (0 : ℝ) ≤ K := zero_le_one.trans hval.one_le_K
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set L : ℕ := l.length with hL
  have len : 0 < L := by
    rcases l with _ | ⟨z, t⟩
    · simp at hp
    · simp [hL]
  set v : ℕ → ℂ := fun k => l.getD k 0 with hv
  have gd : ∀ k (h : k < L), v k = l[k]'h := fun k h => List.getD_eq_getElem _ _ h
  have v0 : v 0 = p := by
    rw [List.head?_eq_getElem?] at hp
    change l.getD 0 0 = p
    rw [List.getD_eq_getElem?_getD, hp, Option.getD_some]
  have vl : v (L - 1) = q := by
    rw [List.getLast?_eq_getElem?, ← hL] at hq
    change l.getD (L - 1) 0 = q
    rw [List.getD_eq_getElem?_getD, hq, Option.getD_some]
  have mem : ∀ k < L, v k ∈ l := fun k hk => by
    rw [gd k hk]
    exact List.getElem_mem hk
  have on : ∀ k, k + 1 < L → On E V (v k) (v (k + 1)) := fun k hk => by
    rw [gd k (by omega), gd (k + 1) hk]
    exact chain.getElem k hk
  classical
  set i : ℕ := Nat.findGreatest (fun k => (v k).re ≤ 0) (L - 1) with hi
  have ire : (v i).re ≤ 0 :=
    Nat.findGreatest_spec (P := fun k => (v k).re ≤ 0) (Nat.zero_le _) (by rw [v0]; exact hpre)
  have iL : i ≤ L - 1 := Nat.findGreatest_le _
  have after : ∀ k, i < k → k ≤ L - 1 → 0 < (v k).re := fun k hk hkL =>
    not_le.1 (Nat.findGreatest_is_greatest hk hkL)
  have iL' : i < L - 1 := by
    rcases eq_or_lt_of_le iL with h | h
    · rw [h, vl] at ire
      linarith
    · exact h
  have ex : ∃ k, i < k ∧ (n : ℝ) ≤ (v k).re := ⟨L - 1, iL', by rw [vl]; exact hqre⟩
  set j : ℕ := Nat.find ex with hj
  obtain ⟨ij, jre⟩ := Nat.find_spec ex
  rw [← hj] at ij jre
  have jL : j ≤ L - 1 := Nat.find_min' ex ⟨iL', by rw [vl]; exact hqre⟩
  have before : ∀ k, i < k → k < j → (v k).re < n := fun k hk hkj =>
    not_le.1 fun h => Nat.find_min ex hkj ⟨hk, h⟩
  have jj : i < j - 1 → (v (j - 1)).re < n := fun h => before _ h (by omega)
  have jlow : (v (j - 1)).re < n := by
    rcases eq_or_lt_of_le (show i ≤ j - 1 by omega) with h | h
    · rw [← h]
      linarith
    · exact jj h
  have i1 : 0 < (v (i + 1)).re := after _ (by omega) (by omega)
  -- the two crossing points
  set t : ℝ := -(v i).re / ((v (i + 1)).re - (v i).re) with ht
  have den1 : 0 < (v (i + 1)).re - (v i).re := by linarith
  have t0 : 0 ≤ t := div_nonneg (by linarith) den1.le
  have t1 : t ≤ 1 := by
    rw [ht, div_le_one den1]
    linarith
  set z : ℂ := v i + t • (v (i + 1) - v i) with hz
  have zre : z.re = 0 := by
    have e : t * ((v (i + 1)).re - (v i).re) = -(v i).re := div_mul_cancel₀ _ den1.ne'
    rw [hz, Complex.add_re, Complex.smul_re, Complex.sub_re, smul_eq_mul, e, add_neg_cancel]
  set t' : ℝ := ((n : ℝ) - (v (j - 1)).re) / ((v j).re - (v (j - 1)).re) with ht'
  have den2 : 0 < (v j).re - (v (j - 1)).re := by linarith
  have t0' : 0 ≤ t' := div_nonneg (by linarith) den2.le
  have t1' : t' ≤ 1 := by
    rw [ht', div_le_one den2]
    linarith
  set f : ℂ := v (j - 1) + t' • (v j - v (j - 1)) with hf
  have fre : f.re = n := by
    have e : t' * ((v j).re - (v (j - 1)).re) = n - (v (j - 1)).re := div_mul_cancel₀ _ den2.ne'
    rw [hf, Complex.add_re, Complex.smul_re, Complex.sub_re, smul_eq_mul, e, add_sub_cancel]
  have seg : ∀ (a b : ℂ) (r : ℝ), 0 ≤ r → r ≤ 1 → a + r • (b - a) ∈ segment ℝ a b := by
    intro a b r r0 r1
    rw [segment_eq_image']
    exact ⟨r, ⟨r0, r1⟩, rfl⟩
  have zseg : z ∈ segment ℝ (v i) (v (i + 1)) := seg _ _ t t0 t1
  have fseg : f ∈ segment ℝ (v (j - 1)) (v j) := seg _ _ t' t0' t1'
  have zs : z ∈ strip M := ⟨zre.ge, zre.le.trans (Nat.cast_nonneg _)⟩
  have fs : f ∈ strip M := ⟨by rw [fre]; exact Nat.cast_nonneg _, fre.le⟩
  have sub : ∀ {a b c d : ℂ}, On E V a b → c ∈ segment ℝ a b → d ∈ segment ℝ a b →
      OnEdge M c d := by
    rintro a b c d ⟨a', b', ha', hb', e, sa, sb⟩ hc hd
    have h := (convex_segment a' b').segment_subset sa sb
    exact ⟨a', b', ha', hb', e, h hc, h hd⟩
  have mids : ∀ k, i < k → k < j → v k ∈ strip M := fun k hk hkj =>
    ⟨(after k hk (by omega)).le, (before k hk hkj).le⟩
  have onj : On E V (v (j - 1)) (v j) := by
    have := on (j - 1) (by omega)
    rwa [show j - 1 + 1 = j by omega] at this
  -- the walk from `z` to `f`
  have walk : Cheap M z f ((∑ k ∈ Finset.Ico i j, dist (v k) (v (k + 1))) / μ) := by
    rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with h | h
    · have hj1 : j - 1 = i := by omega
      have hj2 : j = i + 1 := by omega
      have fseg' : f ∈ segment ℝ (v i) (v (i + 1)) := by rwa [hj1, hj2] at fseg
      refine (Cheap.edge hval zs fs (sub (on i (by omega)) zseg fseg')).mono ?_
      refine div_le_div_of_nonneg_right ?_ μ0.le
      rw [hj2, Nat.Ico_succ_singleton, Finset.sum_singleton]
      have ef : f = v i + t' • (v (i + 1) - v i) := by rw [hf, hj1, hj2]
      have e : z - f = (t - t') • (v (i + 1) - v i) := by
        rw [hz, ef, sub_smul]
        abel
      rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, dist_comm, dist_eq_norm]
      refine mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
    have h2 : i + 1 < j := h
    have first : Cheap M z (v (i + 1)) (dist z (v (i + 1)) / μ) :=
      Cheap.edge hval zs (mids _ (by omega) h2)
        (sub (on i (by omega)) zseg (right_mem_segment ℝ _ _))
    have run : ∀ k, i + 1 ≤ k → k ≤ j - 1 →
        Cheap M z (v k) ((dist z (v (i + 1))
          + ∑ r ∈ Finset.Ico (i + 1) k, dist (v r) (v (r + 1))) / μ) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        intro _
        rw [Finset.Ico_self, Finset.sum_empty, add_zero]
        exact first
      | succ k hk ih =>
        intro hkj
        have st := Cheap.edge hval (mids k (by omega) (by omega))
          (mids (k + 1) (by omega) (by omega))
          (sub (on k (by omega)) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _))
        refine ((ih (by omega)).trans hval st).mono (le_of_eq ?_)
        rw [Finset.sum_Ico_succ_top hk, ← add_assoc, add_div (_ + _)]
    have last : Cheap M (v (j - 1)) f (dist (v (j - 1)) f / μ) :=
      Cheap.edge hval (mids _ (by omega) (by omega)) fs (sub onj (left_mem_segment ℝ _ _) fseg)
    refine ((run (j - 1) (by omega) le_rfl).trans hval last).mono ?_
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ μ0.le
    have e1 : ∑ k ∈ Finset.Ico i j, dist (v k) (v (k + 1))
        = dist (v i) (v (i + 1))
          + (∑ r ∈ Finset.Ico (i + 1) (j - 1), dist (v r) (v (r + 1)))
          + dist (v (j - 1)) (v j) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (show i < j by omega)]
      have e := Finset.sum_Ico_succ_top (show i + 1 ≤ j - 1 by omega)
        (fun r => dist (v r) (v (r + 1)))
      rw [show j - 1 + 1 = j by omega] at e
      rw [e, add_assoc]
    have h3 : dist z (v (i + 1)) ≤ dist (v i) (v (i + 1)) := by
      have := dist_add_dist_of_mem_segment zseg
      linarith [dist_nonneg (x := v i) (y := z)]
    have h4 : dist (v (j - 1)) f ≤ dist (v (j - 1)) (v j) := by
      have := dist_add_dist_of_mem_segment fseg
      linarith [dist_nonneg (x := f) (y := v j)]
    linarith
  have total : ∑ k ∈ Finset.Ico i j, dist (v k) (v (k + 1)) ≤ pathLength l := by
    rw [pathLength_eq_sum 0 l]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => dist_nonneg
    have := Finset.mem_Ico.1 hk
    exact Finset.mem_range.2 (by omega)
  have face : Cheap M s z (K * dist s z) :=
    Cheap.of_step hval ⟨⟨hs.ge, hs.le.trans (Nat.cast_nonneg _)⟩, zs,
      Or.inr ⟨hs.trans zre.symm, Or.inl hs⟩⟩
  refine ⟨f, fs, fre, (face.trans hval walk).mono (add_le_add ?_
    (div_le_div_of_nonneg_right total μ0.le))⟩
  refine mul_le_mul_of_nonneg_left ?_ K0
  have h1 := hB (v i) (mem i (by omega)) ire
  have h2 : dist (v i) z ≤ 8 * σ := by
    have h3 := on_step hE hσ hocc (on i (by omega)) (near _ (mem i (by omega)))
    have := dist_add_dist_of_mem_segment zseg
    linarith [dist_nonneg (x := z) (y := v (i + 1))]
  have := dist_triangle4 s p (v i) z
  rw [dist_comm p (v i)] at this
  linarith

/-- The parts of a walk across the strip: to its last point on the left face, along the edges to
its first point on the right face, and the rest. -/
lemma walk_core {M : Map} (hval : Valid M) (hn : M.n ≠ 0) {x y : ℂ} {l : List ℂ}
    (w : Walk M x y l) (hx : x.re = 0) (hy : y.re = M.n) :
    ∃ z f : ℂ, ∃ pre core rest : List ℂ, Walk M x z pre ∧ Walk M f y rest ∧
      core.IsChain (On M.E M.V) ∧ core.head? = some z ∧ core.getLast? = some f ∧
      (∀ p ∈ core, p ∈ strip M) ∧ z.re = 0 ∧ f.re = M.n ∧ On M.E M.V z z ∧ On M.E M.V f f ∧
      cost M pre + pathLength core / M.μ + cost M rest = cost M l ∧
      (∀ p ∈ l, p ∈ pre ∨ p ∈ core ∨ p ∈ rest) := by
  classical
  obtain ⟨h0, h1, pos⟩ := walk_getD w
  have gd : ∀ k (h : k < l.length), l.getD k 0 = l[k] := fun k h => List.getD_eq_getElem _ _ h
  have ex : ∃ i, i < l.length ∧ (l.getD i 0).re = M.n :=
    ⟨l.length - 1, by omega, by rw [h1]; exact hy⟩
  set i := Nat.find ex with hi
  obtain ⟨il, fr⟩ := Nat.find_spec ex
  rw [← hi] at il fr
  have before : ∀ k < i, (l.getD k 0).re ≠ M.n := fun k hk h =>
    Nat.find_min ex hk ⟨by omega, h⟩
  obtain ⟨w1, wr, c1, -, -⟩ := walk_split_at hval w il
  have hx' : x.re ≠ M.n := by
    rw [hx]
    exact hn.symm
  set f := l.getD i 0 with hf
  set m := l.take (i + 1) with hm
  have chain : m.IsChain
      (fun p q => Step M p q ∧ (On M.E M.V p q ∨ (p.re = 0 ∧ q.re = 0))) := by
    rw [List.isChain_iff_getElem]
    intro k hk
    have hk' : k < i ∧ k + 1 < l.length := by
      rw [hm, List.length_take] at hk
      omega
    simp only [hm, List.getElem_take]
    have st := w.chain.getElem k hk'.2
    refine ⟨st, ?_⟩
    obtain ⟨-, -, h | ⟨e, face⟩⟩ := st
    · exact Or.inl h
    rcases face with face | face
    · exact Or.inr ⟨face, e ▸ face⟩
    · exact absurd face (gd k (by omega) ▸ before k hk'.1)
  obtain ⟨z, pre, post, split, zr, -, w2, -, zz, chain2⟩ :=
    last_left hval hn w1 hx (by rw [fr]; exact hn)
  have zf : z.re ≠ f.re := by
    rw [zr, fr]
    exact hn.symm
  have both : (z :: post).IsChain (On M.E M.V) := by
    have h2 : (z :: post).IsChain
        (fun p q => Step M p q ∧ (On M.E M.V p q ∨ (p.re = 0 ∧ q.re = 0))) := by
      rw [split] at chain
      exact chain.right_of_append
    rw [List.isChain_iff_getElem] at h2 chain2 ⊢
    intro k hk
    rcases (h2 k hk).2 with h | ⟨a, -⟩
    · exact h
    rcases (chain2 k hk).2 with h | ⟨b, -⟩
    · exact h
    exact absurd (a.symm.trans b) hn.symm
  have strips : ∀ p ∈ z :: post, p ∈ strip M := by
    intro p hp
    obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 hp
    rcases k with _ | k
    · rw [List.getElem_cons_zero] at e
      subst e
      exact ⟨zr.ge, zr.le.trans hval.n_nonneg⟩
    · have := (w2.chain.getElem k hk).2.1
      rwa [e] at this
  have cst_eq := (walk_of_route hval _ _ _ both strips w2.head w2.last).2
  have ff : On M.E M.V f f := by
    have hlen : 1 < (z :: post).length := by
      rcases post with _ | ⟨q, t⟩
      · have := w2.last
        simp only [List.getLast?_singleton, Option.some.injEq] at this
        exact absurd (congrArg Complex.re this) zf
      · simp
    have last := both.getElem ((z :: post).length - 2) (by omega)
    have e : (z :: post)[(z :: post).length - 2 + 1]'(by omega) = f := by
      have h3 := w2.last
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
        Option.some.injEq] at h3
      rw [← h3]
      congr 1
      omega
    rw [e] at last
    exact On.right last
  -- the part before `z`
  have pl : pre.length < m.length := by
    rw [split, List.length_append, List.length_cons]
    omega
  obtain ⟨a, -, c, -, -⟩ := walk_split_at hval w1 pl
  have ez : m.getD pre.length 0 = z := by
    rw [split, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have dz : m.drop pre.length = z :: post := by rw [split, List.drop_left]
  rw [ez] at a
  rw [dz] at c
  refine ⟨z, f, m.take (pre.length + 1), z :: post, l.drop i, a, wr, both, w2.head, w2.last,
    strips, zr, fr, zz, ff, ?_, ?_⟩
  · rw [← cst_eq, c, c1]
  · intro p hp
    have : p ∈ m ∨ p ∈ l.drop i := by
      rw [← List.take_append_drop (i + 1) l] at hp
      rcases List.mem_append.1 hp with h | h
      · exact Or.inl h
      · refine Or.inr ?_
        have e : l.drop (i + 1) = (l.drop i).drop 1 := by rw [List.drop_drop]
        rw [e] at h
        exact List.mem_of_mem_drop h
    rcases this with h | h
    · rw [← List.take_append_drop pre.length m] at h
      rcases List.mem_append.1 h with h | h
      · refine Or.inl ?_
        have e : ∀ (t : List ℂ) (k : ℕ), t.take k = (t.take (k + 1)).take k := fun t k => by
          rw [List.take_take, Nat.min_eq_left (Nat.le_succ _)]
        rw [e m pre.length] at h
        exact List.mem_of_mem_take h
      · exact Or.inr (Or.inl (dz ▸ h))
    · exact Or.inr (Or.inr h)

end Ch2
end ProximityRoutesKPZ
