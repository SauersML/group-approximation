/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Planarity
public import ProximityRoutesKPZ.Ch2.ShapeCut

/-!
# Chapter 2, §5: walks along the edges

Almost surely two edges meet only in common ends (also when they have one end in common). So a walk
along the edges can be lifted to a route through the vertices, and the shape lemma gives a lower
bound for the length of every walk along edges.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Real
open ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Cut

namespace ProximityRoutesKPZ
namespace Ch2

variable {E : Set ℂ → ℂ → ℂ → Prop} {V : Set ℂ}

/-- Every edge is a Delaunay edge. -/
lemma delaunay_of_adj (hE : IsNetworkRule E) {x y : ℂ} (h : E V x y) : delaunayAdj V x y := by
  rcases hE with ⟨S, hS, rfl⟩ | rfl
  · exact delaunayAdj_of_gabrielAdj (gabrielAdj_of_templateAdj hS h)
  · exact h

/-- Two segments with one end in common and no three ends on a line meet only there. -/
lemma common_start {s t u z : ℂ} (h : cross s t u ≠ 0) (h1 : z ∈ segment ℝ s t)
    (h2 : z ∈ segment ℝ s u) : z = s := by
  rw [segment_eq_image'] at h1 h2
  obtain ⟨c, -, e1⟩ := h1
  obtain ⟨d, -, e2⟩ := h2
  replace e1 : s + c • (t - s) = z := e1
  replace e2 : s + d • (u - s) = z := e2
  have e : c • (t - s) = d • (u - s) := add_left_cancel (e1.trans e2.symm)
  have er := congrArg Complex.re e
  have ei := congrArg Complex.im e
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.sub_re, Complex.sub_im]
    at er ei
  have c0 : c * cross s t u = 0 := by
    unfold cross
    linear_combination (u.im - s.im) * er - (u.re - s.re) * ei
  rw [(mul_eq_zero.1 c0).resolve_right h, zero_smul, add_zero] at e1
  exact e1.symm

/-- **Two edges meet only in common ends.** -/
lemma edges_meet (hV : GeneralPosition V) (hE : IsNetworkRule E) {a b c d z : ℂ} (ha : a ∈ V)
    (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V) (h1 : E V a b) (h2 : E V c d)
    (z1 : z ∈ segment ℝ a b) (z2 : z ∈ segment ℝ c d) :
    segment ℝ a b = segment ℝ c d ∨ ((z = a ∨ z = b) ∧ (z = c ∨ z = d)) := by
  have D1 := delaunay_of_adj hE h1
  have D2 := delaunay_of_adj hE h2
  have ab : a ≠ b := D1.1
  have cd : c ≠ d := D2.1
  -- one end in common
  have key : ∀ s t u : ℂ, s ∈ V → t ∈ V → u ∈ V → s ≠ t → s ≠ u → z ∈ segment ℝ s t →
      z ∈ segment ℝ s u → segment ℝ s t = segment ℝ s u ∨ z = s := by
    intro s t u hs ht hu st su zt zu
    by_cases tu : t = u
    · exact Or.inl (by rw [tu])
    right
    have inj : Function.Injective ![s, t, u] := by
      intro i j h
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd h st
        | exact absurd h su
        | exact absurd h tu
        | exact absurd h st.symm
        | exact absurd h su.symm
        | exact absurd h (Ne.symm tu)
    have mem : ∀ i, ![s, t, u] i ∈ V := by
      intro i
      fin_cases i
      exacts [hs, ht, hu]
    exact common_start (hV.three _ inj mem) zt zu
  by_cases hac : a = c
  · subst hac
    rcases key a b d ha hb hd ab cd z1 z2 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl h, Or.inl h⟩
  by_cases had : a = d
  · subst had
    rw [segment_symm ℝ c a] at z2 ⊢
    rcases key a b c ha hb hc ab cd.symm z1 z2 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl h, Or.inr h⟩
  by_cases hbc : b = c
  · subst hbc
    rw [segment_symm ℝ a b] at z1 ⊢
    rcases key b a d hb ha hd ab.symm cd z1 z2 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨Or.inr h, Or.inl h⟩
  by_cases hbd : b = d
  · subst hbd
    rw [segment_symm ℝ a b] at z1 ⊢
    rw [segment_symm ℝ c b] at z2 ⊢
    rcases key b a c hb ha hc ab.symm cd.symm z1 z2 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨Or.inr h, Or.inr h⟩
  have inj : Function.Injective ![a, b, c, d] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd h ab
      | exact absurd h hac
      | exact absurd h had
      | exact absurd h hbc
      | exact absurd h hbd
      | exact absurd h cd
      | exact absurd h ab.symm
      | exact absurd h (Ne.symm hac)
      | exact absurd h (Ne.symm had)
      | exact absurd h (Ne.symm hbc)
      | exact absurd h (Ne.symm hbd)
      | exact absurd h cd.symm
  exact absurd z2 (Set.disjoint_left.1 (delaunay_edges_disjoint hV ha hb hc hd inj D1 D2) z1)

/-- Two points on one edge. -/
def On (E : Set ℂ → ℂ → ℂ → Prop) (V : Set ℂ) (p q : ℂ) : Prop :=
  ∃ a b, a ∈ V ∧ b ∈ V ∧ E V a b ∧ p ∈ segment ℝ a b ∧ q ∈ segment ℝ a b

lemma On.left {p q : ℂ} (h : On E V p q) : On E V p p := by
  obtain ⟨a, b, ha, hb, e, hp, -⟩ := h
  exact ⟨a, b, ha, hb, e, hp, hp⟩

lemma On.right {p q : ℂ} (h : On E V p q) : On E V q q := by
  obtain ⟨a, b, ha, hb, e, -, hq⟩ := h
  exact ⟨a, b, ha, hb, e, hq, hq⟩

/-- A walk along the edges either stays on one edge, or it can be replaced inside by a route
through the vertices which is not longer. -/
lemma lift_walk (hV : GeneralPosition V) (hE : IsNetworkRule E) :
    ∀ (l : List ℂ) (x y : ℂ), l.IsChain (On E V) → l.head? = some x → l.getLast? = some y →
      On E V y y → On E V x y ∨
        ∃ a b c d v w : ℂ, ∃ r : List ℂ, a ∈ V ∧ b ∈ V ∧ E V a b ∧ x ∈ segment ℝ a b ∧
          c ∈ V ∧ d ∈ V ∧ E V c d ∧ y ∈ segment ℝ c d ∧ (v = a ∨ v = b) ∧ (w = c ∨ w = d) ∧
          Connects E V {v} {w} r ∧ dist x v + pathLength r + dist w y ≤ pathLength l := by
  intro l
  induction l with
  | nil => intro x y _ hx; simp at hx
  | cons x' t ih =>
    intro x y chain hx hy hyy
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hy
      subst hy
      exact Or.inl hyy
    | cons p rest =>
      have cc := List.isChain_cons_cons.1 chain
      rw [List.getLast?_cons_cons] at hy
      have len : pathLength (x' :: p :: rest) = dist x' p + pathLength (p :: rest) := by
        simp only [pathLength]
      have py : dist p y ≤ pathLength (p :: rest) :=
        dist_le_pathLength_of_mem _ p y rfl (List.mem_of_getLast? hy)
      obtain ⟨a, b, ha, hb, e1, x1, p1⟩ := cc.1
      have vmem : ∀ v, v = a ∨ v = b → v ∈ V := by
        rintro v (rfl | rfl)
        exacts [ha, hb]
      rcases ih p y cc.2 rfl hy hyy with h | ⟨a', b', c, d, v', w, r, ha', hb', e2, p2, hc, hd, e3,
          y3, hv', hw, hr, hlen⟩
      · obtain ⟨c, d, hc, hd, e2, p2, y2⟩ := h
        rcases edges_meet hV hE ha hb hc hd e1 e2 p1 p2 with h | ⟨h1, h2⟩
        · exact Or.inl ⟨c, d, hc, hd, e2, h ▸ x1, y2⟩
        · refine Or.inr ⟨a, b, c, d, p, p, [p], ha, hb, e1, x1, hc, hd, e2, y2, h1, h2, ?_, ?_⟩
          · exact ⟨fun z hz => (List.mem_singleton.1 hz) ▸ vmem p h1, List.isChain_singleton _,
              ⟨p, rfl, rfl⟩, ⟨p, rfl, rfl⟩⟩
          · simp only [pathLength, add_zero]
            linarith
      · rcases edges_meet hV hE ha hb ha' hb' e1 e2 p1 p2 with h | ⟨h1, h2⟩
        · refine Or.inr ⟨a', b', c, d, v', w, r, ha', hb', e2, h ▸ x1, hc, hd, e3, y3, hv', hw,
            hr, ?_⟩
          have := dist_triangle x' p v'
          linarith
        by_cases hpv : p = v'
        · refine Or.inr ⟨a, b, c, d, v', w, r, ha, hb, e1, x1, hc, hd, e3, y3, hpv ▸ h1, hw,
            hr, ?_⟩
          rw [← hpv, dist_self] at hlen
          rw [← hpv]
          linarith
        have epv : E V p v' := by
          rcases h2 with rfl | rfl <;> rcases hv' with rfl | rfl
          · exact absurd rfl hpv
          · exact e2
          · exact Rate.adj_symm hE e2
          · exact absurd rfl hpv
        have hhead : r.head? = some v' := by
          obtain ⟨z, hz, h⟩ := hr.head
          rwa [mem_singleton_iff.1 hz] at h
        have hr0 : r ≠ [] := by
          rintro rfl
          simp at hhead
        have hlast : r.getLast? = some w := by
          obtain ⟨z, hz, h⟩ := hr.last
          rwa [mem_singleton_iff.1 hz] at h
        have plen : pathLength (p :: r) = dist p v' + pathLength r := by
          cases r with
          | nil => exact absurd rfl hr0
          | cons q s =>
            simp only [List.head?_cons, Option.some.injEq] at hhead
            rw [hhead]
            simp only [pathLength]
        refine Or.inr ⟨a, b, c, d, p, w, p :: r, ha, hb, e1, x1, hc, hd, e3, y3, h1, hw, ?_, ?_⟩
        · refine ⟨fun z hz => ?_, List.isChain_cons.2 ⟨fun q hq => ?_, hr.chain⟩,
            ⟨p, rfl, rfl⟩, ⟨w, rfl, ?_⟩⟩
          · rcases List.mem_cons.1 hz with rfl | hz
            · exact vmem _ h1
            · exact hr.mem z hz
          · rw [hhead] at hq
            cases hq
            exact epv
          · rw [show p :: r = [p] ++ r from rfl, List.getLast?_append_of_ne_nil _ hr0, hlast]
        · rw [plen]
          linarith

/-! ### Short edges -/

/-- Where all squares of side `σ` are occupied, an edge through a point near `c` has both ends
within `8 σ` of this point. -/
lemma short_edge (hE : IsNetworkRule E) {c : ℂ} {m : ℕ} {σ : ℝ} (hσ : 10 ≤ σ)
    (hocc : AllOcc V c m σ) {a b x : ℂ} (e : E V a b) (hx : x ∈ segment ℝ a b)
    (hxc : dist x c + 2 ≤ m) : dist a x ≤ 8 * σ ∧ dist b x ≤ 8 * σ := by
  obtain ⟨i, hi, hxi⟩ := exists_cell (n := m) (w := x) (x := c) hxc
  obtain ⟨h1, h2⟩ := (hocc i hi).near hσ hE e hx hxi
  have t1 := dist_triangle a (xc (cellAt c i)) x
  have t2 := dist_triangle b (xc (cellAt c i)) x
  rw [dist_comm (xc (cellAt c i)) x] at t1 t2
  exact ⟨by linarith, by linarith⟩

lemma on_step (hE : IsNetworkRule E) {c : ℂ} {m : ℕ} {σ : ℝ} (hσ : 10 ≤ σ)
    (hocc : AllOcc V c m σ) {p q : ℂ} (h : On E V p q) (hp : dist p c + 2 ≤ m) :
    dist p q ≤ 8 * σ := by
  obtain ⟨a, b, -, -, e, pa, qa⟩ := h
  obtain ⟨h1, h2⟩ := short_edge hE hσ hocc e pa hp
  have : segment ℝ a b ⊆ closedBall p (8 * σ) :=
    (convex_closedBall p (8 * σ)).segment_subset (mem_closedBall.2 h1) (mem_closedBall.2 h2)
  rw [dist_comm]
  exact mem_closedBall.1 (this qa)

/-- **Every walk along the edges is long enough.** -/
lemma walk_lower (hV : GeneralPosition V) (hE : IsNetworkRule E) {c : ℂ} {m : ℕ}
    {σ δ μ R R' : ℝ} (hσ : 10 ≤ σ) (hμ : 1 ≤ μ) (hδ : 0 ≤ δ) (hocc : AllOcc V c m σ)
    (hm : R + 2 ≤ m) (hR : R + 8 * σ ≤ R')
    (hshape : ∀ u ∈ V, ∀ v ∈ V, dist u c ≤ R' → dist v c ≤ R' →
      |cst E μ V u v - dist u v| ≤ δ)
    {l : List ℂ} {x y : ℂ} (chain : l.IsChain (On E V)) (hx : l.head? = some x)
    (hy : l.getLast? = some y) (hxx : On E V x x) (hyy : On E V y y) (xc' : dist x c ≤ R)
    (yc : dist y c ≤ R) : dist x y - δ - 16 * σ ≤ pathLength l / μ := by
  have hμ0 : 0 < μ := one_pos.trans_le hμ
  have len0 : 0 ≤ pathLength l / μ := by
    refine div_nonneg ?_ hμ0.le
    exact le_trans dist_nonneg (dist_le_pathLength_of_mem l x x hx (List.mem_of_head? hx))
  rcases lift_walk hV hE l x y chain hx hy hyy with h | ⟨a, b, c', d, v, w, r, ha, hb, e1, x1,
      hc, hd, e2, y2, hv, hw, hr, hlen⟩
  · have := on_step hE hσ hocc h (show dist x c + 2 ≤ m by linarith)
    linarith
  have hvV : v ∈ V := by
    rcases hv with rfl | rfl
    exacts [ha, hb]
  have hwV : w ∈ V := by
    rcases hw with rfl | rfl
    exacts [hc, hd]
  have xv : dist v x ≤ 8 * σ := by
    have := short_edge hE hσ hocc e1 x1 (show dist x c + 2 ≤ m by linarith)
    rcases hv with rfl | rfl
    exacts [this.1, this.2]
  have yw : dist w y ≤ 8 * σ := by
    have := short_edge hE hσ hocc e2 y2 (show dist y c + 2 ≤ m by linarith)
    rcases hw with rfl | rfl
    exacts [this.1, this.2]
  have vc : dist v c ≤ R' := by linarith [dist_triangle v x c]
  have wc : dist w c ≤ R' := by linarith [dist_triangle w y c]
  have s := (abs_le.1 (hshape v hvV w hwV vc wc)).1
  have e : cst E μ V v w = routeDist E V {v} {w} / μ := by
    change routeDist E V (nearest V v) (nearest V w) / μ = _
    rw [nearest_self hvV, nearest_self hwV]
  rw [e] at s
  have rl : pathLength r ≤ pathLength l := by
    linarith [dist_nonneg (x := x) (y := v), dist_nonneg (x := w) (y := y)]
  have r1 := div_le_div_of_nonneg_right ((routeDist_le hr).trans rl) hμ0.le
  have t := dist_triangle4 x v w y
  rw [dist_comm x v] at t
  linarith

end Ch2
end ProximityRoutesKPZ
