/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Connections
public import ProximityRoutesKPZ.Rate

/-!
# Changing the points inside a fence

Two maps which agree away from a regular cell have nearly the same costs between points which are
on or outside its fence (the first step of Lemma 7.1 of chapter 1).
-/

@[expose] public section

set_option autoImplicit false

open Set Metric
open ProximityRoutesKPZ.Good ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Fence
open ProximityRoutesKPZ.Irregular ProximityRoutesKPZ.Winding
open scoped Real

namespace ProximityRoutesKPZ
namespace Cut

variable {M : Map} {j : ℕ} {q : ℤ × ℤ}

/-- Two regular maps whose points agree away from the cell. -/
structure Twin (M : Map) (V' : Set ℂ) (j : ℕ) (q : ℤ × ℤ) : Prop where
  reg : Regular M j q
  reg' : Regular { M with V := V' } j q
  agree : ∀ v, sa j ≤ dist v (xc q) → (v ∈ M.V ↔ v ∈ V')

variable {V' : Set ℂ}

lemma Twin.symm (h : Twin M V' j q) : Twin { M with V := V' } M.V j q :=
  ⟨h.reg', h.reg, fun v hv => (h.agree v hv).symm⟩

lemma Twin.fence_eq (h : Twin M V' j q) : fenceOf V' j (xc q) = fenceOf M.V j (xc q) := by
  refine (fenceOf_congr ?_).symm
  ext v
  have key : v ∈ ann j (xc q) → (v ∈ M.V ↔ v ∈ V') := fun hv =>
    h.agree v (le_of_lt (not_le.1 fun c => hv.2 (mem_closedBall.2 c)))
  exact ⟨fun hv => ⟨(key hv.2).1 hv.1, hv.2⟩, fun hv => ⟨(key hv.2).2 hv.1, hv.2⟩⟩

lemma Twin.Phi_eq (h : Twin M V' j q) :
    Phi { M with V := V' } (fenceOf V' j (xc q)) = Phi M (fenceOf M.V j (xc q)) := by
  rw [h.fence_eq]
  rfl

/-- An edge which reaches far from the cell is an edge of the other map. -/
lemma Twin.onEdge (h : Twin M V' j q) {x y : ℂ} (e : OnEdge M x y)
    (far : 145 / 100 * sa j ≤ dist x (xc q)) : OnEdge { M with V := V' } x y := by
  obtain ⟨a, b, ha, hb, hab, hx, hy⟩ := e
  have a6 := sa_big j
  have s4 := four_le_sc j
  have er : sa j = Fence.rad (sc j) := rfl
  have hsm := Fence.small s4
  have good : AllGood M.V (sc j) (xc q) := (h.reg.reg.2 j le_rfl).1
  have key : ∀ a b : ℂ, a ∈ M.V → b ∈ M.V → M.E M.V a b → 145 / 100 * sa j ≤ dist a (xc q) →
      a ∈ V' ∧ b ∈ V' ∧ M.E V' a b := by
    intro a b ha hb hab fa
    have bfar : sa j ≤ dist b (xc q) := by
      by_contra hcon
      rw [not_le] at hcon
      have cont : Continuous fun θ : ℝ => dist (AffineMap.lineMap a b θ : ℂ) (xc q) :=
        AffineMap.lineMap_continuous.dist continuous_const
      obtain ⟨θ, hθ, ez⟩ := intermediate_value_Icc' zero_le_one cont.continuousOn
        (show 12 / 10 * sa j ∈ Icc _ _ by
          simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
          constructor <;> linarith)
      have m : (AffineMap.lineMap a b θ : ℂ) ∈ segment ℝ a b := by
        rw [segment_eq_image_lineMap]
        exact ⟨θ, hθ, rfl⟩
      have sh := short_edge h.reg.rule s4 good hab m (by
        refine ⟨?_, ?_⟩ <;> rw [← er] <;> linarith [ez])
      have t := dist_triangle a b (xc q)
      rw [er] at hcon fa
      linarith
    exact ⟨(h.agree a (by linarith)).1 ha, (h.agree b bfar).1 hb,
      adj_of_agree h.reg.rule s4 good h.agree (by rw [← er]; linarith) hab⟩
  have one : 145 / 100 * sa j ≤ dist a (xc q) ∨ 145 / 100 * sa j ≤ dist b (xc q) := by
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    have := (convex_ball (xc q) (145 / 100 * sa j)).segment_subset (mem_ball.2 hcon.1)
      (mem_ball.2 hcon.2) hx
    exact absurd (mem_ball.1 this) (not_lt.2 far)
  rcases one with f | f
  · obtain ⟨a', b', e'⟩ := key a b ha hb hab f
    exact ⟨a, b, a', b', e', hx, hy⟩
  · obtain ⟨b', a', e'⟩ := key b a hb ha (Rate.adj_symm h.reg.rule hab) f
    exact ⟨a, b, a', b', Rate.adj_symm h.reg.rule e', hx, hy⟩

/-- A step from a point far from the cell is a step of the other map, not dearer. -/
lemma Twin.step (h : Twin M V' j q) {x y : ℂ} (s : Step M x y)
    (far : 145 / 100 * sa j ≤ dist x (xc q)) :
    Step { M with V := V' } x y ∧ stepCost { M with V := V' } x y ≤ stepCost M x y := by
  refine ⟨⟨s.1, s.2.1, s.2.2.imp (fun e => h.onEdge e far) id⟩, ?_⟩
  by_cases e : OnEdge M x y
  · have e' := h.onEdge e far
    unfold stepCost
    rw [if_pos e, if_pos e']
  · have : stepCost M x y = M.K * dist x y := if_neg e
    rw [this]
    exact stepCost_le (M := { M with V := V' }) h.reg'.valid x y

/-- A step can be cut at a point of its segment, without extra cost. -/
lemma Step.cut (h : Valid M) {a b z : ℂ} (s : Step M a b) (hz : z ∈ segment ℝ a b) :
    Step M a z ∧ Step M z b ∧ stepCost M a z + stepCost M z b ≤ stepCost M a b := by
  have conv : Convex ℝ (strip M) := by
    have e : strip M = Complex.reLm ⁻¹' Icc 0 M.n := rfl
    rw [e]
    exact (convex_Icc _ _).linear_preimage _
  have zs : z ∈ strip M := conv.segment_subset s.1 s.2.1 hz
  have sum := dist_add_dist_of_mem_segment hz
  by_cases e : OnEdge M a b
  · obtain ⟨e1, e2⟩ := e.sub hz
    refine ⟨⟨s.1, zs, Or.inl e1⟩, ⟨zs, s.2.1, Or.inl e2⟩, le_of_eq ?_⟩
    unfold stepCost
    rw [if_pos e, if_pos e1, if_pos e2, ← add_div, sum]
  · have f : OnFace M a b := s.2.2.resolve_left e
    have zre : z.re = a.re := by
      obtain ⟨u, v, _, _, uv, rfl⟩ := hz
      simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, ← f.1]
      rw [← add_mul, uv, one_mul]
    refine ⟨⟨s.1, zs, Or.inr ⟨zre.symm, f.2⟩⟩,
      ⟨zs, s.2.1, Or.inr ⟨zre.trans f.1, zre ▸ f.2⟩⟩, ?_⟩
    have c : stepCost M a b = M.K * dist a b := if_neg e
    rw [c, ← sum, mul_add]
    exact add_le_add (stepCost_le h a z) (stepCost_le h z b)

/-- The walk meets the set only at the ends of its steps, and never starts a step there. -/
def Clean (S : Set ℂ) (l : List ℂ) : Prop :=
  l.IsChain fun a b => a ∉ S ∧ ∀ w ∈ segment ℝ a b, w ∈ S → w = b

/-- The polyline of the walk meets the set. -/
def Meets (S : Set ℂ) : List ℂ → Prop
  | [] => False
  | [a] => a ∈ S
  | a :: b :: r => (∃ z ∈ segment ℝ a b, z ∈ S) ∨ Meets S (b :: r)

lemma meets_of_mem {S : Set ℂ} : ∀ (l : List ℂ), ∀ v ∈ l, v ∈ S → Meets S l
  | [], v, hv, _ => by simp at hv
  | [a], v, hv, vS => by
    rw [List.mem_singleton] at hv
    exact hv ▸ vS
  | a :: b :: r, v, hv, vS => by
    rcases List.mem_cons.1 hv with rfl | hv
    · exact Or.inl ⟨v, left_mem_segment ℝ _ _, vS⟩
    · exact Or.inr (meets_of_mem (b :: r) v hv vS)

lemma clean_of_not_meets {S : Set ℂ} : ∀ (l : List ℂ), ¬ Meets S l → Clean S l
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: r, h => by
    refine List.isChain_cons_cons.2 ⟨⟨fun c => h (Or.inl ⟨a, left_mem_segment ℝ _ _, c⟩),
      fun w hw wS => absurd (Or.inl ⟨w, hw, wS⟩) h⟩,
      clean_of_not_meets (b :: r) fun c => h (Or.inr c)⟩

/-- **Cutting a walk at the first time it meets a closed set.** -/
lemma first_hit (h : Valid M) {S : Set ℂ} (hS : IsClosed S) : ∀ (l : List ℂ) (x y : ℂ),
    Walk M x y l → Meets S l →
      ∃ z ∈ S, ∃ l1 l2, Walk M x z l1 ∧ Walk M z y l2 ∧ Clean S l1 ∧
        cost M l1 + cost M l2 ≤ cost M l
  | [], x, _, w, _ => absurd w.head (by simp)
  | [v], x, y, w, vS => by
    change v ∈ S at vS
    have hx := w.head
    have hy := w.last
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hx hy
    subst hx hy
    exact ⟨v, vS, [v], [v], w, w, List.isChain_singleton _, by simp [cost]⟩
  | a :: b :: r, x, y, w, m => by
    have hx := w.head
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    have c := List.isChain_cons_cons.1 w.chain
    have w1 : Walk M a a [a] := ⟨List.isChain_singleton _, rfl, rfl⟩
    by_cases aS : a ∈ S
    · exact ⟨a, aS, [a], a :: b :: r, w1, w, List.isChain_singleton _, by simp [cost]⟩
    have wr : Walk M b y (b :: r) := ⟨c.2, rfl, by simpa using w.last⟩
    by_cases hit : ∃ z ∈ segment ℝ a b, z ∈ S
    · have cont : Continuous fun θ : ℝ => (AffineMap.lineMap a b θ : ℂ) :=
        AffineMap.lineMap_continuous
      set T := Icc (0 : ℝ) 1 ∩ (fun θ : ℝ => (AffineMap.lineMap a b θ : ℂ)) ⁻¹' S with hT
      have Tc : IsCompact T := isCompact_Icc.inter_right (hS.preimage cont)
      have Tne : T.Nonempty := by
        obtain ⟨z, hz, zS⟩ := hit
        rw [segment_eq_image_lineMap] at hz
        obtain ⟨θ, hθ, rfl⟩ := hz
        exact ⟨θ, hθ, zS⟩
      obtain ⟨θ, hθ, low⟩ := Tc.exists_isLeast Tne
      set z : ℂ := AffineMap.lineMap a b θ with hz
      have zseg : z ∈ segment ℝ a b := by
        rw [segment_eq_image_lineMap]
        exact ⟨θ, hθ.1, rfl⟩
      obtain ⟨s1, s2, le⟩ := Step.cut h c.1 zseg
      refine ⟨z, hθ.2, [a, z], z :: b :: r, walk_step s1,
        ⟨List.isChain_cons_cons.2 ⟨s2, c.2⟩, rfl, by simpa using w.last⟩,
        List.isChain_pair.2 ⟨aS, fun u hu uS => ?_⟩, ?_⟩
      · rw [segment_eq_image_lineMap] at hu
        obtain ⟨t, ht, rfl⟩ := hu
        have e : (AffineMap.lineMap a z t : ℂ) = AffineMap.lineMap a b (t * θ) := by
          rw [hz]
          simp only [AffineMap.lineMap_apply_module, Complex.real_smul]
          push_cast
          ring
        rw [e] at uS ⊢
        have mem : t * θ ∈ T :=
          ⟨⟨mul_nonneg ht.1 hθ.1.1, mul_le_one₀ ht.2 hθ.1.1 hθ.1.2⟩, uS⟩
        have le2 : t * θ ≤ θ := mul_le_of_le_one_left hθ.1.1 ht.2
        rw [le_antisymm le2 (low mem)]
      · simp only [cost, add_zero]
        linarith
    · have m' : Meets S (b :: r) := Or.resolve_left m hit
      obtain ⟨z, zS, l1, l2, h1, h2, cl, le⟩ := first_hit h hS (b :: r) b y wr m'
      obtain ⟨t, rfl⟩ : ∃ t, l1 = b :: t := by
        rcases l1 with _ | ⟨d, t⟩
        · exact absurd h1.head (by simp)
        · have := h1.head
          simp only [List.head?_cons, Option.some.injEq] at this
          exact ⟨t, by rw [this]⟩
      refine ⟨z, zS, a :: b :: t, l2,
        ⟨List.isChain_cons_cons.2 ⟨c.1, h1.chain⟩, rfl, by simpa using h1.last⟩, h2,
        List.isChain_cons_cons.2 ⟨⟨aS, fun u hu uS => absurd ⟨u, hu, uS⟩ hit⟩, cl⟩, ?_⟩
      simp only [cost] at le ⊢
      linarith

lemma isClosed_Phi (γ : List ℂ) : IsClosed (Phi M γ) := by
  have cl : IsCompact {z | ¬ Avoids z γ} := by
    have e : {z | ¬ Avoids z γ} = ⋃ i ∈ Finset.range (γ.length - 1),
        segment ℝ (γ.getD i 0) (γ.getD (i + 1) 0) := by
      ext z
      simp only [mem_setOf_eq, mem_iUnion, Finset.mem_range, exists_prop]
      constructor
      · intro hz
        obtain ⟨i, hi, hs⟩ := exists_of_not_avoids hz
        refine ⟨i, by omega, ?_⟩
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi]
        exact hs
      · rintro ⟨i, hi, hs⟩ hav
        have h1 : i + 1 < γ.length := by omega
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ h1] at hs
        exact (List.isChain_iff_getElem.1 hav) i h1 hs
    rw [e]
    refine (Finset.range _).isCompact_biUnion fun i _ => ?_
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have cont : Continuous (clamp M) := by
    have e : clamp M = fun p : ℂ => ((max 0 (min M.n p.re) : ℝ) : ℂ) + p.im * Complex.I := by
      funext p
      apply Complex.ext <;> simp [clamp]
    rw [e]
    fun_prop
  exact (cl.image cont).isClosed

/-- On or outside the fence. -/
def Outer (M : Map) (j : ℕ) (q : ℤ × ℤ) (x : ℂ) : Prop :=
  x ∈ strip M ∧ (x ∈ Phi M (fenceOf M.V j (xc q)) ∨ turn x (fenceOf M.V j (xc q)) = 0)

lemma far_of_turn (h : Regular M j q) {x : ℂ} (hx : turn x (fenceOf M.V j (xc q)) = 0) :
    145 / 100 * sa j ≤ dist x (xc q) := by
  by_contra hcon
  have F := h.fence
  have e : sa j = Fence.rad (sc j) := rfl
  rw [F.inside x (e ▸ (not_le.1 hcon).le)] at hx
  linarith [Real.pi_pos]

/-- A clean walk from outside the fence is a walk of the other map, not dearer. -/
lemma Twin.clean_walk (h : Twin M V' j q) : ∀ (l : List ℂ) (x y : ℂ), Walk M x y l →
    Clean (Phi M (fenceOf M.V j (xc q))) l → Outer M j q x →
    Walk { M with V := V' } x y l ∧ cost { M with V := V' } l ≤ cost M l
  | [], x, _, w, _, _ => absurd w.head (by simp)
  | [a], x, y, w, _, _ => ⟨⟨List.isChain_singleton _, w.head, w.last⟩, le_rfl⟩
  | a :: b :: r, x, y, w, cl, ox => by
    have hx := w.head
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    have c := List.isChain_cons_cons.1 w.chain
    have cl' := List.isChain_cons_cons.1 cl
    have F := h.reg.fence
    set γ := fenceOf M.V j (xc q) with hγ
    have ta : turn a γ = 0 := ox.2.resolve_left cl'.1.1
    have far := far_of_turn h.reg ta
    have ob : Outer M j q b := by
      refine ⟨c.1.2.1, ?_⟩
      by_cases bS : b ∈ Phi M γ
      · exact Or.inl bS
      refine Or.inr (Eq.trans ?_ ta)
      obtain ⟨v0, h1, h2⟩ := F.closed
      have av : ∀ u ∈ segment ℝ a b, Avoids u γ ∧ v0 ≠ u := by
        intro u hu
        have us : u ∈ strip M := (Step.cut h.reg.valid c.1 hu).1.2.1
        have au : Avoids u γ := by
          by_contra nav
          have uS : u ∈ Phi M γ := ⟨u, nav, clamp_of_mem us⟩
          exact bS (cl'.1.2 u hu uS ▸ uS)
        refine ⟨au, fun e => ?_⟩
        exact not_avoids_vertex h.reg.two_le (List.mem_of_head? h1) (e ▸ au)
      exact turn_eq_of_preconnected (convex_segment a b).isPreconnected h1 h2 av
        (right_mem_segment ℝ a b) (left_mem_segment ℝ a b)
    have wr : Walk M b y (b :: r) := ⟨c.2, rfl, by simpa using w.last⟩
    obtain ⟨w', le⟩ := Twin.clean_walk h (b :: r) b y wr cl'.2 ob
    obtain ⟨s', le'⟩ := h.step c.1 far
    refine ⟨⟨List.isChain_cons_cons.2 ⟨s', w'.chain⟩, rfl, by simpa using w.last⟩, ?_⟩
    simp only [cost]
    exact add_le_add le' le

/-- **Costs between points on or outside the fence hardly change.** -/
lemma Twin.cheap_outer (h : Twin M V' j q) {x y : ℂ} (hx : Outer M j q x) (hy : Outer M j q y)
    (hj : Joined M x y) :
    Cheap { M with V := V' } x y (d M x y + sa j ^ 5 / 20) := by
  set S := Phi M (fenceOf M.V j (xc q)) with hS
  have Sc : IsClosed S := isClosed_Phi _
  have a5 : 0 ≤ sa j ^ 5 := by
    have := sa_big j
    exact pow_nonneg (by linarith) _
  have one : ∀ l, Walk M x y l → Cheap { M with V := V' } x y (cost M l + sa j ^ 5 / 20) := by
    intro l hl
    by_cases hit : Meets S l
    · obtain ⟨z1, z1S, l1, l2, w1, w2, cl1, le1⟩ := first_hit h.reg.valid Sc l x y hl hit
      have hit2 : Meets S l2.reverse :=
        meets_of_mem _ z1 (List.mem_reverse.2 (List.mem_of_head? w2.head)) z1S
      obtain ⟨z2, z2S, l3, l4, w3, -, cl3, le3⟩ :=
        first_hit h.reg.valid Sc _ _ _ w2.reverse hit2
      obtain ⟨w1', c1⟩ := h.clean_walk l1 x z1 w1 cl1 hx
      obtain ⟨w3', c3⟩ := h.clean_walk l3 y z2 w3 cl3 hy
      have mid : Cheap { M with V := V' } z1 z2 (sa j ^ 5 / 20) := by
        have e := h.Phi_eq
        exact Phi_joined h.reg' (e ▸ z1S) (e ▸ z2S)
      have c13 : Cheap { M with V := V' } x z1 (cost M l1) :=
        ⟨⟨_, w1'⟩, (d_le_cost h.reg'.valid w1').trans c1⟩
      have c31 : Cheap { M with V := V' } y z2 (cost M l3) :=
        ⟨⟨_, w3'⟩, (d_le_cost h.reg'.valid w3').trans c3⟩
      refine ((c13.trans h.reg'.valid mid).trans h.reg'.valid c31.symm).mono ?_
      rw [cost_reverse] at le3
      have := cost_nonneg h.reg.valid l4
      linarith
    · have cl : Clean S l := clean_of_not_meets l hit
      obtain ⟨w', c⟩ := h.clean_walk l x y hl cl hx
      refine Cheap.mono ⟨⟨_, w'⟩, (d_le_cost h.reg'.valid w').trans c⟩ ?_
      linarith
  obtain ⟨l0, hl0⟩ := hj
  refine ⟨(one l0 hl0).1, ?_⟩
  have : d { M with V := V' } x y - sa j ^ 5 / 20 ≤ d M x y := by
    refine le_d ⟨l0, hl0⟩ fun l hl => ?_
    linarith [(one l hl).2]
  linarith

end Cut
end ProximityRoutesKPZ
