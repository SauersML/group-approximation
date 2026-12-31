/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.CutMap
public import ProximityRoutesKPZ.IrregularProb

/-!
# Fences in the cut map (Lemma 6.1 of chapter 1)

The fence of the plane network, clamped into the strip, separates the inside from the outside in the
cut map, and every point inside is joined to it cheaply.
-/

@[expose] public section

set_option autoImplicit false

open Set Metric
open ProximityRoutesKPZ.Good ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Fence
open ProximityRoutesKPZ.Irregular ProximityRoutesKPZ.Winding
open scoped Real

namespace ProximityRoutesKPZ
namespace Cut

/-! ### A fence chosen from the points of the ring -/

/-- The annulus whose points decide the fence. -/
noncomputable def ann (j : ℕ) (p : ℂ) : Set ℂ := ball p (4 * sa j) \ closedBall p (sa j)

open Classical in
/-- A fence of the scale `j` around `p`, depending only on the points of the annulus. -/
noncomputable def fenceOf (V : Set ℂ) (j : ℕ) (p : ℂ) : List ℂ :=
  if h : ∃ γ, IsFence (V ∩ ann j p) (sc j) p γ then h.choose else []

lemma fenceOf_congr {V V' : Set ℂ} {j : ℕ} {p : ℂ} (h : V ∩ ann j p = V' ∩ ann j p) :
    fenceOf V j p = fenceOf V' j p := by
  unfold fenceOf
  generalize hA : V ∩ ann j p = A at h ⊢
  generalize hB : V' ∩ ann j p = B at h ⊢
  subst h
  rfl

/-- The squares which decide whether the ring is good lie in the annulus. -/
lemma square_subset_ann {j : ℕ} {p w : ℂ} {i : ℤ × ℤ}
    (hw : w ∈ Fence.ring (sc j) p (11 / 10) (39 / 10))
    (hwi : w ∈ Good.sq (Fence.ctr (sc j) p i) (sc j ^ 10 / 2)) :
    Good.sq (Fence.ctr (sc j) p i) (5 * sc j ^ 10) ⊆ ann j p := by
  intro v hv
  have s10 : 0 < sc j ^ 10 := pow_pos (lt_of_lt_of_le four_pos (four_le_sc j)) _
  have e : sa j = 400 * sc j ^ 10 := rfl
  have a := norm_le_of_sq hv
  have b := norm_le_of_sq hwi
  have t1 := dist_triangle4 v (Fence.ctr (sc j) p i) w p
  rw [dist_comm (Fence.ctr (sc j) p i) w] at t1
  have t2 := dist_triangle4 w (Fence.ctr (sc j) p i) v p
  rw [dist_comm (Fence.ctr (sc j) p i) v] at t2
  have h1 := hw.1
  have h2 := hw.2
  unfold Fence.rad at h1 h2
  refine ⟨mem_ball.2 (by linarith), fun hc => ?_⟩
  have := mem_closedBall.1 hc
  linarith

lemma allGood_ann {V : Set ℂ} {j : ℕ} {p : ℂ} (h : AllGood V (sc j) p) :
    AllGood (V ∩ ann j p) (sc j) p := by
  intro i w hw hwi
  rw [isGood_iff_inter (four_le_sc j), inter_assoc,
    inter_eq_self_of_subset_right (square_subset_ann hw hwi), ← isGood_iff_inter (four_le_sc j)]
  exact h i w hw hwi

/-- The fence chosen from the annulus is a fence. -/
lemma fenceOf_spec {V : Set ℂ} {j : ℕ} {p : ℂ} (hV : ∀ R : ℝ, (V ∩ closedBall 0 R).Finite)
    (h : AllGood V (sc j) p) : IsFence V (sc j) p (fenceOf V j p) := by
  have ex : ∃ γ, IsFence (V ∩ ann j p) (sc j) p γ :=
    exists_fence (fun R => (hV R).subset (inter_subset_inter_left _ inter_subset_left))
      (four_le_sc j) (allGood_ann h)
  have spec : IsFence (V ∩ ann j p) (sc j) p (fenceOf V j p) := by
    unfold fenceOf
    rw [dif_pos ex]
    exact ex.choose_spec
  set γ := fenceOf V j p
  have s10 : 0 < sc j ^ 10 := pow_pos (lt_of_lt_of_le four_pos (four_le_sc j)) _
  have hsm := Fence.small (four_le_sc j)
  refine ⟨?_, spec.closed, fun v hv => (spec.mem v hv).1, spec.annulus, spec.avoids, spec.inside,
    spec.outside, spec.length⟩
  -- the edges stay edges when the points outside the annulus return
  have key : ∀ (l : List ℂ),
      l.IsChain (fun a b => rngAdj (V ∩ ann j p) a b ∧ dist a b < 4 * sc j) →
      (∀ v ∈ l, 145 / 100 * Fence.rad (sc j) < dist v p ∧
        dist v p < 155 / 100 * Fence.rad (sc j)) →
      l.IsChain (fun a b => rngAdj V a b ∧ dist a b < 4 * sc j) := by
    intro l
    induction l with
    | nil => exact fun _ _ => List.isChain_nil
    | cons a l ih =>
      cases l with
      | nil => exact fun _ _ => List.isChain_singleton _
      | cons b l =>
        intro hc hm
        rw [List.isChain_cons_cons] at hc ⊢
        refine ⟨⟨⟨hc.1.1.1, Set.disjoint_left.2 fun v hv hvV => ?_⟩, hc.1.2⟩,
          ih hc.2 fun v hv => hm v (List.mem_cons_of_mem _ hv)⟩
        refine Set.disjoint_left.1 hc.1.1.2 hv ⟨hvV, ?_⟩
        have ha := hm a (by simp)
        have va : dist v a < dist a b := mem_ball.1 hv.1
        have e : sa j = Fence.rad (sc j) := rfl
        have h4 := hc.1.2
        refine ⟨mem_ball.2 ?_, fun h => ?_⟩
        · have := dist_triangle v a p
          rw [e]
          linarith [ha.2]
        · have := mem_closedBall.1 h
          have := dist_triangle a v p
          rw [dist_comm a v] at this
          rw [e] at *
          linarith [ha.1]
  exact key γ spec.chain spec.annulus

/-! ### The clamped fence -/

variable {M : Map} {γ : List ℂ} {j : ℕ} {q : ℤ × ℤ}

/-- The points of the polyline through `γ`, clamped into the strip. -/
noncomputable def Phi (M : Map) (γ : List ℂ) : Set ℂ := clamp M '' {z | ¬ Avoids z γ}

/-- The assumptions on a cell of the cut map. -/
structure Regular (M : Map) (j : ℕ) (q : ℤ × ℤ) : Prop where
  valid : Valid M
  rule : IsNetworkRule M.E
  general : GeneralPosition M.V
  locFin : ∀ R : ℝ, (M.V ∩ closedBall 0 R).Finite
  reg : Reg M.V j q
  centre : xc q ∈ strip M
  price : 1000 * M.K ≤ sa j

lemma Regular.fence (h : Regular M j q) :
    IsFence M.V (sc j) (xc q) (fenceOf M.V j (xc q)) :=
  fenceOf_spec h.locFin (h.reg.2 j le_rfl).1

lemma sa_big (j : ℕ) : 1000000 ≤ sa j := by
  rw [sa_eq]
  have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  linarith

/-- The clamped fence stays near the cell. -/
lemma Phi_near (h : Regular M j q) {z : ℂ} (hz : z ∈ Phi M (fenceOf M.V j (xc q))) :
    dist z (xc q) ≤ 155 / 100 * sa j ∧ z ∈ strip M := by
  obtain ⟨w, hw, rfl⟩ := hz
  refine ⟨?_, clamp_mem h.valid w⟩
  have F := h.fence
  have d := dist_clamp_le (M := M) w (xc q)
  rw [clamp_of_mem h.centre] at d
  refine d.trans ?_
  obtain ⟨i, hi, hs⟩ := exists_of_not_avoids hw
  have mem : ∀ v ∈ fenceOf M.V j (xc q), v ∈ closedBall (xc q) (155 / 100 * sa j) :=
    fun v hv => mem_closedBall.2 (F.annulus v hv).2.le
  exact mem_closedBall.1 ((convex_closedBall _ _).segment_subset
    (mem _ (List.getElem_mem _)) (mem _ (List.getElem_mem _)) hs)

/-- A segment from inside to outside, within the strip, meets the clamped fence. -/
lemma meets_Phi (h : Regular M j q) {x y : ℂ} (hx : dist x (xc q) ≤ 145 / 100 * sa j)
    (hy : 155 / 100 * sa j ≤ dist y (xc q)) (hxs : x ∈ strip M) (hys : y ∈ strip M) :
    ∃ z ∈ segment ℝ x y, z ∈ Phi M (fenceOf M.V j (xc q)) := by
  have F := h.fence
  set γ := fenceOf M.V j (xc q)
  obtain ⟨v0, h1, h2⟩ := F.closed
  have v0m : v0 ∈ γ := List.mem_of_head? h1
  have ne : turn x γ ≠ turn y γ := by
    rw [F.inside x hx, F.outside y hy]
    have := Real.pi_pos
    positivity
  have conv : Convex ℝ (strip M) := by
    have e : strip M = Complex.reLm ⁻¹' Icc 0 M.n := rfl
    rw [e]
    exact (convex_Icc _ _).linear_preimage _
  have seg : ∀ z ∈ segment ℝ x y, z ∈ strip M := fun z hz => conv.segment_subset hxs hys hz
  by_cases hv : v0 ∈ segment ℝ x y
  · refine ⟨v0, hv, v0, ?_, clamp_of_mem (seg _ hv)⟩
    intro hav
    have two : 2 ≤ γ.length := by
      rcases hγ : γ with _ | ⟨a, _ | ⟨b, r⟩⟩
      · rw [hγ] at v0m
        simp at v0m
      · exact absurd (by rw [hγ]; simp [turn]) ne
      · simp
    have h0 : γ[0]'(by omega) = v0 := by
      rw [List.head?_eq_some_head (List.length_pos_iff.1 (by omega))] at h1
      rw [← Option.some.inj h1, List.head_eq_getElem]
    have := (List.isChain_iff_getElem.1 hav) 0 (by omega)
    exact this (h0 ▸ left_mem_segment ℝ _ _)
  · obtain ⟨z, hz, hn⟩ := meets h1 h2 (fun z hz e => hv (e ▸ hz)) ne
    exact ⟨z, hz, z, hn, clamp_of_mem (seg z hz)⟩

/-- Every point of the polyline is joined to a vertex of it cheaply. -/
lemma Phi_to_vertex (h : Regular M j q) {z : ℂ} (hz : z ∈ Phi M (fenceOf M.V j (xc q))) :
    ∃ v ∈ fenceOf M.V j (xc q), Cheap M z (clamp M v) (M.K * sa j) := by
  have F := h.fence
  set γ := fenceOf M.V j (xc q)
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨i, hi, hs⟩ := exists_of_not_avoids hw
  have e := (List.isChain_iff_getElem.1 F.chain) i hi
  have m1 : γ[i]'(by omega) ∈ γ := List.getElem_mem _
  have edge : OnEdge M w (γ[i]'(by omega)) :=
    ⟨_, _, F.mem _ m1, F.mem _ (List.getElem_mem _), h.rule.of_rngAdj e.1, hs,
      left_mem_segment ℝ _ _⟩
  refine ⟨_, m1, (cheap_clamp h.valid edge).mono
    (mul_le_mul_of_nonneg_left ?_ (le_trans zero_le_one h.valid.one_le_K))⟩
  have h1 := dist_add_dist_of_mem_segment hs
  have h2 := e.2
  have e400 : sa j = 400 * sc j ^ 10 := rfl
  have s4 := four_le_sc j
  have h10 : sc j ≤ sc j ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
  rw [dist_comm w]
  linarith [dist_nonneg (x := w) (y := γ[i + 1])]

lemma pathLength_take_le : ∀ (l : List ℂ) (n : ℕ), pathLength (l.take n) ≤ pathLength l
  | [], n => by simp
  | [a], n => by cases n <;> simp [pathLength]
  | a :: b :: l, 0 => by simpa [pathLength] using pathLength_nonneg (a :: b :: l)
  | a :: b :: l, 1 => by simpa [pathLength] using pathLength_nonneg (a :: b :: l)
  | a :: b :: l, n + 2 => by
    have := pathLength_take_le (b :: l) (n + 1)
    simp only [List.take_succ_cons, pathLength] at this ⊢
    linarith

/-- Any two vertices of the fence are joined cheaply in the cut map. -/
lemma vertices_joined (h : Regular M j q) {u v : ℂ} (hu : u ∈ fenceOf M.V j (xc q))
    (hv : v ∈ fenceOf M.V j (xc q)) :
    Cheap M (clamp M u) (clamp M v) (2 * M.K * (8000 * sc j ^ 40)) := by
  have F := h.fence
  set γ := fenceOf M.V j (xc q)
  have K0 : 0 ≤ M.K := le_trans zero_le_one h.valid.one_le_K
  have chain : γ.IsChain (OnEdge M) := by
    refine List.isChain_iff_getElem.2 fun i hi => ?_
    have e := (List.isChain_iff_getElem.1 F.chain) i hi
    exact ⟨_, _, F.mem _ (List.getElem_mem _), F.mem _ (List.getElem_mem _),
      h.rule.of_rngAdj e.1, left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩
  have onv : ∀ v ∈ γ, ∃ w, OnEdge M v w := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
    have two : 2 ≤ γ.length := by
      by_contra hcon
      have F1 := F.inside (xc q) (by
        rw [dist_self]
        have := sa_big j
        have e : sa j = Fence.rad (sc j) := rfl
        rw [← e]
        linarith)
      have : turn (xc q) γ = 0 := by
        rcases hγ : γ with _ | ⟨a, _ | ⟨b, r⟩⟩
        · rfl
        · rfl
        · rw [hγ] at hcon
          simp at hcon
      rw [this] at F1
      linarith [Real.pi_pos]
    by_cases hi1 : i + 1 < γ.length
    · exact ⟨_, (List.isChain_iff_getElem.1 chain) i hi1⟩
    · have := (List.isChain_iff_getElem.1 chain) (i - 1) (by omega)
      have e : i - 1 + 1 = i := by omega
      simp only [e] at this
      exact ⟨_, (onEdge_comm _ _).1 this⟩
  -- from the start of the walk to any vertex
  have from0 : ∀ u ∈ γ, ∀ v0, γ.head? = some v0 →
      Cheap M (clamp M v0) (clamp M u) (M.K * (8000 * sc j ^ 40)) := by
    intro u hu v0 h0
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
    have head : (γ.take (i + 1)).head? = some v0 := by rw [List.head?_take, if_neg (by omega), h0]
    have last : (γ.take (i + 1)).getLast? = some γ[i] := by
      rw [List.getLast?_take, if_neg (by omega), Nat.add_sub_cancel,
        List.getElem?_eq_getElem hi]
      rfl
    refine (cheap_walk h.valid _ v0 _ (chain.take _) head last (clamp_mem h.valid _)
      fun v hv => onv v (List.mem_of_mem_take hv)).mono
      (mul_le_mul_of_nonneg_left ((pathLength_take_le _ _).trans F.length) K0)
  obtain ⟨v0, h0, -⟩ := F.closed
  have := (from0 u hu v0 h0).symm.trans h.valid (from0 v hv v0 h0)
  exact this.mono (le_of_eq (by ring))

/-- **Lemma 6.1, the fence is connected:** any two of its points are joined at a cost
`a ^ 5 / 20`. -/
lemma Phi_joined (h : Regular M j q) {z z' : ℂ} (hz : z ∈ Phi M (fenceOf M.V j (xc q)))
    (hz' : z' ∈ Phi M (fenceOf M.V j (xc q))) : Cheap M z z' (sa j ^ 5 / 20) := by
  obtain ⟨v, hv, c1⟩ := Phi_to_vertex h hz
  obtain ⟨v', hv', c2⟩ := Phi_to_vertex h hz'
  have c := vertices_joined h hv hv'
  refine ((c1.trans h.valid c).trans h.valid c2.symm).mono ?_
  have a6 := sa_big j
  have K0 : 0 ≤ M.K := le_trans zero_le_one h.valid.one_le_K
  have price := h.price
  have e400 : sa j = 400 * sc j ^ 10 := rfl
  have e40 : 8000 * sc j ^ 40 ≤ sa j ^ 4 := by
    have e : sa j ^ 4 = 400 ^ 4 * sc j ^ 40 := by
      rw [e400]
      ring
    rw [e]
    have s4 := four_le_sc j
    exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (by linarith) _)
  have h1 : M.K * sa j ≤ sa j ^ 2 / 1000 := by
    have := mul_le_mul_of_nonneg_right price (show 0 ≤ sa j by linarith)
    rw [pow_two]
    linarith
  have h2 : 2 * M.K * (8000 * sc j ^ 40) ≤ sa j ^ 5 / 500 := by
    have s4 := four_le_sc j
    have := mul_le_mul (show 2 * M.K ≤ sa j / 500 by linarith) e40
      (mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)) (by linarith)
    have e : sa j / 500 * sa j ^ 4 = sa j ^ 5 / 500 := by ring
    linarith
  have h3 : sa j ^ 2 ≤ sa j ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h4 : 0 ≤ sa j ^ 5 := pow_nonneg (by linarith) _
  linarith

end Cut
end ProximityRoutesKPZ
