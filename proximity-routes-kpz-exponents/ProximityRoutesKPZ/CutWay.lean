/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.CutFence

/-!
# From a point inside to the fence (Lemma 6.1 of chapter 1)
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

/-- A vertex of a walk with at least two points lies on the polyline. -/
lemma not_avoids_vertex {γ : List ℂ} (two : 2 ≤ γ.length) {v : ℂ} (hv : v ∈ γ) :
    ¬ Avoids v γ := by
  intro h
  have h' := List.isChain_iff_getElem.1 h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
  by_cases hi1 : i + 1 < γ.length
  · exact h' i hi1 (left_mem_segment ℝ _ _)
  · have := h' (i - 1) (by omega)
    have e : i - 1 + 1 = i := by omega
    simp only [e] at this
    exact this (right_mem_segment ℝ _ _)

lemma Regular.two_le (h : Regular M j q) : 2 ≤ (fenceOf M.V j (xc q)).length := by
  have F := h.fence
  by_contra hcon
  have F1 := F.inside (xc q) (by
    rw [dist_self]
    have := sa_big j
    have e : sa j = Fence.rad (sc j) := rfl
    rw [← e]
    linarith)
  have : turn (xc q) (fenceOf M.V j (xc q)) = 0 := by
    rcases hγ : fenceOf M.V j (xc q) with _ | ⟨a, _ | ⟨b, r⟩⟩
    · rfl
    · rfl
    · rw [hγ] at hcon
      simp at hcon
  rw [this] at F1
  linarith [Real.pi_pos]

/-- A segment along which the turning changes meets the polyline. -/
lemma meets_line (h : Regular M j q) {x y : ℂ}
    (ne : turn x (fenceOf M.V j (xc q)) ≠ turn y (fenceOf M.V j (xc q))) :
    ∃ z ∈ segment ℝ x y, ¬ Avoids z (fenceOf M.V j (xc q)) := by
  have F := h.fence
  obtain ⟨v0, h1, h2⟩ := F.closed
  by_cases hv : v0 ∈ segment ℝ x y
  · exact ⟨v0, hv, not_avoids_vertex h.two_le (List.mem_of_head? h1)⟩
  · exact meets h1 h2 (fun z hz e => hv (e ▸ hz)) ne

/-- A point of the polyline is near the cell. -/
lemma near_of_not_avoids (h : Regular M j q) {z : ℂ}
    (hz : ¬ Avoids z (fenceOf M.V j (xc q))) : dist z (xc q) ≤ 155 / 100 * sa j := by
  have F := h.fence
  obtain ⟨i, hi, hs⟩ := exists_of_not_avoids hz
  have mem : ∀ v ∈ fenceOf M.V j (xc q), v ∈ closedBall (xc q) (155 / 100 * sa j) :=
    fun v hv => mem_closedBall.2 (F.annulus v hv).2.le
  exact mem_closedBall.1 ((convex_closedBall _ _).segment_subset
    (mem _ (List.getElem_mem _)) (mem _ (List.getElem_mem _)) hs)

/-- A point of a face inside is joined to the fence along the face. -/
lemma face_to_Phi (h : Regular M j q) {x : ℂ} (hx : dist x (xc q) ≤ 145 / 100 * sa j)
    (hs : x ∈ strip M) (hf : x.re = 0 ∨ x.re = M.n) :
    ∃ z ∈ Phi M (fenceOf M.V j (xc q)), z.re = x.re ∧ Cheap M x z (M.K * (3 * sa j)) := by
  have a6 := sa_big j
  set y : ℂ := ⟨x.re, x.im + 10 * sa j⟩ with hy
  have dxy : dist x y = 10 * sa j := by
    have e : y - x = (10 * sa j : ℝ) * Complex.I := by
      apply Complex.ext <;> simp [hy]
    rw [dist_comm, dist_eq_norm, e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have far : 155 / 100 * sa j ≤ dist y (xc q) := by
    have := dist_triangle x (xc q) y
    rw [dist_comm (xc q)] at this
    linarith
  have ys : y ∈ strip M := hs
  obtain ⟨z, hz, hzP⟩ := meets_Phi h hx far hs ys
  have zre : z.re = x.re := by
    obtain ⟨a, b, _, _, hab, rfl⟩ := hz
    simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, hy]
    rw [← add_mul, hab, one_mul]
  obtain ⟨zd, zs⟩ := Phi_near h hzP
  refine ⟨z, hzP, zre, (Cheap.of_step h.valid ⟨hs, zs, Or.inr ⟨zre.symm, hf⟩⟩).mono
    (mul_le_mul_of_nonneg_left ?_ (le_trans zero_le_one h.valid.one_le_K))⟩
  have := dist_triangle x (xc q) z
  rw [dist_comm (xc q)] at this
  linarith

/-- A vertex inside the fence has a short route to it. -/
lemma vertex_to_fence (h : Regular M j q) {v : ℂ} (hv : v ∈ M.V)
    (hav : Avoids v (fenceOf M.V j (xc q))) (ht : turn v (fenceOf M.V j (xc q)) ≠ 0) :
    ∃ b ∈ fenceOf M.V j (xc q), Cheap M (clamp M v) (clamp M b) (M.K * (8 * sa j ^ 4)) := by
  have F := h.fence
  set γ := fenceOf M.V j (xc q) with hγ
  have a6 := sa_big j
  have e400 : sa j = Fence.rad (sc j) := rfl
  have K0 : 0 ≤ M.K := le_trans zero_le_one h.valid.one_le_K
  have vγ : v ∉ γ := fun hm => not_avoids_vertex h.two_le hm hav
  obtain ⟨z, b, hb, hzb, hr⟩ := exists_way_out h.rule h.locFin h.general (four_le_sc j) F hv vγ ht
  set R : ℂ → ℂ → Prop := fun a c => M.E M.V a c ∧ c ∈ M.V ∧ c ∉ γ with hR
  obtain ⟨v0, h1, h2⟩ := F.closed
  have v0m : v0 ∈ γ := List.mem_of_head? h1
  have γchain : γ.IsChain (M.E M.V) := F.chain.imp fun _ _ e => h.rule.of_rngAdj e.1
  have rngchain : γ.IsChain (rngAdj M.V) := F.chain.imp fun _ _ e => e.1
  -- the points of the route are inside
  have inside : ∀ (l : List ℂ) (a : ℂ), (a :: l).IsChain R → a ∈ M.V → a ∉ γ → turn a γ ≠ 0 →
      ∀ u ∈ a :: l, u ∈ M.V ∧ dist u (xc q) < 155 / 100 * sa j := by
    intro l
    have here : ∀ a, turn a γ ≠ 0 → dist a (xc q) < 155 / 100 * sa j := by
      intro a ha
      by_contra hcon
      exact ha (F.outside a (e400 ▸ not_lt.1 hcon))
    induction l with
    | nil =>
      intro a _ haV _ hat u hu
      rw [List.mem_singleton.1 hu]
      exact ⟨haV, here a hat⟩
    | cons c l ih =>
      intro a hc haV haγ hat u hu
      rw [List.isChain_cons_cons] at hc
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ⟨haV, here u hat⟩
      obtain ⟨e, cV, cγ⟩ := hc.1
      have same : turn c γ = turn a γ := by
        by_contra hne
        have av1 := avoids_of_notMem h.general cV rngchain F.mem cγ
        have av2 := avoids_of_notMem h.general haV rngchain F.mem haγ
        obtain ⟨w, hw, hwγ⟩ := route_meets h.rule h.general h1 h2 γchain F.mem [a, c] a c
          (List.isChain_pair.2 e) (fun w hw => by
            rcases List.mem_pair.1 hw with rfl | rfl
            exacts [haV, cV]) rfl rfl av2 av1 (fun e' => haγ (e' ▸ v0m))
          (fun e' => cγ (e' ▸ v0m)) (Ne.symm hne)
        rcases List.mem_pair.1 hw with rfl | rfl
        exacts [haγ hwγ, cγ hwγ]
      exact ih c hc.2 cV cγ (same ▸ hat) u hu
  obtain ⟨l, hl, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen hr
  have mem := inside l v hl hv vγ ht
  obtain ⟨m, hm, hnd, hhead, hmlast, hsub, -⟩ := exists_nodup_chain (v :: l) hl
  have mz : m.getLast? = some z := by
    rw [hmlast, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hlast]
  have mv : m.head? = some v := by rw [hhead]; rfl
  have mne : m ≠ [] := fun e => by simp [e] at mv
  have bd : dist b (xc q) ≤ 155 / 100 * sa j := e400 ▸ (F.annulus b hb).2.le
  set W := m ++ [b] with hW
  have Wmem : ∀ u ∈ W, u ∈ M.V ∧ dist u (xc q) ≤ 155 / 100 * sa j := by
    intro u hu
    rcases List.mem_append.1 hu with hu | hu
    · exact ⟨(mem u (hsub u hu)).1, (mem u (hsub u hu)).2.le⟩
    · rw [List.mem_singleton.1 hu]
      exact ⟨F.mem b hb, bd⟩
  have Wchain : W.IsChain (M.E M.V) := by
    refine List.isChain_append.2 ⟨hm.imp fun _ _ e => e.1, List.isChain_singleton _,
      fun a ha c hc => ?_⟩
    rw [mz] at ha
    cases ha
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
    exact hc ▸ hzb
  have WE : W.IsChain (OnEdge M) := by
    refine List.isChain_iff_getElem.2 fun i hi => ?_
    exact ⟨_, _, (Wmem _ (List.getElem_mem _)).1, (Wmem _ (List.getElem_mem _)).1,
      (List.isChain_iff_getElem.1 Wchain) i hi, left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩
  have onv : ∀ u ∈ W, ∃ w, OnEdge M u w := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
    have two : 2 ≤ W.length := by
      have := List.length_pos_iff.2 mne
      simp only [hW, List.length_append, List.length_singleton]
      omega
    by_cases hi1 : i + 1 < W.length
    · exact ⟨_, (List.isChain_iff_getElem.1 WE) i hi1⟩
    · have := (List.isChain_iff_getElem.1 WE) (i - 1) (by omega)
      have e : i - 1 + 1 = i := by omega
      simp only [e] at this
      exact ⟨_, (onEdge_comm _ _).1 this⟩
  have Wh : W.head? = some v := by rw [hW, List.head?_append_of_ne_nil _ mne, mv]
  have Wl : W.getLast? = some b := by simp [hW]
  have c := cheap_walk h.valid W v b WE Wh Wl (clamp_mem h.valid _) onv
  refine ⟨b, hb, c.mono (mul_le_mul_of_nonneg_left ?_ K0)⟩
  -- few points and short steps
  have steps : ∀ (l : List ℂ), (∀ u ∈ l, dist u (xc q) ≤ 155 / 100 * sa j) →
      pathLength l ≤ l.length * (31 / 10 * sa j) := by
    intro l
    induction l with
    | nil => simp [pathLength]
    | cons a l ih =>
      intro hl
      cases l with
      | nil =>
        simp only [pathLength, List.length_singleton, Nat.cast_one, one_mul]
        linarith
      | cons c l =>
        have := ih fun u hu => hl u (List.mem_cons_of_mem _ hu)
        simp only [pathLength, List.length_cons] at this ⊢
        push_cast at this ⊢
        have t := dist_triangle a (xc q) c
        rw [dist_comm (xc q)] at t
        have h1 := hl a (by simp)
        have h2 := hl c (by simp)
        linarith
  have count : (m.length : ℝ) ≤ 2 * sa j ^ 3 := by
    set A := M.V ∩ ball (xc q) (sa j) with hA
    set B := M.V ∩ (ball (xc q) (4 * sa j) \ ball (xc q) (sa j)) with hB
    have fin : ∀ S : Set ℂ, S ⊆ M.V ∩ ball (xc q) (4 * sa j) → S.Finite := by
      intro S hS
      refine (h.locFin (‖xc q‖ + 4 * sa j)).subset (hS.trans
        (inter_subset_inter_right _ fun w hw => ?_))
      rw [mem_closedBall_zero_iff]
      have a1 := norm_le_norm_add_norm_sub' w (xc q)
      rw [← dist_eq_norm] at a1
      linarith [mem_ball.1 hw]
    have fA : A.Finite := fin A (inter_subset_inter_right _ (ball_subset_ball (by linarith)))
    have fB : B.Finite := fin B (inter_subset_inter_right _ sdiff_subset)
    have sub : (m.toFinset : Set ℂ) ⊆ A ∪ B := by
      intro u hu
      rw [Finset.mem_coe, List.mem_toFinset] at hu
      obtain ⟨uV, ud⟩ := mem u (hsub u hu)
      by_cases hua : u ∈ ball (xc q) (sa j)
      · exact Or.inl ⟨uV, hua⟩
      · exact Or.inr ⟨uV, mem_ball.2 (by linarith), hua⟩
    have le := ncard_le_ncard sub (fA.union fB)
    rw [ncard_coe_finset, List.toFinset_card_of_nodup hnd] at le
    have le2 := le.trans (ncard_union_le A B)
    have cA : A.ncard ≤ ⌊sa j ^ 3⌋₊ := h.reg.1.2
    have cB : B.ncard ≤ ⌊sa j ^ 3⌋₊ := (h.reg.2 j le_rfl).2
    have fl : (⌊sa j ^ 3⌋₊ : ℝ) ≤ sa j ^ 3 := Nat.floor_le (pow_nonneg (by linarith) _)
    have : (m.length : ℝ) ≤ (⌊sa j ^ 3⌋₊ : ℝ) + ⌊sa j ^ 3⌋₊ := by
      exact_mod_cast le2.trans (add_le_add cA cB)
    linarith
  refine (steps W fun u hu => (Wmem u hu).2).trans ?_
  have len : (W.length : ℝ) = m.length + 1 := by
    simp [hW]
  have a3 : (2 : ℝ) ≤ sa j ^ 3 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ sa j) (by norm_num))
  rw [len]
  have := mul_le_mul_of_nonneg_right (show (m.length : ℝ) + 1 ≤ 2 * sa j ^ 3 + 1 by linarith)
    (show 0 ≤ 31 / 10 * sa j by linarith)
  have e : sa j ^ 4 = sa j ^ 3 * sa j := by ring
  have := mul_le_mul_of_nonneg_right a3 (show 0 ≤ sa j by linarith)
  linarith

/-- A point of an edge inside is joined to the fence. -/
lemma edge_to_Phi (h : Regular M j q) {x : ℂ} (hx : dist x (xc q) ≤ 145 / 100 * sa j)
    (hs : x ∈ strip M) (he : OnEdge M x x) :
    ∃ z ∈ Phi M (fenceOf M.V j (xc q)), Cheap M x z (sa j ^ 5 / 50) := by
  have F := h.fence
  have a6 := sa_big j
  have e400 : sa j = Fence.rad (sc j) := rfl
  have K0 : 0 ≤ M.K := le_trans zero_le_one h.valid.one_le_K
  have price := h.price
  obtain ⟨a, b, ha, hb, hab, hxs, -⟩ := he
  have cx := clamp_of_mem hs
  have total : M.K * (31 / 10 * sa j) + M.K * (8 * sa j ^ 4) ≤ sa j ^ 5 / 50 := by
    have a3 : (1000 : ℝ) ≤ sa j ^ 3 :=
      le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ sa j) (by norm_num))
    have a4 : 1000 * sa j ≤ sa j ^ 4 := by
      have := mul_le_mul_of_nonneg_right a3 (show 0 ≤ sa j by linarith)
      rwa [← pow_succ] at this
    have := mul_le_mul_of_nonneg_right price
      (show 0 ≤ 31 / 10 * sa j + 8 * sa j ^ 4 by
        have := pow_nonneg (show 0 ≤ sa j by linarith) 4
        linarith)
    have a5 : 0 ≤ sa j ^ 5 := pow_nonneg (by linarith) _
    have e : sa j ^ 5 = sa j * sa j ^ 4 := by ring
    have := mul_le_mul_of_nonneg_left a4 (show 0 ≤ sa j by linarith)
    linarith
  have xa : OnEdge M x a := ⟨a, b, ha, hb, hab, hxs, left_mem_segment ℝ _ _⟩
  -- a point of the polyline on the segment from `x` to the end `a`
  have direct : ∀ z ∈ segment ℝ x a, ¬ Avoids z (fenceOf M.V j (xc q)) →
      ∃ z ∈ Phi M (fenceOf M.V j (xc q)), Cheap M x z (sa j ^ 5 / 50) := by
    intro z hz hn
    have zd := near_of_not_avoids h hn
    have c := cheap_clamp h.valid (xa.sub hz).1
    rw [cx] at c
    refine ⟨clamp M z, ⟨z, hn, rfl⟩, c.mono (le_trans ?_ total)⟩
    have t := dist_triangle x (xc q) z
    rw [dist_comm (xc q)] at t
    have := mul_le_mul_of_nonneg_left (show dist x z ≤ 31 / 10 * sa j by linarith) K0
    have := mul_nonneg K0 (pow_nonneg (show 0 ≤ sa j by linarith) 4)
    linarith
  by_cases hmeet : ∃ z ∈ segment ℝ x a, ¬ Avoids z (fenceOf M.V j (xc q))
  · obtain ⟨z, hz, hn⟩ := hmeet
    exact direct z hz hn
  push Not at hmeet
  have tx : turn x (fenceOf M.V j (xc q)) = 2 * π := F.inside x (e400 ▸ hx)
  have ta : turn a (fenceOf M.V j (xc q)) = 2 * π := by
    by_contra hne
    obtain ⟨z, hz, hn⟩ := meets_line h (x := x) (y := a) (by rw [tx]; exact Ne.symm hne)
    exact hn (hmeet z hz)
  have ta0 : turn a (fenceOf M.V j (xc q)) ≠ 0 := by
    rw [ta]
    have := Real.pi_pos
    positivity
  have ad : dist a (xc q) ≤ 155 / 100 * sa j := by
    by_contra hcon
    exact ta0 (F.outside a (e400 ▸ (not_le.1 hcon).le))
  obtain ⟨c, hc, c2⟩ := vertex_to_fence h ha (hmeet a (right_mem_segment ℝ _ _)) ta0
  have c1 := cheap_clamp h.valid xa
  rw [cx] at c1
  refine ⟨clamp M c, ⟨c, not_avoids_vertex h.two_le hc, rfl⟩,
    (c1.trans h.valid c2).mono (le_trans (add_le_add ?_ le_rfl) total)⟩
  have t := dist_triangle x (xc q) a
  rw [dist_comm (xc q)] at t
  exact mul_le_mul_of_nonneg_left (by linarith) K0

end Cut
end ProximityRoutesKPZ
