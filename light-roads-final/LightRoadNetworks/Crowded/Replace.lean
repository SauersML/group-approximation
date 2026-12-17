/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LightRoadNetworks.Report
/-!
# Replacing a connected set inside balls

Cut a ball out of a compact connected set `G` and put in a connected set that contains the points of `G` on the sphere. The
result is connected. The same can be done in finitely many balls whose closures are disjoint.
-/

@[expose] public section

open Metric Set MeasureTheory
open scoped ENNReal

namespace LightRoadNetworks

variable {X : Type*} [MetricSpace X]

#report in /-- **Replacing in one ball.** -/
theorem isPreconnected_replace {G Y : Set X} (hG : IsPreconnected G) (hGc : IsClosed G) (hY : IsPreconnected Y) {x : X}
    {r : ℝ} (hx : (G ∩ ball x r).Nonempty) (hs : G ∩ sphere x r ⊆ Y) : IsPreconnected ((G \ ball x r) ∪ Y) := by
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  -- it is enough to treat the case that `Y` lies in the first of the two closed sets
  have key : ∀ u v : Set X, IsClosed u → IsClosed v → (G \ ball x r) ∪ Y ⊆ u ∪ v →
      ((G \ ball x r) ∪ Y) ∩ (u ∩ v) = ∅ → Y ⊆ u → (G \ ball x r) ∪ Y ⊆ u := by
    intro u v hu hv huv hdis hYu
    have hcl : IsClosed (G \ ball x r) := hGc.sdiff isOpen_ball
    have hv' : IsClosed (v ∩ (G \ ball x r)) := hv.inter hcl
    have hu' : IsClosed (u ∩ (G \ ball x r) ∪ G ∩ closedBall x r) := (hu.inter hcl).union (hGc.inter isClosed_closedBall)
    have hcov : G ⊆ (u ∩ (G \ ball x r) ∪ G ∩ closedBall x r) ∪ v ∩ (G \ ball x r) := by
      intro z hz
      by_cases hzb : z ∈ ball x r
      · exact Or.inl (Or.inr ⟨hz, ball_subset_closedBall hzb⟩)
      · rcases huv (Or.inl ⟨hz, hzb⟩) with h | h
        · exact Or.inl (Or.inl ⟨h, hz, hzb⟩)
        · exact Or.inr ⟨h, hz, hzb⟩
    have hdis' : G ∩ ((u ∩ (G \ ball x r) ∪ G ∩ closedBall x r) ∩ (v ∩ (G \ ball x r))) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 ?_
      rintro z ⟨_, hz1, hz2, hz3⟩
      rcases hz1 with h | h
      · have h1 : z ∈ ((G \ ball x r) ∪ Y) ∩ (u ∩ v) := ⟨Or.inl hz3, h.1, hz2⟩
        rw [hdis] at h1
        exact h1
      · have h2 : z ∈ sphere x r := by
          refine mem_sphere.2 (le_antisymm (mem_closedBall.1 h.2) (not_lt.1 fun h3 ↦ hz3.2 (mem_ball.2 h3)))
        have h3 : z ∈ Y := hs ⟨h.1, h2⟩
        have h1 : z ∈ ((G \ ball x r) ∪ Y) ∩ (u ∩ v) := ⟨Or.inr h3, hYu h3, hz2⟩
        rw [hdis] at h1
        exact h1
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hG _ _ hu' hv' hcov hdis' with h | h
    · refine union_subset (fun z hz ↦ ?_) hYu
      rcases huv (Or.inl hz) with h1 | h1
      · exact h1
      · have h2 : z ∈ G ∩ ((u ∩ (G \ ball x r) ∪ G ∩ closedBall x r) ∩ (v ∩ (G \ ball x r))) :=
          ⟨hz.1, h hz.1, h1, hz⟩
        rw [hdis'] at h2
        exact absurd h2 (notMem_empty z)
    · obtain ⟨z, hz1, hz2⟩ := hx
      exact absurd hz2 (h hz1).2.2
  intro u v hu hv huv hdis
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hY u v hu hv (subset_union_right.trans huv)
    (subset_empty_iff.1 ((inter_subset_inter_left _ subset_union_right).trans hdis.subset)) with h | h
  · exact Or.inl (key u v hu hv huv hdis h)
  · refine Or.inr (key v u hv hu ?_ ?_ h)
    · rwa [union_comm v u]
    · rwa [inter_comm v u]

variable [MeasurableSpace X] [BorelSpace X]

#report in /-- **Replacing in finitely many balls** with disjoint closures. For each `b` in the finite set `s` the ball of radius `t b`
around `c b` is cut out and `Y b` is put in. Outside the closed balls nothing changes. The length grows by at most the
lengths of the `Y b`, minus the lengths that are cut out. -/
theorem exists_replace {β : Type*} {G : Set X} (hG : IsConnected G) (hGc : IsCompact G) {W : Set X} (hW : W ⊆ G)
    (c : β → X) (t : β → ℝ) (Y : β → Set X) (s : Finset β) (hc : ∀ b ∈ s, c b ∈ G) (ht : ∀ b ∈ s, 0 < t b)
    (hdis : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (closedBall (c a) (t a)) (closedBall (c b) (t b)))
    (hYc : ∀ b ∈ s, IsCompact (Y b)) (hY : ∀ b ∈ s, IsConnected (Y b)) (hYb : ∀ b ∈ s, Y b ⊆ closedBall (c b) (t b))
    (hYs : ∀ b ∈ s, G ∩ sphere (c b) (t b) ⊆ Y b) (hYW : ∀ b ∈ s, W ∩ closedBall (c b) (t b) ⊆ Y b) :
    ∃ G' : Set X, IsConnected G' ∧ IsCompact G' ∧ W ⊆ G' ∧
      (∀ z, (∀ b ∈ s, z ∉ closedBall (c b) (t b)) → (z ∈ G' ↔ z ∈ G)) ∧
      μH[1] G' + ∑ b ∈ s, μH[1] (G ∩ ball (c b) (t b)) ≤ μH[1] G + ∑ b ∈ s, μH[1] (Y b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨G, hG, hGc, hW, fun z _ ↦ Iff.rfl, ?_⟩
    rw [Finset.sum_empty, Finset.sum_empty]
  | insert a s ha ih =>
    obtain ⟨G', h1, h2, h3, h4, h5⟩ := ih (fun b hb ↦ hc b (Finset.mem_insert_of_mem hb))
      (fun b hb ↦ ht b (Finset.mem_insert_of_mem hb))
      (fun b hb b' hb' ↦ hdis b (Finset.mem_insert_of_mem hb) b' (Finset.mem_insert_of_mem hb'))
      (fun b hb ↦ hYc b (Finset.mem_insert_of_mem hb)) (fun b hb ↦ hY b (Finset.mem_insert_of_mem hb))
      (fun b hb ↦ hYb b (Finset.mem_insert_of_mem hb)) (fun b hb ↦ hYs b (Finset.mem_insert_of_mem hb))
      (fun b hb ↦ hYW b (Finset.mem_insert_of_mem hb))
    have has : a ∈ insert a s := Finset.mem_insert_self a s
    -- in the closed ball of `a` nothing has changed yet
    have hsame : ∀ z ∈ closedBall (c a) (t a), (z ∈ G' ↔ z ∈ G) := by
      intro z hz
      refine h4 z fun b hb hzb ↦ ?_
      have hne : a ≠ b := by
        rintro rfl
        exact ha hb
      exact disjoint_left.1 (hdis a has b (Finset.mem_insert_of_mem hb) hne) hz hzb
    have hca : c a ∈ G' ∩ ball (c a) (t a) :=
      ⟨(hsame _ (mem_closedBall_self (ht a has).le)).2 (hc a has), mem_ball_self (ht a has)⟩
    have hball : G' ∩ ball (c a) (t a) = G ∩ ball (c a) (t a) := by
      ext z
      constructor
      · rintro ⟨g1, g2⟩
        exact ⟨(hsame z (ball_subset_closedBall g2)).1 g1, g2⟩
      · rintro ⟨g1, g2⟩
        exact ⟨(hsame z (ball_subset_closedBall g2)).2 g1, g2⟩
    refine ⟨(G' \ ball (c a) (t a)) ∪ Y a, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · exact (hY a has).nonempty.mono subset_union_right
    · refine isPreconnected_replace h1.isPreconnected h2.isClosed (hY a has).isPreconnected ⟨c a, hca⟩ ?_
      rintro z ⟨g1, g2⟩
      exact hYs a has ⟨(hsame z (sphere_subset_closedBall g2)).1 g1, g2⟩
    · exact (h2.diff isOpen_ball).union (hYc a has)
    · intro w hw
      by_cases hwb : w ∈ ball (c a) (t a)
      · exact Or.inr (hYW a has ⟨hw, ball_subset_closedBall hwb⟩)
      · exact Or.inl ⟨h3 hw, hwb⟩
    · intro z hz
      have hza : z ∉ closedBall (c a) (t a) := hz a has
      have hz' := h4 z fun b hb ↦ hz b (Finset.mem_insert_of_mem hb)
      constructor
      · rintro (g | g)
        · exact hz'.1 g.1
        · exact absurd (hYb a has g) hza
      · intro g
        exact Or.inl ⟨hz'.2 g, fun g1 ↦ hza (ball_subset_closedBall g1)⟩
    · rw [Finset.sum_insert ha, Finset.sum_insert ha, ← hball]
      have h6 : μH[1] (G' ∩ ball (c a) (t a)) + μH[1] (G' \ ball (c a) (t a)) = μH[1] G' :=
        measure_inter_add_sdiff G' isOpen_ball.measurableSet
      have h7 : μH[1] ((G' \ ball (c a) (t a)) ∪ Y a) ≤ μH[1] (G' \ ball (c a) (t a)) + μH[1] (Y a) :=
        measure_union_le _ _
      calc μH[1] ((G' \ ball (c a) (t a)) ∪ Y a) +
            (μH[1] (G' ∩ ball (c a) (t a)) + ∑ b ∈ s, μH[1] (G ∩ ball (c b) (t b)))
          ≤ (μH[1] (G' \ ball (c a) (t a)) + μH[1] (Y a)) +
            (μH[1] (G' ∩ ball (c a) (t a)) + ∑ b ∈ s, μH[1] (G ∩ ball (c b) (t b))) := by gcongr
        _ = ((μH[1] (G' ∩ ball (c a) (t a)) + μH[1] (G' \ ball (c a) (t a))) +
            ∑ b ∈ s, μH[1] (G ∩ ball (c b) (t b))) + μH[1] (Y a) := by ring
        _ = (μH[1] G' + ∑ b ∈ s, μH[1] (G ∩ ball (c b) (t b))) + μH[1] (Y a) := by rw [h6]
        _ ≤ (μH[1] G + ∑ b ∈ s, μH[1] (Y b)) + μH[1] (Y a) := by gcongr
        _ = μH[1] G + (μH[1] (Y a) + ∑ b ∈ s, μH[1] (Y b)) := by ring

end LightRoadNetworks
