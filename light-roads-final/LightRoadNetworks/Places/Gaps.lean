/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LightRoadNetworks.Places.Tube
public import LightRoadNetworks.Report
/-!
# Gaps

Let `Γ` be a connected union of segments between points of `P`, and `q` a place where `Γ` is flat. Suppose that `a` and `b` are
two points of `P` near `q`, and that no point of `P` lies in the middle between them. We call this a gap.

* Either `Γ` crosses the gap. Then it does so along one of its segments, and this segment is not much longer than the gap,
  because no segment is strictly the longest side of a triangle with a third corner in `P` (`exists_crossing`).
* Or `Γ` does not cross the gap. Then the part of `Γ` near `q` falls into two closed parts (`Parts`), and so does the part of `Γ` in
  larger and larger balls around `q`, as long as `Γ` is flat there (`Parts.step`). As `Γ` is connected, there is a first larger
  scale at which it is not flat (`exists_not_flat`). For two such places of the same class with the same first scale, the
  distance is not large (`dist_le_of_not_flat`).
-/

@[expose] public section

open Metric Set

namespace LightRoadNetworks.Places

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In the ball of radius `500 * D` around `q` the set `Γ` lies in a thin tube and falls into two closed parts, one of which is
`G`. Two points that are not too close to `q` are on the same side of `q` if and only if they are in the same part. -/
structure Parts (Γ : Set E) (q : E) (D : ℝ) (G : Set E) : Prop where
  subset : G ⊆ Γ ∩ closedBall q (500 * D)
  closed : IsClosed G
  closed' : IsClosed ((Γ ∩ closedBall q (500 * D)) \ G)
  side : ∀ z ∈ Γ, ∀ z' ∈ Γ, 20 * D ≤ dist z q → dist z q ≤ 500 * D → 20 * D ≤ dist z' q → dist z' q ≤ 500 * D →
    (0 < (inner ℝ (z - q) (z' - q) : ℝ) ↔ (z ∈ G ↔ z' ∈ G))
  tube : ∃ v, Tube (Γ ∩ closedBall q (500 * D)) v (D / 1000)

variable {Γ G : Set E} {q : E} {D : ℝ}

#report in theorem Parts.compl (h : Parts Γ q D G) : Parts Γ q D ((Γ ∩ closedBall q (500 * D)) \ G) := by
  refine ⟨fun z hz ↦ hz.1, h.closed', ?_, fun z hz z' hz' h1 h2 h3 h4 ↦ ?_, h.tube⟩
  · have e : (Γ ∩ closedBall q (500 * D)) \ ((Γ ∩ closedBall q (500 * D)) \ G) = G := by
      ext z
      constructor
      · intro hz
        by_contra h1
        exact hz.2 ⟨hz.1, h1⟩
      · exact fun hz ↦ ⟨h.subset hz, fun h1 ↦ h1.2 hz⟩
    rw [e]
    exact h.closed
  · have e : z ∈ (Γ ∩ closedBall q (500 * D)) \ G ↔ z ∉ G :=
      ⟨fun h5 ↦ h5.2, fun h5 ↦ ⟨⟨hz, mem_closedBall.2 h2⟩, h5⟩⟩
    have e' : z' ∈ (Γ ∩ closedBall q (500 * D)) \ G ↔ z' ∉ G :=
      ⟨fun h5 ↦ h5.2, fun h5 ↦ ⟨⟨hz', mem_closedBall.2 h4⟩, h5⟩⟩
    rw [h.side z hz z' hz' h1 h2 h3 h4, e, e', not_iff_not]

#report in theorem isClosed_le_dist (q : E) (r : ℝ) : IsClosed {z : E | r ≤ dist z q} :=
  isClosed_le continuous_const (continuous_id.dist continuous_const)

#report in theorem isClosed_dist_le (q : E) (r : ℝ) : IsClosed {z : E | dist z q ≤ r} :=
  isClosed_le (continuous_id.dist continuous_const) continuous_const

#report in /-- As `Γ` is connected, each of the two parts reaches the sphere. -/
theorem Parts.exists_dist_eq (hΓ : IsPreconnected Γ) (h : Parts Γ q D G) {a b : E} (ha : a ∈ G) (hb : b ∈ Γ)
    (hb' : b ∉ G) : ∃ g ∈ G, dist g q = 500 * D := by
  by_contra! h1
  have h2 : ∀ z ∈ Γ, z ∉ G → z ∈ (Γ ∩ closedBall q (500 * D)) \ G ∪ {z : E | 500 * D ≤ dist z q} := by
    intro z hz hz'
    rcases le_total (dist z q) (500 * D) with h3 | h3
    · exact mem_union_left _ ⟨⟨hz, mem_closedBall.2 h3⟩, hz'⟩
    · exact mem_union_right _ h3
  have h3 : Γ ⊆ G ∪ ((Γ ∩ closedBall q (500 * D)) \ G ∪ {z : E | 500 * D ≤ dist z q}) := by
    intro z hz
    by_cases hz' : z ∈ G
    · exact mem_union_left _ hz'
    · exact mem_union_right _ (h2 z hz hz')
  obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_closed_iff.1 hΓ _ _ h.closed (h.closed'.union (isClosed_le_dist q _)) h3
    ⟨a, (h.subset ha).1, ha⟩ ⟨b, hb, h2 b hb hb'⟩
  rcases (mem_union _ _ _).1 hz2 with h4 | h4
  · exact h4.2 hz1
  · have h5 : 500 * D ≤ dist z q := h4
    exact h1 z hz1 (le_antisymm (mem_closedBall.1 (h.subset hz1).2) h5)

#report in /-- If `Γ` is flat at the next scale, then the two parts can be continued to the larger ball. -/
theorem Parts.step (hc : IsClosed Γ) (hΓ : IsPreconnected Γ) (hD : 0 < D) (hq : q ∈ Γ) (h : Parts Γ q D G)
    {a b : E} (ha : a ∈ G) (hb : b ∈ Γ) (hb' : b ∉ G) (hbq : dist b q < 500 * D) {v : E}
    (ht : Tube (Γ ∩ closedBall q (500 * (2 * D))) v (2 * D / 1000)) :
    ∃ G', Parts Γ q (2 * D) G' ∧ a ∈ G' ∧ b ∉ G' := by
  obtain ⟨g, hg, hgq⟩ := h.exists_dist_eq hΓ ha hb hb'
  have hgΓ : g ∈ Γ := (h.subset hg).1
  have hin : ∀ z ∈ Γ, dist z q ≤ 500 * (2 * D) → z ∈ Γ ∩ closedBall q (500 * (2 * D)) :=
    fun z hz h1 ↦ ⟨hz, mem_closedBall.2 h1⟩
  have hδ : 0 < 2 * D / 1000 := by linarith
  have hqS := hin q hq (by rw [dist_self]; linarith)
  have hgS := hin g hgΓ (by rw [hgq]; linarith)
  have hdich : ∀ z ∈ Γ, 20 * D ≤ dist z q → dist z q ≤ 500 * (2 * D) →
      0 < (inner ℝ (z - q) (g - q) : ℝ) ∨ (inner ℝ (z - q) (g - q) : ℝ) < 0 := by
    intro z hz h1 h2
    rcases ht.sign hδ (hin z hz h2) hgS hqS (by linarith) (by rw [hgq]; linarith) with h3 | h3
    · exact Or.inl h3.2
    · exact Or.inr h3.2
  have hside : ∀ z ∈ Γ, 20 * D ≤ dist z q → dist z q ≤ 500 * D →
      (0 < (inner ℝ (z - q) (g - q) : ℝ) ↔ z ∈ G) := by
    intro z hz h1 h2
    rw [h.side z hz g hgΓ h1 h2 (by rw [hgq]; linarith) hgq.le]
    exact ⟨fun h4 ↦ h4.2 hg, fun h4 ↦ ⟨fun _ ↦ hg, fun _ ↦ h4⟩⟩
  have hcont : Continuous fun z : E ↦ (inner ℝ (z - q) (g - q) : ℝ) :=
    (continuous_id.sub continuous_const).inner continuous_const
  have hc1 : IsClosed {z : E | 0 ≤ (inner ℝ (z - q) (g - q) : ℝ)} := isClosed_le continuous_const hcont
  have hc2 : IsClosed {z : E | (inner ℝ (z - q) (g - q) : ℝ) ≤ 0} := isClosed_le hcont continuous_const
  obtain ⟨G', hcl, hmem⟩ : ∃ G' : Set E, IsClosed G' ∧ ∀ z, z ∈ G' ↔ z ∈ G ∨
      (z ∈ Γ ∧ 500 * D ≤ dist z q ∧ dist z q ≤ 500 * (2 * D) ∧ 0 ≤ (inner ℝ (z - q) (g - q) : ℝ)) :=
    ⟨_, h.closed.union (hc.inter ((isClosed_le_dist q (500 * D)).inter ((isClosed_dist_le q (500 * (2 * D))).inter
      hc1))), fun z ↦ Iff.rfl⟩
  obtain ⟨G'', hcl', hmem'⟩ : ∃ G'' : Set E, IsClosed G'' ∧ ∀ z, z ∈ G'' ↔
      z ∈ (Γ ∩ closedBall q (500 * D)) \ G ∨
      (z ∈ Γ ∧ 500 * D ≤ dist z q ∧ dist z q ≤ 500 * (2 * D) ∧ (inner ℝ (z - q) (g - q) : ℝ) ≤ 0) :=
    ⟨_, h.closed'.union (hc.inter ((isClosed_le_dist q (500 * D)).inter ((isClosed_dist_le q (500 * (2 * D))).inter
      hc2))), fun z ↦ Iff.rfl⟩
  have key : ∀ z ∈ Γ, 20 * D ≤ dist z q → dist z q ≤ 500 * (2 * D) →
      (z ∈ G' ↔ 0 < (inner ℝ (z - q) (g - q) : ℝ)) := by
    intro z hz h1 h2
    rw [hmem]
    constructor
    · rintro (h3 | ⟨-, -, -, h3⟩)
      · exact (hside z hz h1 (mem_closedBall.1 (h.subset h3).2)).2 h3
      · rcases hdich z hz h1 h2 with h4 | h4
        · exact h4
        · exact absurd h3 (not_le.2 h4)
    · intro h3
      rcases le_total (dist z q) (500 * D) with h4 | h4
      · exact Or.inl ((hside z hz h1 h4).1 h3)
      · exact Or.inr ⟨hz, h4, h2, h3.le⟩
  have hcompl : (Γ ∩ closedBall q (500 * (2 * D))) \ G' = G'' := by
    ext z
    rw [hmem']
    constructor
    · rintro ⟨⟨hz, h1⟩, h2⟩
      have h1' := mem_closedBall.1 h1
      rcases le_total (dist z q) (500 * D) with h3 | h3
      · exact Or.inl ⟨⟨hz, mem_closedBall.2 h3⟩, fun h4 ↦ h2 ((hmem z).2 (Or.inl h4))⟩
      · refine Or.inr ⟨hz, h3, h1', ?_⟩
        by_contra! h4
        exact h2 ((hmem z).2 (Or.inr ⟨hz, h3, h1', h4.le⟩))
    · rintro (⟨⟨hz, h1⟩, h2⟩ | ⟨hz, h1, h2, h3⟩)
      · have h1' := mem_closedBall.1 h1
        refine ⟨hin z hz (by linarith), fun h3 ↦ ?_⟩
        rcases (hmem z).1 h3 with h4 | ⟨-, h4, -, -⟩
        · exact h2 h4
        · have h5 : 20 * D ≤ dist z q := by linarith
          exact h2 ((hside z hz h5 h1').1 ((key z hz h5 (by linarith)).1 h3))
      · refine ⟨hin z hz h2, fun h4 ↦ ?_⟩
        exact absurd ((key z hz (by linarith) h2).1 h4) (not_lt.2 h3)
  refine ⟨G', ⟨fun z hz ↦ ?_, hcl, by rw [hcompl]; exact hcl', fun z hz z' hz' h1 h2 h3 h4 ↦ ?_, v, ht⟩,
    (hmem a).2 (Or.inl ha), fun h1 ↦ ?_⟩
  · rcases (hmem z).1 hz with h1 | ⟨h1, -, h2, -⟩
    · have h2 := mem_closedBall.1 (h.subset h1).2
      exact hin z (h.subset h1).1 (by linarith)
    · exact hin z h1 h2
  · rw [key z hz (by linarith) h2, key z' hz' (by linarith) h4]
    exact ht.same_side_iff hδ (hin z hz h2) (hin z' hz' h4) hgS hqS (by linarith) (by linarith)
      (by rw [hgq]; linarith)
  · rcases (hmem b).1 h1 with h2 | ⟨-, h2, -, -⟩
    · exact hb' h2
    · linarith

#report in /-- If `Γ` does not cross the gap between `a` and `b`, then near `q` it falls into two parts. -/
theorem exists_parts (hc : IsClosed Γ) (hD : 0 < D) {a b v : E} (hq : q ∈ Γ) (ha : a ∈ Γ) (hb : b ∈ Γ)
    (haq : dist a q ≤ 2 * D) (hab : dist a b ≤ 2 * D)
    (ht : Tube (Γ ∩ closedBall q (1000 * D)) v (D / 1000)) (hpos : 0 < (inner ℝ v (b - a) : ℝ))
    (hno : ∀ z ∈ Γ, dist z q ≤ 500 * D → 3 / 10 * (inner ℝ v (b - a) : ℝ) ≤ inner ℝ v (z - a) →
      7 / 10 * (inner ℝ v (b - a) : ℝ) < inner ℝ v (z - a)) :
    ∃ G, Parts Γ q D G ∧ a ∈ G ∧ b ∉ G := by
  have hδ : 0 < D / 1000 := by linarith
  have hball : closedBall q (500 * D) ⊆ closedBall q (1000 * D) := closedBall_subset_closedBall (by linarith)
  have hin : ∀ z ∈ Γ, dist z q ≤ 500 * D → z ∈ Γ ∩ closedBall q (1000 * D) :=
    fun z hz h1 ↦ ⟨hz, hball (mem_closedBall.2 h1)⟩
  have hqS := hin q hq (by rw [dist_self]; linarith)
  have hcont : Continuous fun z : E ↦ (inner ℝ v (z - a) : ℝ) :=
    continuous_const.inner (continuous_id.sub continuous_const)
  have hc1 : IsClosed {z : E | (inner ℝ v (z - a) : ℝ) ≤ 1 / 2 * inner ℝ v (b - a)} :=
    isClosed_le hcont continuous_const
  have hc2 : IsClosed {z : E | 1 / 2 * (inner ℝ v (b - a) : ℝ) ≤ inner ℝ v (z - a)} :=
    isClosed_le continuous_const hcont
  obtain ⟨G, hcl, hmem⟩ : ∃ G : Set E, IsClosed G ∧ ∀ z, z ∈ G ↔
      z ∈ Γ ∧ dist z q ≤ 500 * D ∧ (inner ℝ v (z - a) : ℝ) ≤ 1 / 2 * inner ℝ v (b - a) :=
    ⟨_, hc.inter ((isClosed_dist_le q (500 * D)).inter hc1), fun z ↦ Iff.rfl⟩
  obtain ⟨G'', hcl', hmem'⟩ : ∃ G'' : Set E, IsClosed G'' ∧ ∀ z, z ∈ G'' ↔
      z ∈ Γ ∧ dist z q ≤ 500 * D ∧ 1 / 2 * (inner ℝ v (b - a) : ℝ) ≤ inner ℝ v (z - a) :=
    ⟨_, hc.inter ((isClosed_dist_le q (500 * D)).inter hc2), fun z ↦ Iff.rfl⟩
  have hcompl : (Γ ∩ closedBall q (500 * D)) \ G = G'' := by
    ext z
    rw [hmem']
    constructor
    · rintro ⟨⟨hz, h1⟩, h2⟩
      refine ⟨hz, mem_closedBall.1 h1, ?_⟩
      by_contra! h3
      exact h2 ((hmem z).2 ⟨hz, mem_closedBall.1 h1, h3.le⟩)
    · rintro ⟨hz, h1, h2⟩
      refine ⟨⟨hz, mem_closedBall.2 h1⟩, fun h3 ↦ ?_⟩
      linarith [hno z hz h1 (by linarith), ((hmem z).1 h3).2.2]
  -- the side of a point that is not too close to `q`
  have hside : ∀ z ∈ Γ, 20 * D ≤ dist z q → dist z q ≤ 500 * D →
      ((inner ℝ v (z - q) : ℝ) < 0 ∧ z ∈ G) ∨ (0 < (inner ℝ v (z - q) : ℝ) ∧ z ∉ G) := by
    intro z hz h1 h2
    have h3 := ht.dist_le (hin z hz h2) hqS
    have h4 := abs_le.1 (ht.abs_coord_le q a)
    have h5 := ht.abs_coord_le b a
    have h6 := le_abs_self (inner ℝ v (b - a) : ℝ)
    have e : (inner ℝ v (z - a) : ℝ) = inner ℝ v (z - q) + inner ℝ v (q - a) := by
      rw [← inner_add_right, sub_add_sub_cancel]
    rw [dist_comm q a] at h4
    rw [dist_comm b a] at h5
    rcases le_total (inner ℝ v (z - q) : ℝ) 0 with h7 | h7
    · rw [abs_of_nonpos h7] at h3
      exact Or.inl ⟨by linarith, (hmem z).2 ⟨hz, h2, by linarith [h4.2]⟩⟩
    · rw [abs_of_nonneg h7] at h3
      refine Or.inr ⟨by linarith, fun h8 ↦ ?_⟩
      linarith [((hmem z).1 h8).2.2, h4.1]
  refine ⟨G, ⟨fun z hz ↦ ?_, hcl, by rw [hcompl]; exact hcl', fun z hz z' hz' h1 h2 h3 h4 ↦ ?_, v,
    ht.mono fun z hz ↦ ⟨hz.1, hball hz.2⟩⟩, (hmem a).2 ⟨ha, by linarith, ?_⟩, fun h1 ↦ ?_⟩
  · obtain ⟨h1, h2, -⟩ := (hmem z).1 hz
    exact ⟨h1, mem_closedBall.2 h2⟩
  · have h5 := ht.sign hδ (hin z hz h2) (hin z' hz' h4) hqS (by linarith) (by linarith)
    rcases hside z hz h1 h2 with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> rcases hside z' hz' h3 h4 with ⟨h8, h9⟩ | ⟨h8, h9⟩ <;>
      rcases h5 with ⟨h5, h10⟩ | ⟨h5, h10⟩
    · exact iff_of_true h10 (iff_of_true h7 h9)
    · exact absurd (mul_pos_of_neg_of_neg h6 h8) (not_lt.2 h5.le)
    · exact absurd (mul_neg_of_neg_of_pos h6 h8) (not_lt.2 h5.le)
    · exact iff_of_false (not_lt.2 h10.le) fun h11 ↦ h9 (h11.1 h7)
    · exact absurd (mul_neg_of_pos_of_neg h6 h8) (not_lt.2 h5.le)
    · exact iff_of_false (not_lt.2 h10.le) fun h11 ↦ h7 (h11.2 h9)
    · exact iff_of_true h10 (iff_of_false h7 h9)
    · exact absurd (mul_pos h6 h8) (not_lt.2 h5.le)
  · rw [sub_self, inner_zero_right]
    linarith
  · linarith [((hmem b).1 h1).2.2]

#report in /-- Two places whose distance is large compared with the scale `D` cannot both have two parts: the points between them would be
an open and closed subset of `Γ`. -/
theorem Parts.false_of_mem (hΓ : IsPreconnected Γ) (hD : 0 < D) {q' : E} {A A' : Set E} (hq : q ∈ Γ) (hq' : q' ∈ Γ)
    (h : Parts Γ q D A) (h' : Parts Γ q' D A') (h1 : 25 * D < dist q' q) (h2 : dist q' q ≤ 250 * D) (hA : q' ∈ A)
    (hA' : q ∈ A') {c c' : E} (hc : c ∈ Γ) (hc1 : c ∉ A) (hc' : c' ∈ A') (hcq : dist c' q' ≤ 4 * D) : False := by
  have hδ : 0 < D / 1000 := by linarith
  have hqq := dist_comm q q'
  have hball : ∀ z ∈ A, z ∈ A' → dist z q < 500 * D ∧ dist z q' < 500 * D := by
    intro z hz hz'
    obtain ⟨v, ht⟩ := h.tube
    have hzΓ := (h.subset hz).1
    have hz1 := mem_closedBall.1 (h.subset hz).2
    have hz2 := mem_closedBall.1 (h'.subset hz').2
    rcases lt_or_ge (dist z q) (20 * D) with h3 | h3
    · exact ⟨by linarith, by linarith [dist_triangle z q q']⟩
    rcases lt_or_ge (dist z q') (20 * D) with h4 | h4
    · exact ⟨by linarith [dist_triangle z q' q], by linarith⟩
    have h5 := (h.side z hzΓ q' hq' h3 hz1 (by linarith) (by linarith)).2 ⟨fun _ ↦ hA, fun _ ↦ hz⟩
    have h6 := (h'.side z hzΓ q hq h4 hz2 (by linarith) (by linarith)).2 ⟨fun _ ↦ hA', fun _ ↦ hz'⟩
    have hzS : z ∈ Γ ∩ closedBall q (500 * D) := h.subset hz
    have hqS : q ∈ Γ ∩ closedBall q (500 * D) := ⟨hq, mem_closedBall.2 (by rw [dist_self]; linarith)⟩
    have hqS' : q' ∈ Γ ∩ closedBall q (500 * D) := h.subset hA
    have h7 : 0 < (inner ℝ v (z - q) * inner ℝ v (q' - q) : ℝ) := by
      rcases ht.sign hδ hzS hqS' hqS (by linarith) (by linarith) with h7 | h7
      · exact h7.1
      · exact absurd h5 (not_lt.2 h7.2.le)
    have h8 : 0 < (inner ℝ v (z - q') * inner ℝ v (q - q') : ℝ) := by
      rcases ht.sign hδ hzS hqS hqS' (by linarith) (by linarith) with h8 | h8
      · exact h8.1
      · exact absurd h6 (not_lt.2 h8.2.le)
    have h9 := ht.dist_le hzS hqS
    have h10 := ht.dist_le hzS hqS'
    have h11 := ht.abs_coord_le q' q
    have e1 : (inner ℝ v (z - q') : ℝ) = inner ℝ v (z - q) - inner ℝ v (q' - q) := by
      rw [← inner_sub_right, sub_sub_sub_cancel_right]
    have e2 : (inner ℝ v (q - q') : ℝ) = -inner ℝ v (q' - q) := by rw [← inner_neg_right, neg_sub]
    rw [e1, e2] at h8
    rw [e1] at h10
    have h12 : |(inner ℝ v (z - q) : ℝ)| < |(inner ℝ v (q' - q) : ℝ)| := by
      refine lt_of_mul_lt_mul_right ?_ (abs_nonneg (inner ℝ v (q' - q) : ℝ))
      rw [← abs_mul, abs_of_pos h7, abs_mul_abs_self]
      linarith
    have h13 : |(inner ℝ v (z - q) - inner ℝ v (q' - q) : ℝ)| < |(inner ℝ v (q' - q) : ℝ)| := by
      refine lt_of_mul_lt_mul_right ?_ (abs_nonneg (inner ℝ v (q' - q) : ℝ))
      rw [← abs_mul, abs_of_neg (by linarith), abs_mul_abs_self]
      linarith
    exact ⟨by linarith, by linarith⟩
  have hc'Γ : c' ∈ Γ := (h'.subset hc').1
  have hc'A : c' ∈ A := by
    have h3 := dist_triangle c' q' q
    have h4 := dist_triangle_left q' q c'
    have h5 : 0 < (inner ℝ (c' - q) (q' - q) : ℝ) := by
      have e : c' - q = (c' - q') + (q' - q) := (sub_add_sub_cancel _ _ _).symm
      have h6 := (abs_le.1 (abs_real_inner_le_norm (c' - q') (q' - q))).1
      rw [← dist_eq_norm, ← dist_eq_norm] at h6
      rw [e, inner_add_left, real_inner_self_eq_norm_sq, ← dist_eq_norm]
      have h7 := mul_le_mul_of_nonneg_right hcq (dist_nonneg (x := q') (y := q))
      have h8 : 4 * D * dist q' q < dist q' q * dist q' q :=
        mul_lt_mul_of_pos_right (by linarith) (by linarith)
      linarith
    exact ((h.side c' hc'Γ q' hq' (by linarith) (by linarith) (by linarith) (by linarith)).1 h5).2 hA
  have h3 : ∀ z ∈ Γ, z ∉ A ∩ A' → z ∈ ((Γ ∩ closedBall q (500 * D)) \ A ∪ (Γ ∩ closedBall q' (500 * D)) \ A') ∪
      ({z : E | 500 * D ≤ dist z q} ∪ {z : E | 500 * D ≤ dist z q'}) := by
    intro z hz hz'
    rcases le_total (500 * D) (dist z q) with h4 | h4
    · exact mem_union_right _ (mem_union_left _ h4)
    rcases le_total (500 * D) (dist z q') with h5 | h5
    · exact mem_union_right _ (mem_union_right _ h5)
    refine mem_union_left _ ?_
    by_cases h6 : z ∈ A
    · exact mem_union_right _ ⟨⟨hz, mem_closedBall.2 h5⟩, fun h7 ↦ hz' ⟨h6, h7⟩⟩
    · exact mem_union_left _ ⟨⟨hz, mem_closedBall.2 h4⟩, h6⟩
  have h4 : Γ ⊆ A ∩ A' ∪ (((Γ ∩ closedBall q (500 * D)) \ A ∪ (Γ ∩ closedBall q' (500 * D)) \ A') ∪
      ({z : E | 500 * D ≤ dist z q} ∪ {z : E | 500 * D ≤ dist z q'})) := by
    intro z hz
    by_cases hz' : z ∈ A ∩ A'
    · exact mem_union_left _ hz'
    · exact mem_union_right _ (h3 z hz hz')
  obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_closed_iff.1 hΓ _ _ (h.closed.inter h'.closed)
    ((h.closed'.union h'.closed').union ((isClosed_le_dist q _).union (isClosed_le_dist q' _))) h4
    ⟨c', hc'Γ, hc'A, hc'⟩ ⟨c, hc, h3 c hc fun h5 ↦ hc1 h5.1⟩
  have h5 := hball z hz1.1 hz1.2
  rcases (mem_union _ _ _).1 hz2 with h6 | h6
  · rcases (mem_union _ _ _).1 h6 with h7 | h7
    · exact h7.2 hz1.1
    · exact h7.2 hz1.2
  · rcases (mem_union _ _ _).1 h6 with h7 | h7
    · exact absurd h5.1 (not_lt.2 h7)
    · exact absurd h5.2 (not_lt.2 h7)

#report in theorem Parts.false_of_dist (hΓ : IsPreconnected Γ) (hD : 0 < D) {q' : E} {G' : Set E} (hq : q ∈ Γ) (hq' : q' ∈ Γ)
    (h : Parts Γ q D G) (h' : Parts Γ q' D G') (h1 : 25 * D < dist q' q) (h2 : dist q' q ≤ 250 * D)
    {a b a' b' : E} (ha : a ∈ G) (hb : b ∈ Γ) (hb' : b ∉ G) (ha' : a' ∈ G') (hb1 : b' ∈ Γ) (hb2 : b' ∉ G')
    (haq : dist a' q' ≤ 4 * D) (hbq : dist b' q' ≤ 4 * D) : False := by
  have hqq := dist_comm q q'
  have key : ∀ A, Parts Γ q D A → q' ∈ A → ∀ c ∈ Γ, c ∉ A → False := by
    intro A hA h3 c hc hc1
    by_cases h4 : q ∈ G'
    · exact Parts.false_of_mem hΓ hD hq hq' hA h' h1 h2 h3 h4 hc hc1 ha' haq
    · exact Parts.false_of_mem hΓ hD hq hq' hA h'.compl h1 h2 h3 ⟨⟨hq, mem_closedBall.2 (by linarith)⟩, h4⟩ hc hc1
        ⟨⟨hb1, mem_closedBall.2 (by linarith)⟩, hb2⟩ hbq
  by_cases h3 : q' ∈ G
  · exact key G h h3 b hb hb'
  · exact key _ h.compl ⟨⟨hq', mem_closedBall.2 (by linarith)⟩, h3⟩ a (h.subset ha).1 fun h4 ↦ h4.2 ha

#report in theorem two_zpow_add_one (n : ℤ) : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by
  rw [zpow_add_one₀ (two_ne_zero' ℝ), mul_comm]

#report in /-- As `Γ` is connected, there is a first larger scale at which it is not flat. Up to this scale there are two parts. -/
theorem exists_not_flat (hc : IsClosed Γ) (hΓ : IsPreconnected Γ) {R : ℝ} (hR : ∀ z ∈ Γ, dist z q ≤ R) (hq : q ∈ Γ)
    {j : ℤ} (h : Parts Γ q (2 ^ j) G) {a b : E} (ha : a ∈ G) (hb : b ∈ Γ) (hb' : b ∉ G)
    (hbq : dist b q ≤ 4 * 2 ^ j) (Fl : ℤ → Prop)
    (hFl : ∀ i, j < i → Fl i → ∃ v, Tube (Γ ∩ closedBall q (500 * 2 ^ i)) v (2 ^ i / 1000)) :
    ∃ i, j < i ∧ ¬Fl i ∧ ∀ k, j ≤ k → k < i → ∃ G', Parts Γ q (2 ^ k) G' ∧ a ∈ G' ∧ b ∉ G' := by
  classical
  have key : ∀ n : ℕ, (∀ m : ℕ, m < n → Fl (j + m + 1)) → ∃ G', Parts Γ q (2 ^ (j + n)) G' ∧ a ∈ G' ∧ b ∉ G' := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.cast_zero, add_zero]
      exact ⟨G, h, ha, hb'⟩
    | succ n ih =>
      intro hn
      obtain ⟨G', h1, h2, h3⟩ := ih fun m hm ↦ hn m (hm.trans (Nat.lt_succ_self n))
      have h4 : j ≤ j + n := by linarith [Int.natCast_nonneg n]
      have h5 : (2 : ℝ) ^ j ≤ 2 ^ (j + n) := zpow_le_zpow_right₀ one_le_two h4
      have h6 : (0 : ℝ) < 2 ^ (j + n) := zpow_pos two_pos _
      obtain ⟨v, hv⟩ := hFl (j + n + 1) (by linarith) (hn n (Nat.lt_succ_self n))
      rw [two_zpow_add_one] at hv
      have h7 := h1.step hc hΓ h6 hq h2 hb h3 (by linarith) hv
      rw [Nat.cast_add_one, ← add_assoc, two_zpow_add_one]
      exact h7
  have hex : ∃ n : ℕ, ¬Fl (j + n + 1) := by
    by_contra! h1
    have hD : (0 : ℝ) < 2 ^ j := zpow_pos two_pos _
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / (500 * 2 ^ j)) (one_lt_two (α := ℝ))
    obtain ⟨G', h2, h3, h4⟩ := key n fun m _ ↦ h1 m
    obtain ⟨g, h5, h6⟩ := h2.exists_dist_eq hΓ h3 hb h4
    have h7 := hR g (h2.subset h5).1
    rw [h6, zpow_add₀ (two_ne_zero' ℝ), zpow_natCast] at h7
    have h8 := (div_lt_iff₀ (by linarith)).1 hn
    linarith
  refine ⟨j + Nat.find hex + 1, by linarith [Int.natCast_nonneg (Nat.find hex)], Nat.find_spec hex, fun k h1 h2 ↦ ?_⟩
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h1)
  have e : k = j + n := by linarith
  rw [e]
  refine key n fun m hm ↦ ?_
  have h3 : (n : ℤ) ≤ Nat.find hex := by linarith
  exact not_not.1 (Nat.find_min hex (hm.trans_le (Nat.cast_le.1 h3)))

#report in /-- Two places of the same class with the same first scale at which `Γ` is not flat are close to each other. -/
theorem dist_le_of_not_flat (hΓ : IsPreconnected Γ) {q' : E} (hq : q ∈ Γ) (hq' : q' ∈ Γ) {i j : ℤ} (hij : j < i)
    {a b a' b' : E} (h : ∀ k, j ≤ k → k < i → ∃ G, Parts Γ q (2 ^ k) G ∧ a ∈ G ∧ b ∉ G)
    (h' : ∀ k, j ≤ k → k < i → ∃ G, Parts Γ q' (2 ^ k) G ∧ a' ∈ G ∧ b' ∉ G) (hb : b ∈ Γ) (hb' : b' ∈ Γ)
    (haq : dist a' q' ≤ 4 * 2 ^ j) (hbq : dist b' q' ≤ 4 * 2 ^ j) (hqq : dist q' q ≤ 4 * 2 ^ i) :
    dist q' q ≤ 25 * 2 ^ j := by
  classical
  by_contra! h1
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 (Int.add_one_le_of_lt hij))
  have e : i = (j + n) + 1 := by linarith
  have hD : ∀ k : ℤ, (0 : ℝ) < 2 ^ k := fun k ↦ zpow_pos two_pos _
  have hex : ∃ n : ℕ, dist q' q ≤ 250 * 2 ^ (j + n) := by
    refine ⟨n, ?_⟩
    rw [e, two_zpow_add_one] at hqq
    linarith [hD (j + n)]
  have h2 : (Nat.find hex : ℤ) ≤ n := by
    refine Nat.cast_le.2 (Nat.find_min' hex ?_)
    rw [e, two_zpow_add_one] at hqq
    linarith [hD (j + n)]
  have h3 : dist q' q ≤ 250 * 2 ^ (j + (Nat.find hex : ℤ)) := Nat.find_spec hex
  have h4 : ∀ m : ℕ, m < Nat.find hex → 250 * 2 ^ (j + m) < dist q' q := fun m hm ↦ not_le.1 (Nat.find_min hex hm)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = Nat.find hex := ⟨_, rfl⟩
  rw [← hm] at h2 h3 h4
  have h5 : 25 * 2 ^ (j + m) < dist q' q := by
    rcases Nat.eq_zero_or_pos m with h6 | h6
    · rw [h6, Nat.cast_zero, add_zero]
      exact h1
    · obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero h6.ne'
      have h7 := h4 l (by rw [hl]; exact Nat.lt_succ_self l)
      rw [hl, Nat.cast_succ, ← add_assoc, two_zpow_add_one]
      linarith [hD (j + l)]
  have h6 : j ≤ j + m := by linarith [Int.natCast_nonneg m]
  have h7 : (2 : ℝ) ^ j ≤ 2 ^ (j + m) := zpow_le_zpow_right₀ one_le_two h6
  obtain ⟨G, g1, g2, g3⟩ := h (j + m) h6 (by linarith)
  obtain ⟨G', g4, g5, g6⟩ := h' (j + m) h6 (by linarith)
  exact Parts.false_of_dist hΓ (hD _) hq hq' g1 g4 h5 h3 g2 hb g3 g5 hb' g6 (by linarith) (by linarith)

section Crossing

#report in theorem dist_add_smul_add_smul (p u : E) (s t : ℝ) : dist (p + s • u) (p + t • u) = |s - t| * ‖u‖ := by
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]

#report in /-- A segment that enters a gap is not long: otherwise it would pass by one of the points `a` and `b`. -/
theorem dist_le_of_crossing (hD : 0 < D) {a b v p p' x : E} (ht : Tube (Γ ∩ closedBall q (1000 * D)) v (D / 1000))
    (ha : a ∈ Γ) (hb : b ∈ Γ) (haq : dist a q ≤ 2 * D) (hab : D ≤ dist a b) (hab' : dist a b ≤ 2 * D)
    (hpos : 0 < (inner ℝ v (b - a) : ℝ)) (hseg : segment ℝ p p' ⊆ Γ) (hx : x ∈ segment ℝ p p') (hxq : dist x q ≤ 4 * D)
    (hx1 : 3 / 10 * (inner ℝ v (b - a) : ℝ) ≤ inner ℝ v (x - a))
    (hx2 : (inner ℝ v (x - a) : ℝ) ≤ 7 / 10 * inner ℝ v (b - a))
    (hma : dist p p' ≤ max (dist p a) (dist a p')) (hmb : dist p p' ≤ max (dist p b) (dist b p')) :
    dist x p' ≤ 10 * D := by
  by_contra! h1
  have hin : ∀ z ∈ Γ, dist z q ≤ 1000 * D → z ∈ Γ ∩ closedBall q (1000 * D) := fun z hz h2 ↦ ⟨hz, mem_closedBall.2 h2⟩
  have hbq : dist b q ≤ 4 * D := by linarith [dist_triangle_left b q a]
  have hΔ := ht.dist_le (hin b hb (by linarith)) (hin a ha (by linarith))
  have hΔ' := ht.abs_coord_le b a
  rw [abs_of_pos hpos, dist_comm b a] at hΔ hΔ'
  rw [segment_eq_image'] at hx hseg
  obtain ⟨t, ⟨ht0, ht1⟩, hxt⟩ := hx
  obtain ⟨u, hu⟩ : ∃ u : E, u = p' - p := ⟨_, rfl⟩
  have hxt' : p + t • u = x := by rw [hu]; exact hxt
  have hseg' : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → p + s • u ∈ Γ := fun s h2 h3 ↦ hseg ⟨s, ⟨h2, h3⟩, by rw [hu]⟩
  have hp0 : p + (0 : ℝ) • u = p := by rw [zero_smul, add_zero]
  have hp1 : p + (1 : ℝ) • u = p' := by rw [one_smul, hu, add_sub_cancel]
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ‖u‖ := ⟨_, rfl⟩
  have hdist : ∀ s s' : ℝ, dist (p + s • u) (p + s' • u) = |s - s'| * L := fun s s' ↦ by
    rw [hL]; exact dist_add_smul_add_smul p u s s'
  have hpp : dist p p' = L := by
    have h2 := hdist 0 1
    rw [hp0, hp1] at h2
    rw [h2, zero_sub, abs_neg, abs_one, one_mul]
  have h2 : (1 - t) * L = dist x p' := by
    have h3 := hdist t 1
    rw [hxt', hp1] at h3
    rw [h3, abs_sub_comm, abs_of_nonneg (by linarith)]
  rw [← h2] at h1
  have hL0 : 0 < L := by
    have h3 : 0 ≤ L := by rw [hL]; exact norm_nonneg u
    refine lt_of_le_of_ne h3 fun h4 ↦ ?_
    rw [← h4, mul_zero] at h1
    linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ * L = 10 * D := ⟨10 * D / L, div_mul_cancel₀ _ hL0.ne'⟩
  have hκ0 : 0 < κ := by
    refine lt_of_mul_lt_mul_right ?_ hL0.le
    rw [zero_mul, hκ]
    linarith
  have hκ1 : κ < 1 - t := lt_of_mul_lt_mul_right (by rw [hκ]; exact h1) hL0.le
  have hxS := hin x (by rw [← hxt']; exact hseg' t ht0 ht1) (by linarith)
  -- the direction of the segment is close to that of the tube
  have h3 : 10 * D ≤ κ * |(inner ℝ v u : ℝ)| + D / 1000 := by
    have h4 := hdist (t + κ) t
    rw [hxt', add_sub_cancel_left, abs_of_pos hκ0, hκ] at h4
    have h5 : dist (p + (t + κ) • u) q ≤ 1000 * D := by
      linarith [dist_triangle (p + (t + κ) • u) x q]
    have h6 := ht.dist_le (hin _ (hseg' (t + κ) (by linarith) (by linarith)) h5) hxS
    have e : p + (t + κ) • u - x = κ • u := by
      rw [← hxt', add_sub_add_left_eq_sub, ← sub_smul, add_sub_cancel_left]
    rw [e, real_inner_smul_right, abs_mul, abs_of_pos hκ0, h4] at h6
    exact h6
  have hT : |(inner ℝ v u : ℝ)| ≤ L := by
    have h4 := abs_real_inner_le_norm v u
    rwa [ht.norm_eq, one_mul, ← hL] at h4
  have hT0 : (inner ℝ v u : ℝ) ≠ 0 := by
    intro h4
    rw [h4, abs_zero, mul_zero] at h3
    linarith
  have key : ∀ w ∈ Γ, dist w q ≤ 4 * D → 0 < (inner ℝ v (w - x) * inner ℝ v u : ℝ) →
      29 / 100 * D ≤ |(inner ℝ v (w - x) : ℝ)| → |(inner ℝ v (w - x) : ℝ)| ≤ 7 / 5 * D →
      ¬dist p p' ≤ max (dist p w) (dist w p') := by
    intro w hw hwq h4 h5 h6
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r * inner ℝ v u = inner ℝ v (w - x) :=
      ⟨inner ℝ v (w - x) / inner ℝ v u, div_mul_cancel₀ _ hT0⟩
    have hr0 : 0 < r := by
      rw [← hr, mul_assoc] at h4
      exact pos_of_mul_pos_left h4 (mul_self_nonneg _)
    have hr1 : r * |(inner ℝ v u : ℝ)| = |(inner ℝ v (w - x) : ℝ)| := by rw [← hr, abs_mul, abs_of_pos hr0]
    have hr2 : r ≤ 3 / 20 * κ := by
      have h7 := mul_le_mul_of_nonneg_left h3 hr0.le
      have h8 := mul_le_mul_of_nonneg_left h6 hκ0.le
      rw [← hr1] at h8
      have h9 := mul_pos hκ0 hD
      refine le_of_mul_le_mul_right ?_ hD
      linarith
    have hr3 : r * L ≤ 3 / 2 * D := by
      have h7 := mul_le_mul_of_nonneg_right hr2 hL0.le
      linarith
    have hr4 : 29 / 100 * D ≤ r * L := by
      have h7 := mul_le_mul_of_nonneg_left hT hr0.le
      linarith
    have hr5 : t + r ≤ 1 := by linarith
    have hyx := hdist (t + r) t
    rw [hxt', add_sub_cancel_left, abs_of_pos hr0] at hyx
    have hyq : dist (p + (t + r) • u) q ≤ 1000 * D := by linarith [dist_triangle (p + (t + r) • u) x q]
    have hyw := ht.dist_le (hin _ (hseg' (t + r) (by linarith) hr5) hyq) (hin w hw (by linarith))
    have e : p + (t + r) • u - w = r • u - (w - x) := by
      rw [← hxt']
      module
    rw [e, inner_sub_right, real_inner_smul_right, hr, sub_self, abs_zero, zero_add] at hyw
    have hpy := hdist 0 (t + r)
    rw [hp0, zero_sub, abs_neg, abs_of_nonneg (by linarith)] at hpy
    have hyp := hdist (t + r) 1
    rw [hp1, abs_sub_comm, abs_of_nonneg (by linarith)] at hyp
    have h7 := dist_triangle p (p + (t + r) • u) w
    have h8 := dist_triangle_left w p' (p + (t + r) • u)
    have h9 := mul_nonneg ht0 hL0.le
    rw [not_le, hpp]
    exact max_lt (by linarith) (by linarith)
  rcases lt_or_gt_of_ne hT0 with h4 | h4
  · have e : (inner ℝ v (a - x) : ℝ) = -inner ℝ v (x - a) := by rw [← inner_neg_right, neg_sub]
    refine key a ha (by linarith) ?_ ?_ ?_ hma
    · rw [e]
      exact mul_pos_of_neg_of_neg (by linarith) h4
    · rw [e, abs_neg, abs_of_pos (by linarith)]
      linarith
    · rw [e, abs_neg, abs_of_pos (by linarith)]
      linarith
  · have e : (inner ℝ v (b - x) : ℝ) = inner ℝ v (b - a) - inner ℝ v (x - a) := by
      rw [← inner_sub_right, sub_sub_sub_cancel_right]
    refine key b hb hbq ?_ ?_ ?_ hmb
    · rw [e]
      exact mul_pos (by linarith) h4
    · rw [e, abs_of_pos (by linarith)]
      linarith
    · rw [e, abs_of_pos (by linarith)]
      linarith

#report in /-- If a segment between two points of `P` enters a gap, then it crosses it, and its length is comparable to `D`. -/
theorem exists_crossing (hD : 0 < D) {a b v p p' x : E} (ht : Tube (Γ ∩ closedBall q (1000 * D)) v (D / 1000))
    (ha : a ∈ Γ) (hb : b ∈ Γ) (haq : dist a q ≤ 2 * D) (hab : D ≤ dist a b) (hab' : dist a b ≤ 2 * D)
    (hpos : 0 < (inner ℝ v (b - a) : ℝ)) (hseg : segment ℝ p p' ⊆ Γ) (hx : x ∈ segment ℝ p p') (hxq : dist x q ≤ 4 * D)
    (hx1 : 3 / 10 * (inner ℝ v (b - a) : ℝ) ≤ inner ℝ v (x - a))
    (hx2 : (inner ℝ v (x - a) : ℝ) ≤ 7 / 10 * inner ℝ v (b - a))
    (hma : dist p p' ≤ max (dist p a) (dist a p')) (hmb : dist p p' ≤ max (dist p b) (dist b p'))
    (hno : ∀ w, w = p ∨ w = p' → dist w q ≤ 999 * D → 7 / 25 * (inner ℝ v (b - a) : ℝ) ≤ inner ℝ v (w - a) →
      18 / 25 * (inner ℝ v (b - a) : ℝ) < inner ℝ v (w - a)) :
    3 / 10 * D ≤ dist p p' ∧ dist p p' ≤ 20 * D ∧ dist q p ≤ 25 * D := by
  have h1 := dist_le_of_crossing hD ht ha hb haq hab hab' hpos hseg hx hxq hx1 hx2 hma hmb
  have h2 : dist x p ≤ 10 * D := by
    rw [segment_symm] at hseg hx
    refine dist_le_of_crossing hD ht ha hb haq hab hab' hpos hseg hx hxq hx1 hx2 ?_ ?_
    · rwa [dist_comm p' p, dist_comm p' a, dist_comm a p, max_comm]
    · rwa [dist_comm p' p, dist_comm p' b, dist_comm b p, max_comm]
  have h3 := dist_triangle_left p p' x
  have h4 := dist_triangle_left p q x
  have h5 := dist_triangle_left p' q x
  refine ⟨?_, by linarith, by linarith [dist_comm q p]⟩
  have hpΓ : p ∈ Γ := hseg (left_mem_segment ℝ p p')
  have hpΓ' : p' ∈ Γ := hseg (right_mem_segment ℝ p p')
  have hin : ∀ z ∈ Γ, dist z q ≤ 1000 * D → z ∈ Γ ∩ closedBall q (1000 * D) := fun z hz h2 ↦ ⟨hz, mem_closedBall.2 h2⟩
  have hbq : dist b q ≤ 4 * D := by linarith [dist_triangle_left b q a]
  have hΔ := ht.dist_le (hin b hb (by linarith)) (hin a ha (by linarith))
  rw [abs_of_pos hpos, dist_comm b a] at hΔ
  have h6 := abs_le.1 (ht.abs_coord_le p' p)
  rw [dist_comm p' p] at h6
  have e : (inner ℝ v (p' - p) : ℝ) = inner ℝ v (p' - a) - inner ℝ v (p - a) := by
    rw [← inner_sub_right, sub_sub_sub_cancel_right]
  rw [e] at h6
  have h7 := hno p (Or.inl rfl) (by linarith)
  have h8 := hno p' (Or.inr rfl) (by linarith)
  -- the coordinate of `x` is between those of the two ends
  obtain ⟨t, ⟨ht0, ht1⟩, hxt⟩ : ∃ t ∈ Icc (0 : ℝ) 1, p + t • (p' - p) = x := by
    rw [segment_eq_image'] at hx
    exact hx
  have e' : (inner ℝ v (x - a) : ℝ) = (1 - t) * inner ℝ v (p - a) + t * inner ℝ v (p' - a) := by
    have h9 : x - a = (p - a) + t • (p' - p) := by
      rw [← hxt]
      abel
    rw [h9, inner_add_right, real_inner_smul_right, e]
    ring
  have ht1' : 0 ≤ 1 - t := by linarith
  rcases lt_or_ge (inner ℝ v (p - a) : ℝ) (7 / 25 * inner ℝ v (b - a)) with h9 | h9 <;>
    rcases lt_or_ge (inner ℝ v (p' - a) : ℝ) (7 / 25 * inner ℝ v (b - a)) with h10 | h10
  · have h11 := mul_le_mul_of_nonneg_left h9.le ht1'
    have h12 := mul_le_mul_of_nonneg_left h10.le ht0
    linarith
  · linarith [h8 h10, h6.2]
  · linarith [h7 h9, h6.1]
  · have h11 := mul_le_mul_of_nonneg_left (h7 h9).le ht1'
    have h12 := mul_le_mul_of_nonneg_left (h8 h10).le ht0
    linarith

end Crossing

#report in theorem isCompact_iUnion_segment {n : ℕ} (s t : Fin n → E) : IsCompact (⋃ i, segment ℝ (s i) (t i)) := by
  refine isCompact_iUnion fun i ↦ ?_
  rw [segment_eq_image']
  exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))

#report in /-- **The two kinds of gaps.** Let `q` be a point of `P` such that the union `Γ` of the segments `[s i, t i]` lies in a thin tube
near `q`. If `a`, `b` is a pair near `q` without a point of `P` in the middle, then either one of the segments crosses the gap
and has length about `D`, or `Γ` falls into two parts near `q`. -/
theorem gap_cases {n : ℕ} {P : Set E} {s t : Fin n → E} (hs : ∀ i, s i ∈ P) (hst : ∀ i, t i ∈ P)
    (hP : P ⊆ ⋃ i, segment ℝ (s i) (t i))
    (tri : ∀ i, ∀ w ∈ P, dist (s i) (t i) ≤ max (dist (s i) w) (dist w (t i))) (hD : 0 < D) {a b : E} (hq : q ∈ P)
    (ha : a ∈ P) (hb : b ∈ P) (haq : dist a q ≤ 2 * D) (hab : D ≤ dist a b) (hab' : dist a b ≤ 2 * D)
    (ht : ∃ v, Tube ((⋃ i, segment ℝ (s i) (t i)) ∩ closedBall q (1000 * D)) v (D / 1000))
    (hgap : ∀ w ∈ P, dist w q ≤ 999 * D → 1 / 4 * dist a b ^ 2 ≤ (inner ℝ (w - a) (b - a) : ℝ) →
      3 / 4 * dist a b ^ 2 < (inner ℝ (w - a) (b - a) : ℝ)) :
    (∃ i, 3 / 10 * D ≤ dist (s i) (t i) ∧ dist (s i) (t i) ≤ 20 * D ∧ dist q (s i) ≤ 25 * D) ∨
      ∃ G, Parts (⋃ i, segment ℝ (s i) (t i)) q D G ∧ a ∈ G ∧ b ∉ G := by
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Set E, Γ = ⋃ i, segment ℝ (s i) (t i) := ⟨_, rfl⟩
  have hseg : ∀ i, segment ℝ (s i) (t i) ⊆ Γ := fun i ↦ by
    rw [hΓ]
    exact subset_iUnion (fun i ↦ segment ℝ (s i) (t i)) i
  have hc : IsClosed Γ := by
    rw [hΓ]
    exact (isCompact_iUnion_segment s t).isClosed
  have hx : ∀ x ∈ Γ, ∃ i, x ∈ segment ℝ (s i) (t i) := fun x hx ↦ by
    rw [hΓ] at hx
    exact mem_iUnion.1 hx
  rw [← hΓ] at hP ht ⊢
  have hin : ∀ z ∈ Γ, dist z q ≤ 1000 * D → z ∈ Γ ∩ closedBall q (1000 * D) := fun z hz h2 ↦ ⟨hz, mem_closedBall.2 h2⟩
  have hbq : dist b q ≤ 4 * D := by linarith [dist_triangle_left b q a]
  have haS := hin a (hP ha) (by linarith)
  have hbS := hin b (hP hb) (by linarith)
  -- choose the direction of the tube from `a` to `b`
  obtain ⟨v, ht, hpos⟩ : ∃ v, Tube (Γ ∩ closedBall q (1000 * D)) v (D / 1000) ∧ 0 < (inner ℝ v (b - a) : ℝ) := by
    obtain ⟨v, ht⟩ := ht
    have h1 := ht.dist_le hbS haS
    rw [dist_comm b a] at h1
    rcases lt_trichotomy (inner ℝ v (b - a) : ℝ) 0 with h2 | h2 | h2
    · refine ⟨-v, ht.neg, ?_⟩
      rw [inner_neg_left]
      linarith
    · rw [h2, abs_zero] at h1
      linarith
    · exact ⟨v, ht, h2⟩
  have hΔ := ht.dist_le hbS haS
  have hΔ' := ht.abs_coord_le b a
  rw [abs_of_pos hpos, dist_comm b a] at hΔ hΔ'
  have hΔD : 999 / 1000 * dist a b ≤ inner ℝ v (b - a) := by linarith
  -- no point of `P` has its coordinate in the middle
  have hno : ∀ w ∈ P, dist w q ≤ 999 * D → 7 / 25 * (inner ℝ v (b - a) : ℝ) ≤ inner ℝ v (w - a) →
      18 / 25 * (inner ℝ v (b - a) : ℝ) < inner ℝ v (w - a) := by
    intro w hw h1 h2
    by_contra! h3
    have h4 := abs_le.1 (ht.abs_inner_sub_le (hin w (hP hw) (by linarith)) haS hbS haS)
    have h5 := mul_le_mul_of_nonneg_right h2 hpos.le
    have h6 := mul_le_mul_of_nonneg_right h3 hpos.le
    have h7 : (999 / 1000 * dist a b) * (999 / 1000 * dist a b) ≤ (inner ℝ v (b - a) : ℝ) * inner ℝ v (b - a) :=
      mul_le_mul hΔD hΔD (mul_nonneg (by norm_num) dist_nonneg) hpos.le
    have h8 : (inner ℝ v (b - a) : ℝ) * inner ℝ v (b - a) ≤ dist a b * dist a b :=
      mul_le_mul hΔ' hΔ' hpos.le dist_nonneg
    have h9 : (D / 1000) ^ 2 ≤ (dist a b / 1000) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h10 : 0 < dist a b ^ 2 := pow_pos (by linarith) 2
    linarith [hgap w hw h1 (by linarith [h4.1]), h4.2]
  by_cases hcross : ∃ z ∈ Γ, dist z q ≤ 500 * D ∧ 3 / 10 * (inner ℝ v (b - a) : ℝ) ≤ inner ℝ v (z - a) ∧
      (inner ℝ v (z - a) : ℝ) ≤ 7 / 10 * inner ℝ v (b - a)
  · left
    obtain ⟨z, hz, h1, h2, h3⟩ := hcross
    obtain ⟨i, hi⟩ := hx z hz
    have h4 := ht.dist_le (hin z hz (by linarith)) haS
    rw [abs_of_pos (by linarith)] at h4
    refine ⟨i, exists_crossing hD ht (hP ha) (hP hb) haq hab hab' hpos (hseg i) hi
      (by linarith [dist_triangle z a q]) h2 h3 (tri i a ha) (tri i b hb) fun w hw ↦ ?_⟩
    rcases hw with hw | hw
    · rw [hw]
      exact hno (s i) (hs i)
    · rw [hw]
      exact hno (t i) (hst i)
  · right
    refine exists_parts hc hD (hP hq) (hP ha) (hP hb) haq hab' ht hpos fun z hz h1 h2 ↦ ?_
    by_contra! h3
    exact hcross ⟨z, hz, h1, h2, h3⟩

end LightRoadNetworks.Places
