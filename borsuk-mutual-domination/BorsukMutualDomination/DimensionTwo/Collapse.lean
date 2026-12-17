/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.DimensionTwo.Nerve

/-!
# Pushing in tetrahedra from a free side

`exists_collapse`: let `L` be a finite complex and let `p k`, `q k`, `a k`, `b k` be the corners of
finitely many tetrahedra of `L`.  The side `p k`, `q k`, `b k` is free: it lies in no other
tetrahedron and in no larger face than this one.  If all other faces have at most three vertices,
then `L` is homotopy equivalent to a complex whose faces all have at most three vertices.

The smaller complex consists of the faces that contain none of the free sides.  A point `z` with
positive coordinates at the three corners of the side `k` is moved along the vector
`3 a k - p k - q k - b k` until one of the three coordinates is zero.  This is `collapsePush`.
The point and its image lie in one tetrahedron, so straight lines give the homotopy.
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination

open BorsukMutualDomination.Construction ContinuousMap

noncomputable section

section Push

variable {V K : Type} (p q a b : K → V)

/-- The smallest coordinate at the corners of the free side `k`. -/
def depth (k : K) (z : V → ℝ) : ℝ := min (z (p k)) (min (z (q k)) (z (b k)))

variable {p q a b}

theorem depth_pos {k : K} {z : V → ℝ} :
    0 < depth p q b k z ↔ 0 < z (p k) ∧ 0 < z (q k) ∧ 0 < z (b k) := by
  rw [depth, lt_min_iff, lt_min_iff]

theorem depth_nonneg {k : K} {z : V → ℝ} (hz : ∀ v, 0 ≤ z v) : 0 ≤ depth p q b k z :=
  le_min (hz _) (le_min (hz _) (hz _))

theorem depth_le (k : K) (z : V → ℝ) :
    depth p q b k z ≤ z (p k) ∧ depth p q b k z ≤ z (q k) ∧ depth p q b k z ≤ z (b k) :=
  ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

theorem depth_eq (k : K) (z : V → ℝ) :
    depth p q b k z = z (p k) ∨ depth p q b k z = z (q k) ∨ depth p q b k z = z (b k) := by
  rcases min_choice (z (p k)) (min (z (q k)) (z (b k))) with h | h
  · exact Or.inl h
  · rcases min_choice (z (q k)) (z (b k)) with h' | h'
    · exact Or.inr (Or.inl (h.trans h'))
    · exact Or.inr (Or.inr (h.trans h'))

variable [DecidableEq V]

variable (p q a b) in
/-- The vector `3 a k - p k - q k - b k`. -/
def inward (k : K) (v : V) : ℝ :=
  (if v = a k then 3 else 0) - (if v = p k then 1 else 0) - (if v = q k then 1 else 0) -
    (if v = b k then 1 else 0)

variable [Fintype K]

variable (p q a b) in
/-- Move a point away from the free sides. -/
def collapsePush (z : V → ℝ) (v : V) : ℝ := z v + ∑ k, depth p q b k z * inward p q a b k v

theorem continuous_collapsePush : Continuous (collapsePush p q a b) := by
  have h : ∀ k, Continuous (depth p q b k) := fun k ↦
    (continuous_apply (p k)).min ((continuous_apply (q k)).min (continuous_apply (b k)))
  exact continuous_pi fun v ↦ (continuous_apply v).add
    (continuous_finsetSum _ fun k _ ↦ (h k).mul continuous_const)

theorem collapsePush_eq_self {z : V → ℝ} (hz : ∀ v, 0 ≤ z v) (h : ∀ k, ¬ 0 < depth p q b k z) :
    collapsePush p q a b z = z := by
  funext v
  have h1 : ∑ k, depth p q b k z * inward p q a b k v = 0 := Finset.sum_eq_zero fun k _ ↦ by
    rw [le_antisymm (not_lt.mp (h k)) (depth_nonneg hz), zero_mul]
  rw [collapsePush, h1, add_zero]

/-- What `collapsePush` does to a point that lies over one free side only. -/
theorem collapsePush_spec {k : K} (hpq : p k ≠ q k) (hpb : p k ≠ b k) (hqb : q k ≠ b k)
    (ha : a k ≠ p k ∧ a k ≠ q k ∧ a k ≠ b k) {z : V → ℝ} (hz : ∀ v, 0 ≤ z v)
    (hk : 0 < depth p q b k z) (hother : ∀ l, l ≠ k → depth p q b l z = 0) :
    (∀ v, 0 ≤ collapsePush p q a b z v) ∧ 0 < collapsePush p q a b z (a k) ∧
      (collapsePush p q a b z (p k) = 0 ∨ collapsePush p q a b z (q k) = 0 ∨
        collapsePush p q a b z (b k) = 0) ∧
      ∀ v, 0 < collapsePush p q a b z v → 0 < z v ∨ v = a k := by
  have hval : ∀ v, collapsePush p q a b z v =
      z v + depth p q b k z * inward p q a b k v := fun v ↦ by
    rw [collapsePush, Finset.sum_eq_single k (fun l _ hl ↦ by rw [hother l hl, zero_mul])
      fun h ↦ absurd (Finset.mem_univ k) h]
  have hp : inward p q a b k (p k) = -1 := by
    rw [inward, if_neg ha.1.symm, if_pos rfl, if_neg hpq, if_neg hpb]
    norm_num
  have hq : inward p q a b k (q k) = -1 := by
    rw [inward, if_neg ha.2.1.symm, if_neg hpq.symm, if_pos rfl, if_neg hqb]
    norm_num
  have hb : inward p q a b k (b k) = -1 := by
    rw [inward, if_neg ha.2.2.symm, if_neg hpb.symm, if_neg hqb.symm, if_pos rfl]
    norm_num
  have ha' : inward p q a b k (a k) = 3 := by
    rw [inward, if_pos rfl, if_neg ha.1, if_neg ha.2.1, if_neg ha.2.2]
    norm_num
  have hcases : ∀ v, v = p k ∨ v = q k ∨ v = b k ∨ v = a k ∨ inward p q a b k v = 0 := by
    intro v
    by_cases h1 : v = p k
    · exact Or.inl h1
    by_cases h2 : v = q k
    · exact Or.inr (Or.inl h2)
    by_cases h3 : v = b k
    · exact Or.inr (Or.inr (Or.inl h3))
    by_cases h4 : v = a k
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    rw [inward, if_neg h4, if_neg h1, if_neg h2, if_neg h3]
    norm_num
  obtain ⟨h1, h2, h3⟩ := depth_le (p := p) (q := q) (b := b) k z
  refine ⟨fun v ↦ ?_, ?_, ?_, fun v hv ↦ ?_⟩
  · rw [hval]
    rcases hcases v with h | h | h | h | h
    · rw [h, hp]
      linarith
    · rw [h, hq]
      linarith
    · rw [h, hb]
      linarith
    · rw [h, ha']
      linarith [hz (a k)]
    · rw [h, mul_zero, add_zero]
      exact hz v
  · rw [hval, ha']
    linarith [hz (a k)]
  · rw [hval (p k), hval (q k), hval (b k), hp, hq, hb]
    rcases depth_eq (p := p) (q := q) (b := b) k z with h | h | h
    · exact Or.inl (by rw [h]; ring)
    · exact Or.inr (Or.inl (by rw [h]; ring))
    · exact Or.inr (Or.inr (by rw [h]; ring))
  · rw [hval] at hv
    rcases hcases v with h | h | h | h | h
    · rw [h, hp] at hv
      exact Or.inl (by rw [h]; linarith)
    · rw [h, hq] at hv
      exact Or.inl (by rw [h]; linarith)
    · rw [h, hb] at hv
      exact Or.inl (by rw [h]; linarith)
    · exact Or.inr h
    · rw [h, mul_zero, add_zero] at hv
      exact Or.inl hv

end Push

/-- **Tetrahedra with a free side can be pushed in.** -/
theorem exists_collapse {V : Type} [Fintype V] (L : FinComplex V) {K : Type} [Finite K]
    (p q a b : K → V) (hpq : ∀ k, p k ≠ q k) (hpb : ∀ k, p k ≠ b k) (hqb : ∀ k, q k ≠ b k)
    (ha : ∀ k, a k ≠ p k ∧ a k ≠ q k ∧ a k ≠ b k)
    (hT : ∀ k, ∃ t ∈ L.faces, p k ∈ t ∧ q k ∈ t ∧ a k ∈ t ∧ b k ∈ t)
    (hfree : ∀ k, ∀ s ∈ L.faces, p k ∈ s → q k ∈ s → b k ∈ s →
      ∀ v ∈ s, v = p k ∨ v = q k ∨ v = a k ∨ v = b k)
    (huniq : ∀ k l, ∀ s ∈ L.faces, p k ∈ s → q k ∈ s → b k ∈ s →
      p l ∈ s → q l ∈ s → b l ∈ s → k = l)
    (h4 : ∀ s ∈ L.faces, s.card ≤ 3 ∨ ∃ k, p k ∈ s ∧ q k ∈ s ∧ b k ∈ s) :
    ∃ L' : FinComplex V, (∀ s ∈ L'.faces, s.card ≤ 3) ∧ Nonempty (L.space ≃ₕ L'.space) := by
  classical
  cases nonempty_fintype K
  let L' : FinComplex V :=
    { faces := {s | s ∈ L.faces ∧ ∀ k, ¬ (p k ∈ s ∧ q k ∈ s ∧ b k ∈ s)}
      down_closed := fun _ _ hs hts ↦ ⟨L.down_closed hs.1 hts, fun k h ↦
        hs.2 k ⟨hts h.1, hts h.2.1, hts h.2.2⟩⟩
      singleton_mem := fun v ↦ ⟨L.singleton_mem v, fun k h ↦
        hpq k ((Finset.mem_singleton.mp h.1).trans (Finset.mem_singleton.mp h.2.1).symm)⟩ }
  -- the image of a point lies in the smaller complex, and in one face of `L` with the point
  have hpush : ∀ z ∈ L.space, IsWeight L' (collapsePush p q a b z) ∧
      ∃ t ∈ L.faces, (∀ v, 0 < z v → v ∈ t) ∧ ∀ v, 0 < collapsePush p q a b z v → v ∈ t := by
    intro z hz
    have hw := isWeight_of_mem hz
    obtain ⟨s, hs, hzs⟩ := hw.supp
    by_cases h : ∃ k, 0 < depth p q b k z
    · obtain ⟨k, hk⟩ := h
      obtain ⟨hk1, hk2, hk3⟩ := depth_pos.mp hk
      have hother : ∀ l, l ≠ k → depth p q b l z = 0 := by
        intro l hl
        by_contra h0
        obtain ⟨h1, h2, h3⟩ := depth_pos.mp (lt_of_le_of_ne (depth_nonneg hw.nonneg) (Ne.symm h0))
        exact hl (huniq l k s hs (hzs _ h1) (hzs _ h2) (hzs _ h3) (hzs _ hk1) (hzs _ hk2)
          (hzs _ hk3))
      obtain ⟨h1, h2, h3, h5⟩ :=
        collapsePush_spec (hpq k) (hpb k) (hqb k) (ha k) hw.nonneg hk hother
      obtain ⟨t, ht, hpt, hqt, hat, hbt⟩ := hT k
      have hst : ∀ v ∈ s, v ∈ t := by
        intro v hv
        rcases hfree k s hs (hzs _ hk1) (hzs _ hk2) (hzs _ hk3) v hv with h | h | h | h
        · rwa [h]
        · rwa [h]
        · rwa [h]
        · rwa [h]
      have hpusht : ∀ v, 0 < collapsePush p q a b z v → v ∈ t := by
        intro v hv
        rcases h5 v hv with h | h
        · exact hst v (hzs v h)
        · rwa [h]
      refine ⟨⟨h1, fun h0 ↦ ?_, Finset.univ.filter fun v ↦ 0 < collapsePush p q a b z v,
        ⟨L.down_closed ht fun v hv ↦ hpusht v (Finset.mem_filter.mp hv).2, ?_⟩,
        fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩,
        t, ht, fun v hv ↦ hst v (hzs v hv), hpusht⟩
      · rw [h0] at h2
        exact lt_irrefl _ h2
      · rintro l ⟨hl1, hl2, hl3⟩
        have hl1' := (Finset.mem_filter.mp hl1).2
        have hl2' := (Finset.mem_filter.mp hl2).2
        have hl3' := (Finset.mem_filter.mp hl3).2
        have hlk : l = k := huniq l k t ht (hpusht _ hl1') (hpusht _ hl2') (hpusht _ hl3') hpt hqt
          hbt
        rw [hlk] at hl1' hl2' hl3'
        rcases h3 with h | h | h
        · exact hl1'.ne' h
        · exact hl2'.ne' h
        · exact hl3'.ne' h
    · have h' : collapsePush p q a b z = z := collapsePush_eq_self hw.nonneg fun k hk ↦ h ⟨k, hk⟩
      rw [h']
      refine ⟨⟨hw.nonneg, hw.ne_zero, Finset.univ.filter fun v ↦ 0 < z v,
        ⟨L.down_closed hs fun v hv ↦ hzs v (Finset.mem_filter.mp hv).2, ?_⟩,
        fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩, s, hs, hzs, hzs⟩
      rintro k ⟨h1, h2, h3⟩
      exact h ⟨k, depth_pos.mpr ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2,
        (Finset.mem_filter.mp h3).2⟩⟩
  let r : C(L.space, L'.space) := toSpace
    ⟨fun z ↦ collapsePush p q a b z.1, continuous_collapsePush.comp continuous_subtype_val⟩
    fun z ↦ (hpush z.1 z.2).1
  have hr : ∀ (z : L.space) (v : V), 0 < (r z).1 v → 0 < collapsePush p q a b z.1 v := fun _ _ hv ↦
    toSpace_pos hv
  have hsub : ∀ z ∈ L'.space, z ∈ L.space := fun _ ⟨h1, h2, s, hs, h3⟩ ↦ ⟨h1, h2, s, hs.1, h3⟩
  let i : C(L'.space, L.space) :=
    ⟨fun z ↦ ⟨z.1, hsub z.1 z.2⟩, continuous_subtype_val.subtype_mk fun z ↦ hsub z.1 z.2⟩
  refine ⟨L', fun s hs ↦ (h4 s hs.1).resolve_right fun ⟨k, hk⟩ ↦ hs.2 k hk, ⟨⟨r, i, ?_, ?_⟩⟩⟩
  · refine homotopic_of_common_face _ _ fun z ↦ ?_
    obtain ⟨t, ht, h1, h2⟩ := (hpush z.1 z.2).2
    exact ⟨t, ht, fun v hv ↦ h2 v (hr z v hv), h1⟩
  · refine homotopic_of_common_face _ _ fun z ↦ ?_
    obtain ⟨s, hs, hzs⟩ := (isWeight_of_mem z.2).supp
    have h' : collapsePush p q a b z.1 = z.1 := by
      refine collapsePush_eq_self (isWeight_of_mem z.2).nonneg fun k hk ↦ ?_
      obtain ⟨h1, h2, h3⟩ := depth_pos.mp hk
      exact hs.2 k ⟨hzs _ h1, hzs _ h2, hzs _ h3⟩
    refine ⟨s, hs, fun v hv ↦ hzs v ?_, hzs⟩
    have h1 : 0 < collapsePush p q a b z.1 v := hr (i z) v hv
    rwa [h'] at h1

end

end BorsukMutualDomination
