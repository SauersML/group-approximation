/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.Construction.Triangulate

/-!
# Cutting the letters and the words into segments

The complex of a finite presentation lies in a union of convex sets (`Triangulate.lean`).  Here the
loops of the letters and the boundaries of the squares are cut into segments, so that these convex
sets become simplices.

* `IsGraph 𝒢 V`: segments that meet only in points of `V`, and `V` meets each segment only in its
  two ends.
* `isGraph_loop`: the triangles of the letters are such a graph.
* `exists_grid`: finitely many numbers cut the unit interval so that a word runs along a single edge
  between two neighbouring numbers.
* `exists_frame`: the boundary of every square is such a graph, and along each of its segments the
  boundary word stays on one edge.
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination

open BorsukMutualDomination.Construction BorsukMutualDomination.Construction.Triangulate
open scoped unitInterval

noncomputable section

/-! ## Graphs of segments -/

section Graph

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Segments, given by their ends, that meet only in points of `V`. -/
structure IsGraph (𝒢 : Set (E × E)) (V : Set E) : Prop where
  ne : ∀ e ∈ 𝒢, e.1 ≠ e.2
  fst_mem : ∀ e ∈ 𝒢, e.1 ∈ V
  snd_mem : ∀ e ∈ 𝒢, e.2 ∈ V
  end_of_mem : ∀ e ∈ 𝒢, ∀ v ∈ V, v ∈ segment ℝ e.1 e.2 → v = e.1 ∨ v = e.2
  inter : ∀ e ∈ 𝒢, ∀ f ∈ 𝒢, e ≠ f → ∀ x, x ∈ segment ℝ e.1 e.2 → x ∈ segment ℝ f.1 f.2 → x ∈ V

variable {𝒢 : Set (E × E)} {V : Set E}

/-- For every point of the graph one vertex lies on all segments through this point. -/
theorem IsGraph.exists_vertex (h : IsGraph 𝒢 V) {e : E × E} (he : e ∈ 𝒢) {x : E}
    (hx : x ∈ segment ℝ e.1 e.2) :
    ∃ v ∈ V, ∀ f ∈ 𝒢, x ∈ segment ℝ f.1 f.2 → v ∈ segment ℝ f.1 f.2 := by
  by_cases hxV : x ∈ V
  · exact ⟨x, hxV, fun _ _ hf ↦ hf⟩
  · refine ⟨e.1, h.fst_mem e he, fun f hf hxf ↦ ?_⟩
    by_cases hef : e = f
    · rw [← hef]
      exact left_mem_segment ℝ _ _
    · exact absurd (h.inter e he f hf hef x hx hxf) hxV

/-- A segment is determined by any segment that contains its ends. -/
theorem IsGraph.eq_of_ends (h : IsGraph 𝒢 V) {e f : E × E} (he : e ∈ 𝒢) (hf : f ∈ 𝒢)
    (h1 : e.1 ∈ segment ℝ f.1 f.2) (h2 : e.2 ∈ segment ℝ f.1 f.2) : e = f := by
  by_contra hne
  have hm : (1 / 2 : ℝ) • e.1 + (1 / 2 : ℝ) • e.2 ∈ segment ℝ e.1 e.2 :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hm' : (1 / 2 : ℝ) • e.1 + (1 / 2 : ℝ) • e.2 ∈ segment ℝ f.1 f.2 :=
    (convex_segment f.1 f.2).segment_subset h1 h2 hm
  have h3 : e.1 = (2 : ℝ) • ((1 / 2 : ℝ) • e.1 + (1 / 2 : ℝ) • e.2) - e.2 := by module
  have h4 : e.2 = (2 : ℝ) • ((1 / 2 : ℝ) • e.1 + (1 / 2 : ℝ) • e.2) - e.1 := by module
  refine h.ne e he ?_
  rcases h.end_of_mem e he _ (h.inter e he f hf hne _ hm hm') hm with h5 | h5
  · rw [h5] at h4
    exact (by module : e.1 = (2 : ℝ) • e.1 - e.1).trans h4.symm
  · rw [h5] at h3
    exact h3.trans (by module)

end Graph

/-! ## The triangle in the plane -/

section Plane

/-- The corner `(1/2, 0)` of the triangle. -/
def ptB : ℝ × ℝ := (1 / 2, 0)

/-- The corner `(1/4, 1/2)` of the triangle. -/
def ptC : ℝ × ℝ := (1 / 4, 1 / 2)

/-- The three edges of the triangle. -/
def planeEdges : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {(0, ptB), (ptB, ptC), (ptC, 0)}

/-- The three corners of the triangle. -/
def planeVerts : Set (ℝ × ℝ) := {0, ptB, ptC}

/-- The lines that contain the edges. -/
theorem edge_line {e : (ℝ × ℝ) × (ℝ × ℝ)} (he : e ∈ planeEdges) {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ e.1 e.2) :
    (e = (0, ptB) ∧ p.2 = 0) ∨ (e = (ptB, ptC) ∧ p.2 = 1 - 2 * p.1) ∨
      (e = (ptC, 0) ∧ p.2 = 2 * p.1) := by
  obtain ⟨α, β, -, -, hαβ, rfl⟩ := hp
  rcases he with rfl | rfl | rfl
  · refine Or.inl ⟨rfl, ?_⟩
    change α * 0 + β * 0 = 0
    ring
  · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    change α * 0 + β * (1 / 2) = 1 - 2 * (α * (1 / 2) + β * (1 / 4))
    linarith
  · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
    change α * (1 / 2) + β * 0 = 2 * (α * (1 / 4) + β * 0)
    ring

theorem isGraph_plane : IsGraph planeEdges planeVerts where
  ne := by
    rintro e (rfl | rfl | rfl) h
    · have h1 : (0 : ℝ) = 1 / 2 := congrArg Prod.fst h
      linarith
    · have h1 : (0 : ℝ) = 1 / 2 := congrArg Prod.snd h
      linarith
    · have h1 : (1 / 2 : ℝ) = 0 := congrArg Prod.snd h
      linarith
  fst_mem := by
    rintro e (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  snd_mem := by
    rintro e (rfl | rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
  end_of_mem := by
    intro e he v hv hve
    rcases edge_line he hve with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rcases hv with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · have h1 : (1 / 2 : ℝ) = 0 := h
      linarith
    · have h1 : (0 : ℝ) = 1 - 2 * 0 := h
      linarith
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · have h1 : (0 : ℝ) = 2 * (1 / 2) := h
      linarith
    · exact Or.inl rfl
  inter := by
    intro e he f hf hne p hp hp'
    have h0 : p.1 = 0 → p.2 = 0 → p ∈ planeVerts := fun h h' ↦ Or.inl (Prod.ext h h')
    have hB : p.1 = 1 / 2 → p.2 = 0 → p ∈ planeVerts := fun h h' ↦
      Or.inr (Or.inl (Prod.ext h h'))
    have hC : p.1 = 1 / 4 → p.2 = 1 / 2 → p ∈ planeVerts := fun h h' ↦
      Or.inr (Or.inr (Prod.ext h h'))
    rcases edge_line he hp with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      rcases edge_line hf hp' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩
    · exact absurd rfl hne
    · exact hB (by linarith) (by linarith)
    · exact h0 (by linarith) (by linarith)
    · exact hB (by linarith) (by linarith)
    · exact absurd rfl hne
    · exact hC (by linarith) (by linarith)
    · exact h0 (by linarith) (by linarith)
    · exact hC (by linarith) (by linarith)
    · exact absurd rfl hne

theorem plane_mem_low {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 1 / 2) :
    (planeX t, planeY t) ∈ segment ℝ (0 : ℝ × ℝ) ptB := by
  rw [planeX_low h, planeY_low h]
  refine ⟨1 - 2 * t, 2 * t, by linarith, by linarith, by ring, Prod.ext ?_ ?_⟩
  · change (1 - 2 * t) * 0 + 2 * t * (1 / 2) = t
    ring
  · change (1 - 2 * t) * 0 + 2 * t * 0 = 0
    ring

theorem plane_mem_mid {t : ℝ} (h : 1 / 2 ≤ t) (h' : t ≤ 3 / 4) :
    (planeX t, planeY t) ∈ segment ℝ ptB ptC := by
  rw [planeX_high h, planeY_mid h h']
  refine ⟨3 - 4 * t, 4 * t - 2, by linarith, by linarith, by ring, Prod.ext ?_ ?_⟩
  · change (3 - 4 * t) * (1 / 2) + (4 * t - 2) * (1 / 4) = 1 - t
    ring
  · change (3 - 4 * t) * 0 + (4 * t - 2) * (1 / 2) = 2 * t - 1
    ring

theorem plane_mem_high {t : ℝ} (h : 3 / 4 ≤ t) (h1 : t ≤ 1) :
    (planeX t, planeY t) ∈ segment ℝ ptC (0 : ℝ × ℝ) := by
  rw [planeX_high (by linarith), planeY_high h h1]
  refine ⟨4 - 4 * t, 4 * t - 3, by linarith, by linarith, by ring, Prod.ext ?_ ?_⟩
  · change (4 - 4 * t) * (1 / 4) + (4 * t - 3) * 0 = 1 - t
    ring
  · change (4 - 4 * t) * (1 / 2) + (4 * t - 3) * 0 = 2 - 2 * t
    ring

/-- The loop passes every point of the edges. -/
theorem exists_plane_eq {e : (ℝ × ℝ) × (ℝ × ℝ)} (he : e ∈ planeEdges) {p : ℝ × ℝ}
    (hp : p ∈ segment ℝ e.1 e.2) : ∃ t : I, (planeX t, planeY t) = p := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hp
  rcases he with rfl | rfl | rfl
  · have h : β / 2 ≤ 1 / 2 := by linarith
    refine ⟨⟨β / 2, by linarith, by linarith⟩, ?_⟩
    change (planeX (β / 2), planeY (β / 2)) = _
    rw [planeX_low h, planeY_low h]
    refine Prod.ext ?_ ?_
    · change β / 2 = α * 0 + β * (1 / 2)
      ring
    · change (0 : ℝ) = α * 0 + β * 0
      ring
  · have h : 1 / 2 ≤ 1 / 2 + β / 4 := by linarith
    have h' : 1 / 2 + β / 4 ≤ 3 / 4 := by linarith
    refine ⟨⟨1 / 2 + β / 4, by linarith, by linarith⟩, ?_⟩
    change (planeX (1 / 2 + β / 4), planeY (1 / 2 + β / 4)) = _
    rw [planeX_high h, planeY_mid h h']
    refine Prod.ext ?_ ?_
    · change 1 - (1 / 2 + β / 4) = α * (1 / 2) + β * (1 / 4)
      linarith
    · change 2 * (1 / 2 + β / 4) - 1 = α * 0 + β * (1 / 2)
      ring
  · have h : 3 / 4 ≤ 3 / 4 + β / 4 := by linarith
    have h' : 3 / 4 + β / 4 ≤ 1 := by linarith
    refine ⟨⟨3 / 4 + β / 4, by linarith, h'⟩, ?_⟩
    change (planeX (3 / 4 + β / 4), planeY (3 / 4 + β / 4)) = _
    rw [planeX_high (by linarith), planeY_high h h']
    refine Prod.ext ?_ ?_
    · change 1 - (3 / 4 + β / 4) = α * (1 / 4) + β * 0
      linarith
    · change 2 - 2 * (3 / 4 + β / 4) = α * (1 / 2) + β * 0
      linarith

end Plane

/-! ## The triangles of the letters -/

section Loops

variable {S : Type} [DecidableEq S]

/-- The point `p` in the plane of the letter `s`. -/
def tri (s : S) (p : ℝ × ℝ) : S → ℝ × ℝ := Pi.single s p

theorem tri_same (s : S) (p : ℝ × ℝ) : tri s p s = p :=
  Pi.single_eq_same (M := fun _ : S ↦ ℝ × ℝ) s p

theorem tri_ne {j s : S} (h : j ≠ s) (p : ℝ × ℝ) : tri s p j = 0 :=
  Pi.single_eq_of_ne (M := fun _ : S ↦ ℝ × ℝ) h p

theorem tri_zero (s : S) : tri s 0 = 0 := Pi.single_zero s

theorem tri_injective (s : S) : Function.Injective (tri s) := fun p q h ↦
  (tri_same s p).symm.trans ((congrFun h s).trans (tri_same s q))

theorem tri_comb (s : S) (α β : ℝ) (a b : ℝ × ℝ) :
    tri s (α • a + β • b) = α • tri s a + β • tri s b := by
  funext j
  change tri s (α • a + β • b) j = α • tri s a j + β • tri s b j
  by_cases hj : j = s
  · rw [hj, tri_same, tri_same, tri_same]
  · rw [tri_ne hj, tri_ne hj, tri_ne hj, smul_zero, smul_zero, add_zero]

theorem tri_mem_segment (s : S) {a b p : ℝ × ℝ} (h : p ∈ segment ℝ a b) :
    tri s p ∈ segment ℝ (tri s a) (tri s b) := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := h
  exact ⟨α, β, hα, hβ, hαβ, (tri_comb s α β a b).symm⟩

theorem exists_of_mem_segment_tri {s : S} {a b : ℝ × ℝ} {x : S → ℝ × ℝ}
    (h : x ∈ segment ℝ (tri s a) (tri s b)) : ∃ p ∈ segment ℝ a b, x = tri s p := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := h
  exact ⟨α • a + β • b, ⟨α, β, hα, hβ, hαβ, rfl⟩, (tri_comb s α β a b).symm⟩

variable (S) in
/-- The edges of the triangles of all letters. -/
def loopEdges : Set ((S → ℝ × ℝ) × (S → ℝ × ℝ)) :=
  {e | ∃ s : S, ∃ f ∈ planeEdges, e = (tri s f.1, tri s f.2)}

variable (S) in
/-- The corners of the triangles of all letters. -/
def loopVerts : Set (S → ℝ × ℝ) := insert 0 {v | ∃ s : S, ∃ p ∈ planeVerts, v = tri s p}

theorem isGraph_loop : IsGraph (loopEdges S) (loopVerts S) where
  ne := by
    rintro _ ⟨s, f, hf, rfl⟩ h
    exact isGraph_plane.ne f hf (tri_injective s h)
  fst_mem := by
    rintro _ ⟨s, f, hf, rfl⟩
    exact Or.inr ⟨s, f.1, isGraph_plane.fst_mem f hf, rfl⟩
  snd_mem := by
    rintro _ ⟨s, f, hf, rfl⟩
    exact Or.inr ⟨s, f.2, isGraph_plane.snd_mem f hf, rfl⟩
  end_of_mem := by
    rintro _ ⟨s, f, hf, rfl⟩ v hv hve
    obtain ⟨p, hp, rfl⟩ := exists_of_mem_segment_tri hve
    have hpV : p ∈ planeVerts := by
      rcases hv with hv | ⟨s', q, hq, hv⟩
      · exact Or.inl ((tri_same s p).symm.trans (congrFun hv s))
      · by_cases hs : s = s'
        · subst hs
          rw [tri_injective s hv]
          exact hq
        · exact Or.inl ((tri_same s p).symm.trans ((congrFun hv s).trans (tri_ne hs q)))
    exact (isGraph_plane.end_of_mem f hf p hpV hp).imp (congrArg (tri s)) (congrArg (tri s))
  inter := by
    rintro _ ⟨s, f, hf, rfl⟩ _ ⟨s', f', hf', rfl⟩ hne x hx hx'
    obtain ⟨p, hp, rfl⟩ := exists_of_mem_segment_tri hx
    obtain ⟨q, hq, hpq⟩ := exists_of_mem_segment_tri hx'
    by_cases hs : s = s'
    · subst hs
      have hpq' : p = q := tri_injective s hpq
      rw [← hpq'] at hq
      exact Or.inr ⟨s, p, isGraph_plane.inter f hf f' hf' (fun h ↦ hne (by rw [h])) p hp hq, rfl⟩
    · have h0 : p = 0 := (tri_same s p).symm.trans ((congrFun hpq s).trans (tri_ne hs q))
      exact Or.inl (by rw [h0, tri_zero])

variable (S) in
/-- The edges, and the base point as a segment of length zero. -/
def labels : Set ((S → ℝ × ℝ) × (S → ℝ × ℝ)) := insert (0, 0) (loopEdges S)

theorem zero_mem_labels : ((0, 0) : (S → ℝ × ℝ) × (S → ℝ × ℝ)) ∈ labels S := Or.inl rfl

/-- For every point of the triangles one corner lies on all edges through this point. -/
theorem exists_loopVert {a : (S → ℝ × ℝ) × (S → ℝ × ℝ)} (ha : a ∈ labels S) {x : S → ℝ × ℝ}
    (hx : x ∈ segment ℝ a.1 a.2) :
    ∃ v ∈ loopVerts S, ∀ f ∈ labels S, x ∈ segment ℝ f.1 f.2 → v ∈ segment ℝ f.1 f.2 := by
  by_cases hx0 : x = 0
  · exact ⟨0, Or.inl rfl, fun f _ hf ↦ by rwa [← hx0]⟩
  · have hne : ∀ f ∈ labels S, x ∈ segment ℝ f.1 f.2 → f ∈ loopEdges S := by
      rintro f (rfl | hf) hxf
      · have hxf' : x ∈ segment ℝ (0 : S → ℝ × ℝ) 0 := hxf
        rw [segment_same] at hxf'
        exact absurd hxf' hx0
      · exact hf
    obtain ⟨v, hv, hvf⟩ := isGraph_loop.exists_vertex (hne a ha hx) hx
    exact ⟨v, hv, fun f hf hxf ↦ hvf f (hne f hf hxf) hxf⟩

theorem finite_planeEdges : planeEdges.Finite := by
  unfold planeEdges
  exact Set.toFinite _

theorem finite_planeVerts : planeVerts.Finite := by
  unfold planeVerts
  exact Set.toFinite _

theorem finite_loopEdges [Finite S] : (loopEdges S).Finite := by
  refine (Set.finite_iUnion fun s : S ↦ finite_planeEdges.image
    fun f ↦ (tri s f.1, tri s f.2)).subset ?_
  rintro _ ⟨s, f, hf, rfl⟩
  exact Set.mem_iUnion.mpr ⟨s, f, hf, rfl⟩

theorem finite_labels [Finite S] : (labels S).Finite := finite_loopEdges.insert _

theorem finite_loopVerts [Finite S] : (loopVerts S).Finite := by
  refine ((Set.finite_iUnion fun s : S ↦ finite_planeVerts.image (tri s)).subset ?_).insert _
  rintro _ ⟨s, p, hp, rfl⟩
  exact Set.mem_iUnion.mpr ⟨s, p, hp, rfl⟩

/-- Every corner lies on an edge or is the base point. -/
theorem exists_label_of_loopVert {v : S → ℝ × ℝ} (hv : v ∈ loopVerts S) :
    ∃ a ∈ labels S, v ∈ segment ℝ a.1 a.2 := by
  rcases hv with rfl | ⟨s, p, rfl | rfl | rfl, rfl⟩
  · exact ⟨_, zero_mem_labels, left_mem_segment ℝ _ _⟩
  · exact ⟨_, Or.inr ⟨s, (0, ptB), Or.inl rfl, rfl⟩, left_mem_segment ℝ _ _⟩
  · exact ⟨_, Or.inr ⟨s, (0, ptB), Or.inl rfl, rfl⟩, right_mem_segment ℝ _ _⟩
  · exact ⟨_, Or.inr ⟨s, (ptC, 0), Or.inr (Or.inr rfl), rfl⟩, left_mem_segment ℝ _ _⟩

/-- The edges lie on the wedge of circles. -/
theorem segment_subset_range {a : (S → ℝ × ℝ) × (S → ℝ × ℝ)} (ha : a ∈ labels S) :
    segment ℝ a.1 a.2 ⊆ Set.range (wedgeEmb (S := S)) := by
  intro x hx
  rcases ha with rfl | ⟨s, f, hf, rfl⟩
  · have hx1 : x ∈ segment ℝ (0 : S → ℝ × ℝ) 0 := hx
    rw [segment_same] at hx1
    have hx2 : x = 0 := hx1
    exact ⟨Wedge.pt S, by rw [wedgeEmb_pt, hx2]⟩
  · obtain ⟨p, hp, rfl⟩ := exists_of_mem_segment_tri hx
    obtain ⟨t, ht⟩ := exists_plane_eq hf hp
    refine ⟨Wedge.loop s t, ?_⟩
    rw [wedgeEmb_loop, triLoop_apply, ht]
    rfl

end Loops

/-! ## Cutting a word -/

section Grid

variable {S : Type} [DecidableEq S]

/-- Finitely many numbers cut the unit interval.  Between two neighbouring numbers the path stays on
one edge. -/
structure IsGrid {x y : S → ℝ × ℝ} (γ : Path x y) (B : Set ℝ) : Prop where
  finite : B.Finite
  zero_mem : (0 : ℝ) ∈ B
  one_mem : (1 : ℝ) ∈ B
  subset : B ⊆ Set.Icc 0 1
  maps : ∀ c d : ℝ, (∀ e ∈ B, e ≤ c ∨ d ≤ e) →
    ∃ a ∈ labels S, ∀ t : I, c ≤ t → (t : ℝ) ≤ d → γ t ∈ segment ℝ a.1 a.2

theorem isGrid_refl : IsGrid (Path.refl (0 : S → ℝ × ℝ)) {0, 1} where
  finite := Set.toFinite _
  zero_mem := Or.inl rfl
  one_mem := Or.inr rfl
  subset := by
    rintro e (rfl | rfl)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  maps := fun _ _ _ ↦ ⟨(0, 0), zero_mem_labels, fun _ _ _ ↦ left_mem_segment ℝ _ _⟩

theorem isGrid_triLoop (s : S) : IsGrid (triLoop s) {0, 1 / 2, 3 / 4, 1} where
  finite := Set.toFinite _
  zero_mem := Or.inl rfl
  one_mem := Or.inr (Or.inr (Or.inr rfl))
  subset := by
    rintro e (rfl | rfl | rfl | rfl) <;> constructor <;> norm_num
  maps := by
    intro c d h
    rcases h (1 / 2) (Or.inr (Or.inl rfl)) with h1 | h1
    · rcases h (3 / 4) (Or.inr (Or.inr (Or.inl rfl))) with h2 | h2
      · exact ⟨(tri s ptC, tri s 0), Or.inr ⟨s, (ptC, 0), Or.inr (Or.inr rfl), rfl⟩,
          fun t hc _ ↦ tri_mem_segment s (plane_mem_high (h2.trans hc) t.2.2)⟩
      · exact ⟨(tri s ptB, tri s ptC), Or.inr ⟨s, (ptB, ptC), Or.inr (Or.inl rfl), rfl⟩,
          fun t hc hd ↦ tri_mem_segment s (plane_mem_mid (h1.trans hc) (hd.trans h2))⟩
    · exact ⟨(tri s 0, tri s ptB), Or.inr ⟨s, (0, ptB), Or.inl rfl, rfl⟩,
        fun t _ hd ↦ tri_mem_segment s (plane_mem_low t.2.1 (hd.trans h1))⟩

variable {x y z : S → ℝ × ℝ}

theorem IsGrid.symm {γ : Path x y} {B : Set ℝ} (h : IsGrid γ B) :
    IsGrid γ.symm ((fun t : ℝ ↦ 1 - t) '' B) where
  finite := h.finite.image _
  zero_mem := ⟨1, h.one_mem, sub_self 1⟩
  one_mem := ⟨0, h.zero_mem, sub_zero 1⟩
  subset := by
    rintro _ ⟨e, he, rfl⟩
    have h1 : 0 ≤ e ∧ e ≤ 1 := h.subset he
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  maps := by
    intro c d hcd
    obtain ⟨a, ha, hm⟩ := h.maps (1 - d) (1 - c) fun e he ↦ by
      have h1 : 1 - e ≤ c ∨ d ≤ 1 - e := hcd _ ⟨e, he, rfl⟩
      rcases h1 with h1 | h1
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    refine ⟨a, ha, fun t h1 h2 ↦ hm (σ t) ?_ ?_⟩
    · change 1 - d ≤ 1 - (t : ℝ)
      linarith
    · change 1 - (t : ℝ) ≤ 1 - c
      linarith

omit [DecidableEq S] in
theorem trans_low (γ : Path x y) (γ' : Path y z) (t : I) (ht : (t : ℝ) ≤ 1 / 2) :
    ∃ s : I, (s : ℝ) = 2 * t ∧ (γ.trans γ') t = γ s := by
  have hs : 2 * (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith⟩
  refine ⟨⟨_, hs⟩, rfl, ?_⟩
  rw [← Path.extend_extends' (γ.trans γ') t, Path.extend_trans_of_le_half _ _ ht,
    Path.extend_apply γ hs]

omit [DecidableEq S] in
theorem trans_high (γ : Path x y) (γ' : Path y z) (t : I) (ht : 1 / 2 ≤ (t : ℝ)) :
    ∃ s : I, (s : ℝ) = 2 * t - 1 ∧ (γ.trans γ') t = γ' s := by
  have hs : 2 * (t : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [t.2.2]⟩
  refine ⟨⟨_, hs⟩, rfl, ?_⟩
  rw [← Path.extend_extends' (γ.trans γ') t, Path.extend_trans_of_half_le _ _ ht,
    Path.extend_apply γ' hs]

theorem IsGrid.trans {γ : Path x y} {γ' : Path y z} {B B' : Set ℝ} (h : IsGrid γ B)
    (h' : IsGrid γ' B') :
    IsGrid (γ.trans γ') ((fun t : ℝ ↦ t / 2) '' B ∪ (fun t : ℝ ↦ (1 + t) / 2) '' B') where
  finite := (h.finite.image _).union (h'.finite.image _)
  zero_mem := Or.inl ⟨0, h.zero_mem, zero_div 2⟩
  one_mem := Or.inr ⟨1, h'.one_mem, by norm_num⟩
  subset := by
    rintro _ (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · have h1 : 0 ≤ e ∧ e ≤ 1 := h.subset he
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · have h1 : 0 ≤ e ∧ e ≤ 1 := h'.subset he
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  maps := by
    intro c d hcd
    have hhalf : (1 : ℝ) / 2 ≤ c ∨ d ≤ 1 / 2 := hcd _ (Or.inl ⟨1, h.one_mem, rfl⟩)
    rcases hhalf with hc | hd
    · obtain ⟨a, ha, hm⟩ := h'.maps (2 * c - 1) (2 * d - 1) fun e he ↦ by
        have h1 : (1 + e) / 2 ≤ c ∨ d ≤ (1 + e) / 2 := hcd _ (Or.inr ⟨e, he, rfl⟩)
        rcases h1 with h1 | h1
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      refine ⟨a, ha, fun t h1 h2 ↦ ?_⟩
      obtain ⟨s, hs, hts⟩ := trans_high γ γ' t (hc.trans h1)
      rw [hts]
      exact hm s (by linarith) (by linarith)
    · obtain ⟨a, ha, hm⟩ := h.maps (2 * c) (2 * d) fun e he ↦ by
        have h1 : e / 2 ≤ c ∨ d ≤ e / 2 := hcd _ (Or.inl ⟨e, he, rfl⟩)
        rcases h1 with h1 | h1
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      refine ⟨a, ha, fun t h1 h2 ↦ ?_⟩
      obtain ⟨s, hs, hts⟩ := trans_low γ γ' t (h2.trans hd)
      rw [hts]
      exact hm s (by linarith) (by linarith)

/-- Every word has a grid. -/
theorem exists_grid (w : List (S × Bool)) :
    ∃ B : Set ℝ, IsGrid (wordPath (triLoop (S := S)) w) B := by
  induction w with
  | nil => exact ⟨_, isGrid_refl⟩
  | cons a w ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨s, _ | _⟩ := a
    · exact ⟨_, (isGrid_triLoop s).symm.trans hB⟩
    · exact ⟨_, (isGrid_triLoop s).trans hB⟩

/-- Every number of the unit interval lies between two neighbouring numbers of a finite set that
contains `0` and `1`. -/
theorem exists_gap {B : Set ℝ} (hfin : B.Finite) (h0 : (0 : ℝ) ∈ B) (h1 : (1 : ℝ) ∈ B) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ c ∈ B, ∃ d ∈ B, c < d ∧ (∀ e ∈ B, e ≤ c ∨ d ≤ e) ∧ c ≤ t ∧ t ≤ d := by
  rcases ht1.lt_or_eq with ht | ht
  · obtain ⟨c, ⟨hcB, hct⟩, hc⟩ := Set.exists_max_image {b | b ∈ B ∧ b ≤ t} id
      (hfin.subset fun _ h ↦ h.1) ⟨0, h0, ht0⟩
    obtain ⟨d, ⟨hdB, hdt⟩, hd⟩ := Set.exists_min_image {b | b ∈ B ∧ t < b} id
      (hfin.subset fun _ h ↦ h.1) ⟨1, h1, ht⟩
    refine ⟨c, hcB, d, hdB, lt_of_le_of_lt hct hdt, fun e he ↦ ?_, hct, hdt.le⟩
    rcases le_or_gt e t with h | h
    · exact Or.inl (hc e ⟨he, h⟩)
    · exact Or.inr (hd e ⟨he, h⟩)
  · obtain ⟨c, ⟨hcB, hc1⟩, hc⟩ := Set.exists_max_image {b | b ∈ B ∧ b < 1} id
      (hfin.subset fun _ h ↦ h.1) ⟨0, h0, zero_lt_one⟩
    refine ⟨c, hcB, 1, h1, hc1, fun e he ↦ ?_, by linarith, ht1⟩
    rcases lt_or_ge e 1 with h | h
    · exact Or.inl (hc e ⟨he, h⟩)
    · exact Or.inr h

end Grid

/-! ## The boundary of a square -/

section Rim

/-- The numbers between `b` and `b'` are the means of `b` and `b'` with weights. -/
theorem exists_mean {b b' t : ℝ} (h : b < b') (h1 : b ≤ t) (h2 : t ≤ b') :
    ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ (1 - β) * b + β * b' = t := by
  have hpos : 0 < b' - b := sub_pos.mpr h
  have hmean : ∀ β : ℝ, β * (b' - b) = t - b → (1 - β) * b + β * b' = t := fun β hβ ↦ by
    linarith
  exact ⟨(t - b) / (b' - b), div_nonneg (by linarith) hpos.le,
    (div_le_one hpos).mpr (by linarith), hmean _ (div_mul_cancel₀ _ hpos.ne')⟩

theorem mean_bounds {α β b b' : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) (h : b ≤ b') :
    b ≤ α * b + β * b' ∧ α * b + β * b' ≤ b' := by
  have h1 := mul_nonneg hα (sub_nonneg.mpr h)
  have h2 := mul_nonneg hβ (sub_nonneg.mpr h)
  obtain rfl : α = 1 - β := by linarith
  constructor <;> linarith

/-- The points of an upright segment. -/
theorem mem_upright {a b b' : ℝ} (h : b < b') {z : ℝ × ℝ} :
    z ∈ segment ℝ (a, b) (a, b') ↔ z.1 = a ∧ b ≤ z.2 ∧ z.2 ≤ b' := by
  constructor
  · rintro ⟨α, β, hα, hβ, hαβ, rfl⟩
    refine ⟨?_, mean_bounds hα hβ hαβ h.le⟩
    change α * a + β * a = a
    rw [← add_mul, hαβ, one_mul]
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨β, h4, h5, h6⟩ := exists_mean h h2 h3
    refine ⟨1 - β, β, by linarith, h4, by ring, Prod.ext ?_ h6⟩
    change (1 - β) * a + β * a = z.1
    rw [h1]
    ring

/-- The points of a level segment. -/
theorem mem_level {a a' b : ℝ} (h : a < a') {z : ℝ × ℝ} :
    z ∈ segment ℝ (a, b) (a', b) ↔ z.2 = b ∧ a ≤ z.1 ∧ z.1 ≤ a' := by
  constructor
  · rintro ⟨α, β, hα, hβ, hαβ, rfl⟩
    refine ⟨?_, mean_bounds hα hβ hαβ h.le⟩
    change α * b + β * b = b
    rw [← add_mul, hαβ, one_mul]
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨β, h4, h5, h6⟩ := exists_mean h h2 h3
    refine ⟨1 - β, β, by linarith, h4, by ring, Prod.ext h6 ?_⟩
    change (1 - β) * b + β * b = z.2
    rw [h1]
    ring

/-- The boundary of the square, with the left side cut at the numbers of `B`. -/
def rimEdges (B : Set ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {f | (∃ c ∈ B, ∃ d ∈ B, c < d ∧ (∀ e ∈ B, e ≤ c ∨ d ≤ e) ∧
      f = ((-1, 2 * c - 1), (-1, 2 * d - 1))) ∨
    f = ((1, -1), (1, 1)) ∨ f = ((-1, -1), (1, -1)) ∨ f = ((-1, 1), (1, 1))}

/-- The ends of these segments. -/
def rimVerts (B : Set ℝ) : Set (ℝ × ℝ) :=
  {v | (∃ b ∈ B, v = (-1, 2 * b - 1)) ∨ v = (1, -1) ∨ v = (1, 1)}

variable {B : Set ℝ}

/-- Where the points of the four kinds of segments lie. -/
theorem rim_line {f : (ℝ × ℝ) × (ℝ × ℝ)} (hf : f ∈ rimEdges B) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ f.1 f.2) :
    (∃ c ∈ B, ∃ d ∈ B, c < d ∧ (∀ e ∈ B, e ≤ c ∨ d ≤ e) ∧
      f = ((-1, 2 * c - 1), (-1, 2 * d - 1)) ∧ z.1 = -1 ∧ 2 * c - 1 ≤ z.2 ∧ z.2 ≤ 2 * d - 1) ∨
    (f = ((1, -1), (1, 1)) ∧ z.1 = 1 ∧ -1 ≤ z.2 ∧ z.2 ≤ 1) ∨
    (f = ((-1, -1), (1, -1)) ∧ z.2 = -1 ∧ -1 ≤ z.1 ∧ z.1 ≤ 1) ∨
    (f = ((-1, 1), (1, 1)) ∧ z.2 = 1 ∧ -1 ≤ z.1 ∧ z.1 ≤ 1) := by
  have h1 : (-1 : ℝ) < 1 := by norm_num
  rcases hf with ⟨c, hc, d, hd, hcd, hgap, rfl⟩ | rfl | rfl | rfl
  · exact Or.inl ⟨c, hc, d, hd, hcd, hgap, rfl, (mem_upright (by linarith)).mp hz⟩
  · exact Or.inr (Or.inl ⟨rfl, (mem_upright h1).mp hz⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, (mem_level h1).mp hz⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, (mem_level h1).mp hz⟩))

theorem isGraph_rim (h0 : (0 : ℝ) ∈ B) (h1 : (1 : ℝ) ∈ B) :
    IsGraph (rimEdges B) (rimVerts B) where
  ne := by
    rintro _ (⟨c, -, d, -, hcd, -, rfl⟩ | rfl | rfl | rfl) h
    · have h2 : 2 * c - 1 = 2 * d - 1 := congrArg Prod.snd h
      linarith
    · have h2 : (-1 : ℝ) = 1 := congrArg Prod.snd h
      linarith
    · have h2 : (-1 : ℝ) = 1 := congrArg Prod.fst h
      linarith
    · have h2 : (-1 : ℝ) = 1 := congrArg Prod.fst h
      linarith
  fst_mem := by
    rintro _ (⟨c, hc, d, -, -, -, rfl⟩ | rfl | rfl | rfl)
    · exact Or.inl ⟨c, hc, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl ⟨0, h0, Prod.ext rfl (by change (-1 : ℝ) = 2 * 0 - 1; norm_num)⟩
    · exact Or.inl ⟨1, h1, Prod.ext rfl (by change (1 : ℝ) = 2 * 1 - 1; norm_num)⟩
  snd_mem := by
    rintro _ (⟨c, -, d, hd, -, -, rfl⟩ | rfl | rfl | rfl)
    · exact Or.inl ⟨d, hd, rfl⟩
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  end_of_mem := by
    intro f hf v hv hvf
    rcases rim_line hf hvf with ⟨c, -, d, -, -, hgap, rfl, h2, h3, h4⟩ | ⟨rfl, h2, -⟩ |
      ⟨rfl, h2, -⟩ | ⟨rfl, h2, -⟩ <;> rcases hv with ⟨b, hb, rfl⟩ | rfl | rfl
    · have h3' : 2 * c - 1 ≤ 2 * b - 1 := h3
      have h4' : 2 * b - 1 ≤ 2 * d - 1 := h4
      rcases hgap b hb with h | h
      · exact Or.inl (by rw [show b = c by linarith])
      · exact Or.inr (by rw [show b = d by linarith])
    · have h5 : (1 : ℝ) = -1 := h2
      linarith
    · have h5 : (1 : ℝ) = -1 := h2
      linarith
    · have h5 : (-1 : ℝ) = 1 := h2
      linarith
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl (Prod.ext rfl h2)
    · exact Or.inr rfl
    · have h5 : (1 : ℝ) = -1 := h2
      linarith
    · exact Or.inl (Prod.ext rfl h2)
    · have h5 : (-1 : ℝ) = 1 := h2
      linarith
    · exact Or.inr rfl
  inter := by
    intro f hf g hg hne z hz hz'
    have hv : ∀ b ∈ B, z.1 = -1 → z.2 = 2 * b - 1 → z ∈ rimVerts B := fun b hb h h' ↦
      Or.inl ⟨b, hb, Prod.ext h h'⟩
    have hlow : z.1 = -1 → z.2 = -1 → z ∈ rimVerts B := fun h h' ↦ hv 0 h0 h (by linarith)
    have hhigh : z.1 = -1 → z.2 = 1 → z ∈ rimVerts B := fun h h' ↦ hv 1 h1 h (by linarith)
    have hlow' : z.1 = 1 → z.2 = -1 → z ∈ rimVerts B := fun h h' ↦ Or.inr (Or.inl (Prod.ext h h'))
    have hhigh' : z.1 = 1 → z.2 = 1 → z ∈ rimVerts B := fun h h' ↦ Or.inr (Or.inr (Prod.ext h h'))
    rcases rim_line hf hz with ⟨c, hc, d, hd, -, hgap, rfl, h2, h3, h4⟩ | ⟨rfl, h2, -⟩ |
      ⟨rfl, h2, -⟩ | ⟨rfl, h2, -⟩ <;>
      rcases rim_line hg hz' with ⟨c', hc', d', hd', -, hgap', rfl, h2', h3', h4'⟩ |
        ⟨rfl, h2', -⟩ | ⟨rfl, h2', -⟩ | ⟨rfl, h2', -⟩
    · rcases hgap c' hc' with h5 | h5
      · rcases hgap' c hc with h6 | h6
        · rcases hgap d' hd' with h7 | h7
          · exact hv c hc h2 (by linarith)
          · rcases hgap' d hd with h8 | h8
            · exact hv d hd h2 (by linarith)
            · exact absurd (by rw [show c = c' by linarith, show d = d' by linarith]) hne
        · exact hv c hc h2 (by linarith)
      · exact hv d hd h2 (by linarith)
    · linarith
    · exact hlow h2 h2'
    · exact hhigh h2 h2'
    · linarith
    · exact absurd rfl hne
    · exact hlow' h2 h2'
    · exact hhigh' h2 h2'
    · exact hlow h2' h2
    · exact hlow' h2' h2
    · exact absurd rfl hne
    · linarith
    · exact hhigh h2' h2
    · exact hhigh' h2' h2
    · linarith
    · exact absurd rfl hne

theorem finite_rimEdges (hB : B.Finite) : (rimEdges B).Finite := by
  have h1 := (hB.prod hB).image fun q : ℝ × ℝ ↦
    (((-1, 2 * q.1 - 1), (-1, 2 * q.2 - 1)) : (ℝ × ℝ) × (ℝ × ℝ))
  refine (h1.union (Set.toFinite {((1, -1), (1, 1)), ((-1, -1), (1, -1)),
    ((-1, 1), (1, 1))})).subset ?_
  rintro f (⟨c, hc, d, hd, -, -, rfl⟩ | hf)
  · exact Or.inl ⟨(c, d), ⟨hc, hd⟩, rfl⟩
  · exact Or.inr hf

theorem finite_rimVerts (hB : B.Finite) : (rimVerts B).Finite := by
  refine ((hB.image fun b : ℝ ↦ ((-1, 2 * b - 1) : ℝ × ℝ)).union
    (Set.toFinite {(1, -1), (1, 1)})).subset ?_
  rintro v (⟨b, hb, rfl⟩ | hv)
  · exact Or.inl ⟨b, hb, rfl⟩
  · exact Or.inr hv

theorem norm_eq_one_of_mem_rim (hB : B ⊆ Set.Icc 0 1) {f : (ℝ × ℝ) × (ℝ × ℝ)}
    (hf : f ∈ rimEdges B) {z : ℝ × ℝ} (hz : z ∈ segment ℝ f.1 f.2) : ‖z‖ = 1 := by
  have hside : |z.1| = 1 → -1 ≤ z.2 → z.2 ≤ 1 → ‖z‖ = 1 := fun h h2 h3 ↦
    norm_eq_one_of_fst (norm_le_one h.le (abs_le.mpr ⟨h2, h3⟩)) h
  have hside' : |z.2| = 1 → -1 ≤ z.1 → z.1 ≤ 1 → ‖z‖ = 1 := fun h h2 h3 ↦
    norm_eq_one_of_snd (norm_le_one (abs_le.mpr ⟨h2, h3⟩) h.le) h
  rcases rim_line hf hz with ⟨c, hc, d, hd, -, -, -, h2, h3, h4⟩ | ⟨-, h2, h3, h4⟩ |
    ⟨-, h2, h3, h4⟩ | ⟨-, h2, h3, h4⟩
  · have hc' : 0 ≤ c ∧ c ≤ 1 := hB hc
    have hd' : 0 ≤ d ∧ d ≤ 1 := hB hd
    exact hside (by rw [h2, abs_neg, abs_one]) (by linarith [hc'.1]) (by linarith [hd'.2])
  · exact hside (by rw [h2, abs_one]) h3 h4
  · exact hside' (by rw [h2, abs_neg, abs_one]) h3 h4
  · exact hside' (by rw [h2, abs_one]) h3 h4

theorem exists_rimEdge (hB : B.Finite) (h0 : (0 : ℝ) ∈ B) (h1 : (1 : ℝ) ∈ B) {z : ℝ × ℝ}
    (hz : ‖z‖ = 1) : ∃ f ∈ rimEdges B, z ∈ segment ℝ f.1 f.2 := by
  have ha : -1 ≤ z.1 ∧ z.1 ≤ 1 := abs_le.mp (abs_fst_le hz.le)
  have hb : -1 ≤ z.2 ∧ z.2 ≤ 1 := abs_le.mp (abs_snd_le hz.le)
  have hlt : (-1 : ℝ) < 1 := by norm_num
  have hmax : max |z.1| |z.2| = 1 := (Prod.norm_def z).symm.trans hz
  rcases max_choice |z.1| |z.2| with h | h
  · rw [h] at hmax
    rcases eq_or_eq_neg_of_abs_eq hmax with h2 | h2
    · exact ⟨_, Or.inr (Or.inl rfl), (mem_upright hlt).mpr ⟨h2, hb⟩⟩
    · obtain ⟨c, hc, d, hd, hcd, hgap, h3, h4⟩ := exists_gap hB h0 h1 (t := (z.2 + 1) / 2)
        (by linarith [hb.1]) (by linarith [hb.2])
      exact ⟨_, Or.inl ⟨c, hc, d, hd, hcd, hgap, rfl⟩,
        (mem_upright (by linarith)).mpr ⟨h2, by linarith, by linarith⟩⟩
  · rw [h] at hmax
    rcases eq_or_eq_neg_of_abs_eq hmax with h2 | h2
    · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), (mem_level hlt).mpr ⟨h2, ha⟩⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), (mem_level hlt).mpr ⟨h2, ha⟩⟩

end Rim

/-! ## All squares -/

section Frame

variable {S R : Type} [DecidableEq S]

/-- The boundary of every square as a graph of segments, and for each segment an edge that contains
the boundary word along it. -/
structure Frame (rel : R → List (S × Bool)) where
  G : R → Set ((ℝ × ℝ) × (ℝ × ℝ))
  V : R → Set (ℝ × ℝ)
  lab : R → (ℝ × ℝ) × (ℝ × ℝ) → (S → ℝ × ℝ) × (S → ℝ × ℝ)
  isGraph : ∀ r, IsGraph (G r) (V r)
  finite_G : ∀ r, (G r).Finite
  finite_V : ∀ r, (V r).Finite
  norm_eq : ∀ r, ∀ f ∈ G r, ∀ z ∈ segment ℝ f.1 f.2, ‖z‖ = 1
  norm_V : ∀ r, ∀ v ∈ V r, ‖v‖ = 1
  cover : ∀ r, ∀ z : ℝ × ℝ, ‖z‖ = 1 → ∃ f ∈ G r, z ∈ segment ℝ f.1 f.2
  lab_mem : ∀ r, ∀ f ∈ G r, lab r f ∈ labels S
  bdry_mem : ∀ r, ∀ f ∈ G r, ∀ z ∈ segment ℝ f.1 f.2,
    bdry rel r z ∈ segment ℝ (lab r f).1 (lab r f).2

variable (rel : R → List (S × Bool))

/-- Along each segment the boundary word stays on one edge. -/
theorem exists_label {r : R} {B : Set ℝ} (hB : IsGrid (wordPath (triLoop (S := S)) (rel r)) B)
    {f : (ℝ × ℝ) × (ℝ × ℝ)} (hf : f ∈ rimEdges B) :
    ∃ a ∈ labels S, ∀ z ∈ segment ℝ f.1 f.2, bdry rel r z ∈ segment ℝ a.1 a.2 := by
  have hzero : (∀ z ∈ segment ℝ f.1 f.2, bdry rel r z = 0) →
      ∃ a ∈ labels S, ∀ z ∈ segment ℝ f.1 f.2, bdry rel r z ∈ segment ℝ a.1 a.2 := fun h ↦
    ⟨(0, 0), zero_mem_labels, fun z hz ↦ by
      rw [h z hz]
      exact left_mem_segment ℝ _ _⟩
  have h1 : (-1 : ℝ) < 1 := by norm_num
  rcases hf with ⟨c, hc, d, hd, hcd, hgap, rfl⟩ | rfl | rfl | rfl
  · obtain ⟨a, ha, hm⟩ := hB.maps c d hgap
    refine ⟨a, ha, fun z hz ↦ ?_⟩
    obtain ⟨h2, h3, h4⟩ := (mem_upright (by linarith)).mp hz
    have hc' : 0 ≤ c ∧ c ≤ 1 := hB.subset hc
    have hd' : 0 ≤ d ∧ d ≤ 1 := hB.subset hd
    have h5 : (clamp ((z.2 + 1) / 2) : ℝ) = (z.2 + 1) / 2 :=
      clamp_val (by linarith [hc'.1]) (by linarith [hd'.2])
    rw [bdry_left rel r h2]
    exact hm (clamp ((z.2 + 1) / 2)) (by rw [h5]; linarith) (by rw [h5]; linarith)
  · exact hzero fun z hz ↦ bdry_right rel r ((mem_upright h1).mp hz).1
  · exact hzero fun z hz ↦ bdry_bottom rel r ((mem_level h1).mp hz).1
  · exact hzero fun z hz ↦ bdry_top rel r ((mem_level h1).mp hz).1

theorem exists_frame : Nonempty (Frame rel) := by
  classical
  choose B hB using fun r ↦ exists_grid (S := S) (rel r)
  have hlab : ∀ r f, ∃ a, f ∈ rimEdges (B r) → a ∈ labels S ∧
      ∀ z ∈ segment ℝ f.1 f.2, bdry rel r z ∈ segment ℝ a.1 a.2 := by
    intro r f
    by_cases hf : f ∈ rimEdges (B r)
    · obtain ⟨a, ha, hm⟩ := exists_label rel (hB r) hf
      exact ⟨a, fun _ ↦ ⟨ha, hm⟩⟩
    · exact ⟨(0, 0), fun h ↦ absurd h hf⟩
  choose lab hlab using hlab
  refine ⟨{
    G := fun r ↦ rimEdges (B r)
    V := fun r ↦ rimVerts (B r)
    lab := lab
    isGraph := fun r ↦ isGraph_rim (hB r).zero_mem (hB r).one_mem
    finite_G := fun r ↦ finite_rimEdges (hB r).finite
    finite_V := fun r ↦ finite_rimVerts (hB r).finite
    norm_eq := fun r f hf z hz ↦ norm_eq_one_of_mem_rim (hB r).subset hf hz
    norm_V := fun r v hv ↦ ?_
    cover := fun r z hz ↦ exists_rimEdge (hB r).finite (hB r).zero_mem (hB r).one_mem hz
    lab_mem := fun r f hf ↦ (hlab r f hf).1
    bdry_mem := fun r f hf ↦ (hlab r f hf).2 }⟩
  have hone : |(1 : ℝ)| = 1 := abs_one
  have hneg : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  rcases hv with ⟨b, hb, rfl⟩ | rfl | rfl
  · have hb' : 0 ≤ b ∧ b ≤ 1 := (hB r).subset hb
    exact norm_eq_one_of_fst (norm_le_one hneg.le
      (abs_le.mpr ⟨by linarith [hb'.1], by linarith [hb'.2]⟩)) hneg
  · exact norm_eq_one_of_fst (norm_le_one hone.le hneg.le) hone
  · exact norm_eq_one_of_fst (norm_le_one hone.le hone.le) hone

end Frame

end

end BorsukMutualDomination
