/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.DimensionTwo.Segments

/-!
# The complex of a finite presentation as a union of small simplices

The convex sets of `Triangulate.lean`, cut into simplices with at most four corners.

* The edges of the triangles of the letters, and the base point.
* For every segment `f` of the boundary of a square the triangle with the corners `0`, `f.1`, `f.2`
  in the flat disc.
* For every such segment the join with the edge that the boundary word runs along.  This is a
  tetrahedron, or a triangle if the word rests at the base point.

`Frame.nonempty_homotopyEquiv`: the complex is homotopy equivalent to the union of these cells.
`Frame.exists_vert`: for every point of the union one corner lies in all cells through this point.
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination

open BorsukMutualDomination.Construction BorsukMutualDomination.Construction.Triangulate
open ContinuousMap
open scoped unitInterval

noncomputable section

/-! ## Triangles in the disc -/

section Cone

/-- The triangle with the corners `0`, `f.1`, `f.2`. -/
def cone (f : (ℝ × ℝ) × (ℝ × ℝ)) : Set (ℝ × ℝ) := convexJoin ℝ {0} (segment ℝ f.1 f.2)

variable {f : (ℝ × ℝ) × (ℝ × ℝ)} {p : ℝ × ℝ}

theorem mem_cone : p ∈ cone f ↔
    ∃ (t : ℝ) (d : ℝ × ℝ), 0 ≤ t ∧ t ≤ 1 ∧ d ∈ segment ℝ f.1 f.2 ∧ p = t • d := by
  rw [cone, mem_convexJoin]
  constructor
  · rintro ⟨a, ha, d, hd, α, β, hα, hβ, hαβ, rfl⟩
    have ha' : a = 0 := ha
    exact ⟨β, d, hβ, by linarith, hd, by rw [ha', smul_zero, zero_add]⟩
  · rintro ⟨t, d, h0, h1, hd, rfl⟩
    exact ⟨0, rfl, d, hd, 1 - t, t, by linarith, h0, by ring, by rw [smul_zero, zero_add]⟩

theorem segment_subset_cone (h : p ∈ segment ℝ f.1 f.2) : p ∈ cone f :=
  mem_cone.mpr ⟨1, p, zero_le_one, le_rfl, h, (one_smul ℝ p).symm⟩

theorem zero_mem_cone : (0 : ℝ × ℝ) ∈ cone f :=
  mem_cone.mpr ⟨0, f.1, le_rfl, zero_le_one, left_mem_segment ℝ _ _, (zero_smul ℝ f.1).symm⟩

/-- The points of the triangle on the boundary of the square. -/
theorem mem_segment_of_mem_cone (hf : ∀ z ∈ segment ℝ f.1 f.2, ‖z‖ = 1) (h : p ∈ cone f)
    (hp : ‖p‖ = 1) : p ∈ segment ℝ f.1 f.2 := by
  obtain ⟨t, d, h0, -, hd, rfl⟩ := mem_cone.mp h
  rw [norm_smul, hf d hd, mul_one, Real.norm_of_nonneg h0] at hp
  rwa [hp, one_smul]

theorem norm_le_one_of_mem_cone (hf : ∀ z ∈ segment ℝ f.1 f.2, ‖z‖ = 1) (h : p ∈ cone f) :
    ‖p‖ ≤ 1 := by
  obtain ⟨t, d, h0, h1, hd, rfl⟩ := mem_cone.mp h
  rwa [norm_smul, hf d hd, mul_one, Real.norm_of_nonneg h0]

theorem isCompact_segment' {T : Type*} [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]
    [ContinuousAdd T] [ContinuousSMul ℝ T] (a b : T) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

theorem isCompact_cone : IsCompact (cone f) :=
  isCompact_convexJoin isCompact_singleton (isCompact_segment' _ _)

theorem convex_cone : Convex ℝ (cone f) := (convex_singleton 0).convexJoin (convex_segment _ _)

end Cone

/-! ## Points of the ambient space -/

section Points

variable {S R : Type}

theorem mem_edge {Q : Set (S → ℝ × ℝ)} {z : Ambient S R} : z ∈ edge R Q ↔ ∃ x ∈ Q, z = (x, 0) := by
  constructor
  · rintro ⟨hx, hk⟩
    exact ⟨z.1, hx, Prod.ext rfl hk⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩

theorem flat_mem_edge {a : (S → ℝ × ℝ) × (S → ℝ × ℝ)} {x : S → ℝ × ℝ} :
    ((x, 0) : Ambient S R) ∈ edge R (segment ℝ a.1 a.2) ↔ x ∈ segment ℝ a.1 a.2 := by
  rw [mem_edge]
  constructor
  · rintro ⟨y, hy, h⟩
    rwa [show x = y from congrArg Prod.fst h]
  · exact fun h ↦ ⟨x, h, rfl⟩

variable [DecidableEq R]

theorem mem_plate {r : R} {D : Set (ℝ × ℝ)} {z : Ambient S R} :
    z ∈ plate S r D ↔ ∃ p ∈ D, z = join r 0 0 p := by
  constructor
  · intro hz
    obtain ⟨x, k⟩ := z
    obtain ⟨hx, ⟨a, p⟩, ⟨ha, hp⟩, hk⟩ := hz
    have hx' : x = 0 := hx
    have ha' : a = 1 := ha
    have hk' : (Pi.single r (a, p) : R → ℝ × (ℝ × ℝ)) = k := hk
    refine ⟨p, hp, ?_⟩
    rw [join_zero, hx', ← hk', ha']
  · rintro ⟨p, hp, rfl⟩
    rw [join_zero]
    exact ⟨rfl, (1, p), ⟨rfl, hp⟩, rfl⟩

/-- Off the wedge the place, the height and the direction of a point of a join are determined. -/
theorem join_inj {r r' : R} {s s' : ℝ} {x x' : S → ℝ × ℝ} {p p' : ℝ × ℝ}
    (h : join r s x p = join r' s' x' p') (hs : s < 1) : r = r' ∧ s = s' ∧ p = p' := by
  have h1 : (Pi.single r (1 - s, (1 - s) • p) : R → ℝ × (ℝ × ℝ)) r =
      (Pi.single r' (1 - s', (1 - s') • p') : R → ℝ × (ℝ × ℝ)) r :=
    congrArg (fun z : Ambient S R ↦ z.2 r) h
  rw [single_same] at h1
  by_cases hr : r = r'
  · subst hr
    rw [single_same] at h1
    have h2 : 1 - s = 1 - s' := congrArg Prod.fst h1
    have h3 : (1 - s) • p = (1 - s') • p' := congrArg Prod.snd h1
    rw [← h2] at h3
    exact ⟨rfl, by linarith, smul_right_injective (ℝ × ℝ) (by linarith : (0 : ℝ) < 1 - s).ne' h3⟩
  · rw [single_ne hr] at h1
    have h2 : 1 - s = 0 := congrArg Prod.fst h1
    linarith

/-- The points of a join on the wedge. -/
theorem join_eq_flat {r : R} {s : ℝ} {x y : S → ℝ × ℝ} {p : ℝ × ℝ}
    (h : join r s x p = ((y, 0) : Ambient S R)) : s = 1 ∧ x = y := by
  have h1 : (Pi.single r (1 - s, (1 - s) • p) : R → ℝ × (ℝ × ℝ)) r = 0 :=
    congrArg (fun z : Ambient S R ↦ z.2 r) h
  rw [single_same] at h1
  have h2 : 1 - s = 0 := congrArg Prod.fst h1
  have hs : s = 1 := by linarith
  rw [hs, join_one] at h
  exact ⟨hs, congrArg Prod.fst h⟩

theorem join_zero_eq (r : R) (x y : S → ℝ × ℝ) (p : ℝ × ℝ) : join r 0 x p = join r 0 y p := by
  rw [join_zero, join_zero]

theorem flat_notMem_plate {r : R} {D : Set (ℝ × ℝ)} {x : S → ℝ × ℝ} :
    ((x, 0) : Ambient S R) ∉ plate S r D := by
  rw [mem_plate]
  rintro ⟨p, -, h⟩
  exact zero_ne_one (join_eq_flat h.symm).1

theorem join_notMem_edge {r : R} {Q : Set (S → ℝ × ℝ)} {s : ℝ} (hs : s < 1) {x : S → ℝ × ℝ}
    {p : ℝ × ℝ} : join r s x p ∉ edge R Q := by
  rw [mem_edge]
  rintro ⟨y, -, h⟩
  exact hs.ne (join_eq_flat h).1

theorem join_mem_plate {r r' : R} {D : Set (ℝ × ℝ)} {s : ℝ} (hs : s < 1) {x : S → ℝ × ℝ}
    {p : ℝ × ℝ} (h : join r s x p ∈ plate S r' D) : r = r' ∧ s = 0 ∧ p ∈ D := by
  obtain ⟨p', hp', h'⟩ := mem_plate.mp h
  obtain ⟨h1, h2, h3⟩ := join_inj h' hs
  exact ⟨h1, h2, by rwa [h3]⟩

theorem disc_mem_plate {r : R} {D : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hp : p ∈ D) :
    (join r 0 0 p : Ambient S R) ∈ plate S r D := mem_plate.mpr ⟨p, hp, rfl⟩

end Points

/-! ## The cells -/

namespace Frame

variable {S R : Type} [DecidableEq S] [DecidableEq R] {rel : R → List (S × Bool)} (F : Frame rel)

/-- The join of the segment `f` of the square of `r` with the edge that the word runs along. -/
def joint (r : R) (f : (ℝ × ℝ) × (ℝ × ℝ)) : Set (Ambient S R) :=
  convexJoin ℝ (edge R (segment ℝ (F.lab r f).1 (F.lab r f).2)) (plate S r (segment ℝ f.1 f.2))

/-- All cells. -/
def cells : Set (Set (Ambient S R)) :=
  {q | (∃ a ∈ labels S, q = edge R (segment ℝ a.1 a.2)) ∨
    (∃ r, ∃ f ∈ F.G r, q = plate S r (cone f)) ∨ ∃ r, ∃ f ∈ F.G r, q = F.joint r f}

/-- The corners of the cells. -/
def verts : Set (Ambient S R) :=
  {z | (∃ v ∈ loopVerts S, z = (v, 0)) ∨ ∃ r, ∃ v ∈ insert 0 (F.V r), z = join r 0 0 v}

variable {F}

theorem mem_joint {r : R} {f : (ℝ × ℝ) × (ℝ × ℝ)} {z : Ambient S R} : z ∈ F.joint r f ↔
    ∃ s x p, 0 ≤ s ∧ s ≤ 1 ∧ x ∈ segment ℝ (F.lab r f).1 (F.lab r f).2 ∧ p ∈ segment ℝ f.1 f.2 ∧
      z = join r s x p := mem_convexJoin_plate

/-! ### Which corners lie in which cells -/

theorem flat_mem_joint {r : R} {f : (ℝ × ℝ) × (ℝ × ℝ)} {x : S → ℝ × ℝ} :
    ((x, 0) : Ambient S R) ∈ F.joint r f ↔ x ∈ segment ℝ (F.lab r f).1 (F.lab r f).2 := by
  rw [mem_joint]
  constructor
  · rintro ⟨s, y, p, -, -, hy, -, h⟩
    rwa [← (join_eq_flat h.symm).2]
  · exact fun h ↦ ⟨1, x, f.1, zero_le_one, le_rfl, h, left_mem_segment ℝ _ _,
      (join_one r x f.1).symm⟩

theorem join_mem_joint {r r' : R} {f : (ℝ × ℝ) × (ℝ × ℝ)} {s : ℝ} (hs : s < 1) {x : S → ℝ × ℝ}
    {p : ℝ × ℝ} (h : join r s x p ∈ F.joint r' f) : r = r' ∧ p ∈ segment ℝ f.1 f.2 := by
  obtain ⟨s', x', p', -, -, -, hp', h'⟩ := mem_joint.mp h
  obtain ⟨h1, -, h3⟩ := join_inj h' hs
  exact ⟨h1, by rwa [h3]⟩

theorem disc_mem_joint {r : R} {f : (ℝ × ℝ) × (ℝ × ℝ)} {p : ℝ × ℝ} (hp : p ∈ segment ℝ f.1 f.2) :
    (join r 0 0 p : Ambient S R) ∈ F.joint r f :=
  mem_joint.mpr ⟨0, (F.lab r f).1, p, le_rfl, zero_le_one, left_mem_segment ℝ _ _, hp,
    join_zero_eq r _ _ p⟩

/-- The corners in a flat cell. -/
theorem vert_edge {a : (S → ℝ × ℝ) × (S → ℝ × ℝ)} (ha : a ∈ labels S) {z : Ambient S R}
    (hz : z ∈ F.verts) (h : z ∈ edge R (segment ℝ a.1 a.2)) : z = (a.1, 0) ∨ z = (a.2, 0) := by
  rcases hz with ⟨v, hv, rfl⟩ | ⟨r, v, -, rfl⟩
  · have hva := flat_mem_edge.mp h
    rcases ha with rfl | ha
    · have hva' : v ∈ segment ℝ (0 : S → ℝ × ℝ) 0 := hva
      rw [segment_same] at hva'
      have hv0 : v = 0 := hva'
      exact Or.inl (by rw [hv0])
    · exact (isGraph_loop.end_of_mem a ha v hv hva).imp (fun h ↦ by rw [h]) fun h ↦ by rw [h]
  · exact absurd h (join_notMem_edge zero_lt_one)

/-- The corners in a triangle of the disc. -/
theorem vert_plate {r : R} {f : (ℝ × ℝ) × (ℝ × ℝ)} (hf : f ∈ F.G r) {z : Ambient S R}
    (hz : z ∈ F.verts) (h : z ∈ plate S r (cone f)) :
    z = join r 0 0 0 ∨ z = join r 0 0 f.1 ∨ z = join r 0 0 f.2 := by
  rcases hz with ⟨v, -, rfl⟩ | ⟨r', v, hv, rfl⟩
  · exact absurd h flat_notMem_plate
  · obtain ⟨rfl, -, hvf⟩ := join_mem_plate zero_lt_one h
    rcases hv with rfl | hv
    · exact Or.inl rfl
    · have h1 := mem_segment_of_mem_cone (F.norm_eq r' f hf) hvf (F.norm_V r' v hv)
      exact Or.inr (((F.isGraph r').end_of_mem f hf v hv h1).imp (fun h ↦ by rw [h])
        fun h ↦ by rw [h])

/-- The corners in a join. -/
theorem vert_joint {r : R} {f : (ℝ × ℝ) × (ℝ × ℝ)} (hf : f ∈ F.G r) {z : Ambient S R}
    (hz : z ∈ F.verts) (h : z ∈ F.joint r f) :
    z = join r 0 0 f.1 ∨ z = join r 0 0 f.2 ∨ z = ((F.lab r f).1, 0) ∨ z = ((F.lab r f).2, 0) := by
  have hz' := hz
  rcases hz with ⟨v, -, rfl⟩ | ⟨r', v, hv, rfl⟩
  · exact Or.inr (Or.inr (vert_edge (F.lab_mem r f hf) hz'
      (flat_mem_edge.mpr (flat_mem_joint.mp h))))
  · obtain ⟨rfl, hvf⟩ := join_mem_joint zero_lt_one h
    rcases hv with rfl | hv
    · have h1 := F.norm_eq r' f hf 0 hvf
      rw [norm_zero] at h1
      exact absurd h1 zero_ne_one
    · rcases (F.isGraph r').end_of_mem f hf v hv hvf with h1 | h1
      · exact Or.inl (by rw [h1])
      · exact Or.inr (Or.inl (by rw [h1]))

variable (F)

/-! ### A corner for every point -/

/-- For every point of the wedge one corner lies in all cells through this point. -/
theorem exists_vert_flat {a : (S → ℝ × ℝ) × (S → ℝ × ℝ)} (ha : a ∈ labels S) {x : S → ℝ × ℝ}
    (hx : x ∈ segment ℝ a.1 a.2) :
    ∃ w ∈ F.verts, ∀ q ∈ F.cells, ((x, 0) : Ambient S R) ∈ q → w ∈ q := by
  obtain ⟨v, hv, hvf⟩ := exists_loopVert ha hx
  refine ⟨(v, 0), Or.inl ⟨v, hv, rfl⟩, ?_⟩
  rintro q (⟨b, hb, rfl⟩ | ⟨r, f, -, rfl⟩ | ⟨r, f, hf, rfl⟩) hxq
  · exact flat_mem_edge.mpr (hvf b hb (flat_mem_edge.mp hxq))
  · exact absurd hxq flat_notMem_plate
  · exact flat_mem_joint.mpr (hvf _ (F.lab_mem r f hf) (flat_mem_joint.mp hxq))

/-- The same for the points over the boundary of a square. -/
theorem exists_vert_join {r : R} {f : (ℝ × ℝ) × (ℝ × ℝ)} (hf : f ∈ F.G r) {s : ℝ} (hs : s < 1)
    (x : S → ℝ × ℝ) {p : ℝ × ℝ} (hp : p ∈ segment ℝ f.1 f.2) :
    ∃ w ∈ F.verts, ∀ q ∈ F.cells, join r s x p ∈ q → w ∈ q := by
  obtain ⟨v, hv, hvf⟩ := (F.isGraph r).exists_vertex hf hp
  refine ⟨join r 0 0 v, Or.inr ⟨r, v, Or.inr hv, rfl⟩, ?_⟩
  rintro q (⟨b, -, rfl⟩ | ⟨r', g, hg, rfl⟩ | ⟨r', g, hg, rfl⟩) hxq
  · exact absurd hxq (join_notMem_edge hs)
  · obtain ⟨rfl, -, hpg⟩ := join_mem_plate hs hxq
    have h1 := mem_segment_of_mem_cone (F.norm_eq r g hg) hpg (F.norm_eq r f hf p hp)
    exact disc_mem_plate (segment_subset_cone (hvf g hg h1))
  · obtain ⟨rfl, hpg⟩ := join_mem_joint hs hxq
    exact disc_mem_joint (hvf g hg hpg)

/-- **For every point of the union one corner lies in all cells through this point.** -/
theorem exists_vert {z : Ambient S R} (hz : z ∈ ⋃₀ F.cells) :
    ∃ w ∈ F.verts, ∀ q ∈ F.cells, z ∈ q → w ∈ q := by
  obtain ⟨q, ⟨a, ha, rfl⟩ | ⟨r, f, hf, rfl⟩ | ⟨r, f, hf, rfl⟩, hzq⟩ := hz
  · obtain ⟨x, hx, rfl⟩ := mem_edge.mp hzq
    exact F.exists_vert_flat ha hx
  · obtain ⟨p, hp, rfl⟩ := mem_plate.mp hzq
    by_cases h1 : ‖p‖ = 1
    · exact F.exists_vert_join hf zero_lt_one 0 (mem_segment_of_mem_cone (F.norm_eq r f hf) hp h1)
    · refine ⟨join r 0 0 0, Or.inr ⟨r, 0, Or.inl rfl, rfl⟩, ?_⟩
      rintro q (⟨b, -, rfl⟩ | ⟨r', g, hg, rfl⟩ | ⟨r', g, hg, rfl⟩) hxq
      · exact absurd hxq (join_notMem_edge zero_lt_one)
      · obtain ⟨rfl, -, -⟩ := join_mem_plate zero_lt_one hxq
        exact disc_mem_plate zero_mem_cone
      · obtain ⟨rfl, hpg⟩ := join_mem_joint zero_lt_one hxq
        exact absurd (F.norm_eq r g hg p hpg) h1
  · obtain ⟨s, x, p, -, h1, hx, hp, rfl⟩ := mem_joint.mp hzq
    rcases h1.lt_or_eq with hs | rfl
    · exact F.exists_vert_join hf hs x hp
    · rw [join_one]
      exact F.exists_vert_flat (F.lab_mem r f hf) hx

/-- Every corner lies in a cell. -/
theorem exists_cell {w : Ambient S R} (hw : w ∈ F.verts) : ∃ q ∈ F.cells, w ∈ q := by
  rcases hw with ⟨v, hv, rfl⟩ | ⟨r, v, hv, rfl⟩
  · obtain ⟨a, ha, hva⟩ := exists_label_of_loopVert hv
    exact ⟨_, Or.inl ⟨a, ha, rfl⟩, flat_mem_edge.mpr hva⟩
  · rcases hv with rfl | hv
    · obtain ⟨f, hf, -⟩ := F.cover r (1, 1) (norm_eq_one_of_fst (norm_le_one abs_one.le abs_one.le)
        abs_one)
      exact ⟨_, Or.inr (Or.inl ⟨r, f, hf, rfl⟩), disc_mem_plate zero_mem_cone⟩
    · obtain ⟨f, hf, hvf⟩ := F.cover r v (F.norm_V r v hv)
      exact ⟨_, Or.inr (Or.inl ⟨r, f, hf, rfl⟩), disc_mem_plate (segment_subset_cone hvf)⟩

/-! ### Finitely many compact convex cells -/

theorem finite_cells [Finite S] [Finite R] : F.cells.Finite := by
  have h1 := (finite_labels (S := S)).image fun a ↦ edge R (segment ℝ a.1 a.2)
  have h2 := Set.finite_iUnion fun r ↦ (F.finite_G r).image fun f ↦ plate S r (cone f)
  have h3 := Set.finite_iUnion fun r ↦ (F.finite_G r).image fun f ↦ F.joint r f
  refine (h1.union (h2.union h3)).subset ?_
  rintro q (⟨a, ha, rfl⟩ | ⟨r, f, hf, rfl⟩ | ⟨r, f, hf, rfl⟩)
  · exact Or.inl ⟨a, ha, rfl⟩
  · exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨r, f, hf, rfl⟩))
  · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨r, f, hf, rfl⟩))

theorem finite_verts [Finite S] [Finite R] : F.verts.Finite := by
  have h1 := (finite_loopVerts (S := S)).image fun v ↦ ((v, 0) : Ambient S R)
  have h2 := Set.finite_iUnion fun r ↦ ((F.finite_V r).insert 0).image
    fun v ↦ (join r 0 0 v : Ambient S R)
  refine (h1.union h2).subset ?_
  rintro z (⟨v, hv, rfl⟩ | ⟨r, v, hv, rfl⟩)
  · exact Or.inl ⟨v, hv, rfl⟩
  · exact Or.inr (Set.mem_iUnion.mpr ⟨r, v, hv, rfl⟩)

/-- A join is compact: it is the image of a compact set under `join`. -/
theorem isCompact_joint (r : R) (f : (ℝ × ℝ) × (ℝ × ℝ)) : IsCompact (F.joint r f) := by
  have hs : Continuous fun q : ℝ × (S → ℝ × ℝ) × (ℝ × ℝ) ↦ q.1 := continuous_fst
  have hx : Continuous fun q : ℝ × (S → ℝ × ℝ) × (ℝ × ℝ) ↦ q.2.1 :=
    continuous_fst.comp continuous_snd
  have hp : Continuous fun q : ℝ × (S → ℝ × ℝ) × (ℝ × ℝ) ↦ q.2.2 :=
    continuous_snd.comp continuous_snd
  have h1 : Continuous fun q : ℝ × (S → ℝ × ℝ) × (ℝ × ℝ) ↦ 1 - q.1 := continuous_const.sub hs
  have h2 : Continuous fun q : ℝ × (S → ℝ × ℝ) × (ℝ × ℝ) ↦
      (join r q.1 q.2.1 q.2.2 : Ambient S R) :=
    (hs.smul hx).prodMk ((continuous_single (A := fun _ : R ↦ ℝ × (ℝ × ℝ)) r).comp
      (h1.prodMk (h1.smul hp)))
  have h3 : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ segment ℝ (F.lab r f).1 (F.lab r f).2 ×ˢ
      segment ℝ f.1 f.2) :=
    isCompact_Icc.prod ((isCompact_segment' (F.lab r f).1 (F.lab r f).2).prod
      (isCompact_segment' f.1 f.2))
  have h4 : (fun q : ℝ × (S → ℝ × ℝ) × (ℝ × ℝ) ↦ (join r q.1 q.2.1 q.2.2 : Ambient S R)) ''
      (Set.Icc (0 : ℝ) 1 ×ˢ segment ℝ (F.lab r f).1 (F.lab r f).2 ×ˢ segment ℝ f.1 f.2) =
        F.joint r f := by
    ext z
    rw [mem_joint]
    constructor
    · rintro ⟨⟨s, x, p⟩, ⟨⟨h5, h6⟩, h7, h8⟩, rfl⟩
      exact ⟨s, x, p, h5, h6, h7, h8, rfl⟩
    · rintro ⟨s, x, p, h5, h6, h7, h8, rfl⟩
      exact ⟨(s, x, p), ⟨⟨h5, h6⟩, h7, h8⟩, rfl⟩
  rw [← h4]
  exact h3.image h2

theorem isCompact_convex {q : Set (Ambient S R)} (hq : q ∈ F.cells) :
    IsCompact q ∧ Convex ℝ q := by
  have h1 : ∀ a : (S → ℝ × ℝ) × (S → ℝ × ℝ), IsCompact (edge R (segment ℝ a.1 a.2)) ∧
      Convex ℝ (edge R (segment ℝ a.1 a.2)) := fun a ↦
    ⟨(isCompact_segment' _ _).prod isCompact_singleton,
      (convex_segment _ _).prod (convex_singleton _)⟩
  rcases hq with ⟨a, -, rfl⟩ | ⟨r, f, -, rfl⟩ | ⟨r, f, -, rfl⟩
  · exact h1 a
  · exact ⟨isCompact_plate r isCompact_cone, convex_plate r convex_cone⟩
  · exact ⟨F.isCompact_joint r f,
      (h1 (F.lab r f)).2.convexJoin (convex_plate r (convex_segment _ _))⟩

theorem nonempty_of_mem_cells {q : Set (Ambient S R)} (hq : q ∈ F.cells) : q.Nonempty := by
  rcases hq with ⟨a, -, rfl⟩ | ⟨r, f, -, rfl⟩ | ⟨r, f, -, rfl⟩
  · exact ⟨(a.1, 0), flat_mem_edge.mpr (left_mem_segment ℝ _ _)⟩
  · exact ⟨join r 0 0 0, disc_mem_plate zero_mem_cone⟩
  · exact ⟨join r 0 0 f.1, disc_mem_joint (left_mem_segment ℝ _ _)⟩

/-! ### The retraction onto the complex -/

/-- The wedge lies in the union of the edges. -/
theorem exists_edge_of_wedge (w : Wedge S) : ∃ a ∈ labels S, wedgeEmb w ∈ segment ℝ a.1 a.2 := by
  rcases wedge_cases w with rfl | ⟨s, t, rfl, -, -⟩
  · exact ⟨_, zero_mem_labels, left_mem_segment ℝ _ _⟩
  · have hB := isGrid_triLoop s
    obtain ⟨c, -, d, -, -, hgap, h1, h2⟩ :=
      exists_gap hB.finite hB.zero_mem hB.one_mem t.2.1 t.2.2
    obtain ⟨a, ha, hm⟩ := hB.maps c d hgap
    exact ⟨a, ha, hm t h1 h2⟩

theorem flat_mem_range {x : S → ℝ × ℝ} (hx : x ∈ Set.range (wedgeEmb (S := S))) :
    ((x, 0) : Ambient S R) ∈ Set.range (emb rel) := by
  obtain ⟨w, rfl⟩ := hx
  exact ⟨PC.skel rel w, emb_skel rel w⟩

/-- The complex lies in the union. -/
theorem emb_mem (P : PC rel) : emb rel P ∈ ⋃₀ F.cells := by
  rcases pc_cases rel P with ⟨w, rfl⟩ | ⟨r, u, t, rfl, hv⟩
  · obtain ⟨a, ha, hw⟩ := exists_edge_of_wedge w
    rw [emb_skel]
    exact ⟨_, Or.inl ⟨a, ha, rfl⟩, flat_mem_edge.mpr hw⟩
  · have h1 := half_le_rad (sq u t)
    have h2 := rad_le_one hv.le
    have hg := good_rad (sq u t)
    have hs0 : 0 ≤ 2 * rad (sq u t) - 1 := by linarith
    have hs1 : 2 * rad (sq u t) - 1 ≤ 1 := by linarith
    rw [emb_disc, discPt]
    generalize (rad (sq u t))⁻¹ • sq u t = p at hg ⊢
    generalize 2 * rad (sq u t) - 1 = s at hg hs0 hs1 ⊢
    by_cases hp : ‖p‖ = 1
    · obtain ⟨f, hf, hpf⟩ := F.cover r p hp
      exact ⟨_, Or.inr (Or.inr ⟨r, f, hf, rfl⟩),
        mem_joint.mpr ⟨s, _, p, hs0, hs1, F.bdry_mem r f hf p hpf, hpf, rfl⟩⟩
    · rcases hg with ⟨hs, hp1⟩ | hp1
      · -- the point lies in the triangle over the direction of `p`
        obtain ⟨f, hf, t, d, h3, h4, hd, hpd⟩ : ∃ f ∈ F.G r, ∃ (t : ℝ) (d : ℝ × ℝ), 0 ≤ t ∧
            t ≤ 1 ∧ d ∈ segment ℝ f.1 f.2 ∧ p = t • d := by
          by_cases hp0 : p = 0
          · obtain ⟨f, hf, h3⟩ := F.cover r (1, 1)
              (norm_eq_one_of_fst (norm_le_one abs_one.le abs_one.le) abs_one)
            exact ⟨f, hf, 0, _, le_rfl, zero_le_one, h3, by rw [hp0, zero_smul]⟩
          · have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp0
            obtain ⟨f, hf, h3⟩ := F.cover r (‖p‖⁻¹ • p) (by
              rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
            exact ⟨f, hf, ‖p‖, _, norm_nonneg p, hp1, h3, by rw [smul_inv_smul₀ hn]⟩
        refine ⟨_, Or.inr (Or.inl ⟨r, f, hf, rfl⟩), mem_plate.mpr
          ⟨p, mem_cone.mpr ⟨t, d, h3, h4, hd, hpd⟩, ?_⟩⟩
        rw [hs]
        exact join_zero_eq r _ _ p
      · exact absurd hp1 hp

/-- A point of a cell and its image under the retraction lie in one cell. -/
theorem retr_mem [Fintype R] {q : Set (Ambient S R)} (hq : q ∈ F.cells) {z : Ambient S R}
    (hz : z ∈ q) : retr rel z ∈ q ∧ retr rel z ∈ Set.range (emb rel) := by
  rcases hq with ⟨a, ha, rfl⟩ | ⟨r, f, hf, rfl⟩ | ⟨r, f, hf, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := mem_edge.mp hz
    rw [retr_wedge]
    exact ⟨hz, flat_mem_range (segment_subset_range ha hx)⟩
  · obtain ⟨p, hp, rfl⟩ := mem_plate.mp hz
    have h1 : retr rel (join r 0 0 p) = join r 0 (bdry rel r p) p := by
      rw [retr_join_low rel r (s := 0) (by norm_num), mul_zero]
    rw [h1]
    refine ⟨?_, join_mem_range rel r le_rfl zero_le_one
      (Or.inl ⟨rfl, norm_le_one_of_mem_cone (F.norm_eq r f hf) hp⟩)⟩
    rw [join_zero_eq r (bdry rel r p) 0 p]
    exact hz
  · obtain ⟨s, x, p, h0, -, hx, hp, rfl⟩ := mem_joint.mp hz
    have hb := F.bdry_mem r f hf p hp
    rcases le_total s (1 / 2) with hs | hs
    · rw [retr_join_low rel r hs]
      exact ⟨mem_joint.mpr ⟨2 * s, _, p, by linarith, by linarith, hb, hp, rfl⟩,
        join_mem_range rel r (by linarith) (by linarith) (Or.inr (F.norm_eq r f hf p hp))⟩
    · obtain ⟨τ, hτ⟩ := retr_join_high rel r hs x p
      have hy := segment_mem_of_convex (convex_segment (F.lab r f).1 (F.lab r f).2) hx hb τ
      rw [hτ]
      exact ⟨flat_mem_joint.mpr hy,
        flat_mem_range (segment_subset_range (F.lab_mem r f hf) hy)⟩

/-- From a point of the complex the straight line to its image stays in the complex. -/
theorem line_mem_range [Fintype R] (rel : R → List (S × Bool)) (P : PC rel) (τ : I) :
    (1 - (τ : ℝ)) • emb rel P + (τ : ℝ) • retr rel (emb rel P) ∈ Set.range (emb rel) := by
  have hτ0 : 0 ≤ (τ : ℝ) := τ.2.1
  have hτ1 : 0 ≤ 1 - (τ : ℝ) := sub_nonneg.mpr τ.2.2
  rcases pc_cases rel P with ⟨w, rfl⟩ | ⟨r, u, t, rfl, hv⟩
  · rw [emb_skel, retr_wedge, ← add_smul, sub_add_cancel, one_smul]
    exact ⟨PC.skel rel w, rfl⟩
  · have h1 := half_le_rad (sq u t)
    have h2 := rad_le_one hv.le
    have hg := good_rad (sq u t)
    have hs0 : 0 ≤ 2 * rad (sq u t) - 1 := by linarith
    have hs1 : 2 * rad (sq u t) - 1 ≤ 1 := by linarith
    rw [emb_disc, discPt]
    generalize (rad (sq u t))⁻¹ • sq u t = p at hg ⊢
    generalize 2 * rad (sq u t) - 1 = s at hg hs0 hs1 ⊢
    rcases le_total s (1 / 2) with hs | hs
    · rw [retr_join_low rel r hs, join_segment]
      have h3 : (1 - (τ : ℝ)) * s + τ * (2 * s) = (1 + τ) * s := by ring
      rw [h3]
      refine join_mem_range rel r (mul_nonneg (by linarith) hs0) ?_ ?_
      · calc (1 + (τ : ℝ)) * s ≤ 2 * (1 / 2) :=
              mul_le_mul (by linarith) hs hs0 (by norm_num)
          _ = 1 := by norm_num
      · rcases hg with ⟨h4, hp⟩ | hp
        · exact Or.inl ⟨by rw [h4, mul_zero], hp⟩
        · exact Or.inr hp
    · have hp : ‖p‖ = 1 := by
        rcases hg with ⟨h4, -⟩ | hp
        · linarith
        · exact hp
      obtain ⟨c, hc⟩ := retr_join_high rel r hs (bdry rel r p) p
      have h3 : (1 - (c : ℝ)) • bdry rel r p + (c : ℝ) • bdry rel r p = bdry rel r p := by
        rw [← add_smul, sub_add_cancel, one_smul]
      rw [hc, h3, ← join_one r (bdry rel r p) p, join_segment]
      refine join_mem_range rel r ?_ ?_ (Or.inr hp)
      · exact add_nonneg (mul_nonneg hτ1 hs0) (mul_nonneg hτ0 zero_le_one)
      · have h4 : (1 - (τ : ℝ)) * s ≤ (1 - (τ : ℝ)) * 1 := mul_le_mul_of_nonneg_left hs1 hτ1
        linarith

/-- **The complex of a finite presentation is homotopy equivalent to the union of the cells.** -/
theorem nonempty_homotopyEquiv [Fintype S] [Fintype R] :
    Nonempty (PC rel ≃ₕ (⋃₀ F.cells : Set (Ambient S R))) :=
  nonempty_homotopyEquiv_of_retract (A := ⋃₀ F.cells) (emb rel) (emb_injective rel)
    (fun P ↦ F.emb_mem P) (retr rel)
    (fun _ ⟨_, hq, hz⟩ ↦ (F.retr_mem hq hz).2)
    (fun _ ⟨q, hq, hz⟩ τ ↦
      ⟨q, hq, segment_mem_of_convex (F.isCompact_convex hq).2 hz (F.retr_mem hq hz).1 τ⟩)
    (line_mem_range rel)

end Frame

end

end BorsukMutualDomination
