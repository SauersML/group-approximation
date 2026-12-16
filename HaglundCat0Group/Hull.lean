/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HaglundCat0Group.Comparison
import Mathlib.Tactic

/-!
# The tree spanned by a set with the four-point condition

Let `V` be a set with a pseudometric that satisfies the four-point condition, for example the
vertices of a tree. A point of the tree is described by its distances to the elements of `V`: the
point at distance `s` from `v` on the segment from `v` to `w` is the function

`seg v w s : x ↦ max (d(v, x) - s) (d(w, x) - (d(v, w) - s))`.

`Hull V` is the set of these functions with the supremum metric. It is geodesic and satisfies the
four-point condition, so it is a CAT(0) space. Isometries of `V` act on it.
-/

@[expose] public section

set_option autoImplicit false

namespace HaglundCat0Group

/-- The four-point condition as a class. -/
class TreeLike (V : Type*) [PseudoMetricSpace V] : Prop where
  /-- The four-point condition. -/
  fourPoint : FourPoint V

variable {V : Type*} [PseudoMetricSpace V]

/-- The distances from the point at distance `s` from `v` on the segment from `v` to `w`. -/
noncomputable def seg (v w : V) (s : ℝ) : V → ℝ :=
  fun x => max (dist v x - s) (dist w x - (dist v w - s))

theorem seg_left (v w : V) {s : ℝ} (h0 : 0 ≤ s) : seg v w s v = s := by
  rw [seg, dist_self, dist_comm w v, max_eq_right (by linarith)]
  ring

theorem seg_right (v w : V) {s : ℝ} (h1 : s ≤ dist v w) : seg v w s w = dist v w - s := by
  rw [seg, dist_self, max_eq_left (by linarith)]

theorem seg_congr {v v' w w' : V} (hv : dist v v' = 0) (hw : dist w w' = 0) (s : ℝ) :
    seg v w s = seg v' w' s := by
  have h1 : ∀ x, dist v x = dist v' x := fun x => by
    have a := dist_triangle v v' x
    have b := dist_triangle v' v x
    rw [dist_comm v' v] at b
    linarith
  have h2 : ∀ x, dist w x = dist w' x := fun x => by
    have a := dist_triangle w w' x
    have b := dist_triangle w' w x
    rw [dist_comm w' w] at b
    linarith
  funext x
  rw [seg, seg, h1 x, h2 x, h1 w, dist_comm v' w, h2 v', dist_comm w' v']

variable (V) in
/-- The points of the tree spanned by `V`. -/
@[ext] structure Hull where
  /-- The distances to the elements of `V`. -/
  f : V → ℝ
  /-- The point lies on some segment. -/
  isSeg : ∃ (v w : V) (s : ℝ), 0 ≤ s ∧ s ≤ dist v w ∧ f = seg v w s

namespace Hull

/-- The point at distance `s` from `v` on the segment from `v` to `w`; the end points for `s`
outside the segment. -/
noncomputable def pt (v w : V) (s : ℝ) : Hull V :=
  ⟨seg v w (max 0 (min (dist v w) s)), v, w, _, le_max_left _ _,
    max_le dist_nonneg (min_le_left _ _), rfl⟩

theorem pt_f (v w : V) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ dist v w) : (pt v w s).f = seg v w s := by
  change seg v w (max 0 (min (dist v w) s)) = seg v w s
  rw [min_eq_right h1, max_eq_right h0]

theorem exists_pt (F : Hull V) :
    ∃ (v w : V) (s : ℝ), 0 ≤ s ∧ s ≤ dist v w ∧ F = pt v w s := by
  obtain ⟨v, w, s, h0, h1, h⟩ := F.isSeg
  exact ⟨v, w, s, h0, h1, Hull.ext (h.trans (pt_f v w h0 h1).symm)⟩

/-- A vertex as a point of the tree. -/
noncomputable def ι (v : V) : Hull V := pt v v 0

theorem ι_f (v x : V) : (ι v).f x = dist v x := by
  rw [ι, pt_f v v le_rfl dist_nonneg, seg, dist_self, sub_zero, sub_zero, sub_zero, max_self]

/-! ### Isometries of the vertices -/

theorem seg_apply_inv (e : V ≃ᵢ V) (v w : V) (s : ℝ) (x : V) :
    seg v w s (e⁻¹ x) = seg (e v) (e w) s x := by
  have h' : e (e⁻¹ x) = x := e.apply_symm_apply x
  have h : ∀ u : V, dist u (e⁻¹ x) = dist (e u) x := fun u => by
    rw [← e.dist_eq u (e⁻¹ x), h']
  rw [seg, seg, h v, h w, e.dist_eq]

/-- The map of the tree given by an isometry of the vertices. -/
noncomputable def map (e : V ≃ᵢ V) (F : Hull V) : Hull V :=
  ⟨fun x => F.f (e⁻¹ x), by
    obtain ⟨v, w, s, h0, h1, h⟩ := F.isSeg
    refine ⟨e v, e w, s, h0, by rw [e.dist_eq]; exact h1, funext fun x => ?_⟩
    rw [h, seg_apply_inv]⟩

theorem map_mul (e e' : V ≃ᵢ V) (F : Hull V) : map (e * e') F = map e (map e' F) := by
  refine Hull.ext (funext fun x => ?_)
  change F.f ((e * e')⁻¹ x) = F.f (e'⁻¹ (e⁻¹ x))
  rw [mul_inv_rev, IsometryEquiv.mul_apply]

theorem map_one (F : Hull V) : map 1 F = F := by
  refine Hull.ext (funext fun x => ?_)
  have h : (1 : V ≃ᵢ V)⁻¹ x = x := rfl
  exact congrArg F.f h

theorem map_pt (e : V ≃ᵢ V) (v w : V) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ dist v w) :
    map e (pt v w s) = pt (e v) (e w) s := by
  refine Hull.ext (funext fun x => ?_)
  change (pt v w s).f (e⁻¹ x) = _
  rw [pt_f v w h0 h1, pt_f (e v) (e w) h0 (by rw [e.dist_eq]; exact h1), seg_apply_inv]

theorem map_ι (e : V ≃ᵢ V) (v : V) : map e (ι v) = ι (e v) :=
  map_pt e v v le_rfl dist_nonneg

/-! ### The four-point condition for a point and three vertices -/

variable [TreeLike V]

theorem dist_le_add (F : Hull V) (x y : V) : dist x y ≤ F.f x + F.f y := by
  obtain ⟨v, w, s, -, -, h⟩ := F.isSeg
  rw [h]
  have a1 : dist v x - s ≤ seg v w s x := le_max_left _ _
  have a2 : dist w x - (dist v w - s) ≤ seg v w s x := le_max_right _ _
  have b1 : dist v y - s ≤ seg v w s y := le_max_left _ _
  have b2 : dist w y - (dist v w - s) ≤ seg v w s y := le_max_right _ _
  have k := TreeLike.fourPoint x y v w
  rw [dist_comm x v, dist_comm y w, dist_comm x w, dist_comm y v] at k
  rcases le_max_iff.mp k with k | k <;> linarith

theorem four (F : Hull V) (x y z : V) :
    F.f x + dist y z ≤ max (F.f y + dist x z) (F.f z + dist x y) := by
  obtain ⟨v, w, s, -, -, h⟩ := F.isSeg
  rw [h]
  have a1 : dist v y - s ≤ seg v w s y := le_max_left _ _
  have a2 : dist w y - (dist v w - s) ≤ seg v w s y := le_max_right _ _
  have b1 : dist v z - s ≤ seg v w s z := le_max_left _ _
  have b2 : dist w z - (dist v w - s) ≤ seg v w s z := le_max_right _ _
  rw [le_max_iff]
  rcases le_total (dist v x - s) (dist w x - (dist v w - s)) with c | c
  · have e : seg v w s x = dist w x - (dist v w - s) := max_eq_right c
    rw [e]
    rcases le_max_iff.mp (TreeLike.fourPoint w x y z) with k | k
    · left; linarith
    · right; linarith
  · have e : seg v w s x = dist v x - s := max_eq_left c
    rw [e]
    rcases le_max_iff.mp (TreeLike.fourPoint v x y z) with k | k
    · left; linarith
    · right; linarith

/-! ### The metric -/

theorem abs_sub_le (G : Hull V) (v w : V) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ dist v w) (x : V) :
    |(pt v w s).f x - G.f x| ≤ max (G.f v - s) (G.f w - (dist v w - s)) := by
  rw [pt_f v w h0 h1]
  have m1 : G.f v - s ≤ max (G.f v - s) (G.f w - (dist v w - s)) := le_max_left _ _
  have m2 : G.f w - (dist v w - s) ≤ max (G.f v - s) (G.f w - (dist v w - s)) := le_max_right _ _
  have a1 : dist v x - s ≤ seg v w s x := le_max_left _ _
  have a2 : dist w x - (dist v w - s) ≤ seg v w s x := le_max_right _ _
  have d1 := G.dist_le_add v x
  have d2 := G.dist_le_add w x
  rw [abs_le]
  constructor
  · have k := G.four x v w
    rw [dist_comm x w, dist_comm x v] at k
    rcases le_max_iff.mp k with k | k <;> linarith
  · rcases le_total (dist v x - s) (dist w x - (dist v w - s)) with c | c
    · have e : seg v w s x = dist w x - (dist v w - s) := max_eq_right c
      rw [e]
      linarith
    · have e : seg v w s x = dist v x - s := max_eq_left c
      rw [e]
      linarith

theorem bddAbove (F G : Hull V) : BddAbove (Set.range fun x => |F.f x - G.f x|) := by
  obtain ⟨v, w, s, h0, h1, rfl⟩ := F.exists_pt
  exact ⟨_, by rintro _ ⟨x, rfl⟩; exact abs_sub_le G v w h0 h1 x⟩

variable [Nonempty V]

noncomputable instance : MetricSpace (Hull V) where
  dist F G := ⨆ x, |F.f x - G.f x|
  dist_self F := by
    change (⨆ x, |F.f x - F.f x|) = 0
    simp only [sub_self, abs_zero, ciSup_const]
  dist_comm F G := by
    change (⨆ x, |F.f x - G.f x|) = ⨆ x, |G.f x - F.f x|
    exact congrArg iSup (funext fun x => abs_sub_comm _ _)
  dist_triangle F G K := by
    change (⨆ x, |F.f x - K.f x|) ≤ (⨆ x, |F.f x - G.f x|) + ⨆ x, |G.f x - K.f x|
    refine ciSup_le fun x => ?_
    have a := le_ciSup (bddAbove F G) x
    have b := le_ciSup (bddAbove G K) x
    have c := _root_.abs_sub_le (F.f x) (G.f x) (K.f x)
    exact c.trans (add_le_add a b)
  eq_of_dist_eq_zero := by
    intro F G h
    refine Hull.ext (funext fun x => ?_)
    have a : |F.f x - G.f x| ≤ ⨆ x, |F.f x - G.f x| := le_ciSup (bddAbove F G) x
    have h' : (⨆ x, |F.f x - G.f x|) = 0 := h
    rw [h'] at a
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm a (abs_nonneg _)))

theorem abs_sub_le_dist (F G : Hull V) (x : V) : |F.f x - G.f x| ≤ dist F G :=
  le_ciSup (bddAbove F G) x

/-- The distance to a point of a segment. -/
theorem dist_pt (G : Hull V) (v w : V) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ dist v w) :
    dist (pt v w s) G = max (G.f v - s) (G.f w - (dist v w - s)) := by
  apply le_antisymm
  · change (⨆ x, |(pt v w s).f x - G.f x|) ≤ _
    exact ciSup_le fun x => abs_sub_le G v w h0 h1 x
  · have a := abs_sub_le_dist (pt v w s) G v
    have b := abs_sub_le_dist (pt v w s) G w
    rw [pt_f v w h0 h1, seg_left v w h0] at a
    rw [pt_f v w h0 h1, seg_right v w h1] at b
    have a' := (abs_le.mp a).1
    have b' := (abs_le.mp b).1
    exact max_le (by linarith) (by linarith)

theorem dist_ι (v : V) (G : Hull V) : dist (ι v) G = G.f v := by
  rw [ι, dist_pt G v v le_rfl dist_nonneg, dist_self, sub_zero, sub_zero, sub_zero, max_self]

theorem dist_ι_ι (v w : V) : dist (ι v) (ι w) = dist v w := by
  rw [dist_ι, ι_f, dist_comm]

theorem dist_pt_pt (v w : V) {s s' : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ dist v w) (h0' : 0 ≤ s')
    (h1' : s' ≤ dist v w) : dist (pt v w s) (pt v w s') = |s - s'| := by
  rw [dist_pt _ v w h0 h1, pt_f v w h0' h1', seg_left v w h0', seg_right v w h1',
    show dist v w - s' - (dist v w - s) = s - s' by ring, max_comm, show s' - s = -(s - s') by ring]
  rfl

/-! ### The four-point condition -/

theorem four_replace (F b c d : Hull V)
    (h : ∀ x : V, dist (ι x) b + dist c d ≤ max (dist (ι x) c + dist b d) (dist (ι x) d + dist b c)) :
    dist F b + dist c d ≤ max (dist F c + dist b d) (dist F d + dist b c) := by
  obtain ⟨v, w, s, h0, h1, rfl⟩ := F.exists_pt
  simp only [dist_ι] at h
  rw [dist_pt b v w h0 h1, dist_pt c v w h0 h1, dist_pt d v w h0 h1]
  have c1 : c.f v - s ≤ max (c.f v - s) (c.f w - (dist v w - s)) := le_max_left _ _
  have c2 : c.f w - (dist v w - s) ≤ max (c.f v - s) (c.f w - (dist v w - s)) := le_max_right _ _
  have d1 : d.f v - s ≤ max (d.f v - s) (d.f w - (dist v w - s)) := le_max_left _ _
  have d2 : d.f w - (dist v w - s) ≤ max (d.f v - s) (d.f w - (dist v w - s)) := le_max_right _ _
  rw [le_max_iff]
  rcases le_total (b.f v - s) (b.f w - (dist v w - s)) with e | e
  · rw [max_eq_right e]
    rcases le_max_iff.mp (h w) with k | k
    · left; linarith
    · right; linarith
  · rw [max_eq_left e]
    rcases le_max_iff.mp (h v) with k | k
    · left; linarith
    · right; linarith

theorem four_swap {X : Type*} [PseudoMetricSpace X] {a b c d : X}
    (h : dist a b + dist c d ≤ max (dist a c + dist b d) (dist a d + dist b c)) :
    dist b a + dist c d ≤ max (dist b c + dist a d) (dist b d + dist a c) := by
  rw [dist_comm b a, le_max_iff]
  rcases le_max_iff.mp h with k | k
  · right; linarith
  · left; linarith

theorem four_swap' {X : Type*} [PseudoMetricSpace X] {a b c d : X}
    (h : dist a b + dist c d ≤ max (dist a c + dist b d) (dist a d + dist b c)) :
    dist c d + dist a b ≤ max (dist c a + dist d b) (dist c b + dist d a) := by
  rw [dist_comm c a, dist_comm d b, dist_comm c b, dist_comm d a, le_max_iff]
  rcases le_max_iff.mp h with k | k
  · left; linarith
  · right; linarith

variable (V) in
theorem fourPoint : FourPoint (Hull V) := by
  intro F b c d
  refine four_replace F b c d fun x => four_swap ?_
  refine four_replace b (ι x) c d fun y => four_swap' ?_
  refine four_replace c d (ι y) (ι x) fun z => four_swap ?_
  refine four_replace d (ι z) (ι y) (ι x) fun u => ?_
  simp only [dist_ι_ι]
  exact TreeLike.fourPoint u z y x

/-! ### Geodesics -/

/-- A point is determined by its distances to two vertices between which it lies. -/
theorem eq_pt (F : Hull V) (v w : V) (h : F.f v + F.f w = dist v w) : F = pt v w (F.f v) := by
  have p1 : 0 ≤ F.f v := by rw [← dist_ι]; exact dist_nonneg
  have p2 : 0 ≤ F.f w := by rw [← dist_ι]; exact dist_nonneg
  refine Hull.ext (funext fun x => ?_)
  rw [pt_f v w p1 (by linarith)]
  apply le_antisymm
  · have k := F.four x v w
    rw [seg, le_max_iff]
    rw [dist_comm x w, dist_comm x v] at k
    rcases le_max_iff.mp k with k | k
    · right; linarith
    · left; linarith
  · have a := F.dist_le_add v x
    have b := F.dist_le_add w x
    exact max_le (by linarith) (by linarith)

theorem exists_dist_eq (F G : Hull V) : ∃ v : V, dist F G = G.f v - F.f v := by
  obtain ⟨v, w, s, h0, h1, rfl⟩ := F.exists_pt
  rw [dist_pt G v w h0 h1, pt_f v w h0 h1]
  rcases le_total (G.f v - s) (G.f w - (dist v w - s)) with e | e
  · exact ⟨w, by rw [seg_right v w h1, max_eq_right e]⟩
  · exact ⟨v, by rw [seg_left v w h0, max_eq_left e]⟩

variable (V) in
theorem isGeodesic : IsGeodesic (Hull V) := by
  intro F G
  obtain ⟨v, hv⟩ := exists_dist_eq F G
  obtain ⟨w, hw⟩ := exists_dist_eq G (ι v)
  rw [dist_comm, dist_ι, ι_f] at hw
  have hG : G.f v + G.f w = dist v w := by linarith
  have hF : F.f v + F.f w = dist v w := by
    have a := F.dist_le_add v w
    have b := (abs_le.mp (abs_sub_le_dist F G w)).2
    linarith
  have p1 : 0 ≤ F.f v := by rw [← dist_ι]; exact dist_nonneg
  have p2 : 0 ≤ G.f w := by rw [← dist_ι]; exact dist_nonneg
  refine ⟨fun s => pt v w (F.f v + s), ?_, ?_, ?_⟩
  · change pt v w (F.f v + 0) = F
    rw [add_zero]
    exact (eq_pt F v w hF).symm
  · change pt v w (F.f v + dist F G) = G
    rw [hv, add_sub_cancel]
    exact (eq_pt G v w hG).symm
  · intro s hs t ht
    change dist (pt v w (F.f v + s)) (pt v w (F.f v + t)) = |s - t|
    rw [dist_pt_pt v w (add_nonneg p1 hs.1) (by linarith [hs.2]) (add_nonneg p1 ht.1)
      (by linarith [ht.2]), add_sub_add_left_eq_sub]

/-! ### The action of the isometries of the vertices -/

theorem dist_map (e : V ≃ᵢ V) (F G : Hull V) : dist (map e F) (map e G) = dist F G :=
  Equiv.iSup_comp (g := fun x => |F.f x - G.f x|) (e⁻¹ : V ≃ᵢ V).toEquiv

/-- Isometries of the vertices act on the tree. -/
noncomputable def mapHom : (V ≃ᵢ V) →* (Hull V ≃ᵢ Hull V) :=
  MonoidHom.mk' (fun e =>
    { toFun := map e
      invFun := map e⁻¹
      left_inv := fun F => by rw [← map_mul, inv_mul_cancel, map_one]
      right_inv := fun F => by rw [← map_mul, mul_inv_cancel, map_one]
      isometry_toFun := Isometry.of_dist_eq (dist_map e) })
    fun e e' => IsometryEquiv.ext fun F => map_mul e e' F

theorem mapHom_apply (e : V ≃ᵢ V) (F : Hull V) : mapHom e F = map e F := rfl

end Hull

end HaglundCat0Group
