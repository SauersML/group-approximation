import GroupApproximation.SmoothCAT.Assumed
import GroupApproximation.SmoothCAT.RiemannianTangent
import GroupApproximation.SmoothCAT.ExplicitComplex

/-!
# The parts of the proof of the main theorem

Each part is STATED here as a proposition, and `mainTheorem_of_parts` proves that the parts together
give `MainTheorem`. The parts themselves are proved in other files, one file for each.

* `CATMinusOneIsCATZero`: a CAT(-1) space is CAT(0).
* `CartanHadamard`: the universal cover of a compact locally CAT(-1) space is CAT(-1).
* `SubdivisionExists`: the subdivision of P. Przytycki and J. Świątkowski of a complex of dimension
  at most 3, which is flag and has no empty squares.
* `ThickeningExists`: complexes `X v`, one for each vertex of a complex `K` with three colours, that
  complete the link of each vertex to a sphere of dimension 3.
* `HadamardCover`: a metric of nonpositive sectional curvature makes the universal cover a Hadamard
  space with Euclidean tangent spaces, on which the deck transformations are isometries. This follows
  from `LocallyHadamard` (small balls are Hadamard spaces) and from `CartanHadamardZero` (the theorem
  of Cartan and Hadamard for metric spaces, in curvature 0).
* `NoNonpositiveCurvature`: a compact space that retracts onto the explicit complex has no such
  metric. (From `HadamardCover` and `ExplicitComplex.exists_potential`.)
* `Construction`: the closed manifold of dimension 4 that retracts onto the explicit complex. By
  `construction_of_parts` it follows from `SubdivisionExists`, `ThickeningExists` and from
  - `LinksAfterSubdivision`: after the subdivision the links are still spheres, and have no empty
    squares outside the link graphs;
  - `BodyTopology` and `BodyIsManifold`: the subcomplex `body` of `|K| × [0,2]^W` is compact, connected
    and a piecewise linear manifold;
  - `BodyMetric`: it has a locally CAT(-1) metric;
  - `ExplicitGirth` and `ExplicitConnected`: two properties of the explicit complex.
-/

open scoped Manifold ContDiff Topology UpperHalfPlane

namespace SmoothCAT

/-! ### Simplicial complexes and piecewise linear homeomorphisms -/

/-- Simplicial complexes: sets of nonempty finite sets, closed under nonempty subsets. -/
abbrev Cx (V : Type*) := PreAbstractSimplicialComplex V

/-- The geometric realization of a finite complex, in barycentric coordinates. -/
def Cx.space {V : Type*} [Fintype V] (K : Cx V) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ ∃ s ∈ K.faces, ∀ v, x v ≠ 0 → v ∈ s}

/-- The cone over the geometric realization: all nonnegative vectors whose support is empty or a
simplex. -/
def Cx.cone {V : Type*} (K : Cx V) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ (x = 0 ∨ ∃ s ∈ K.faces, ∀ v, x v ≠ 0 → v ∈ s)}

/-- `f` and `g` are inverse piecewise linear homeomorphisms between `s` and `t`. -/
structure IsPLHomeo {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E → F) (g : F → E) (s : Set E) (t : Set F) : Prop where
  mapsTo : Set.MapsTo f s t
  mapsTo_inv : Set.MapsTo g t s
  left_inv : ∀ x ∈ s, g (f x) = x
  right_inv : ∀ y ∈ t, f (g y) = y
  affine : IsPiecewiseAffineOn f s
  affine_inv : IsPiecewiseAffineOn g t

/-! ### Metric geometry -/

/-- PART 1a. A CAT(-1) space is CAT(0). (Bridson and Haefliger, Theorem II.1.12.) -/
def CATMinusOneIsCATZero : Prop :=
  ∀ (X : Type) [MetricSpace X], IsCAT ℍ X → IsCAT (EuclideanSpace ℝ (Fin 2)) X

/-- PART 4. The theorem of Cartan and Hadamard for compact spaces of curvature at most `-1`.
(Bridson and Haefliger, Theorem II.4.1.) -/
def CartanHadamard : Prop :=
  ∀ (M : Type) [MetricSpace M] [CompactSpace M] [ConnectedSpace M],
    IsGeodesicSpace M → IsLocallyCATMinusOne M →
      ∃ (X : Type) (_ : MetricSpace X) (cov : X → M),
        IsMetricUniversalCover cov ∧ IsCAT ℍ X ∧ CompleteSpace X

/-- PART 4, in curvature 0. If small balls of a compact geodesic space are Hadamard spaces, then the
universal cover is a Hadamard space. (Bridson and Haefliger, Theorem II.4.1.) -/
def CartanHadamardZero : Prop :=
  ∀ (N : Type) [MetricSpace N] [CompactSpace N] [ConnectedSpace N], IsGeodesicSpace N →
    (∀ b : N, ∃ r > 0, IsHadamard (Metric.ball b r)) →
      ∃ (X : Type) (_ : MetricSpace X) (cov : X → N),
        IsMetricUniversalCover cov ∧ IsHadamard X ∧ CompleteSpace X

/-! ### The subdivision without empty squares -/

/-- `S` is a subdivision of the complex `Y` with the properties of the special subdivision of
P. Przytycki and J. Świątkowski, *Flag-no-square triangulations and Gromov boundaries in dimension 3*,
Groups Geom. Dyn. 3 (2009), 453-468. Here `c b` is the carrier of the vertex `b` of `S`: the smallest
simplex of `Y` that contains `b`. -/
structure IsSpecialSubdivision {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (Y : Cx V) (S : Cx W) (c : W → Finset V) : Prop where
  vertex : ∀ b, {b} ∈ S.faces
  carrier : ∀ b, c b ∈ Y.faces
  /-- Of two adjacent vertices one lies inside the smallest simplex that contains both
  (Lemmas 2.9 and 2.10). -/
  chain : ∀ a b, {a, b} ∈ S.faces → c a ⊆ c b ∨ c b ⊆ c a
  /-- `S` is a flag complex (Proposition 2.13). -/
  flag : ∀ t : Finset W, t.Nonempty → (∀ a ∈ t, ∀ b ∈ t, {a, b} ∈ S.faces) → t ∈ S.faces
  /-- In a cycle of four edges two opposite vertices are adjacent (Proposition 2.13). -/
  no_square : ∀ a b a' b', {a, b} ∈ S.faces → {b, a'} ∈ S.faces → {a', b'} ∈ S.faces →
    {b', a} ∈ S.faces → {a, a'} ∈ S.faces ∨ {b, b'} ∈ S.faces
  /-- Two neighbours of `b` that lie in one proper face of the simplex around `b` are adjacent
  (Lemma 2.11 in dimension 3). -/
  boundary : ∀ a a' b, {a, b} ∈ S.faces → {a', b} ∈ S.faces → c a ∪ c a' ⊂ c b →
    {a, a'} ∈ S.faces
  /-- The realizations are homeomorphic, and the homeomorphism preserves each simplex of `Y`. -/
  realization : ∃ f g, IsPLHomeo f g S.space Y.space ∧
    ∀ x ∈ S.space, ∀ s ∈ Y.faces, (∀ b, x b ≠ 0 → c b ⊆ s) ↔ ∀ v, f x v ≠ 0 → v ∈ s

/-- PART 5. Every finite complex of dimension at most 3 has a special subdivision. -/
def SubdivisionExists : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (Y : Cx V), (∀ s ∈ Y.faces, s.card ≤ 4) →
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (S : Cx W) (c : W → Finset V),
      IsSpecialSubdivision Y S c

/-! ### The spheres around the links -/

/-- Let `K` be a complex with vertices `V`, and let a complex `X v` on the vertices `I` be given for
each `v`. The complex `vertexLink K X v` has the simplices `s ∪ t`, where `insert v s` is a simplex
of `K` with `v ∉ s`, and `t` is empty or a simplex of `X w` for all `w` in `insert v s`. So it is the
union of the link of `v` in `K`, of the complex `X v`, and of joins between them. -/
def vertexLink {V I : Type*} [DecidableEq V] (K : Cx V) (X : V → Cx I) (v : V) : Cx (V ⊕ I) where
  faces := {u | u.Nonempty ∧ v ∉ u.toLeft ∧ insert v u.toLeft ∈ K.faces ∧
    (u.toRight.Nonempty → ∀ w ∈ insert v u.toLeft, u.toRight ∈ (X w).faces)}
  isRelLowerSet_faces := by
    rintro u ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun u' hu hn => ⟨hn, fun h => h2 (Finset.toLeft_subset_toLeft hu h), ?_,
      fun hr w hw => ?_⟩⟩
    · exact (K.isRelLowerSet_faces h3).2
        (Finset.insert_subset_insert v (Finset.toLeft_subset_toLeft hu)) (Finset.insert_nonempty _ _)
    · have hr' := Finset.toRight_subset_toRight hu
      exact ((X w).isRelLowerSet_faces (h4 (hr.mono hr') w
        (Finset.insert_subset_insert v (Finset.toLeft_subset_toLeft hu) hw))).2 hr' hr

/-- The complexes `X v` thicken `K` to a manifold of dimension 4. -/
structure IsThickening {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] (K : Cx V)
    (X : V → Cx I) : Prop where
  dim : ∀ v, ∀ t ∈ (X v).faces, t.card ≤ 4
  /-- Complexes with a common simplex belong to the vertices of one simplex of `K`. -/
  meet : ∀ (s : Finset V) (t : Finset I), s.Nonempty → t.Nonempty →
    (∀ v ∈ s, t ∈ (X v).faces) → s ∈ K.faces
  /-- `X v ∩ X w` is a full subcomplex of `X v`. -/
  full : ∀ v w, ∀ t ∈ (X v).faces, (∀ i ∈ t, {i} ∈ (X w).faces) → t ∈ (X w).faces
  cover : ∀ i, ∃ v, {i} ∈ (X v).faces
  /-- The cone over the link is homeomorphic to `ℝ⁴`. So the link is a sphere of dimension 3 with a
  piecewise linear triangulation. -/
  sphere : ∀ v, ∃ f g, IsPLHomeo f g (vertexLink K X v).cone (Set.univ : Set (Fin 4 → ℝ))

/-- PART 6. A finite complex whose vertices have three colours, different on each simplex, has a
thickening. -/
def ThickeningExists : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] (K : Cx (Fin 3 × A)), (∀ v, {v} ∈ K.faces) →
    (∀ s ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s, v.1 = w.1 → v = w) →
      ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (X : Fin 3 × A → Cx I), IsThickening K X

/-! ### Riemannian geometry -/

/-- PART 10A. A compact connected manifold with a metric of nonpositive sectional curvature is
homeomorphic to a geodesic space whose small balls are Hadamard spaces, and whose tangent spaces are
Euclidean. -/
def LocallyHadamard : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M],
    AdmitsNonpositiveCurvature n M →
      ∃ (N : Type) (_ : MetricSpace N) (_ : M ≃ₜ N), IsGeodesicSpace N ∧
        (∀ b : N, HasEuclideanTangent b) ∧ ∀ b : N, ∃ r > 0, IsHadamard (Metric.ball b r)

/-- PART 10. The theorem of Cartan and Hadamard for Riemannian metrics: if the compact connected
manifold `M` has a metric of nonpositive sectional curvature, then a simply connected covering space
`X` of `M` is homeomorphic to a complete Hadamard space `Y` with Euclidean tangent spaces, on which the
deck transformations are isometries. This follows from `LocallyHadamard` and `CartanHadamardZero`
(PART 10B). -/
def HadamardCover : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M],
    AdmitsNonpositiveCurvature n M →
      ∀ (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] (cov : X → M), IsCoveringMap cov →
        ∃ (Y : Type) (_ : MetricSpace Y) (φ : X ≃ₜ Y), CompleteSpace Y ∧ IsHadamard Y ∧
          (∀ b : Y, HasEuclideanTangent b) ∧
          ∀ f : X ≃ₜ X, cov ∘ f = cov → Isometry (φ ∘ f ∘ φ.symm)

/-! ### The explicit complex -/

/-- The explicit complex: its simplices are the nonempty subsets of the triangles `cvert τ`. -/
def ExplicitComplex.complex (F : Type*) [Field F] : Cx (ExplicitComplex.Vert F) where
  faces := {s | s.Nonempty ∧ ∃ τ : ExplicitComplex.Tri F, ∀ v ∈ s,
    ∃ j, v = ExplicitComplex.cvert τ j}
  isRelLowerSet_faces := by
    rintro s ⟨h1, τ, h2⟩
    exact ⟨h1, fun t hts ht => ⟨ht, τ, fun v hv => h2 v (hts hv)⟩⟩

/-- The realization of the explicit complex over the field with `11` elements. -/
abbrev ExplicitSpace : Type := (ExplicitComplex.complex (ZMod 11)).space

/-- PART 11. If a compact connected space `M` retracts onto the explicit complex and has a universal cover, then
no smooth structure on `M` has a Riemannian metric of nonpositive sectional curvature. -/
def NoNonpositiveCurvature : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] (X : Type)
    [TopologicalSpace X] [SimplyConnectedSpace X] (cov : X → M), IsCoveringMap cov →
      Function.Surjective cov → ∀ (i : C(ExplicitSpace, M)) (r : C(M, ExplicitSpace)),
        (∀ x, r (i x) = x) → ¬ AdmitsNonpositiveCurvature n M

/-- There is a closed piecewise linear manifold of dimension 4 with a locally CAT(-1) metric that
retracts onto the explicit complex. This follows from other parts: `construction_of_parts`. -/
def Construction : Prop :=
  ∃ (P : Type) (_ : MetricSpace P), CompactSpace P ∧ ConnectedSpace P ∧ IsGeodesicSpace P ∧
    IsLocallyCATMinusOne P ∧ HasPLStructure 4 P ∧
    ∃ (i : C(ExplicitSpace, P)) (r : C(P, ExplicitSpace)), ∀ x, r (i x) = x

/-! ### The construction -/

/-- The union of the complexes `X v`. -/
def unionCx {V I : Type*} (X : V → Cx I) : Cx I where
  faces := {t | ∃ v, t ∈ (X v).faces}
  isRelLowerSet_faces := by
    rintro t ⟨v, h⟩
    have k := (X v).isRelLowerSet_faces h
    exact ⟨k.1, fun t' ht hn => ⟨v, k.2 ht hn⟩⟩

/-- The part of the subdivision `S` of `unionCx X` that subdivides `X v`. -/
def subdivide {V I W : Type*} (X : V → Cx I) (S : Cx W) (c : W → Finset I) (v : V) : Cx W where
  faces := {t | t ∈ S.faces ∧ ∀ b ∈ t, c b ∈ (X v).faces}
  isRelLowerSet_faces := by
    rintro t ⟨h1, h2⟩
    have k := S.isRelLowerSet_faces h1
    exact ⟨k.1, fun t' ht hn => ⟨k.2 ht hn, fun b hb => h2 b (ht hb)⟩⟩

/-- The neighbours in `V` of the vertex `u` of `L`. -/
def nbrs {V W : Type*} [DecidableEq V] [DecidableEq W] (L : Cx (V ⊕ W)) (u : W) : Set V :=
  {w | {Sum.inl w, Sum.inr u} ∈ L.faces}

/-- The conditions (L1), (L3), (L4), (L5) and (L6) of the written proof, for a complex whose vertices
are of two kinds. -/
structure IsGoodLink {V W : Type*} [DecidableEq V] [DecidableEq W] (L : Cx (V ⊕ W)) : Prop where
  /-- (L1) The full subcomplex on `V` is a graph. -/
  graph : ∀ s ∈ L.faces, s.toLeft.card ≤ 2
  /-- (L3) The neighbours in `V` of a vertex in `W` span a simplex, if there are any. -/
  simplex : ∀ u, ∀ s : Finset V, s.Nonempty → (∀ w ∈ s, w ∈ nbrs L u) → s.disjSum ∅ ∈ L.faces
  /-- (L4) -/
  chain : ∀ u u', {Sum.inr u, Sum.inr u'} ∈ L.faces → nbrs L u ⊆ nbrs L u' ∨ nbrs L u' ⊆ nbrs L u
  /-- (L5) -/
  join : ∀ (s : Finset V) (t : Finset W), (s.disjSum t).Nonempty →
    (s.Nonempty → s.disjSum ∅ ∈ L.faces) →
    (∀ u ∈ t, ∀ u' ∈ t, {Sum.inr u, Sum.inr u'} ∈ L.faces) →
    (∀ u ∈ t, ∀ w ∈ s, w ∈ nbrs L u) → s.disjSum t ∈ L.faces
  /-- (L6) Two vertices that are adjacent to both of two non-adjacent vertices in `W` are adjacent. -/
  no_square : ∀ u u', {Sum.inr u, Sum.inr u'} ∉ L.faces → ∀ a b,
    {a, Sum.inr u} ∈ L.faces → {a, Sum.inr u'} ∈ L.faces →
    {b, Sum.inr u} ∈ L.faces → {b, Sum.inr u'} ∈ L.faces → {a, b} ∈ L.faces

/-- PART 7a. (Lemmas B and C of the written proof, without the metric.) The special subdivision of a
thickening has good links, and the cones over them are still homeomorphic to `ℝ⁴`. -/
def LinksAfterSubdivision : Prop :=
  ∀ (V I W : Type) [Fintype V] [Fintype I] [Fintype W] [DecidableEq V] [DecidableEq I]
    [DecidableEq W] (K : Cx V) (X : V → Cx I) (S : Cx W) (c : W → Finset I),
    (∀ s ∈ K.faces, s.card ≤ 3) → (∀ v, {v} ∈ K.faces) → IsThickening K X →
      IsSpecialSubdivision (unionCx X) S c → ∀ v, IsGoodLink (vertexLink K (subdivide X S c) v) ∧
        ∃ f g, IsPLHomeo f g (vertexLink K (subdivide X S c) v).cone (Set.univ : Set (Fin 4 → ℝ))

/-- The points `(x, h)` of `|K| × [0,2]^W` for which the set of all `i` with `0 < h i < 2` is empty or
a simplex of `X v` for every vertex `v` of the simplex that contains `x` in its interior. This is a
subcomplex, and the links of its vertices are the complexes `vertexLink K X v`. -/
def body {V W : Type*} [Fintype V] (K : Cx V) (X : V → Cx W) : Set ((V → ℝ) × (W → ℝ)) :=
  {p | p.1 ∈ K.space ∧ (∀ i, 0 ≤ p.2 i ∧ p.2 i ≤ 2) ∧
    ∀ t : Finset W, t.Nonempty → (∀ i, i ∈ t ↔ 0 < p.2 i ∧ p.2 i < 2) →
      ∀ v, p.1 v ≠ 0 → t ∈ (X v).faces}

/-- PART 8a. -/
def BodyTopology : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (K : Cx V) (X : V → Cx W),
    IsConnected K.space → (∀ v, {v} ∈ K.faces) → (∀ i, ∃ v, {i} ∈ (X v).faces) →
      CompactSpace (body K X) ∧ ConnectedSpace (body K X)

/-- PART 8b. If the cones over the links are piecewise linearly homeomorphic to `ℝ⁴`, then `body K X`
is a piecewise linear manifold of dimension 4. -/
def BodyIsManifold : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (K : Cx V) (X : V → Cx W),
    (∀ v, ∃ f g, IsPLHomeo f g (vertexLink K X v).cone (Set.univ : Set (Fin 4 → ℝ))) →
      HasPLStructure 4 (body K X)

/-- The link of the vertex `v` in a complex of dimension 2, as a graph. -/
def linkGraph {V : Type*} [DecidableEq V] (K : Cx V) (v : V) : SimpleGraph V :=
  SimpleGraph.fromRel fun w w' => v ≠ w ∧ v ≠ w' ∧ {v, w, w'} ∈ K.faces

/-- PART M (parts 1, 2, 3 and Lemmas A and D). If the links are good and the link graphs of `K` have no
cycles with fewer than 7 edges, then `body K X` has a geodesic metric that is locally CAT(-1). (With
Euclidean triangles all edges of the link graphs have the length `π / 3`, and `7 π / 3 > 2 π`.) -/
def BodyMetric : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (K : Cx V) (X : V → Cx W),
    (∀ v, {v} ∈ K.faces) → ConnectedSpace (body K X) →
      (∀ v, IsGoodLink (vertexLink K X v)) → (∀ v, 7 ≤ (linkGraph K v).egirth) →
        ∃ d : MetricSpace (body K X),
          d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (body K X)) ∧
          @IsGeodesicSpace _ d ∧ @IsLocallyCATMinusOne _ d

/-- PART 9b. The link graphs of the explicit complex have no short cycles. (In fact every cycle has at
least 8 edges: three different directions of the lines are linearly independent.) -/
def ExplicitGirth : Prop :=
  ∀ v, 7 ≤ (linkGraph (ExplicitComplex.complex (ZMod 11)) v).egirth

/-- PART 9c. -/
def ExplicitConnected : Prop := IsConnected (ExplicitComplex.complex (ZMod 11)).space

/-! ### The parts fit together -/

/-- **The parts of the construction give the construction.** -/
theorem construction_of_parts (h5 : SubdivisionExists) (h6 : ThickeningExists)
    (h7 : LinksAfterSubdivision) (h8a : BodyTopology) (h8b : BodyIsManifold) (hM : BodyMetric)
    (h9b : ExplicitGirth) (h9c : ExplicitConnected) : Construction := by
  obtain ⟨K, hK⟩ : ∃ K, K = ExplicitComplex.complex (ZMod 11) := ⟨_, rfl⟩
  have hv : ∀ v, {v} ∈ K.faces := by
    intro v
    obtain ⟨c, hc, -⟩ := ExplicitComplex.exists_corner v (v.1 + 1, 1) (by
      have : ∀ k : Fin 3, k ≠ k + 1 := by decide
      exact this v.1)
    rw [hK]
    exact ⟨Finset.singleton_nonempty v, c.2, fun w hw =>
      ⟨_, (Finset.mem_singleton.1 hw).trans hc.symm⟩⟩
  have hcol : ∀ s ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s, v.1 = w.1 → v = w := by
    rw [hK]
    rintro s ⟨-, τ, hs⟩ v h1 w h2 e
    obtain ⟨j, rfl⟩ := hs v h1
    obtain ⟨k, rfl⟩ := hs w h2
    have e' : j = k := e
    rw [e']
  have hcard : ∀ s ∈ K.faces, s.card ≤ 3 := fun s hs =>
    Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin 3))) Prod.fst
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) fun v h1 w h2 e => hcol s hs v h1 w h2 e
  obtain ⟨I, fI, dI, X, hX⟩ := h6 (ExplicitComplex.Q (ZMod 11)) K hv hcol
  obtain ⟨W, fW, dW, S, c, hS⟩ := h5 I (unionCx X) (by
    rintro s ⟨v, hs⟩
    exact hX.dim v s hs)
  have L := h7 _ I W K X S c hcard hv hX hS
  have cover : ∀ i, ∃ v, {i} ∈ (subdivide X S c v).faces := by
    intro i
    obtain ⟨v, hvi⟩ := hS.carrier i
    refine ⟨v, hS.vertex i, fun b hb => ?_⟩
    rw [Finset.mem_singleton.1 hb]
    exact hvi
  obtain ⟨cmp, conn⟩ := h8a _ W K (subdivide X S c) (by rw [hK]; exact h9c) hv cover
  have pl := h8b _ W K (subdivide X S c) fun v => (L v).2
  obtain ⟨d, hd, geo, loc⟩ := hM _ W K (subdivide X S c) hv conn (fun v => (L v).1)
    (by rw [hK]; exact h9b)
  have e := MetricSpace.replaceTopology_eq d hd.symm
  rw [← e] at geo loc
  subst hK
  have zero : ∀ x : ExplicitSpace, ((x : _ → ℝ), (0 : W → ℝ)) ∈
      body (ExplicitComplex.complex (ZMod 11)) (subdivide X S c) := by
    intro x
    refine ⟨x.2, fun i => ⟨le_rfl, zero_le_two⟩, fun t ht h => ?_⟩
    obtain ⟨i, hi⟩ := ht
    exact absurd ((h i).1 hi).1 (lt_irrefl _)
  refine ⟨body _ (subdivide X S c), d.replaceTopology hd.symm, cmp, conn, geo, loc, pl,
    ⟨fun x => ⟨(x, 0), zero x⟩, ?_⟩, ⟨fun p => ⟨p.1.1, p.2.1⟩, ?_⟩, fun x => rfl⟩
  · exact (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  · exact (continuous_fst.comp continuous_subtype_val).subtype_mk _

/-- Charts of a covering space. -/
theorem nonempty_chartedSpace {H X M : Type*} [TopologicalSpace H] [TopologicalSpace X]
    [TopologicalSpace M] [ChartedSpace H M] {f : X → M} (hf : IsLocalHomeomorph f) :
    Nonempty (ChartedSpace H X) := by
  choose e he hfe using hf
  exact ⟨{ atlas := Set.range fun x => (e x).trans (chartAt H (f x))
           chartAt := fun x => (e x).trans (chartAt H (f x))
           mem_chart_source := fun x => by
             refine ⟨he x, ?_⟩
             show e x x ∈ (chartAt H (f x)).source
             rw [← hfe x]
             exact mem_chart_source H (f x)
           chart_mem_atlas := fun x => ⟨x, rfl⟩ }⟩

/-- **The parts together give the main theorem.** -/
theorem mainTheorem_of_parts (h1 : CATMinusOneIsCATZero) (h4 : CartanHadamard)
    (h11 : NoNonpositiveCurvature) (hC : Construction) : MainTheorem := by
  intro hA hB
  obtain ⟨P, mP, c1, c2, c3, c4, ⟨cP, pl⟩, i, r, hri⟩ := hC
  obtain ⟨cs, im⟩ := hA P ⟨cP, pl⟩
  obtain ⟨X, mX, cov, hcov, hcat, hcomp⟩ := h4 P c3 c4
  have sc : SimplyConnectedSpace X := hcov.simplyConnected
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨cX⟩ : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 4)) X) :=
    nonempty_chartedSpace hcov.isCoveringMap.isLocalHomeomorph
  exact ⟨P, mP, cs, im, c1, c2, c4, ⟨X, mX, cov, x, hcov, hcat, hB X (h1 X hcat) x⟩,
    h11 4 P X cov hcov.isCoveringMap hcov.surjective i r hri⟩

end SmoothCAT
