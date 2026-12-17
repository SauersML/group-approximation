import GroupApproximation.SmoothCAT.Comparison

/-!
# The metric part, divided

`BodyMetric` (part M in `Parts.lean`) says that the closed manifold `body K X` has a locally CAT(-1)
metric. Here it is divided into seven statements, and `bodyMetric_of_parts` proves that they give
`BodyMetric`. The division, the definition of `IsSpherical` and the use of vertex links only are due to
the writer of `Spherical.lean`.

The metric. For a number `z > 0` give each triangle of `K` the metric of an equilateral hyperbolic
triangle with sides `z`, and each cell of `|K| × [0,2]^W` the metric of a hyperbolic polytope: the point
`(x, h)` goes to the vector `U = ∑ x a • f a + sinh z • ∑ (h j - 1) • n j` of Minkowski space, where the
`n j` are orthonormal, orthogonal to the `f a`, and `⟨f a, f b⟩ = - cosh (z d(a,b)) - |W| sinh² z`, with
`d(a,b) = 1` for `a ≠ b` and `d(a,a) = 0`. Then `-⟨U, U'⟩` is the function `bodyForm z` below.

The links. The link of each corner of `body K X` is the complex `vertexLink K X v` with a metric in which
each simplex is spherical. Such a metric is given by a Gram matrix on the vertices. Here it is the matrix
`linkGram z`, with `1` on the diagonal and three other values. For `z = 0` they are `1/2, 0, 0`: the edges
of the link graph have length `π/3`, all other edges have length `π/2`.

* `LinkMetricExists` (M2), `LinkCondition` (M3): complexes of spherical simplices.
* `SphericalOfLocal` (M4): from local to global.
* `GoodLinksHaveNoCircles` (M5): Lemma A of the written proof, for `z = 0`.
* `SphericalNearby` (M6): Lemma D of the written proof.
* `BodyMetricExists` (M7), `BodyLinkCondition` (M8): the metric of `body K X`.

M2 is used in the proofs of M6 and M8, and M4 in the proof of M6. M6 needs M3 in a stronger form, with
one radius for all matrices near `G`. M5 needs none of them.
-/

open scoped Topology UpperHalfPlane

namespace SmoothCAT

/-! ### Curvature at most 1 -/

/-- `X` is a CAT(1) space, with the metric cut off at `π`: points at distance less than `π` are joined
by a segment, and along the segment `f = cos d(z, ·)` satisfies `f'' ≤ - f`, for EVERY point `z`. (For
triangles with perimeter at least `2π` this follows from the triangle inequality.) -/
structure IsSpherical (X : Type*) [MetricSpace X] : Prop where
  le_pi : ∀ x y : X, dist x y ≤ Real.pi
  seg : ∀ x y : X, dist x y < Real.pi → ∀ s ∈ Set.Icc 0 (dist x y),
    ∃ p, dist x p = s ∧ dist p y = dist x y - s
  stewart : ∀ x y p : X, dist x y < Real.pi → Between x p y → ∀ z : X,
    Real.sin (dist p y) * Real.cos (dist x z) + Real.sin (dist x p) * Real.cos (dist y z) ≤
      Real.sin (dist x y) * Real.cos (dist p z)

/-- Every point has a ball that satisfies `IsSpherical`. -/
def IsLocallySpherical (X : Type*) [MetricSpace X] : Prop :=
  ∀ x : X, ∃ r > 0, IsSpherical (Metric.ball x r)

/-- Every point has a ball that satisfies `IsHyperbolic`. -/
def IsLocallyHyperbolic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x : X, ∃ r > 0, IsHyperbolic (Metric.ball x r)

theorem IsLocallyHyperbolic.isLocallyCATMinusOne {X : Type*} [MetricSpace X]
    (h : IsLocallyHyperbolic X) : IsLocallyCATMinusOne X := fun x => by
  obtain ⟨r, hr, k⟩ := h x
  exact ⟨r, hr, isCAT_iff.2 k⟩

/-- `X` contains an isometric copy of the circle of length `l`. -/
def HasCircle (X : Type*) [MetricSpace X] (l : ℝ) : Prop :=
  ∃ c : ℝ → X, (∀ s, c (s + l) = c s) ∧ ∀ s t, |s - t| ≤ l / 2 → dist (c s) (c t) = |s - t|

/-! ### Metrics of lengths -/

/-- Chains of points in which any two neighbours lie in a common cell, with their length. -/
inductive Chain {P : Type*} (cell : P → P → Prop) (len : P → P → ℝ) : P → P → ℝ → Prop
  | nil (x : P) : Chain cell len x x 0
  | cons {x y w : P} {a : ℝ} : cell x y → Chain cell len y w a → Chain cell len x w (len x y + a)

/-- The distance of two points is the infimum of the lengths of the chains between them. -/
structure IsChainMetric {P : Type*} (d : MetricSpace P) (cell : P → P → Prop) (len : P → P → ℝ) :
    Prop where
  le : ∀ x y, cell x y → dist x y ≤ len x y
  chain : ∀ x y, ∀ a > dist x y, ∃ b < a, Chain cell len x y b

/-- The distance of two points is the infimum of the lengths of the chains between them, or `π` if
this infimum is larger than `π`. -/
structure IsCutChainMetric {P : Type*} (d : MetricSpace P) (cell : P → P → Prop)
    (len : P → P → ℝ) : Prop where
  le : ∀ x y, cell x y → dist x y ≤ len x y
  le_pi : ∀ x y : P, dist x y ≤ Real.pi
  chain : ∀ x y, dist x y < Real.pi → ∀ a > dist x y, ∃ b < a, Chain cell len x y b

/-! ### Complexes of spherical simplices -/

section Gram

variable {U : Type*} [Fintype U]

/-- The bilinear form with the matrix `G`. -/
def gramForm (G : Matrix U U ℝ) (c c' : U → ℝ) : ℝ := ∑ a, ∑ b, c a * G a b * c' b

/-- `G` is symmetric, and positive definite on each simplex of `L`. So each simplex is a spherical
simplex: its vertices are linearly independent vectors with the Gram matrix `G`. -/
structure IsGram (L : Cx U) (G : Matrix U U ℝ) : Prop where
  symm : ∀ a b, G a b = G b a
  pos : ∀ s ∈ L.faces, ∀ c : U → ℝ, (∀ a, c a ≠ 0 → a ∈ s) → c ≠ 0 → 0 < gramForm G c c

/-- The realization of `L` by spherical simplices: the vectors of length `1` in the cone. -/
def Sph (L : Cx U) (G : Matrix U U ℝ) : Type _ := {c : U → ℝ // c ∈ L.cone ∧ gramForm G c c = 1}

/-- Two points lie in a common simplex. -/
def Sph.cell {L : Cx U} {G : Matrix U U ℝ} (c c' : Sph L G) : Prop :=
  ∃ s ∈ L.faces, (∀ a, c.1 a ≠ 0 → a ∈ s) ∧ ∀ a, c'.1 a ≠ 0 → a ∈ s

/-- Their distance in this simplex. -/
noncomputable def Sph.len {L : Cx U} {G : Matrix U U ℝ} (c c' : Sph L G) : ℝ :=
  Real.arccos (gramForm G c.1 c'.1)

/-- `d` is the metric of lengths on the realization, cut off at `π`. There is only one such metric. -/
def IsLinkMetric (L : Cx U) (G : Matrix U U ℝ) (d : MetricSpace (Sph L G)) : Prop :=
  IsCutChainMetric d Sph.cell Sph.len

/-- The realization of `L` with the Gram matrix `G` is a CAT(1) space. -/
def LinkIsSpherical (L : Cx U) (G : Matrix U U ℝ) : Prop :=
  ∀ d : MetricSpace (Sph L G), IsLinkMetric L G d → @IsSpherical _ d

variable [DecidableEq U]

/-- The link of the vertex `u`. -/
def linkCx (L : Cx U) (u : U) : Cx U where
  faces := {t | t.Nonempty ∧ u ∉ t ∧ insert u t ∈ L.faces}
  isRelLowerSet_faces := by
    rintro t ⟨h1, h2, h3⟩
    exact ⟨h1, fun t' ht hn => ⟨hn, fun h => h2 (ht h), (L.isRelLowerSet_faces h3).2
      (Finset.insert_subset_insert u ht) (Finset.insert_nonempty _ _)⟩⟩

/-- The Gram matrix of the link of the vertex `u`: that of the projections to the orthogonal
complement of the vector `u`. -/
noncomputable def linkMatrix (G : Matrix U U ℝ) (u : U) : Matrix U U ℝ :=
  fun a b => G a b - G a u * G u b / G u u

omit [Fintype U] in
/-- `L'` with the matrix `G'` is `L`, or a link of a vertex in `L`, or a link in such a link, and so
on. -/
inductive IsLinkOf (L : Cx U) (G : Matrix U U ℝ) : Cx U → Matrix U U ℝ → Prop
  | refl : IsLinkOf L G L G
  | step {L' : Cx U} {G' : Matrix U U ℝ} (u : U) : IsLinkOf L G L' G' → {u} ∈ L'.faces →
      IsLinkOf L G (linkCx L' u) (linkMatrix G' u)

/-- Neither `L` nor a link in `L` contains an isometric circle of length at most `2π`. -/
def NoCircles (L : Cx U) (G : Matrix U U ℝ) : Prop :=
  ∀ L' G', IsLinkOf L G L' G' → ∀ d : MetricSpace (Sph L' G'), IsLinkMetric L' G' d →
    ∀ l, 0 < l → l ≤ 2 * Real.pi → ¬ @HasCircle _ d l

end Gram

/-- PART M2. The metric exists and is compact, and points at distance less than `π` are joined by a
segment. -/
def LinkMetricExists : Prop :=
  ∀ (U : Type) [Fintype U] (L : Cx U) (G : Matrix U U ℝ), IsGram L G →
    ∃ d : MetricSpace (Sph L G), IsLinkMetric L G d ∧
      @CompactSpace _ d.toUniformSpace.toTopologicalSpace ∧
      ∀ x y : Sph L G, dist x y < Real.pi → ∀ s ∈ Set.Icc 0 (dist x y),
        ∃ p, dist x p = s ∧ dist p y = dist x y - s

/-- PART M3. The link condition: if the links of the vertices are CAT(1), then `L` is locally CAT(1).
(Bridson and Haefliger, Theorem II.5.2.) -/
def LinkCondition : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] (L : Cx U) (G : Matrix U U ℝ), IsGram L G →
    (∀ u, {u} ∈ L.faces → LinkIsSpherical (linkCx L u) (linkMatrix G u)) →
      ∀ d : MetricSpace (Sph L G), IsLinkMetric L G d → @IsLocallySpherical _ d

/-- PART M4. From local to global: a compact locally CAT(1) space without isometric circles shorter
than `2π` is CAT(1). Here `X` need not be connected, and its metric is cut off at `π`: this is the usual
theorem (Bridson and Haefliger, Chapter II.4) for the length metric of each component. -/
def SphericalOfLocal : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X], (∀ x y : X, dist x y ≤ Real.pi) →
    (∀ x y : X, dist x y < Real.pi → ∀ s ∈ Set.Icc 0 (dist x y),
      ∃ p, dist x p = s ∧ dist p y = dist x y - s) →
    IsLocallySpherical X → (∀ l, 0 < l → l < 2 * Real.pi → ¬ HasCircle X l) → IsSpherical X

/-! ### The links of the closed manifold -/

/-- The matrix with `1` on the diagonal, and with the entries `p` between two vertices in `V`, `r`
between two vertices in `W`, and `q` between a vertex in `V` and one in `W`. -/
def threeValues {V W : Type*} [DecidableEq V] [DecidableEq W] (p q r : ℝ) :
    Matrix (V ⊕ W) (V ⊕ W) ℝ := fun a b =>
  if a = b then 1 else if a.isLeft ∧ b.isLeft then p else if a.isRight ∧ b.isRight then r else q

/-- The Gram matrix of the link of each corner of `body K X`, for the side length `z`. -/
noncomputable def linkGram {V W : Type*} [DecidableEq V] [DecidableEq W] (z : ℝ) :
    Matrix (V ⊕ W) (V ⊕ W) ℝ :=
  threeValues (Real.cosh z / (Real.cosh z + 1)) ((Real.cosh z - 1) / Real.cosh z)
    (Real.sinh z ^ 2 / Real.cosh z ^ 2)

/-- PART M5. Lemma A of the written proof. For `z = 0` a good link has no isometric circles of length
at most `2π`, if its graph has no cycles with fewer than 7 edges. -/
def GoodLinksHaveNoCircles : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (L : Cx (V ⊕ W))
    (Γ : SimpleGraph V), IsGoodLink L →
      (∀ w w', w ≠ w' → {Sum.inl w, Sum.inl w'} ∈ L.faces → Γ.Adj w w') → 7 ≤ Γ.egirth →
        IsGram L (linkGram 0) ∧ NoCircles L (linkGram 0)

/-- PART M6. Lemma D of the written proof. If neither `L` nor a link in `L` contains an isometric
circle of length at most `2π`, then `L` is CAT(1) for all Gram matrices near `G`. -/
def SphericalNearby : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] (L : Cx U) (G : Matrix U U ℝ), IsGram L G →
    NoCircles L G → ∀ᶠ G' in 𝓝 G, (∀ a b, G' a b = G' b a) → LinkIsSpherical L G'

/-! ### The metric of the closed manifold -/

section Body

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Minus the inner product of the vectors of `p` and `q` in Minkowski space. -/
noncomputable def bodyForm (z : ℝ) (p q : (V → ℝ) × (W → ℝ)) : ℝ :=
  Real.cosh z - (Real.cosh z - 1) * ∑ a, p.1 a * q.1 a +
    Real.sinh z ^ 2 * ∑ j, (1 - (p.2 j - 1) * (q.2 j - 1))

/-- Two points lie in a common cell: the product of a simplex `s` of `K` and of a face of the cube
`[0,2]^W` with the free coordinates `t`. -/
def bodyCell {K : Cx V} {X : V → Cx W} (p q : body K X) : Prop :=
  ∃ s ∈ K.faces, ∃ t : Finset W, (t.Nonempty → ∀ v ∈ s, t ∈ (X v).faces) ∧
    (∀ v, p.1.1 v ≠ 0 → v ∈ s) ∧ (∀ v, q.1.1 v ≠ 0 → v ∈ s) ∧
    ∀ i, i ∉ t → p.1.2 i = q.1.2 i ∧ (p.1.2 i = 0 ∨ p.1.2 i = 2)

/-- Their distance in this cell. -/
noncomputable def bodyLen (z : ℝ) {K : Cx V} {X : V → Cx W} (p q : body K X) : ℝ :=
  Real.arcosh (bodyForm z p.1 q.1 / √(bodyForm z p.1 p.1 * bodyForm z q.1 q.1))

/-- `d` is the metric of lengths on `body K X` for the side length `z`. -/
def IsBodyMetric (K : Cx V) (X : V → Cx W) (z : ℝ) (d : MetricSpace (body K X)) : Prop :=
  IsChainMetric d bodyCell (bodyLen z)

end Body

/-- PART M7. The metric exists, it has the old topology, and it is geodesic. -/
def BodyMetricExists : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (K : Cx V) (X : V → Cx W), ConnectedSpace (body K X) →
    ∀ z, 0 < z → ∃ d : MetricSpace (body K X), IsBodyMetric K X z d ∧
      d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (body K X)) ∧
      @IsGeodesicSpace _ d

/-- PART M8. The link condition for `body K X`: if the links of the corners are CAT(1), then the metric
is locally CAT(-1). -/
def BodyLinkCondition : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (K : Cx V) (X : V → Cx W)
    (z : ℝ), 0 < z → (∀ v, {v} ∈ K.faces) →
      (∀ v, LinkIsSpherical (vertexLink K X v) (linkGram z)) →
        ∀ d : MetricSpace (body K X), IsBodyMetric K X z d → @IsLocallyHyperbolic _ d

/-! ### The parts fit together -/

section Together

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem threeValues_symm (p q r : ℝ) (a b : V ⊕ W) :
    threeValues p q r a b = threeValues p q r b a := by
  by_cases h : a = b
  · rw [h]
  · have h' : ¬ b = a := fun k => h k.symm
    simp only [threeValues]
    rw [if_neg h, if_neg h']
    rcases a with a | a <;> rcases b with b | b <;> simp

theorem continuous_linkGram : Continuous (linkGram (V := V) (W := W)) := by
  have c1 : ∀ z, Real.cosh z ≠ 0 := fun z => (Real.cosh_pos z).ne'
  have c2 : ∀ z, Real.cosh z + 1 ≠ 0 := fun z => (add_pos (Real.cosh_pos z) one_pos).ne'
  refine continuous_matrix fun a b => ?_
  unfold linkGram threeValues
  split_ifs
  · exact continuous_const
  · exact Real.continuous_cosh.div (Real.continuous_cosh.add continuous_const) c2
  · exact (Real.continuous_sinh.pow 2).div (Real.continuous_cosh.pow 2) fun z => pow_ne_zero 2 (c1 z)
  · exact (Real.continuous_cosh.sub continuous_const).div Real.continuous_cosh c1

/-- An edge of `vertexLink K X v` between two vertices in `V` is an edge of the link graph. -/
theorem linkGraph_adj_of_mem {K : Cx V} {X : V → Cx W} {v w w' : V} (n : w ≠ w')
    (h : {Sum.inl w, Sum.inl w'} ∈ (vertexLink K X v).faces) : (linkGraph K v).Adj w w' := by
  obtain ⟨-, h1, h2, -⟩ := h
  have e : ({Sum.inl w, Sum.inl w'} : Finset (V ⊕ W)).toLeft = {w, w'} := by
    ext a
    simp
  rw [e] at h1 h2
  have k1 : v ≠ w := fun k => h1 (by rw [k]; exact Finset.mem_insert_self w {w'})
  have k2 : v ≠ w' := fun k => h1 (by
    rw [k]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w'))
  exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨n, Or.inl ⟨k1, k2, h2⟩⟩

end Together

/-- **The parts of the metric part give the metric part.** -/
theorem bodyMetric_of_parts (h5 : GoodLinksHaveNoCircles) (h6 : SphericalNearby)
    (h7 : BodyMetricExists) (h8 : BodyLinkCondition) : BodyMetric := by
  intro V W _ _ _ _ K X hv conn good girth
  have near : ∀ v, ∀ᶠ G in 𝓝 (linkGram (V := V) (W := W) 0), (∀ a b, G a b = G b a) →
      LinkIsSpherical (vertexLink K X v) G := by
    intro v
    obtain ⟨g1, g2⟩ := h5 V W (vertexLink K X v) (linkGraph K v) (good v)
      (fun w w' n h => linkGraph_adj_of_mem n h) (girth v)
    exact h6 (V ⊕ W) (vertexLink K X v) (linkGram 0) g1 g2
  have lim : Filter.Tendsto (linkGram (V := V) (W := W)) (𝓝[>] 0) (𝓝 (linkGram 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_linkGram.tendsto 0)
  have ev := (lim.eventually (Filter.eventually_all.2 near)).and self_mem_nhdsWithin
  obtain ⟨z, hz, z0⟩ := ev.exists
  obtain ⟨d, d1, d2, d3⟩ := h7 V W K X conn z z0
  refine ⟨d, d2, d3, ?_⟩
  exact @IsLocallyHyperbolic.isLocallyCATMinusOne _ d
    (h8 V W K X z z0 hv (fun v => hz v (threeValues_symm _ _ _)) d d1)

end SmoothCAT
