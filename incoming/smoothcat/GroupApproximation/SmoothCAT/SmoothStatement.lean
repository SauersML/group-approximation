import GroupApproximation.SmoothCAT.GroupStatement
import GroupApproximation.SmoothCAT.Parts

/-!
# The smooth structure without smoothing theory: the statements

`groupTheorem` has two hypotheses. The first one, `SmoothingOfPLFourManifolds`, is used for one manifold only,
the closed manifold `body K X` of the construction. Here are the statements that replace it. They do not prove
the hypothesis for other manifolds.

* `IsFan K X t lam w y`: a complete simplicial fan in a vector space `E`, given by its coordinate functions `t u`
  for those rays `u` that belong to `K` or to the complexes `X v`. The function `lam` is linear on the cones. Its
  zero set is, near `K`, the union of the cones over the simplices `s ∪ t` with `s` a simplex of `K` and `t` empty
  or a simplex of `X v` for all `v` in `s`.
* `FanExists`: for a complex with three colours there are complexes `X v` with good links, and such a fan in
  dimension 6.
* `BodyOfFan`: then `body K X` has a smooth structure. It is the set of all `(p, u)` in `E × ℝ^W` with
  `lam p = 0`, `∑ v, t v p = 1` and `|u i| + t i p = 1` for all `i`; these functions become smooth by a
  convolution, and the set of zeros stays the same up to homeomorphism.
* `SmoothGroupTheorem`: the theorem with only one hypothesis left.

This file only states.
-/

open scoped Manifold ContDiff Topology UpperHalfPlane

namespace SmoothCAT

/-- The support of `a` is `s ∪ t`, where `s` is a simplex of `K` and `t` is empty or a simplex of `X v` for all
`v` in `s`. -/
def IsMixed {V W : Type*} (K : Cx V) (X : V → Cx W) (a : V ⊕ W → ℝ) : Prop :=
  ∃ (s : Finset V) (t : Finset W), s ∈ K.faces ∧ (t.Nonempty → ∀ v ∈ s, t ∈ (X v).faces) ∧
    (∀ v, v ∈ s ↔ a (Sum.inl v) ≠ 0) ∧ ∀ i, i ∈ t ↔ a (Sum.inr i) ≠ 0

/-- Coordinates of a complete simplicial fan in `E` around the cone over `K`. The vector on the ray `u` is `w u`,
and `t u p` is the coordinate of `p` at this ray. -/
structure IsFan {V W E : Type*} [Fintype V] [Fintype W] [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Cx V)
    (X : V → Cx W) (t : V ⊕ W → E → ℝ) (lam : E → ℝ) (w : V ⊕ W → E) (y : V → E) : Prop where
  lipschitz : ∃ C, (∀ u, LipschitzWith C (t u)) ∧ LipschitzWith C lam
  nonneg : ∀ u p, 0 ≤ t u p
  /-- Along the ray `u` only the coordinate at `u` changes, as long as it is positive. -/
  shift : ∀ (u : V ⊕ W) (p : E) (r : ℝ), 0 < t u p → 0 < t u p + r →
    lam (p + r • w u) = lam p ∧ t u (p + r • w u) = t u p + r ∧
      ∀ u', u' ≠ u → t u' (p + r • w u) = t u' p
  /-- Near the ray `v` the function `lam` grows with speed one in the direction `y v`. -/
  cross : ∀ (v : V) (p : E) (r : ℝ), 0 < t (Sum.inl v) p → 0 < t (Sum.inl v) (p + r • y v) →
    lam (p + r • y v) = lam p + r
  /-- A zero of `lam` near `K` lies in the cone over a mixed simplex. -/
  mixed : ∀ (p : E) (v : V), lam p = 0 → 0 < t (Sum.inl v) p →
    IsMixed K X (fun u => t u p) ∧ ∑ u, t u p • w u = p
  /-- The cones over all mixed simplices belong to the fan, and `lam` is zero on them. -/
  coord : ∀ a : V ⊕ W → ℝ, (∀ u, 0 ≤ a u) → IsMixed K X a →
    lam (∑ u, a u • w u) = 0 ∧ ∀ u, t u (∑ u', a u' • w u') = a u
  /-- Near `K` the other rays of a cone have values of `lam` of one sign. So `lam` bounds their coordinates. -/
  proper : ∃ C : ℝ, ∀ (p : E) (v : V), 0 < t (Sum.inl v) p → ‖p‖ ≤ C * (|lam p| + ∑ u, t u p)

/-- PART A3. A finite complex whose vertices have three colours, different on each simplex, has a thickening with
good links, and there is a fan for it in a space of dimension 6. -/
def FanExists : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] (K : Cx (Fin 3 × A)), (∀ v, {v} ∈ K.faces) →
    (∀ s ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s, v.1 = w.1 → v = w) →
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (X : Fin 3 × A → Cx W),
        (∀ v, IsGoodLink (vertexLink K X v) ∧
          ∃ f g, IsPLHomeo f g (vertexLink K X v).cone (Set.univ : Set (Fin 4 → ℝ))) ∧
        (∀ i, ∃ v, {i} ∈ (X v).faces) ∧
        ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (t : Fin 3 × A ⊕ W → E → ℝ)
          (lam : E → ℝ) (w : Fin 3 × A ⊕ W → E) (y : Fin 3 × A → E),
          Module.finrank ℝ E = 6 ∧ IsFan K X t lam w y

/-- PART A4. A fan in dimension 6 gives a smooth structure on the closed manifold. -/
def BodyOfFan : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (K : Cx V) (X : V → Cx W) (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (t : V ⊕ W → E → ℝ) (lam : E → ℝ) (w : V ⊕ W → E) (y : V → E),
    Module.finrank ℝ E = 6 → IsFan K X t lam w y → HasSmoothStructure 4 (body K X)

/-- As `Construction`, with a smooth structure in addition. -/
def SmoothConstruction : Prop :=
  ∃ (P : Type) (_ : MetricSpace P), CompactSpace P ∧ ConnectedSpace P ∧ IsGeodesicSpace P ∧
    IsLocallyCATMinusOne P ∧ HasSmoothStructure 4 P ∧
    ∃ (i : C(ExplicitSpace, P)) (r : C(P, ExplicitSpace)), ∀ x, r (i x) = x

/-- The theorem in dimension 4 with one hypothesis: the theorem of Lytchak, Nagano and Stadler. -/
def SmoothGroupTheorem : Prop := BoundaryOfCATZeroFourManifold → HasGroupExample 4

end SmoothCAT
