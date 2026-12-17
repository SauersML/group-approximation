import GroupApproximation.Aspherical.HalfCubeMoves
import GroupApproximation.Aspherical.Theta

/-!
# The page between the parts D, F and G

**Conditional.**  The final theorem of this plan takes two statements of this page as hypotheses,
as long as they are not proved in Lean: `StatementF` (`W` is compact, with charts, and mirrors that
meet are comparable) and `StatementWCover` (the covering of `W`, the lifts of its mirrors and the
lifts of `beta`).  Do not call the final theorem proved without naming both.

Goal: in every dimension `n ≥ 4` a closed aspherical topological manifold with a self-map of degree
one that is not injective on the fundamental group.  This file fixes the objects that several parts
share, and states what each part has to prove.  It proves nothing: every `Statement...` is a
proposition.  The complex of cliques is in `CliqueComplex.lean`, the group `Cgrp` in
`TorusGroup.lean`, the sphere, `Theta` and its covering in `Theta.lean`.

The geometry is not that of the written proof.  For topological manifolds it can be chosen so that
almost everything is a formula.  Only `StatementD` is about large dimension.

* The sphere is the complex of cliques of a finite graph `H`, with a complete fan (`Sphere`).  It
  contains the doubled graph `G<2>`, two vertices for each vertex `y` of `G`.
* For each `y` the two coordinates are one complex number `om y`.  It is `1` if `y` is not in the
  support.  `Theta` is where all `‖om y‖ ≥ 1/4`, with equality for some `y`.
* The circles act on `Theta` by multiplication on `om y`.  The map to the circle is a formula
  (`hAt`), and it turns exactly with every circle.
* The mirrors are those of `HalfCubes.lean`: `r` belongs to a point of the boundary if no other cell
  has a larger weight there.

*Dictionary to `F-paper.md`.*  `om y = (-1 + i) z_y`, so `‖om y‖ = √2 d_y`, and
`om y / ‖om y‖ = e_y`.  Here the numbers are `‖om y‖ = 1/4` for `Theta` and `‖om y‖ < 5/16` for
the flow.  As `√2 / 4 > 5/16`, both coordinates are between `1/4` and `3/4` wherever the flow
moves something.  The space of the fan has any dimension, so that the same parts serve dimension 4.

What each part has to prove:

* `StatementD`: the sphere exists.  `StatementLink`: its links are cones on spheres.
* The covering of `Theta` is the theorem `thetaCover` in `ThetaCover.lean`.  It assumes exactly
  `Voltage.IsUniversal`.
* `StatementF`: `W` is compact, with charts for the space reflected in its mirrors.
* `StatementWCover`: the covering of `W`, its mirrors, and the lifts of `beta`.
* `StatementG`: near the copy of a subcomplex `W` is an open piece of a sphere.
-/

namespace GroupApproximation.Aspherical

open Topology

noncomputable section

/-! ## 1. Input: a finite flag complex with a group, given by a graph with group elements -/

namespace Voltage

variable {V : Type} {G : SimpleGraph V} {Γ : Type} [Group Γ] (γ : Voltage G Γ)

/-- `χ : C → ℤ` is `l` on `Γ` and `1` on all `t y`.  Part B gives such a `χ`. -/
structure IsChi (l : Γ →* Multiplicative ℤ) (χ : γ.Cgrp →* Multiplicative ℤ) : Prop where
  onG : ∀ a, χ (γ.ofG a) = l a
  onT : ∀ y, χ (γ.t y) = Multiplicative.ofAdd 1

/-- `e : C → ℤ^V` counts the `t y` and is trivial on `Γ`. -/
structure IsCount [DecidableEq V] (e : γ.Cgrp →* Multiplicative (V → ℤ)) : Prop where
  onG : ∀ a, e (γ.ofG a) = 1
  onT : ∀ y, e (γ.t y) = Multiplicative.ofAdd (Pi.single y 1 : V → ℤ)

/-- The integer of an edge. -/
def zeta (l : Γ →* Multiplicative ℤ) (y z : V) : ℤ := Multiplicative.toAdd (l (γ.g y z))

/-- **The input**: the complex of `G` is aspherical, and its fundamental group is `Γ`, given by the
elements on the edges.  Between any two points every element of `Γ` belongs to a path, and a loop
with the element `1` contracts. -/
structure IsUniversal : Prop where
  full : γ.transport.Full
  faithful : γ.transport.Faithful
  asph : IsAsph (Realization G)

/-- The same for the full subcomplex on `V₁` and the subgroup `P`. -/
structure IsSub (P : Subgroup Γ) (V₁ : Set V) : Prop where
  nonempty : V₁.Nonempty
  /-- The elements of the edges in `V₁` lie in `P`, and with them the subcomplex has the group
  `P`. -/
  sub : ∃ κ : Voltage (G.induce V₁) P,
    (∀ y z, (G.induce V₁).Adj y z → (κ.g y z : Γ) = γ.g y z) ∧ κ.IsUniversal

end Voltage

/-! ## 2. Part D: the sphere -/

instance {V I : Type} {G : SimpleGraph V} [Nonempty V] (S : Sphere G I) : Nonempty S.U :=
  ⟨S.ι (Classical.arbitrary V, true)⟩

/-- The point of the space of the fan. -/
def Sphere.toFan {V I : Type} {G : SimpleGraph V} (S : Sphere G I) (x : S.U → ℝ) : I → ℝ :=
  ∑ v, x v • S.w v

/-- The rays of the doubled complex are the unit vectors, and there are `k` more coordinates. -/
def Sphere.IsUnit {V : Type} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (S : Sphere G ((V × Bool) ⊕ Fin k)) : Prop :=
  ∀ a, S.w (S.ι a) = Pi.single (Sum.inl a) 1

/-- **Part D**, for large dimension: the space of the fan has dimension `2 |V| + k`. -/
def StatementD : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    ∃ S : Sphere G ((V × Bool) ⊕ Fin k), S.IsUnit

/-- The cone on the link of the pairs of all `y` in `C`. -/
def Sphere.linkCone {V I : Type} {G : SimpleGraph V} (S : Sphere G I) (C : Set V) :
    Set (S.U → ℝ) :=
  {x | x ∈ CliqueCone S.H ∧ ∀ y ∈ C, ∀ b, x (S.ι (y, b)) = 0 ∧
    ∀ v, x v ≠ 0 → S.H.Adj (S.ι (y, b)) v}

/-- **Part D, links.**  The cone on the link of a clique is a space `ℝ^m`, and the homeomorphism
commutes with scaling.  So the part with all coordinates `≤ 1` is a ball, and the part with largest
coordinate `1` is its sphere. -/
def StatementLink : Prop :=
  ∀ (V I : Type) [Fintype I] (G : SimpleGraph V) (S : Sphere G I) (C : Finset V),
    G.IsClique (C : Set V) →
      ∃ e : S.linkCone (C : Set V) ≃ₜ EuclideanSpace ℝ (Fin (Fintype.card I - 2 * C.card)),
        ∀ (s : ℝ) (x y : S.linkCone (C : Set V)), 0 ≤ s → (y : S.U → ℝ) = s • (x : S.U → ℝ) →
          e y = s • e x

/-! ## 3. The flow, and `W` -/

namespace Sphere

variable {V I : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (S : Sphere G I)

/-- The weight of `y`.  It is positive exactly if `‖om y‖ < 5/16`. -/
def wt (y : V) (x : S.U → ℝ) : ℝ := max 0 (5 / 16 - ‖S.om y x‖)

/-- The weights with sum one.  On `Theta` the sum of the `wt` is at least `1/16`. -/
def nwt (y : V) (x : S.U → ℝ) : ℝ := S.wt y x / ∑ z, S.wt z x

/-- The flow. -/
def flow (s : ℝ) (x : S.U → ℝ) : S.U → ℝ := S.rot (fun y ↦ s * S.nwt y x) x

variable {Γ : Type} [Group Γ] (γ : Voltage G Γ) (l : Γ →* Multiplicative ℤ)

/-- The map to the circle, written at a vertex `y₀` with `‖om y₀ x‖ < 5/16`.  It does not depend on
`y₀`, because `zeta` is additive on triangles and has integer values. -/
def hAt (y₀ : V) (x : S.U → ℝ) : ℂ :=
  (∏ y, S.om y x / (‖S.om y x‖ : ℂ)) *
    Complex.exp (2 * Real.pi * (∑ y, S.nwt y x * γ.zeta l y₀ y : ℝ) * Complex.I)

/-- The fibre of the map to the circle. -/
def W : Set (S.U → ℝ) := {x | x ∈ S.Theta ∧ ∀ y₀, ‖S.om y₀ x‖ = 1 / 4 → S.hAt γ l y₀ x = 1}

/-- The dimension of `W`. -/
def dim [Fintype I] (_ : Sphere G I) : ℕ := Fintype.card I - 2

/-! ## 4. The mirrors -/

/-- Stretch the interval from `4/5` to `‖x‖` to the interval from `4/5` to `1`; the coordinates up
to `4/5` do not move.  So a point of the ball with `9/10 ≤ ‖x‖` goes to the boundary, and a point of
the boundary does not move. -/
def stretch (x : S.U → ℝ) (v : S.U) : ℝ :=
  min (x v) (4 / 5) + max 0 (x v - 4 / 5) / (5 * (max ‖x‖ (9 / 10) - 4 / 5))

/-- The barycentric coordinate of `x` at the cell `r`: first go to the boundary of the ball by
`stretch`, then take the coordinate for the barycentric subdivision of the half-cubes.  A cell has
five possible values in each coordinate: `0`, `2`, `4` are the points `0`, "the middle", `1`, and
`1`, `3` are the open intervals `(0, 1/5)` and `(4/5, 1)`. -/
def cellWt [Nonempty V] (r : HalfCube.Cell S.U) (x : S.U → ℝ) : ℝ :=
  HalfCube.wt r (HalfCube.sc (S.stretch x))

/-- The mirror function of a cell: the distance from the boundary of the ball, plus what is missing
to the largest weight.  The mirror is its set of zeros.  Near a corner these functions are the
coordinates of the corner. -/
def mir [Nonempty V] (r : HalfCube.Cell S.U) (x : S.U → ℝ) : ℝ :=
  (1 - ‖x‖) + ((⨆ r', S.cellWt r' x) - S.cellWt r x)

/-- The cells whose mirror meets `W`. -/
def Mirror [Nonempty V] : Type := {r : HalfCube.Cell S.U // ∃ x ∈ S.W γ l, S.mir r x = 0}

end Sphere

/-- The space made by reflection in the zeros of the functions `m j ≥ 0`: a sign for each `j` with
`m j x ≠ 0`.  No quotient is needed. -/
def Reflect {X J : Type} (m : J → X → ℝ) : Set (X × (J → ℝ)) := {p | ∀ j, |p.2 j| = m j p.1}

section Parts

variable {V I : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {Γ : Type} [Group Γ]

/-! ## 5. Part F: `W`, its covering, its mirrors, its charts, and `beta` -/

/-- The covering of `W` and the mirrors in it, see `StatementWCover`. -/
structure IsWCover [Nonempty V] (S : Sphere G I) (γ : Voltage G Γ) (l : Γ →* Multiplicative ℤ)
    (χ : γ.Cgrp →* Multiplicative ℤ) {E : Type} [TopologicalSpace E] [MulAction χ.ker E]
    (p : E → S.W γ l) : Prop where
  covering : IsQuotientCoveringMap p χ.ker
  point : IsWeakPoint E
  /-- A lift of a mirror, cut with the mirrors of smaller cells, is simply connected and acyclic.
  In particular it is not empty. -/
  lifts : ∀ (r : S.Mirror γ l) (s : Finset (S.Mirror γ l)), (∀ r' ∈ s, r'.1 ≤ r.1) →
    (∀ r' ∈ s, ∀ r'' ∈ s, r'.1 ≤ r''.1 ∨ r''.1 ≤ r'.1) →
      ∀ x : E, S.mir r.1 (p x) = 0 →
        IsWeakPoint ↥{z : E | z ∈ connectedComponentIn {z | S.mir r.1 (p z) = 0} x ∧
          ∀ r' ∈ s, S.mir r'.1 (p z) = 0}
  /-- Mirrors that meet belong to comparable cells. -/
  comparable : ∀ (r r' : S.Mirror γ l) (x : S.W γ l), S.mir r.1 x = 0 → S.mir r'.1 x = 0 →
    r.1 ≤ r'.1 ∨ r'.1 ≤ r.1
  /-- The stabilizer of a lift is detected by `e`. -/
  stab : ∀ e, γ.IsCount e → ∀ (r : S.Mirror γ l) (x : E) (n : χ.ker), S.mir r.1 (p x) = 0 →
    n • x ∈ connectedComponentIn {z | S.mir r.1 (p z) = 0} x → e (n : γ.Cgrp) = 1 → n = 1
  /-- The covering complex of a part of `G` on which `l` is trivial lies in `E`. -/
  base : ∀ (P : Subgroup Γ) (V₁ : Set V), γ.IsSub P V₁ → (hP : ∀ a ∈ P, γ.ofG a ∈ χ.ker) →
    ∃ q : C(Realization (γ.cover P V₁), E),
      (∀ ξ, (p (q ξ) : S.U → ℝ) = S.lam (Voltage.push ξ.1)) ∧
        ∀ (a : P) (ξ ξ' : Realization (γ.cover P V₁)),
          (∀ b : P × V₁, ξ'.1 (a * b.1, b.2) = ξ.1 b) → q ξ' = (⟨γ.ofG a, hP a a.2⟩ : χ.ker) • q ξ
  /-- `beta` keeps every mirror, and for each `t` with `χ t = 1` it lifts to a homeomorphism that
  acts on the group as conjugation by `t`. -/
  beta : ∃ β : S.W γ l ≃ₜ S.W γ l,
    (∀ (r : S.Mirror γ l) (x : S.W γ l), S.mir r.1 x = 0 → S.mir r.1 (β x) = 0) ∧
      ∀ (t : γ.Cgrp) (_ : χ t = Multiplicative.ofAdd 1), ∃ β' : E ≃ₜ E, (∀ x, p (β' x) = β (p x)) ∧
        ∀ (n n' : χ.ker) (x : E), (n' : γ.Cgrp) = t * n * t⁻¹ → β' (n • x) = n' • β' x

/-- **Part F**: `W` is compact, the reflected space has charts, and mirrors that meet belong to
comparable cells.  No covering space is used. -/
def StatementF : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (I Γ : Type)
    [Fintype I] [Group Γ] (S : Sphere G I) (γ : Voltage G Γ) (l : Γ →* Multiplicative ℤ),
      IsCompact (S.W γ l) ∧
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin S.dim))
        (Reflect fun (r : S.Mirror γ l) (x : S.W γ l) ↦ S.mir r.1 x)) ∧
      ∀ (r r' : S.Mirror γ l) (x : S.W γ l), S.mir r.1 x = 0 → S.mir r'.1 x = 0 →
        r.1 ≤ r'.1 ∨ r'.1 ≤ r.1

/-- **The covering of `W`**, from the covering of `Theta`.  Not proved in Lean.  As long as this is
so, the final theorem takes it as a visible hypothesis. -/
def StatementWCover : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (I Γ : Type)
    [Fintype I] [Group Γ] (S : Sphere G I) (γ : Voltage G Γ) (l : Γ →* Multiplicative ℤ)
    (χ : γ.Cgrp →* Multiplicative ℤ), γ.IsUniversal → γ.IsChi l χ →
      ∀ (E : Type) [TopologicalSpace E] [MulAction γ.Cgrp E] (p : E → S.Theta),
        IsThetaCover S γ p →
          ∃ (E' : Type) (_ : TopologicalSpace E') (_ : MulAction χ.ker E') (p' : E' → S.W γ l),
            IsWCover S γ l χ p'

/-! ## 6. Part G, first half: a chart around the copy of a subcomplex -/

/-- The unit sphere in the kernel of a linear function on the space of the fan. -/
def Slice (φ : (I → ℝ) →ₗ[ℝ] ℝ) [Fintype I] : Set (I → ℝ) := {z | ‖z‖ = 1 ∧ φ z = 0}

/-- **Part G, first half.**  Let `V₁` be a set of vertices on which `zeta` is `0`, and `φ` a linear
function with opposite values on the two rays of each `y` in `V₁`.  Then a neighbourhood of the copy
of the complex of `V₁` in `W` is an open piece of the sphere `Slice φ`; on the copy the
homeomorphism is the radial projection.  If `S.IsUnit`, then such a `φ` exists, with `c = 1`. -/
def StatementG : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (I Γ : Type) [Fintype I] [Group Γ]
    (S : Sphere G I) (γ : Voltage G Γ) (l : Γ →* Multiplicative ℤ) (V₁ : Set V)
    (φ : (I → ℝ) →ₗ[ℝ] ℝ) (c : V → ℝ), V₁.Nonempty →
      (∀ y ∈ V₁, ∀ z ∈ V₁, G.Adj y z → γ.zeta l y z = 0) →
        (∀ y ∈ V₁, 0 < c y ∧ φ (S.w (S.ι (y, true))) = c y ∧ φ (S.w (S.ι (y, false))) = -c y) →
          ∃ j : OpenPartialHomeomorph (S.W γ l) (Slice φ),
            ∀ ξ ∈ Realization G, (∀ y, ξ y ≠ 0 → y ∈ V₁) → ∃ x ∈ j.source,
              (x : S.U → ℝ) = S.lam ξ ∧
                (j x : I → ℝ) = ‖S.toFan (S.lam ξ)‖⁻¹ • S.toFan (S.lam ξ)

end Parts

end

end GroupApproximation.Aspherical
