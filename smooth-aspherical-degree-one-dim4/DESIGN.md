# Design of the formal proof

Goal (`SmoothAsphericalDimFour.Statement` in `SmoothAsphericalDimFour/Challenge.lean`): for every `n ≥ 4` there
is a closed connected orientable aspherical smooth `n`-manifold with a self-map of degree one that is onto and
not injective on `π₁`.

## Sources

Two written proofs are in the main repository.

* **A** `research/smooth-aspherical-degree-one-kernel-from-dimension-4-proof.md`: knot group of the
  Whitehead double of the square knot, a fan in `R^6`, slice-disc exteriors.
* **B** `papers/aspherical/aspherical.tex`: Baumslag's group, unit squares in `Z^4`, planes and a polytope
  in `R^6`. Smooth from the start.

## Choice: B

A builds a topological manifold and smooths it at the end. That needs "a triangulated 4-manifold is PL"
(Perelman, Moise, Alexander) and "PL = smooth in dimension 4" (Cerf, Hirsch-Mazur). Formalizing these is far
beyond the rest of the work, so A is not used. B needs neither.

B also has the same group as the Lean proof of the topological version in dimension `≥ 630` (folder
`aspherical-hopf-question`): `A = ⟨x, y | y₁ y y₁⁻¹ = y²⟩`, `Γ = ⟨A, s | s x s⁻¹ = y⟩`. Its 60 000 lines are
copied here (namespace renamed) and reused.

## Shortcuts relative to B

1. **No manifold with corners.** Work on an open smooth 4-manifold `W⁺` with smooth functions `g_r`; the
   compact piece is `W = {g_r ≥ 0}`, and the `g_r` that vanish at a point have independent differentials. The
   reflected manifold is the regular zero set `M = {(w, u) ∈ W⁺ × R^J : u_r² = g_r(w)}`. One general
   lemma (regular zero sets are smooth manifolds) gives the smooth structure. Corner charts for the
   topological theorems already in Lean (`davis_manifold_of_lifts`, the degree arguments) come from the
   same lemma.
2. **No smoothed neighbourhood `V` and no abstract piece `V°`.** In B, `V ∪_∂ V°` is `S¹ × S³`: `S⁴` without
   two balls, plus the handle `∂(d × D) × [0,1]`. So `V°` is the complement of `V` in `S¹ × S³`, and the
   exchange is: cut the polyhedron `X = L₁'` out of `W` and glue in `T ∖ X`, `T = S¹ × S³`, along a
   neighbourhood `O` of `X` that embeds smoothly and openly in both. This is the exchange already in Lean
   (`ontoAnswerIn_of_exchange`, there with `T = Circle × S`). The glued space is smooth because it is a union
   of two open smooth manifolds along an open diffeomorphism; `X` need not be smooth.
3. **`n > 4`**: product with a torus (`f × id`). Needs: `H_{n+1}(M × S¹) ≠ 0` (Mayer-Vietoris, already in
   Lean), `π_k` of a product, smooth products (Mathlib).
4. `T` as a quotient of `R⁴ ∖ 0` (or of `S⁴` minus two points) by a dilation: smooth by Mathlib's quotient
   manifolds.
5. Where B uses flows of vector fields (Lemma `lem:move`), use compositions of maps `id + small smooth
   field`, which are diffeomorphisms for a small Lipschitz constant; no smooth dependence of ODE flows.
6. **The core is a smooth domain.** The exchange in Lean cuts out a core `{ρ = 0}` of a conical space `O`
   and glues by the flip `ρ -> 1/ρ`. Take as core not the polyhedron `X` but a smooth compact neighbourhood
   `N` of it, and as `ρ` the collar coordinate. Then the flip is smooth and the new manifold is smooth with no
   further work (`Smooth/Cone.lean`, `Smooth/Exchange.lean`). `N = {F >= 1/2}` for the random-cube function
   `F` of the cubical complex (`Geometry/Thicken.lean`).
7. **Davis.** The existing files use a collared reflected space; the smooth manifold here is `{u² = g(w)}`.
   A homeomorphism between the two is needed (topological collars of the mirrors suffice).

## What exists in Lean and is reused (copied files)

| need | files |
|---|---|
| row of groups, `N`, the killed subgroup | `Aspherical/Row*.lean`, `TorusGroup.lean`, `HNNTree.lean` |
| singular homology, Mayer-Vietoris, spheres | `Topology/*.lean`, `Construction/*.lean` |
| acyclic coverings, Hurewicz-type statement | `AcyclicCovering.lean`, `WeakContractible.lean` |
| exchange and its homotopy theory | `Exchange*.lean`, `Glue*.lean`, `Conical*.lean` |
| Davis reflection, asphericity | `Reflection.lean`, `Davis.lean`, `Chamber*.lean` |
| degree, top homology, onto `π₁` | `ManifoldDegree/*.lean`, `Mirror*.lean`, `CoversOnce*.lean` |

## What must be formalized from scratch

In the order of the proof.

1. **Smooth foundations** (`Smooth/*.lean`): regular zero sets are smooth manifolds; the reflected manifold;
   gluing two smooth manifolds along an open diffeomorphism; products with tori.
2. **The squares** (B, Section 4): the complex `K ⊂ L₁ ⊂ L` in `Z⁴`, triangulated; `L` is a `K(Γ,1)` and `L₁` a
   full `K(A,1)` (in the form `Voltage.IsUniversal`, `Voltage.IsSub`).
3. **Lemma `lem:U`**: the complement of `K` in `S⁴` has a simply connected acyclic infinite cyclic cover. Route:
   the complement retracts onto a finite dual cubical complex; check a collapse by `decide`.
4. **The place of `X` in `T = S¹ × S³`** and the smooth embedding `O → T` (B, Lemma `lem:V`).
5. **Planes, polytope, complement of the planes** (B, Section 5): `lem:planes`, `lem:compl`, `lem:faces`,
   `lem:cut`.
6. **Tubes and `Θ`** (B, Section 6): `lem:tubes` (smooth partitions of unity), `lem:Theta` (`Θ` is a `K(C,1)`),
   `lem:torus`.
7. **`W`, `β`** (B, Section 7): the map `h`, the flow, mirrors, `β` a diffeomorphism.
8. **The place of the piece** (B, Section 8): `lem:Lsharp`, `lem:move`, `lem:graph` (implicit function theorem),
   `lem:incl`.
9. **Assembly**: the exchange with `T`, the lifts of the mirrors, Davis, degree.

## Risks

* Items 5 to 8 are analysis that has been read only by AI agents, and B's Sections 5 to 8 had only a spot check
  (the adversarial review reviewed A). Formalizing is the check; if a step fails, it is repaired here.
* Item 3 is a finite computation; its size for the kernel must be kept under control.
