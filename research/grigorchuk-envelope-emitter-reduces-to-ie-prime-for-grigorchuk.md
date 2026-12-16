---
rg: 2
id: grigorchuk-envelope-emitter-reduces-to-ie-prime-for-grigorchuk
kind: claim
title: The branch set at the emitter of Grigorchuk's finitely presented envelope is two free orbits of a finite-index subgroup B of the Grigorchuk group, one through each level-one section; so a finite-type (IE′) blow-up of that emitter exists only if B has an SFT compactification, and the branch envelope hands the emitter problem back to its input
distinct_from:
  stabilizer-engines-embed-in-every-branch-compactification: that treats the free-product emitter of Z/2 * S, whose branch set is the free S-orbit S; this treats the ascending-HNN emitter of Grigorchuk's envelope, with a fixed end and a homogeneous branch set G/φ(G), and identifies that set with two free orbits of a finite-index subgroup of G through level-one sections.
  finite-type-branch-blow-ups-are-sft-compactifications: that gets SFT compactifications from metric seeds (Cannon cones) for hyperbolic S; this shows that the Grigorchuk envelope needs the same object for the Grigorchuk group, where no seed mechanism is known.
---

**ESTABLISHED** for items 1–3 (lane proof, bh-e3prime, 2026-09-18; elementary). *Corrected 2026-12-15:* an independent AI referee
found that the last bullet of item 2 was false for the second half of the branch set, and supplied the present form of items 2
and 3, which a second AI referee then checked. The main conclusion is unchanged.
Item 4 is **OPEN**. The answer to the coordinator's test is: *not yet a concrete (IE′) instance*,
and exactly why.

## Setting

- `G = ⟨a, c, d⟩` is the first Grigorchuk group, with `b = cd` and wreath recursion `ψ`.
- `φ` is Lysionok's substitution, and `ψ(φ(g)) = (θ(g), g)`, where `θ : G -> ⟨a, d⟩ ≅ D_8` has
  `θ(a) = d`, `θ(c) = θ(d) = a`, and hence `θ(b) = 1` (`grigorchuk-type-vertex-groups-fail-ss-hard-at-the-emitter`,
  item 2).
- `H = G*_φ = ⟨G, t | t^(-1) g t = φ(g)⟩` is Grigorchuk's finitely presented envelope, and `T` its
  Bass–Serre tree with base vertex `v_0 = G`.

## Statement

1. **The emitter.**
   - Each vertex has exactly one *up-edge* (the translate of `[v_0, t v_0]`, stabilizer `G`).
   - Each vertex has the *down-edges* `h [v_0, t^(-1) v_0]` for `h ∈ G/φ(G)`, with stabilizer
     `φ(G)`. These are infinitely many.
   - `H` fixes the end `ω = lim t^n v_0`.
   - So the engine lives on a compact open *horoball* reduction avoiding `ω`, as for `BS(1,2)` and
     the odometer. Its emitters are the vertex points, and the branch set at `v_0` is the `G`-set
     `G/φ(G)`.
2. **The branch set is two copies of `B`, one through each section.** Put `S_1 = St_G(1)`, of index 2. Then
   `G/φ(G) = S_1/φ(G) ⊔ a·S_1/φ(G)`, and the map `(x, y) ↦ x θ(y)^(-1)` induces an
   `S_1`-isomorphism
   `S_1/φ(G) ≅ O`, where `O ⊆ G` is the orbit of `1` under the action `g·z = g|_0 · z · θ(g|_1)^(-1)` of `g ∈ S_1`.
   - Let `B = ker θ`, the normal closure of `b`, of index 8 in `G`. On the finite-index subgroup
     `L_0 = {g ∈ S_1 : g|_1 ∈ B}` this action is left multiplication by `g|_0`.
   - `ψ(L_0) = B × B` and `O = B`. So `S_1/φ(G)` is one free orbit of `B`, acting through the first section, and
     `a·S_1/φ(G)` is one free orbit of `B`, acting through the second section.
   - So as an `L_0`-set the branch set is two copies of `B`, and the two factors of `B × B` act separately, each on its own
     copy. No nontrivial element of `G` acts trivially on the whole branch set.
3. **Reduction.**
   - A finite-type blow-up of this emitter, in the sense of the parent nodes, is a `G`-equivariant
     compactification `K` of `G/φ(G)` in which `G/φ(G)` is an isolated dense orbit and which is
     conjugate to an SFT in which that point has dense orbit.
   - Such `K` exists only if `B` has an SFT compactification: an SFT with an isolated, dense, free orbit. It is the closure of
     `S_1/φ(G)` in `K`, on which `B` acts through the first section. That is (IE′) for the Grigorchuk group, up to
     commensurability. The converse (inducing back to a `G`-compactification of `G/φ(G)`) is not claimed.
   - The remainder of that SFT compactification is infinite, by the two-defect argument written out below. `G`, and so `B`, is
     one-ended, because a finitely generated infinite
     torsion group fixes a vertex in every tree action (Serre) and so does not split over a finite
     subgroup (Stallings).
   - So by part 3(a) of `finite-type-branch-blow-ups-are-sft-compactifications`, applied to `B`, the remainder is also
     clopen-indecomposable.
4. **Open: (IE′) for the Grigorchuk group.** No seed mechanism is known.
   - The Cannon distance-gradient seed of `finite-type-branch-blow-ups-are-sft-compactifications` needs
     (TP): cones determined by bounded tails, hence finitely many cone types. Then the geodesic language
     would be regular for that generating set. This lane expects that to fail for a group of
     intermediate growth, but did not prove it.
   - Strongly aperiodic SFTs on `G` are recalled from the literature (Barbieri), not re-read. They are
     the opposite object: no isolated points.

## Proof

**Item 1.**
- `t^(-1) G t = φ(G) <= G` gives `Stab([v_0, t^(-1) v_0]) = G ∩ φ(G) = φ(G)`. The down-edges at
  `v_0` are its `G`-translates, indexed by `G/φ(G)`, which is infinite.
- `t φ(G) t^(-1) = G` gives `G <= t G t^(-1)`, so `G` fixes `t v_0`, and `[v_0, t v_0]` is the only
  edge of its type at `v_0`.
- Iterating, `G <= t^n G t^(-n)`, so `G` fixes the up-ray `(t^n v_0)`. Every vertex stabilizer fixes
  its up-ray, and all up-rays are cofinal, so `H` fixes their common end `ω`.
- The reduction to the clopen set of ends and blow-up points below `v_0` avoids `ω`.

**Item 2.**
- `φ(G) <= S_1`, and `ψ(S_1)` has finite index in `G × G`. It contains `ψ(φ(G)) = graph(θ)`.
- `(x, y) ↦ x θ(y)^(-1)` is constant exactly on the left cosets of `graph(θ)` in `G × G`, and it is
  equivariant for the action `(x, y)·z = x z θ(y)^(-1)`.
- The map is injective on cosets: equal values force `ψ(g^(-1)g') ∈ graph(θ) = ψ(φ(G))`, and `ψ` is
  injective on `S_1`. So it identifies `S_1/φ(G)` with the orbit `O` of `1`.
- For `g ∈ L_0`, `θ(g|_1) = 1`, so `g` acts as `z ↦ g|_0 z`.
- `θ(b) = 1`, and `G/B` and `⟨a, d⟩` both have order 8, so `ker θ = B`. On the generators `b, c, d` and their conjugates by `a`,
  `ψ(S_1)` consists of pairs `(x, y)` with `x ∈ θ(y)B`: the pairs are `(a,c), (a,d), (1,b), (c,a), (d,a), (b,1)`. The set of all
  such pairs is a subgroup of `G × G` that contains `B × B`. `ψ(S_1)` contains `B × B` too: it contains `(b,1)` and `(1,b)`, and both of its
  projections are onto `G`. Modulo `B × B` both groups are the graph of the isomorphism `G/B -> G/B` induced by `θ`. So they are equal.
- So `ψ(L_0) = B × B`, and `O = {x θ(y)^(-1)} = B`. For `g ∈ L_0` with `ψ(g) = (x, y)`, `g·a s φ(G) = a (a g a) s φ(G)` and
  `ψ(a g a) = (y, x)`. So `g` acts on `a·S_1/φ(G)` through `y`.
- The core of `φ(G)` in `G` is trivial: it has infinite index and `G` is just infinite. So `G` acts faithfully on `G/φ(G)`, and
  so does each of its subgroups.

**Item 3.**
- **Finite index.** `K` is also an SFT over the finite-index subgroup `L_0 = B × B`. Let `K_0` be the closure of `S_1/φ(G)` and
  `K_1 = aK_0`, so `K = K_0 ∪ K_1`. Put `N_0 = 1 × B` and `N_1 = B × 1`. Then `N_0` acts trivially on `K_0` and `N_1` on `K_1`.
- **One factor.** The `N_0`-fixed points of `K` are the configurations constant on `N_0`-cosets. They form an SFT over
  `L_0/N_0 = B`. It is the union of `K_0` and the points of `K_1` fixed by `N_0`. The latter are fixed by `N_0 N_1 = L_0`, so they
  are constant configurations, and there are finitely many. So `K_0` is clopen and `B`-invariant in an SFT over `B`, hence an SFT
  over `B` itself. Its free orbit `S_1/φ(G)` is isolated and dense.
- **No finite remainder (two-defect argument).** Let `S` be one-ended, and let `Y = S·y ⊔ P` be an SFT with `y` isolated by a seed
  pattern, `Stab(y) = 1`, `S·y` dense and `P` finite. Let `N` be a finite-index normal subgroup fixing `P` pointwise.
  - For `t ∈ S` and `p ∈ P`, the set of `n ∈ N` with `nty` near `p` is almost `N`-invariant. As `N` is one-ended, `nty` converges
    to one point of `P` as `n → ∞` in `N`.
  - Using finitely many `t`, the configuration `y` agrees outside a finite set `E` with an `N`-invariant configuration `Q`, and
    `n·y → Q`. So `Q ∈ Y`.
  - For `n ∈ N` far out let `z` be `y` on `E`, `n·y` on `nE` and `Q` elsewhere. Every window of `z` is a window of `y`, of `n·y` or
    of `Q`, so `z ∈ Y`. But `z` has the seed pattern at `1` and at `n`. So `z = y = n·y`, against `Stab(y) = 1`.
- **Remainder.** Apply this and the cited parent part to the one-ended group `B`.

## Consequence for the gates

- **The branch envelope creates no room at its emitter.** Blowing up the emitter of Grigorchuk's
  finitely presented envelope requires (as a necessary condition) (IE′) for the Grigorchuk group itself, up to commensurability.
  So the emitter the branch data forced (`grigorchuk-type-vertex-groups-fail-ss-hard-at-the-emitter`)
  cannot be repaired by the finite-type blow-up engine without first solving the input's own emitter
  problem.
- **This is a general feature of self-replicating envelopes.** The argument uses mainly
  `ψ(φ(g)) = (θ(g), g)` with `θ` of finite image, and that `ψ(St(1))` has finite index in `G × G`
  with first projection onto `G` (regular branch and self-replicating). So one expects the same for every
  substitution envelope of this form: a branch set made of free orbits of a finite-index subgroup, each through its own level-one
  section. Only the Grigorchuk case is written out here.
- **The live (IE′) instances stay metric** (`Z`, `Z^2`, free and surface groups).
  - The question for branch inputs is now: does a self-replicating group have an SFT with an isolated
    free orbit, built from its own self-similarity rather than from a metric? That is (IE′)-branch.
  - A positive answer for `G` would give a concrete finite-type blow-up over a branch input, and a
    negative answer would close branch inputs at the emitter.

## Lesson for general BH

**A substitution envelope hands its emitter back to its input.** When a self-replicating group is
finitely presented by an ascending substitution HNN extension `ψ(φ(g)) = (θ(g), g)`, the branch set
at the resulting emitter is made of copies of a finite-index subgroup of the input group, each acting through its own level-one
section (proved here for the Grigorchuk group). So the blow-up engine can repair that emitter only if a finite-index subgroup of the
input (here `B`) already has an SFT compactification.

Finite presentation of branch data therefore moves the problem to (IE′) for the same group; it does
not shrink it. For one-ended torsion inputs the missing object is a seed not built from a metric: an
SFT whose isolated free orbit is pinned down by self-similarity. No such seed is known for any
branch group.
