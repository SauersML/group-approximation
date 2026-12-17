---
rg: 2
id: separable-transitive-banach-space-is-hilbert
kind: claim
root: true
title: "Every separable Banach space whose linear isometries act transitively on the unit sphere is a Hilbert space"
---

**OPEN (17 December 2026). Nobody claims the title here.** This is the rotation problem of S. Mazur, from Banach's book of 1932.

**In plain words.** A ball looks the same from every point of its surface. In finite dimensions this forces it to be a round ball or an ellipsoid. Is that still true in infinitely many dimensions, if the space is not too large?

## What is known

- *Finite dimensions:* yes (Mazur).
- *Nonseparable spaces:* no (Pelczynski and Rolewicz; certain L_p spaces).
- *Dense orbits are not enough:* the isometries of `L_p[0,1]`, `1 <= p < oo`, have dense orbits on the sphere.
- A separable transitive space has a strictly convex and smooth norm, and its dual is almost transitive (Ferenczi and Rosendal).
- *Two halves, both open in the survey* of F. Cabello Sánchez, V. Ferenczi and B. Randrianantoanina, *On Mazur rotations problem and its multidimensional versions* (São Paulo J. Math. Sci. 16, 2022, https://arxiv.org/abs/2012.08344): must such a space be isomorphic to a Hilbert space, and can a Hilbert space carry another transitive norm?

*All of this is from search excerpts of 17 December 2026 (four searches); no paper was read in full. We found no solution.*

## What is proved here

- `skew-operators-in-all-directions-give-transitivity`: if bounded skew operators move every point of the sphere in every direction at bounded cost, the space is transitive. For this road a nonseparable or an approximate finite-dimensional example is enough to answer the question with no.
- `families-moving-every-line-need-2n-minus-3-operators`: such a family on `R^n`, `n = 2^k + 1`, has dimension at least `2n - 3`.
- `free-rotations-about-a-point-keep-the-bound`: to a bounded function that a group of rotations changes only by quadratic forms, one can freely add rotations about a point, with the same bound (used in Attempt 11).

## Where it is blocked, and paths

**The missing object.** Either a separable transitive space that is not Hilbert, or a reason why there is none. In every attempt below a compactness or averaging argument comes back in and pushes the space to Hilbert space: a limit of small motions is a Gaussian diffusion, an invariant measure gives an invariant `L_2` norm, many independent skew operators average to one of rank two, an algebra gives derivations that should be inner. So a counterexample seems to need a group that is transitive on points but not on pairs of points, with bounded actions that cannot be averaged.

**Path 1. Lipschitz.** Find a norm-closed Lie algebra of skew operators on a real Hilbert space that moves every point in every direction, is not transitive on pairs in general position and does not come from an associative algebra; then a bounded action of it that is not similar to an orthogonal one. *First step:* finitely many generators that neighbouring tasks share. *Killed by:* a proof that transitivity on points with uniform bounds forces it on pairs.

**Path 2. Unbounded operators.** Skew operators with a common core, and an argument of Nash-Moser type for exact orbits. *First step:* one non-Hilbert example with dense orbits and tame estimates. *Killed by:* a proof that the estimates lose too much at each step.

**Path 3. The other answer.** Show that condition (K) of the first page above forces a Hilbert space. *First step:* transitivity on pairs from (K). *Killed by:* an example for Path 1.

**Path 4. Steps of size |x - x'|^(1/2) (heuristic).** Ask only that `x` goes to `x'` by an isometry `g` with `|g - 1| <= C|x - x'|^(1/2)`. Then many small independent steps no longer average to a rotation of rank two, and exact transitivity would still follow, because the errors shrink geometrically. *First step:* extend a bounded function with Lipschitz gradient over infinitely many new pieces at once, keeping the Lipschitz constant and respecting the group. *Killed by:* a proof that every bounded action obtained this way is similar to an orthogonal one.

## Attempts

*Eleven attempts of 17 December 2026 by an AI agent. All failed. "Proved" is said where something is proved; the rest is calculation by hand. It was read by one other AI agent, but not checked line by line.*

**Attempt 1. A generic limit among all Banach spaces.** Build the space as a limit of countably many steps: given `x, x'` close, a finite set `F` and `e > 0`, enlarge the space and add an isometry `t` with `tx = x'`, within `e` of the identity on `F`. One step is possible if the slices of the dual ball at `x` are small on `F`. *Where it breaks:* the step gives only the largest norm, which is not smooth, and every point of the completion has to be a smooth point. Points reached by slowly converging sequences escape every countable list of requirements.

**Attempt 2. A fixed constant of 2-smoothness.** The same step inside the class `|x+y|^2 + |x-y|^2 <= 2|x|^2 + 2C^2|y|^2`, with the new isometry from `L_2` averages. It works to first order. *Where it breaks:* at second order. If `(x, y)` is an equality pair for `C`, each part of an `L_2` decomposition must send it to an equality pair again, and the correction does not. The loss per step is not summable, so the constant diverges.

**Attempt 3. Subspaces of `L_p` whose elements never vanish,** `p` not an even integer, from convex bodies. Free amalgamation works where conditional densities are jointly log-concave. *Where it breaks:* an isometry close to the identity is a coupling close to the diagonal. Its powers converge to a diffusion that preserves log-concavity, and only the Ornstein-Uhlenbeck process does that (Kolesnikov, quoted from memory). So the law is Gaussian and the space is Hilbert.

**Attempt 4. Fisher information in place of convexity.** The condition is exact under independent sums and passes to subspaces. *Where it breaks:* after a short time of a Langevin coupling the defect has the wrong sign unless the law is Gaussian (computed for constant noise and the measure-preserving case only). With an invariant probability measure the `L_2` norm is invariant, so the motion has to change the density.

**Attempt 5. Fields of Hilbert norms with bounded distortion.** `N(x)^p = integral of q_w(x)^(p/2)`, all `q_w` comparable up to a factor `C`; a new isometry turns inside each `q_w`. *Where it breaks:* at the extreme directions of a pair the needed coupling is forced to be 0, and amalgamation over a common line has no completion that is monotone in the data, so `C` grows at each step.

**Attempt 6. Many random skew operators.** A Euclidean norm plus a small function, with skew operators from a random subspace of `so(n)` of dimension `Cn`. Every point is moved in every direction at bounded cost. *Where it breaks:* for large `C` the same subspace moves pairs freely (a net argument, not written out). Then Birkhoff orthogonality is symmetric, and the space is Hilbert.

**Attempt 7. Transitivity from Kadison's theorem.** The unitary group of an irreducible C*-algebra is transitive on the sphere; deform this action to a bounded one that is not similar to a unitary one. *Where it breaks:* a bounded cocycle is inner on the powers of one element, so it is Lipschitz in the operator norm and differentiates to a bounded Lie derivation of the skew part, which should be inner (one source still to be checked).

**Attempt 8. A positive answer from the geometry of the sphere.** Under (K) the sphere is a homogeneous Riemannian manifold, and a symmetric trilinear form measures the distance from Hilbert space. Follow the orbit in a direction where this form is largest. *Where it breaks:* the logarithmic spiral satisfies all the local equations, so boundedness has to enter, and it enters only through averaging.

**Attempt 9. A positive answer from two points at once.** Compare the second derivatives of the norm at two points where their ratio is largest. *Where it breaks:* the equations say only that the pair is a critical point. If skew operators that fix one point still move the other in all directions, the space is Hilbert, but nothing gives this.

**Attempt 10. Few operators, one task each.** Infinitely many generators, each moving one point to one other and free of the others elsewhere. *Where it breaks:* a point lies near infinitely many of the chosen points. The average of `m` generators has free parts of size about `1/sqrt(m)`, so the closed algebra contains the rotation of rank two, and then all of them.

**Attempt 11. The square-root regime.** To first order, a bounded action that is not orthogonal is a bounded function `k`, homogeneous of degree 2 and not quadratic, that every group element changes only by a quadratic form. If the gradient of `k` is Lipschitz, one can add freely a one-parameter group that fixes a point `x` and turns everything orthogonal to `x` into new directions, and `k` extends with the same bound (`free-rotations-about-a-point-keep-the-bound`). *Where it breaks:* at the second new generator. The extended `k` is still bounded, but its gradient is not Lipschitz: with `N` independent pieces it changes by a fixed amount over a distance of about `1/sqrt(N)`. Moving `x` to a different point `x'` was not done.
