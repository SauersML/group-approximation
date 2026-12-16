---
rg: 2
id: smooth-hotels-copy-only-neutral-elements
kind: claim
title: "In a group of C^1 diffeomorphisms of the closed interval, the group that is copied in the copying criterion has derivative 1 at all its fixed points; and if the rooms lie in a row, some orbit grows exponentially in every order-preserving action in which the central element c moves a point"
distinct_from:
  piecewise-projective-groups-have-no-infinite-hotel: "That is about maps with finitely many pieces, which have finitely many supporting intervals, and excludes the hotel. This is about C^1 maps, counts fixed points with a given derivative, and restricts the hotel without excluding it."
  three-rooms-contain-a-free-group: "That uses the mirror and three rooms and excludes classes of groups. No smoothness and no order occur there."
  a-hotel-with-an-invariant-measure-needs-fast-orbits: "That needs an invariant probability measure. Theorem C here has no measure; it needs an order, and uses the switch x and the central element c."
---

**The question.** Can a group of C^1 diffeomorphisms of a closed interval fail to be hyperlinear? By Thurston's stability theorem finitely generated groups of this kind are locally indicable, and there are locally indicable groups that are not hyperlinear (`locally-indicable-group-that-is-not-hyperlinear`). So this is the next step. In this repository and in one web search (2026-12-16) we found neither an answer nor a place that asks. Here is what smoothness demands of the criterion `nonhyperlinear-by-copies-of-a-perfect-group` that gives those examples.

**In words.** In that criterion one group `A` is copied into infinitely many rooms, and one move works in all rooms at once. Conjugation by smooth maps does not change the derivative at a fixed point. So if a guest had a fixed point with derivative 2, the move that works in all rooms would have infinitely many fixed points with derivative 2. They would accumulate, and where fixed points accumulate the derivative is 1. *So all guests are neutral.* Neutral groups move slowly. But the switches of the rooms, if the rooms lie in a row, cannot all move slowly.

## The theorems

All maps preserve the orientation. `Diff` denotes the group of C^1 diffeomorphisms of the closed interval `[0,1]`; at the ends the derivative is one-sided. A fixed point `y` of `f` is *neutral* if `f'(y) = 1`, and *hyperbolic* if `f'(y) != 1`.

**Theorem A (for each number, a hotel copies only finitely many fixed points with that derivative).** Let `P` be a group, `N` a set, and let `b -> b_k` (`k in N`) and `b -> b_oo` be homomorphisms from `P` to `Diff`. Let `P_k` be the image of the first. Suppose that `P_j` commutes with `P_k` for `j != k`, and that `b_oo b_k^-1` commutes with `P_k` for all `b in P`, `k in N`. Let `a` be in the commutator subgroup `[P,P]`, and let `l != 1` be a positive number. Then

    the number of k in N such that a_k has a fixed point with derivative l
      is at most   the number of fixed points of a_oo with derivative l,   and this is finite.

**Corollary.** Let `G` satisfy (H1) to (H4) and (H0) of `nonhyperlinear-by-copies-of-a-perfect-group`, and let `phi : G -> Diff` be any homomorphism. Then for every `a` in `A` all fixed points of `phi(a)` are neutral.

**Theorem B (neutral groups move slowly).** Let `S` be a finite set in `Diff` that contains 1 and the inverses of its elements, and `H` the group that it generates. Let `D_n` be the maximum of `|log w'(x)|` over all `x` in `[0,1]` and all products `w` of `n` elements of `S`. If all fixed points of all elements of `H` are neutral, then `D_n / n -> 0`. Hence:

1. If `I` is an open interval in `[0,1]`, not empty, such that any two of the intervals `wI`, `w in H`, are equal or disjoint, then the number of different intervals `wI`, `w` a product of `n` elements of `S`, is at most `exp(D_n)/|I|`. So it grows more slowly than every exponential.
2. There are no `f, g` in `H` and no closed interval `I` of positive length such that `f(I)` and `g(I)` are disjoint and contained in `I`.
3. No element `b != 1` of `H` is exponentially distorted: there is no `C` such that for every `i >= 2` the power `b^i` is a product of at most `C log i` elements of `S`. In particular `H` contains no group `BS(1,n) = <a, b | a b a^-1 = b^n>` with `n >= 2`.

**Theorem C (rooms in a row need a fast orbit).** Let `G` satisfy (H1), (H2) and (H3) of `nonhyperlinear-by-copies-of-a-perfect-group` with `c != 1`. *Rooms in a row* means: there are different rooms `k(j)`, one for each integer `j`, and an element `t` of `A` such that the elements `z_j = p_(k(j)) z_o p_(k(j))^-1` satisfy `t z_j t^-1 = z_(j+1)` for all `j`. Suppose this, and let `y = p_(k(0))`. Let `G` act on a totally ordered set by maps that preserve the order, and let `q` be a point with `cq != q`. Then there is a finite subset `S` of `G` such that for every `n` at least `2^(n/2)` points of the form `gq`, `g` a product of `n` elements of `S`, are different. The set `S` depends neither on the action nor on `q`.

**Corollary D (someone in a smooth hotel is not neutral).** Let `G` satisfy (H0) to (H4) with `c != 1` and rooms in a row as in Theorem C, and let `phi : G -> Diff` be a homomorphism with `phi(c) != 1`. Then all fixed points of `phi(t)` are neutral, but the group generated by `phi(t)` and `phi(y x y^-1)` contains an element with a hyperbolic fixed point.

## What this means for the question

- *A known way to smooth an action.* Kim, Matte Bon, de la Salle and Triestino, *Subexponential growth and C^1 actions on one-manifolds*, arXiv:2410.02614v1, Theorem 3.1: if a countable group acts on a countable cyclically ordered set, preserving the order, and all orbits have subexponential growth, then it acts on the circle by C^1 diffeomorphisms that permute intervals as the group permutes the points. With one more point that is fixed this gives actions on `[0,1]` for totally ordered sets. So the question would be answered by a countable group `G` as in the criterion that acts on a countable totally ordered set, preserving the order, such that `c` moves a point and all orbits have subexponential growth. The action need not be faithful: the criterion sends `c` to 1 in every homomorphism from `G` to the unitary group of a tracial ultraproduct of matrix algebras, so already the image of `G` is not hyperlinear if `c` is not trivial in it.
- *Rooms in a row do not allow this* (Theorem C). The three ordered groups to which this repository applies the criterion all have rooms in a row. In `locally-indicable-not-hyperlinear-from-a-free-group-proof` take the rooms `k_j` and the shift `t` that moves each of them to the next. In `left-orderable-group-that-is-not-hyperlinear-proof` and `locally-indicable-group-that-is-not-hyperlinear-proof` the rooms are dyadic numbers, `A` contains elements `t` of a Thompson group (its lift, or the group `F` of a small interval inside the set of rooms), and `t b_k t^-1 = b_(tk)`; take `t` with a fixed point on the circle or interval (for the circle, a lift of an element of `F` that is not trivial), a room `k(0)` that `t` moves, and `k(j) = t^j k(0)`; because of the fixed point these rooms are different. That each room has its own letter `p_k` there does not matter. So no action of these groups on a totally ordered set that preserves the order, and in which `c` moves a point, can be made smooth in this way. It does not follow that they have no C^1 action. One can still look for slow orbits in groups of another kind, in which no element of `A` moves infinitely many rooms in a row.
- *What an example must look like* (Corollary D). With rooms in a row: neutral guests, and a hyperbolic fixed point somewhere else in the group. We know neither an example nor an obstacle.

## Remarks

1. *The circle.* Theorem B holds for C^1 diffeomorphisms of the circle, with the same proof: distances are measured along the circle, `r` is less than half of its length, so that `I_i` is an arc, and `J` is the part of the arc `I` between `f(I)` and `g(I)`. Consequence 3 needs a further condition there, for example that some power `b^q != 1` has a fixed point: a rotation of finite order has only finitely many powers. Theorem A holds there for all `a` in `[P',P']`, where `P' = [P,P]`: a homeomorphism that preserves a finite set `F_k` on the circle permutes it cyclically, so `P'` fixes its points, and the two homomorphisms to the positive real numbers are defined on `P'`. For `a` in `[P,P]` alone the bound is false (examples of both readers, with one room).
2. *Compactness is needed in the proof of A.* On an open interval the sets `F_k` and `F_oo` can be infinite, and what commutes with `a_k` can shift `F_k`.
3. *What Theorem A does not say.* Under the hypotheses of Theorem A alone, infinitely many `a_k` can have hyperbolic fixed points, with derivatives that tend to 1. In the corollary this cannot happen: `a_k` is in `A` for every `a` in `P`, so all its fixed points are neutral.
4. *Which hypotheses the corollary uses:* (H0), (H4), the first half of (H3), and that there are infinitely many rooms.

## Attempts

- *Smoother maps, 2026-12-16, by hand, not finished.* For C^2 diffeomorphisms Kopell's lemma (from memory) says: if `f` and `g` are commuting C^2 diffeomorphisms of `[0,1)`, `f` has no fixed point in `(0,1)` and `g` has one, then `g` is the identity. If the move that works in all rooms commutes with a shift of the rooms, this should exclude the hotel. What is missing: the supports of commuting copies can overlap or be nested, so one first has to find an interval on which the lemma applies.

**Novelty.** The main step of Theorem B, from exponential growth of derivatives to a hyperbolic fixed point by Pliss's lemma, is known for C^1 foliations: Hurder and Langevin, *Dynamics and the Godbillon-Vey class of C^1 foliations*, arXiv:1403.0494, Section 5 (we saw excerpts only). The second consequence is probably known too (Deroin, Kleptsyn and Navas; from memory). That hyperbolic fixed points are an obstacle to smoothing an action is a known theme; arXiv:1706.05704 uses it for the group of Lodha and Moore and for some groups of Monod (we saw an excerpt only). For Theorems A and C we know no source; the searches of 2026-12-16 had the topic words C^1 actions on the interval, hyperbolic fixed points, subexponential growth, Pliss's lemma.

**Status.** Proved by hand in `smooth-hotels-copy-only-neutral-elements-proof`. One AI agent who had not seen it before checked Theorems A and B, another one Theorem C and the third consequence of B; both found small errors in the remarks, the title and the proof of the third consequence, which are repaired. The third consequence of B was proposed by the first of them and checked by the second. The second also checked Corollary D, and proposed the present form of the hypothesis of Theorem C. No human expert has read this, and it is not formalized.
