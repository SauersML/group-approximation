---
rg: 2
id: one-group-with-retreat-depth-near-half-the-length-proof
kind: route
title: "Close every beginning of length just below l/2 to a relator of length l, choose the ends by the local lemma so that no short diagram appears, and repeat at larger scales"
target: one-group-with-retreat-depth-near-half-the-length
requires: []
---

**The idea.** Suppose a group has very many relators of length about `ℓ`, one for *each* beginning `q` of length `a`, a little less than `ℓ/2`. Do not kill the relators, but make them all equal to one central element `x` of order 2. Then over each `q` there are two elements, `q` and `qx`, and the second one is reached by reading the rest of the relator backwards, with about `ℓ/2` letters. So whoever walks from `x` to infinity comes at some time to length about `ℓ/2`. If `x` itself has length about `ℓ`, its retreat depth is about half of its length.

The danger is that several relators together make a shorter word for `x`. With random relators this happens. But the ends of the relators can be *chosen*, and the Lovász local lemma gives a choice without any bad coincidence. Afterwards one repeats the step over the new group, at a much larger scale.

**Conventions.** `S` is a finite symmetric generating set, `|g|` the word length, `B(r)` the ball. `[I]` for an interval `I` of a path means the group element read along `I`. *Positions* on words are real numbers, and we count them by length. `O(1)` is a constant that may depend on the group `H`, on `S`, `δ` and `K` below, but not on `ℓ`. A geodesic word labels a geodesic.

**What is cited.**

* [Oll] Y. Ollivier, *Sharp phase transition theorems for hyperbolicity of random groups*, arXiv:math/0301187: Lemma 38, Proposition 53 (the local-to-global principle of Gromov and Papasoglu) and Proposition 67. No randomness enters these three.
* [Coo] M. Coornaert, Pacific J. Math. 159 (1993), 241–270: in a hyperbolic group that is not elementary, `c_1 e^{vn} ≤ |B(n)| ≤ c_2 e^{vn}` with `v > 0`.
* The Lovász local lemma in this form: finitely many events `E`, each determined by a set of independent variables; if for each `E` the sum of `P(E')` over all events `E'` that share a variable with `E` (including `E`) is at most 1/4, then with positive probability none happens.
* Standard facts on hyperbolic groups (thin triangles, quasi-geodesics, axes of elements of infinite order).

## Part I. One step

**Proposition 1.** Let `H` be a torsion-free hyperbolic group that is not cyclic, `S` a finite symmetric generating set and `0 < δ < 1/10`. For all large `ℓ` put `a = floor((1/2 - δ)ℓ)` and `n = ℓ - a`. Then one can choose, for each `q` in `H` with `|q| = a`, an element `u_q` with `|u_q| ≤ n` such that the relators `r_q = w(q) w(u_q)` (where `w(g)` is a fixed geodesic word for `g`) have these properties. Let `R` be the set of all `r_q`.

* (A) If an element `h` of `H` is the outer label of a reduced diagram over `R` with at least one hole (defined below), then `|h| ≥ 2a + δℓ`.
* (B) `H/<<R>>` is hyperbolic.

**Diagrams.** A *diagram over `R`* is a closed disc with `m ≥ 0` open holes, with a base point on the boundary of each hole and on the outer boundary, and a label in `H` for each homotopy class of paths between such points, compatible with composition. Around each hole one reads some `r_q` or its inverse. (So we can speak of the point at position `s` on a hole, and of labels of paths between such points.) The label around the outer boundary is the *outer label*. So an element `h` is the outer label of a diagram with `m` holes exactly if `h = ∏ g_i r_{q_i}^{±1} g_i^{-1}` in `H` with `m` factors.

A diagram is *reduced* if there is no simple arc with trivial label between the base points of two holes that carry the same `q` with opposite signs. If there is such an arc, a neighbourhood of the two holes and the arc is a disc with boundary label `r·1·r^{-1}·1 = 1`; we replace it by a disc without holes. This keeps the outer label and lowers `m` by 2. So each diagram can be made reduced, and the parity of `m` stays. A disc in a reduced diagram bounded by a simple closed curve is again a reduced diagram.

**The choice of the ends.** Take constants `k_0, κ` and let `U(q)` be the set of all `u` with `n - k_0 < |u| ≤ n` whose Gromov products `(q^{-1}|u)` and `(u^{-1}|q)` are at most `κ`. For suitable `k_0` and `κ`, which depend on `H` and `S` only, `|U(q)| ≥ c_3 e^{vn}` with `c_3 > 0`. Indeed at least `c_1 e^{vn}/2` elements have length in `(n - k_0, n]` if `k_0` is large, and those with a Gromov product above `κ` pass within a bounded distance of a given point at distance `κ` from one of their ends, so there are at most `O(e^{v(n-κ)})` of them, with a constant that depends on `H` and `S` only. For `u` in `U(q)` the word `w(q)w(u)` has length between `ℓ - k_0` and `ℓ`. For large `ℓ` the path that reads an end piece of `w(q)`, then all of `w(u)`, then a beginning of `w(q)` is a quasi-geodesic with constants from `H` and `S`, since its long middle part makes only bounded backtracking at both of its ends. We call `w(q)` the *`q`-part* and `w(u)` the *`u`-part*.

### Step 1. Matching

**Lemma 2.** For each `K` there is a constant `C_0` such that the following holds. Let `D` be a diagram over `R` with `m` holes, `1 ≤ m ≤ K`, and outer label `h`. Suppose that each simple closed curve in `D` that encloses at least one but not all holes has a label of length greater than `C_0`. Then `D` contains a disc `D'` with all `m` holes and an outer label of length at most `max(|h|, C_0)`, such that, after leaving out segments of total length at most `C_0`, the points of the boundaries of the holes and of the outer boundary of `D'` are matched in pairs. The matching consists of at most `C_0` pairs of segments. Each segment lies in one geodesic word. Matched points are joined by simple disjoint arcs with labels of length at most `C_0`, and the matching reverses the orientation of the boundary of the surface.

*Proof.* A *cut system* is a finite graph `Γ` in the surface such that `Γ` together with the boundary curves is connected and its complement is an open disc. Its edges are labelled, and the length of an edge is the length of its label. Among all discs `D'` in `D` that contain all holes and have an outer label of length at most `max(|h|, C_0)`, with a geodesic word on the outer boundary, and all cut systems in them, choose one for which the total length of `Γ` is less than 1/2 above the infimum. We may take `Γ` without superfluous ends, so all its ends lie on boundary curves. If one contracts each boundary curve to a point, `Γ` becomes a tree with `m + 1` marked points that contain all ends; so it has at most `2m - 1` edges. We may take the edges geodesic. So the open disc is bounded by a closed polygon in the Cayley graph of `H` with at most `20K` geodesic sides: parts of holes, parts of the outer boundary, and each edge of `Γ` twice.

Triangulate the polygon by diagonals. In a thin triangle each point of a side, except the three inner points, has a partner on another side at bounded distance. Going from triangle to triangle through the diagonals one gets a matching `σ` of all points of the polygon's sides, except finitely many. It is non-crossing, reverses orientation, never matches a side with itself (one never goes back through a diagonal), consists of boundedly many pairs of segments, and matched points have distance at most `C`, where `C` depends on `H, S, K` only. Matched points can be joined by simple disjoint arcs in the open disc, with labels of length at most `C`.

*Claim: a pair of segments of `σ` that both lie on edges of `Γ` has length at most `3C + 4`.* Suppose it is longer.

(i) They lie on different edges `e, e'`. Take a piece of `e` of length `C + 1` between points `t_1, t_2` in the segment and remove it. Then `Γ` with the boundary curves falls into two parts, with `t_1` in one and `t_2` in the other, and `e'` lies in one of them. Join the other one of `t_1, t_2` to its partner on `e'` by the arc. This is a cut system that is shorter by at least 1, a contradiction.

(ii) They lie on the same edge `e`. As no side of the polygon is matched with itself, they lie on the two opposite sides of `e`, and `σ` maps `t` to `t + τ`. If `|τ| ≥ C + 1`, remove `[t_1, t_1 + C + 1]`. If `τ > 0`, join `t_1` to `t_1 + τ`; if `τ < 0`, join `t_1 + C + 1` to its partner, which lies before `t_1`. Again shorter. If `|τ| < C + 1`, the arc from `t` to `t + τ` together with the piece of `e` between them is a simple closed curve with a label of length at most `2C + 1`. It separates the two parts of `Γ ∪ (boundary curves)` on both sides of the point, so it encloses at least one hole. If it does not enclose all holes, this contradicts the assumption, once `C_0 ≥ 2C + 1`. If it encloses all holes, then it bounds a smaller disc `D''` with an outer label of length at most `2C + 1`, and the part of `Γ` inside is a cut system of `D''`. If we take `t` and `t + τ` at distance at least 1 from the end of `e` near the outer boundary, this is shorter by at least 1, a contradiction. This proves the claim.

So all pairs of `σ` between edges of `Γ` have bounded total length. Now let `y` be a point on a hole or on the outer boundary. If `σ(y)` is on such a curve too, match them. Otherwise `σ(y)` is on one side of an edge of `Γ`. Pass to the same point on the other side of the edge and apply `σ` again. Outside a set of bounded total length one is then on a hole or on the outer boundary; match `y` with this point. The arcs have labels of length at most `2C`. All this is symmetric. We take `C_0` large enough. ∎

**Relations between words.** Let `D` be a reduced diagram as in the lemma. Each pair of matched segments on holes with letters `q, q'` gives a relation

`r_q[I] = g_1 · r_{q'}[J]^{±1} · g_2`,  `|g_1|, |g_2| ≤ C_0`,

and the same holds for corresponding subsegments, with other elements of `B(C_0)`. Since the matching reverses orientation, the sign is `+1` (*direct*) if the two holes have opposite signs, and `-1` (*inverse*) if they have the same sign.

Consider a direct relation between two holes with the same `q`, where position `s + t` corresponds to `s + τ + t`, `0 ≤ t ≤ b`, `τ ≥ 0`. Go along the first hole from its base point to position `s + τ`, cross, and go back along the second hole to its base point. This is a simple arc with label `g = r_q[0, s+τ] g_1 r_q[0, s]^{-1}`. As `D` is reduced, `g ≠ 1`.

### Step 2. Words that are related to themselves

**Lemma 3.** There is a constant `C_1` (depending on `H, S, C_0`) such that for each geodesic path `p` in the Cayley graph of `H` the following holds. Let position `s + t` of `p` correspond to `s + τ + t`, `0 ≤ t ≤ b`, by a direct relation with given `g_1, g_2`, and `τ ≥ 0`. Let `g` be the element that sends the first segment to within `C_0` of the second one, point by point, and suppose `g ≠ 1`. Then, for a given element `p[s, s+τ]`, there are at most `C_1` possibilities for the element `p[s+τ, s+τ+b]`.

*Proof.* If `τ ≥ b`, the element `p[s, s+b]` is known, and then also `p[s+τ, s+τ+b]`. Let `τ < b`. Put `p(s) = 1`. Then `g` is known, `g = p[s, s+τ] g_1`, and `|g| ≤ τ + C_0`. For all points `y = p(s+t)`, `0 ≤ t ≤ b`, we have `d(y, gy) ≤ τ + 2C_0`. As `g` has infinite order, it has an axis (a quasi-geodesic line that it moves along itself). If `τ` is larger than a constant `τ_0`, then the translates of `p[s, s+τ]` under powers of `g` form a local quasi-geodesic, since the geodesic `p[s, s+2τ]` runs along the first two of them (here we use `b > τ`). Hence the translation length of `g` is at least `τ - O(1)`. Since `d(y, gy)` is at least the translation length plus twice the distance of `y` to the axis, minus a constant, all `y` are within a constant of the axis. If `τ ≤ τ_0`, there are finitely many possible `g`, all of infinite order as `H` is torsion-free, and for each of them the points which it moves by at most `τ_0 + 2C_0` are within a constant of the axis. So in both cases `p(s+b)` is within a constant of the known axis, at distance `b` from `p(s)`, and there are boundedly many possibilities for it. The point `p(s+τ+b)` is within `C_0` of `g p(s+b)`, and `p(s+τ)` is known. ∎

### Step 3. Counting

A *type* `Θ` consists of a number `p ≤ K`, the lengths of the `u`-parts of `p` words, and a list of at most `C_0` relations as above between the words with numbers `1, ..., p`: the two intervals with ends in `(1/2)Z` (we shorten each segment by at most 1 at its ends), the sign, and `g_1, g_2`. Each interval lies in one `q`-part or `u`-part. A *solution* of `Θ` is a choice of `p` different elements `q_1, ..., q_p` of length `a` and of `u_i` in `U(q_i)` such that the words `w(q_i)w(u_i)` satisfy all relations, and `g ≠ 1` for each direct relation of a word with itself. There are at most `O(ℓ^{4C_0})` types.

For a type `Θ`, a number `i ≤ p` and an element `q` let `N_i(Θ; q)` be the number of solutions with `q_i = q`.

**Lemma 4.** Suppose that the positions of all words outside the `q`-part of word `i` are divided into at most `M` intervals, in some order, such that each interval is either *free* or *determined*: it is related by `Θ` to an interval which lies in the `q`-part of word `i` or in earlier intervals of the list, or it is the part `[s+τ, s+τ+b]` in a direct relation of a geodesic word with itself where `[s, s+τ]` is known in this sense. If the free intervals have total length `f`, then `N_i(Θ; q) ≤ C(M) e^{vf}` for all `q`.

*Proof.* A solution is given by the elements read along the intervals. "Known" means known up to boundedly many possibilities; this is enough, since the number of intervals is at most `M`. For a free interval of length `b` there are at most `|B(b)| ≤ c_2 e^{vb}` possibilities. For a determined one there are boundedly many, by the relation (for a part of a related segment there are boundedly many possibilities for the elements at its two ends) and by Lemma 3. ∎

**The choice.** Call `Θ` *bad* if `N_i(Θ; q) ≤ e^{v(pn - δℓ/10)}` for all `i ≤ p` and all `q`. Choose `u_q` in `U(q)` at random, uniformly and independently for all `q`. For each bad type `Θ` and all `q_1, ..., q_p` consider the event that `(q_i, u_{q_i})` is a solution. For a given `q`, the sum of the probabilities of all events in which `q` occurs is at most

`Σ_Θ Σ_i N_i(Θ; q) (c_3 e^{vn})^{-p} ≤ O(ℓ^{4C_0}) e^{-vδℓ/10}`,

which is less than `1/(4K)` for large `ℓ`. An event depends on at most `K` variables. So by the local lemma there is a choice of all `u_q` for which *no solution of a bad type occurs*. We fix it. Together with Lemma 4 this gives:

> (∗) If different `q_1, ..., q_p`, `p ≤ K`, with the chosen `u_q` satisfy the relations of a type `Θ`, then there is an `i` such that each division as in Lemma 4 for this `i` has free intervals of total length at least `pn - δℓ/10 - O(1)`.

(The constant depends on the number `M` of intervals, which is bounded in all divisions below.)

### Step 4. Short diagrams have long boundaries

We show by induction on `m`: *each reduced diagram with `m` holes, `1 ≤ m ≤ K`, has an outer label of length at least `2a + δℓ`, for large `ℓ`.* Let `D` be such a diagram, and suppose the statement holds for fewer holes. Then the assumption of Lemma 2 holds. We pass to the disc `D'` of the lemma. It is enough to prove the bound for its outer label, since this has length at most `max(|h|, C_0)`. We use the matching. If `P` is the number (that is, total length) of pairs between points on holes, then

`|outer label| ≥ (total length of all holes) - 2P - O(1)`.  (1)

Let `L_2` be the set of all `q` that occur on at least two holes, `L_1` the set of those that occur once, and `p_2, p_1` their numbers, `p = p_1 + p_2`. A *place* is a pair of a `q` and a position on `r_q`. So a place with `q` in `L_2` has at least two *copies* in `D'`, and one with `q` in `L_1` has one copy. We write `A` for `δℓ/10 + O(1)`. Recall `ℓ - n = a` and `2n - ℓ = ℓ - 2a ≥ 2δℓ`.

**Exposing places of `L_2`.** Let `Y` be the set of places of `L_2` that have a copy matched to a copy of a place of `L_2`. Suppose some set of places is known already, a union of boundedly many intervals. We claim: *all other places in `Y` can be exposed in boundedly many intervals, with free length at most half of their total length.* Go through the relations (pairs of segments between holes of `L_2`) one by one. Let the relation be `ρ: I -> J`.

* If `x` and `ρ(x)` are both unknown for `x` in an interval, and `ρ` relates two disjoint intervals, take the one as free, and then the other one is determined. For an inverse relation of a geodesic word with itself, `x -> c - x`, divide at `c/2` first, and take the part before `c/2` as free.
* Let `ρ` be a direct relation of a geodesic word with itself, `x -> x + τ` with `τ ≥ 0`, whose two intervals `I` and `J = I + τ` overlap. Each place in `I ∪ J` has a partner `x + τ` or `x - τ` in `I ∪ J`.
  *Long pieces first.* In each maximal unknown interval in `I ∪ J` of length at least `2τ`, take the first piece of length `τ` as free. The rest is determined by Lemma 3. At most half is free, and nothing if `τ = 0`.
  *Then the short ones.* If `τ > 0`, there remain boundedly many maximal unknown intervals, all shorter than `2τ`. Cut them at all points that are congruent mod `τ` to an end of one of them or to an end of `I`. This gives boundedly many pieces, and for each piece `B` the interval `B + τ` is again a piece, or is known, or lies outside `I ∪ J`; the same holds for `B - τ`. So the unknown pieces form chains `B, B + τ, B + 2τ, ...`. In a chain of at least two pieces take the first one as free; the others are determined one after another. A piece that is a chain by itself has a known partner, so it is determined.
* Now for each `x` in `I`, if one of `x, ρ(x)` is still unknown then the other one is known. So it is determined.

After this the places in `I` and `J` are all known. This proves the claim.

**The number `s`.** Let `s` be the total length of the places of `L_2` that are not in `Y`. If `L_2` is not empty, then

`s ≥ a + 2δℓ p_2 - 2A`.  (2)

To see this, apply (∗) to the words of `L_2` and the relations between them. Let `i` be as in (∗), and let `s' ≤ s` be the part of `s` outside the `q`-part of word `i`. This `q`-part is known. Outside it there are `p_2 ℓ - a - O(1)` places. By the claim, the free length can be made at most `s' + (p_2 ℓ - a - s')/2`. So this is at least `p_2 n - A`, which gives `s' ≥ p_2(2n - ℓ) + a - 2A`.

**Case 0: `L_1` is empty.** Each copy of the places counted in `s` is not matched to a hole, except for `O(1)`. So the outer label has length at least `2s - O(1) ≥ 2a + 2δℓ p_2·2 - 4A - O(1) ≥ 2a + δℓ`.

**Pairs in one `q`-part.** Take a hole `c` with `q` in `L_1`, and let `Z_0` be the number of pairs between two points of its `q`-part. Let `y, y'` be such a pair, joined by the arc `η`. The arc and the hole together separate the rest of the surface into two regions. One of them, `W`, does not contain the outer boundary. It is bounded by `η` and by one of the two parts of the boundary of `c` between `y` and `y'`; call this part `β`, and the other one `β'`. The region `W` contains `m' < m` holes, since `c` is not among them.

* If `m' = 0`, the element read along `β` has length at most `C_0`. If `β` contained the `u`-part, it would be one of the long quasi-geodesics from the choice of `U(q)`, which is impossible. So `β` lies in the `q`-part and has length at most `C_0`. All pairs of this kind have total length `O(1)`, because in each of the boundedly many relations `y -> c' - y` only a bounded part has `|y - y'| ≤ C_0`.
* If `m' ≥ 1`, then `W` is a reduced diagram with fewer holes, so by induction `β` has length at least `2a + δℓ - C_0 > a`. So `β` is not contained in the `q`-part, and `β'` is. Its length is at most `ℓ - 2a - δℓ + C_0 ≤ δℓ + O(1)`. For two pairs of this kind the parts `β'` are nested: if they were disjoint, then the two regions next to them, on the other side of the arcs, would be disjoint, but both contain the outer boundary. So all points of these pairs lie in the largest `β'`.

Together,

`2 Z_0 ≤ δℓ + O(1)`, and `Z_0 = O(1)` if `m = 1`.  (3)

**Case 1: `L_2` is empty.** Then all holes have different `q`, and `p = m`. Let `P` be the number of pairs between holes. Apply (∗) to all `p` words, and let `i` be as in (∗). The `q`-part of word `i` is known. Each place has only one copy, so the pairs are disjoint. Each pair with at least one point outside this `q`-part contains a determined place: take the second point as determined by the first one, and if one of the points is in the `q`-part of word `i`, take the other one. So the free length is `p ℓ - a - (P - Z_0) + O(1)`, and by (∗) `P ≤ (p - 1) a + Z_0 + A`. By (1) and (3) the outer label has length at least

`pℓ - 2(p-1)a - δℓ - 2A - O(1) ≥ ℓ + (p-1)2δℓ - δℓ - 2A - O(1)`.

For `p ≥ 2` this is at least `ℓ ≥ 2a + δℓ`. For `p = m = 1` we have `Z_0 = O(1)`, and the length is at least `ℓ - 2A - O(1) ≥ 2a + δℓ`.

**Case 2: `L_1` and `L_2` are not empty.** Count copies (points on holes):

* `X`: the points on holes of `L_2` that are not matched to holes of `L_2`;
* `V`: the pairs between holes of `L_1` and holes of `L_2`;
* `Z`: the pairs between holes of `L_1` (including pairs on one hole).

The points on holes that are not matched to holes are `X - V` on `L_2` and `p_1 ℓ - V - 2Z` on `L_1`, up to `O(1)`. So

`|outer label| ≥ X + p_1 ℓ - 2(V + Z) - O(1)`.  (4)

Apply (∗) to all `p` words with all relations, and let `i` be as in (∗).

*Case 2a: `q_i` is in `L_2`.* Its `q`-part is known. As above, expose the other places of `L_2`, with free length at most `s' + (p_2 ℓ - a - s')/2`, where `s' ≤ s`. Now `L_2` is known. On `L_1` each point that is matched to `L_2` is determined, and in each pair on `L_1` one point is determined. So the free length on `L_1` is `p_1 ℓ - V - Z + O(1)`, and (∗) gives

`2(V + Z) ≤ s' + p_2 ℓ - a + 2 p_1 ℓ - 2pn + 2A`.

Further `X ≥ 2s - O(1)`, since the places counted in `s` have at least two copies, and none of them is matched to `L_2`. By (4) and (2),

`|outer label| ≥ 2s - s - p_2 ℓ + a - p_1 ℓ + 2pn - 2A - O(1) = s + a + p(2n - ℓ) - 2A - O(1) ≥ 2a + 2δℓ(p + p_2) - 4A - O(1) ≥ 2a + δℓ`.

*Case 2b: `q_i` is in `L_1`.* Its `q`-part is known. Let `y ≤ a` be the number of its points that are matched to `L_2`, and `T` the set of places of `L_2` to which they are matched. So `T` is determined. Let `c` be the length of the part of `T` outside `Y`, let `y_1` be the number of those of the `y` points that are matched to copies of this part, and `y_2 = y - y_1`. Now expose the remaining places of `L_2`: at most `(p_2 ℓ - s)/2` in `Y` are free, and `s - c` outside `Y`. On `L_1`, outside the `q`-part of word `i`, there are `p_1 ℓ - a` places. Of these, `V - y` are determined by `L_2`, and each pair on `L_1` with at least one point outside this `q`-part contains a determined one. So the free length is at most

`(s - c) + (p_2 ℓ - s)/2 + p_1 ℓ - a - (V - y) - (Z - Z_0) + O(1)`,

and (∗) gives

`2(V + Z) ≤ s - 2c + p_2 ℓ + 2p_1 ℓ - 2a + 2y + 2Z_0 - 2pn + 2A`.

On the other hand `X ≥ 2(s - c) + max(2c, y_1) + y_2 - O(1)`: the places outside `Y` and outside `T` have at least two copies each, none matched to `L_2`; the part of `T` outside `Y` has at least `2c` and at least `y_1` copies, none matched to `L_2`; and `y_2` copies of places of `T` in `Y` are matched to `L_1`. By (4), (3), `y ≤ a` and (2),

`|outer label| ≥ X - s + 2c + 2a - 2y + p(2n - ℓ) - 2Z_0 - 2A - O(1)`
`≥ s + 2a + max(2c, y_1) - 2y_1 - y_2 + 2δℓ p - δℓ - 2A - O(1)`
`≥ s + 2a - y + 2δℓ p - δℓ - 2A - O(1)`
`≥ s + a + 2δℓ p - δℓ - 2A - O(1) ≥ 2a + 2δℓ(p + p_2) - δℓ - 4A - O(1) ≥ 2a + δℓ`.

This finishes the induction. ∎

### Step 5. A linear bound for at most `K` holes

*Each reduced diagram with `m` holes, `1 ≤ m ≤ K`, has an outer label of length at least `δℓm`, for large `ℓ`.* The point is that `δ` does not depend on `K`.

By Step 4 the assumption of Lemma 2 holds, and as before we may pass to `D'`. Let `q_1, ..., q_p` be the elements that occur, `q_i` on `m_i` holes, `m_1 ≥ m_2 ≥ ... ≥ m_p`. Order the places: first by the number `i`, then by the position. In each pair between holes, call the point at the later place *late*. If both points are at the same place (a direct relation with `τ = 0`; for inverse relations this happens only at single points), call both late. For each `i` choose a hole `c(i)` with letter `q_i` that has the largest number `κ_i` of late points. So the number of pairs between holes is at most `Σ m_i κ_i`.

Let `k ≤ p`. Consider the words `1, ..., k` with the relations that come from the late points on the holes `c(1), ..., c(k)`. The late places among them have total length `κ_1 + ... + κ_k`. By (∗) there is an `i ≤ k` for which each division has free length at least `kn - A`. Take the `q`-part of word `i` as known, and then expose all other places in their order. Late places are determined; a direct relation of a geodesic word with itself is treated with Lemma 3. So the free length is at most `kℓ - a - (κ_1 + ... + κ_k - a)`, and

`κ_1 + ... + κ_k ≤ k(ℓ - n) + A = ka + A`.

Summing this with the weights `m_k - m_{k+1} ≥ 0` (`m_{p+1} = 0`) we get `Σ m_i κ_i ≤ a m + A m_1`. By (1), the outer label has length at least `mℓ - 2am - 2Am - O(1) ≥ (2δℓ - 2A - O(1)) m ≥ δℓm`. ∎

### Step 6. All diagrams, and the end of the proof of Proposition 1

Fix a finite presentation of `H` on `S`, with relators of length at most `λ`, and let `C ≤ 1` be its isoperimetric constant: `|∂E| ≥ C|E|` for minimal van Kampen diagrams `E`. Consider the presentation of `H/<<R>>` with the additional relators `R`, and van Kampen diagrams `E = E' ∪ E''` for it, where `E''` consists of the faces from `R`. Such an `E` gives a diagram over `R` in our sense, with the faces in `E''` as holes. Let property (P) be: this diagram is reduced, and `E'` has the smallest possible number of faces for its boundary words and labels. Subdiscs of a disc with (P) have (P). (The proof of [Oll], Proposition 53, also uses discs in a triangulation of the complex that cut through faces. We say that such a disc has (P) if it lies in a disc with (P).) Each word that is trivial in `H/<<R>>` is the boundary of an `E` with (P): reduce, and fill in minimally.

Let `E` have (P), `m = |E''|`, `1 ≤ m ≤ K`. If `|E'| ≥ 4mℓ/C`, then `|∂E| ≥ C|E'|/3 + ℓm/3` for large `ℓ` by [Oll], Lemma 38 (it uses only the isoperimetric inequality for minimal diagrams with holes over `H`, Proposition 67). If `|E'| < 4mℓ/C`, then by Step 5 `|∂E| ≥ δℓm ≥ (δ/2)ℓm + (δC/8)|E'|`. For `m = 0` we have `|∂E| ≥ C|E'|`. So with `β = min(1/3, δC/8)`, which depends on `H, S, δ` only (note `C ≤ 1` and `δ < 1/10`),

`|∂E| ≥ β(ℓ|E''| + |E'|)` for all `E` with (P) and `|E''| ≤ K`.  (5)

Let `A_c(E)` be the sum of the squares of the lengths of the faces. For `ℓ ≥ λ²` we have `A_c(E) ≤ ℓ(ℓ|E''| + |E'|)`. Let `k` be the smallest integer with `k ≥ 10^{10} ℓ/β`, and choose from the beginning `K ≥ 10^{28}/β²`. If `k²/10^4 ≤ A_c(E) ≤ 10^5 k²`, then `|E''| ≤ K`, so by (5) `|∂E|² ≥ β² A_c(E)²/ℓ² ≥ β² k² A_c(E)/(10^4 ℓ²) ≥ 2·10^{14} A_c(E)`. (The proposition needs this only for `k²/4 ≤ A_c(E) ≤ 480k²`. We leave room, since its proof passes between several notions of area that differ by factors up to 100.) Thus [Oll], Proposition 53, applies to property (P): each `E` with (P) and `A_c(E) ≥ 100k²` has `|∂E| ≥ A_c(E)/(10^6 k)`. This is a linear isoperimetric inequality, which proves (B).

(A) For `m ≤ K` it is Step 4. Let `m > K`, and let `E` have (P), with a geodesic word for `h` on the boundary. Then `A_c(E) ≥ mℓ²/2 ≥ 100k²`, so `|h| ≥ mℓ²/(2·10^6 k) ≥ βmℓ/(4·10^{16}) ≥ ℓ ≥ 2a + δℓ`. ∎

**Order of the constants.** `H, S, δ` are given; they fix `β`; then `K`; then `C_0, C_1` and all `O(1)`; then `ℓ` is taken large.

**Lemma 5.** In Proposition 1 the group `H/<<R>>` is not cyclic, and `H -> H/<<R>>` is injective on the ball of radius `a`. If `H` is given by a presentation on `S` whose presentation complex has trivial `π_2`, then so has `H/<<R>>` with the additional relators `R`, and `H/<<R>>` is torsion-free.

*Proof.* An element `h ≠ 1` of the kernel is the outer label of a diagram, which we make reduced; it still has a hole, so `|h| ≥ 2a + δℓ` by (A). This gives injectivity. Two generators of `H` that do not commute still do not commute. Let a spherical van Kampen diagram be given for the larger presentation. It defines an element of the free module `C_2` on the relators over the group ring of `H/<<R>>`, and `π_2` is the kernel of `C_2 -> C_1`, all of whose elements come from spherical diagrams. If the diagram contains faces from `R`, then after removing a point it is a disc with trivial outer label, and by (A) it is not reduced. Reducing it means: remove two faces with the same relator and opposite signs, joined by a path `γ` with trivial label in `H`, and fill the two copies of `γ` with a diagram over the presentation of `H` and its mirror image. The two faces have the same lift, since the label of `γ` is trivial, and cancel in `C_2`; so do the diagram and its mirror image. So the element of `C_2` does not change. In the end there are no faces from `R`, and the element is 0 since `π_2` was trivial for `H`. So the presentation complex is a finite-dimensional classifying space, and the group is torsion-free. ∎

## Part II. One group

Let `F` be a free group of finite rank at least 2, `S` a basis with its inverses, `H_0 = F` and `δ_j = 1/(20j)`. Apply Proposition 1 for `j = 1, 2, ...` to `H_{j-1}` with `δ_j` and a large `ℓ_j`, and let `R_j` be the set of relators, as words in `S`, and `H_j = H_{j-1}/<<R_j>>`. By Lemma 5 this can go on for ever. We write `a_j, n_j` for the numbers of the `j`-th step. We choose `ℓ_j` so large that `ℓ_j ≥ j(ℓ_1 + ... + ℓ_{j-1} + 3)`, `a_j > 2ℓ_{j-1}` and `δ_j ℓ_j > 1`.

Let `N_j` be the kernel of `F -> H_j`, `N` the union of all `N_j`, and `Q = F/N`. By Lemma 5 and the choice of the `ℓ_j`, `H_j -> Q` is injective on the ball of radius `2ℓ_j`. So `Q` is infinite.

Let `M` be the normal subgroup of `F` generated by all `r²`, `[r, s]` and `r r'^{-1}`, where `r, r'` are in the same `R_j` and `s` in `S`. Put

`G = F/M`, `π: G -> Q`, and let `x_j` be the image of the elements of `R_j` in `G`.

The kernel of `π` is `N/M`. It is generated by the `x_j`, which are central and of order at most 2. For each `j` there is a homomorphism `ν_j: N -> Z/2`, invariant under conjugation by `F`, with value 1 on `R_j` and 0 on `R_i` for `i ≠ j`: since the presentation complex of `H_k` has trivial `π_2`, the abelianization of `N_k` is a free module over the group ring of `H_k` with the relators `R_1, ..., R_k` as basis, and we take the sum of the coefficients at `R_j`, mod 2. (These maps are compatible for growing `k`.) They vanish on `M`. So the kernel of `π` is the direct sum of the groups `<x_j>` of order 2. Let `A_{<j}` be the finite group generated by `x_1, ..., x_{j-1}`. Its elements have length at most `c_j = ℓ_1 + ... + ℓ_{j-1}`.

**(1) `|x_j| ≥ 2a_j + δ_j ℓ_j`.** Let `w` be a word for `x_j` that is shorter. Then `w` is trivial in `Q`, so by injectivity in `H_j`. By (A), an element of `H_{j-1}` that is shorter than `2a_j + δ_j ℓ_j` and trivial in `H_j` is trivial in `H_{j-1}`. So `w` lies in `N_{j-1}`, and `x_j` lies in `A_{<j}`. This contradicts `ν_j(x_j) = 1`.

**(2) Short loops.** In the same way: *a word of length at most `2a_j + 1` that is trivial in `Q` represents an element of `A_{<j}` in `G`.*

**(3) Two elements over each `q`.** Let `z` be an element of `Q` with `|z| = a_j`, and `w_z` a geodesic word for it. It is also geodesic in `H_{j-1}`; let `q` be its element there. In `R_j` there is the relator `r_q = w(q) w(u_q)`. The words `w_z` and `w(q)` are equal in `H_{j-1}`, so their elements of `G` differ by an element of `A_{<j}`. Hence in `G`

`[w_z] · x_j = [w(u_q)^{-1}] · α` with some `α` in `A_{<j}`,

and all elements of `[w_z] · x_j · A_{<j}` have length at most `ρ_j = n_j + c_j`.

**(4) The way out.** Consider a path in the Cayley graph of `G` that starts at `x_j` and avoids the ball `B(ρ_j)`. *All its points `g` satisfy `|π(g)| < a_j`.* Otherwise let `g` be the first point with `|π(g)| = a_j = |z|`, `z = π(g)`. The path has a label `t` with `g = x_j [t]`. Its image in `Q` goes from 1 to `z` in the ball of radius `a_j`. Join each point on it to 1 by a geodesic word, taking `w_z` for the last one. So `t w_z^{-1}` is a product of conjugates of loops of length at most `2a_j + 1`, and by (2) `[t]` lies in `[w_z] A_{<j}`. So `g` lies in `[w_z] x_j A_{<j}` and has length at most `ρ_j` by (3), a contradiction.

The same argument shows: over each `z` with `|z| < a_j` the path meets only elements of `[w_z] x_j A_{<j}`. So the component `Y_j` of `x_j` in the Cayley graph without `B(ρ_j)` is finite, if `|x_j| > ρ_j`.

**(5) The ratio.** By (1), `|x_j| ≥ 2a_j + δ_j ℓ_j ≥ (1 - δ_j) ℓ_j - 2`, and `ρ_j = n_j + c_j ≤ (1/2 + δ_j) ℓ_j + 1 + ℓ_j/j`. So `|x_j| > ρ_j` for large `j`. For each `d` with `|x_j| - d - 1 ≥ ρ_j` the component of `x_j` without `B(|x_j| - d - 1)` lies in `Y_j` and is finite. So

`rd(x_j) ≥ |x_j| - ρ_j`,  `rd(x_j)/|x_j| ≥ 1 - ρ_j/|x_j| -> 1/2`.

As `rd(g) ≤ |g|/2` always, the limit is exactly 1/2, and `|x_j| -> ∞`. ∎

**Strong depth.** Let `y_j` be a longest element of `Y_j`. Then `|y_j| ≥ |x_j|`, and each path from `y_j` to a longer element leaves `Y_j`, so it meets `B(ρ_j)`. So the strong depth of `y_j` is at least `|y_j| - ρ_j`, and its ratio to `|y_j|` also tends to 1/2. (Here the strong depth is the least `d` such that some path from `y` to a longer element never goes below the length `|y| - d`.) So the upper limit `Ω(G)` of Gapinski, Horak and Weber is 1/2 for this group.
