VERDICT: correct
REVIEWER: ga-trees-ref-13
PROVER: ga-trees

I read `v.md` and `v-proof.md` completely and checked every step by hand. I also looked at `rooms-and-doors.svg` and at the local file `root.md`, to compare the sentences on the statement page with it. I found no error in the proof. There is one place in Step 0 (the groups `nV` with `n ≥ 3`) where one more sentence is needed for some definitions of `nV`; the assertion itself is true, and I give the argument below. The other requests are wording.

## Step by step

**Step 0, `V_{n,r}`.** Correct. A partition of `X` into cones has `r` modulo `n − 1` elements. Together with the `a_j` cones of the `A_j` (or of the `W_j`), a partition of `A_0` (or of `X ∖ ⋃W_j`) gives a partition of `X`, so both numbers are congruent to `r − a_1 − … − a_s`. The set `X ∖ ⋃W_j` is nonempty: `O_1` contains a point outside the chosen cone, and this point is in no other `O_j`. This uses `s ≥ 1`, which is assumed. `A_0 ≠ ∅` is also needed and is assumed.

**Step 0, `nV`.** Correct, but the sentence "any two partitions of `X` into the same number of bricks are related by an element of `nV`" hides a small point. If `nV` is defined by partitions that arise by repeated halving, then for `n ≥ 3` not every partition into bricks is of this kind. Example for `n = 3`, with the first digits of the three coordinates and `*` for a free coordinate: the bricks `*00`, `0*1`, `11*`, `010`, `101` form a partition, and each of the three possible first halvings cuts one of them. (For `n = 2` this cannot happen: a brick that is full in the first direction meets every brick that is full in the second.) The assertion remains true. Let `h` map the bricks of a partition `P` to those of `Q` in the standard way. Choose `N` larger than all the lengths of prefixes in `P` and `Q`, and cut each brick of `P` into `2^N` parts in every direction. The new partition arises by repeated halving: first cut `X` into the grid with prefixes of length `N` in every direction; each cell lies in one brick of `P`, and the new partition cuts each cell as a grid. The same holds for the images in `Q`. So `h` is in `nV` for either definition.

**Larger groups.** The property only asks for the existence of an element, so it passes to larger groups. Correct.

**Step 1.** Correct. The set where `f⁻¹` and `f'⁻¹` differ is open, and nonempty since elements of `G` are homeomorphisms and not only abstract elements. The number of classes starts at 1, grows with each point, and is at most `m`. Separation is an open condition on `(y_1, …, y_s)`. For (1), a new point has to avoid the points `f f'⁻¹y` for the finitely many earlier `y`; every nonempty open set is infinite, so this is possible inside the small neighbourhoods. The number of points per index stays the minimal `s`.

**Step 2, order of the choices.** Points, then `Y`, then rooms, then doors away from `Y`, then the neighbourhoods `O^i_j`, then `z_i`. Nothing refers to a later choice. The `y^i_j` are pairwise different by (1) with `f = f'`, so the `O^i_j` can be disjoint. The doors are closed and miss `Y`, so `f⁻¹O^i_j` can miss all doors. (Spreading) is used with `A_0 = R_i` and `A_j = K^i_j`, all nonempty, since a door does not fill its room. (2) follows from `W^i ⊆ X ∖ W^a = z_aR_a`.

**Number of elements of `T`.** Correct. `n = 2s ≥ 2`, so `k ≠ i` exists. Two doors never fill `X`, whether they are in the same room or not.

**Lemma 1.** Correct, all cases are covered: one element in `F` and the other not; `z_a` and `z_b`; the same `t`; two different elements of `F` with `i ≠ k` and with `i = k`. In the last case the part with number `j` of either piece misses the part number `j` of the other piece by the choice of `j`, and the parts `l ≠ j` by (1). Both directions are needed later, and both are proved.

**Lemma 2.** Correct. The two doors are disjoint and leave a nonempty rest of the room, so their weights have a sum strictly less than `w`.

**Lemma 3.** Correct: `z_i⁻¹W^i_j = K^i_j` and `z_i⁻¹(X ∖ W^i) = R_i`.

**Lemma 4.** Correct. In the chain, the first and third inequality are inclusions, `Q ⊆ X ∖ P'` and `Q' ⊆ X ∖ P`. The strict ones are Lemma 3 for `x'` and for `x`. Both sets of weights are taken from the same `g`. Equal labels give `c_x = c_{x'}` and the same index, so `x = x'`.

**Lemma 5.** Correct, also for `q = 1`. `e(g)` is well defined by Lemma 4. In a cycle every vertex has a parent in the cycle, so `e` would fall strictly all the way round. In both cases `R_k ⊆ X ∖ P` with a nonempty open rest, and positivity of the measure gives the strict inequality. In the case `t = z_a` the inequality `ν_g(R_a) > ν_g(K^a_1)` does show that `a` is not good for `g`.

**Step 4.** Correct. With at most one parent for every vertex, a cycle in the undirected graph would be a directed one, so the graph is a forest. In a component without a root, two neighbours have a common ancestor, hence so do any two vertices. Of two common ancestors of `g` and `v_0`, one is an ancestor of the other, since the ancestors of `g` form one chain without repetition. So both distances change by the same number and the parity of the sum does not change. For (4), take a common ancestor of `g` and `v_0` different from `g` (go one step up if necessary); passing from `g` to its parent changes one distance by 1. The covering and the disjointness follow as written. For uncountable `G` the choice of `v_0` in every component uses the axiom of choice, which is harmless. `m = 1` is trivial.

## A case by hand: `m = 2`, `F = {1, f}`, `f` of order 3

I write `[u]` for the cone of words that begin with `u`. Let `G = V` and `f: 00w → 01w → 1w → 00w`. The set `F` itself is not a tile, since `{c, cf}` lies in the coset `c⟨f⟩` of 3 elements. Here `s = 1`, there is one room `X`, and two doors.

- `y^1 = 000…`, `y^2 = 0111…`, so `Y = {000…, 1000…, 0111…, 00111…}`, four different points.
- Doors `R_1 = [010]`, `R_2 = [11]`. Neighbourhoods `O^1 = [000]`, `O^2 = [011]`, with `f⁻¹O^1 = [10]`, `f⁻¹O^2 = [001]`.
- `z_1`: `00 → 0000`, `011 → 00010`, `1 → 00011`, and on the door `0100 → 001`, `01010 → 01`, `01011 → 1`. So `W^1 = [000]`.
- `z_2`: `0 → 0110`, `10 → 0111`, and on the door `110 → 00`, `1110 → 010`, `1111 → 1`. So `W^2 = [011]`.
- The six pieces are `[000]`, `[011]` (for `t = 1`), `[10]`, `[001]` (for `t = f`), `z_1⁻¹W^2 = [010101] ⊂ R_1`, `z_2⁻¹W^1 = [1100] ⊂ R_2`. They are disjoint, as Lemma 1 says.

Now let `x` be an element that squeezes everything outside a small part of the door `R_1` into a tiny cone. Then `ν_x(R_1)` is nearly 1, index 1 is not good, and index 2 is good with `δ = ν_x(R_2) < 1/2`. The children of `x` are `xz_2⁻¹`, `xz_2⁻¹f`, `xz_2⁻¹z_1`. They see `[011]`, `[001]`, `[010101]` with weight `1 − δ`. For the third child the door `R_1` is therefore heavy, so index 1 is not good for it, as in Lemma 5. The next values of `e` are weights, seen from `x`, of these sets:

- first child: `z_2⁻¹[010] = [1110]` or `z_2⁻¹[11] = [11111]`;
- second child: `z_2⁻¹f[010] = [11110]` or `z_2⁻¹f[11] = [1101]`;
- third child: `z_2⁻¹z_1[11] = [1100111]`.

All of them are proper parts of `R_2 = [11]`, so `e` falls below `δ` in every case. If `x` makes `R_2` heavy, the roles are exchanged.

## A case with nearly invisible rooms: `m = 3`, `s = 2`

Let `F = {1, f, g}`, where `f` moves only points of `[0]` and `g` only points of `[1]`. No single point separates `F`, so `s = 2`. Suppose that `x` sees room 1 with weight `1 − w` and room 2 with a tiny weight `w`. The lighter door of room 2 has weight `δ < w/2`; the parts of the child's piece have weights `1 − w` and `w − δ`, and the complement has weight `δ < w − δ`. So (3) holds although room 2 is nearly invisible.

The dangerous collision is between the labels `(i, 1)` and `(i, f)`, when the shared part `W^i_2` (say in `[1]`) carries almost all the weight. If `g'` were a child in both ways, the first gives `weight(W^i_1) > weight(X ∖ P) ≥ weight(f⁻¹W^i_1)`, and the second gives the opposite strict inequality. So the tiny weights do decide, and there is no collision. This is the point where I expected the proof to break, and it does not.

The same kind of example (`1` and `m − 1` elements with disjoint supports) has `s = m − 1` for every `m`. So `3m − 2` is the true output of this method.

## The statement page

- **List of groups.** Correct, by Step 0. Note that for `n ≥ 3` the group `V_{n,r}` contains no copy of `V` that acts on `X` as `V` acts on the Cantor set: elements of `V_{n,r}` preserve the number of cones modulo `n − 1`, while `V` moves every proper nonempty clopen set to every other one. So the property (Spreading) covers strictly more than "groups that contain `V`". This matters for the wording in two places, see below.
- **Comparison with `3^(m−1)`.** The numbers are 1, 3, 9, 27 against 1, 4, 7, 10 for `m = 1, 2, 3, 4`. So the new bound is better exactly for `m ≥ 3`, as stated. That 2 is not enough for `m = 2` I checked (element of order 3, above). The upper bound 3 for `m = 2` is on a page that I did not read.
- **`T`.** The remark is right, for `s ≥ 2`. The images of the `s` arcs are near `s` different points, so between neighbouring arcs there is always a gap that is stretched. That all choices can fail at once is also true, for any finite list of choices: take a point `p_1`; go round the circle, and whenever the first gap of a choice not yet treated begins, put the next point just inside it. Let `x` give `p_1, p_2, …` neighbourhoods of quickly falling weights, and let the rest be much lighter still. For every choice, either `p_1` lies in a gap, or its first gap contains a point that is heavier than all of the arcs that do not contain `p_1`. So no choice satisfies the comparison. This shows that this method fails for `T`, not that the bound fails, and the page says no more than that ("open").
- **"For `V` the answer is yes."** Correct: `V` is simple and not amenable, so its largest amenable normal subgroup is trivial. The question in the local file `root.md` is the one quoted, with `T` and `V` as first tests.
- **Not checked:** the contents of the other pages that are named (`micro-supported-groups-are-monotileable`, `op-small-tiles-in-groups-containing-v`, `ping-pong-tile-lemma`, `completing-finite-sets-counts-direct-factors`), and the sentence on the literature search.

## The weakest step

In the written text: the one sentence on `nV` in Step 0. It is outside the main argument, and `V` and `V_{n,r}` do not depend on it. In the main argument everything rests on Lemma 1 in both directions together with the strict inequality (3), used in Lemma 4. I checked these most carefully, and they hold.

## Changes

**Real errors:** none.

**A small addition to the proof:**

1. Step 0, `nV`: say which definition is used (all homeomorphisms that map the bricks of one finite partition to the bricks of another by replacing prefixes), or add one sentence that a common refinement by a fine grid shows that this agrees with the definition by repeated halving.

**Wording:**

2. `v.md`, `distinct_from`, first entry: "for the same groups" should be "for groups that contain `V`" (if that page has no more), since `V_{n,r}` with `n ≥ 3` and other groups with (Spreading) are also covered here.
3. `v.md`, Idea, and the last lines of the picture, and the title of the proof: "the door of `z` weighs less than every room". The proof needs, and has, more: less than what is left of every room without the door. For the room that contains the door the two are not the same. Suggestion: "less than what remains of every room".
4. `v.md`, "one may add any homeomorphisms whatsoever to `V`: the group that they generate": write "the group generated by `V` and these homeomorphisms".
5. `v.md`, `T`: "needs `s` doors" is for `s ≥ 2`, and "Homeomorphisms of the circle keep the cyclic order" is for those that preserve orientation, as the elements of `T` do.
6. `v-proof.md`: the letter `n` has three meanings (`V_{n,r}`, `nV`, and `n = 2s`). Another letter for `2s` would help.
7. `v-proof.md`, Step 4, optional: "(go up one more step if the common ancestor is `g` itself)" would make the check of (4) in components without a root complete.
