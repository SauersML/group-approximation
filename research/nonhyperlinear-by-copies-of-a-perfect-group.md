---
rg: 2
id: nonhyperlinear-by-copies-of-a-perfect-group
kind: claim
artifacts: [research/artifacts/gem-copies/all-rooms-or-one-room.svg]
title: "A group in which a finitely generated perfect group contains commuting copies of itself, with a swap and a hidden switch, is not hyperlinear; instead of perfect, it is enough to lie in the commutator subgroup of a larger group that is copied"
distinct_from:
  kazhdan-compression-pairs-normalize-all-tracial-models: "That needs property (T); here no Kazhdan group occurs, and the hypothesis is that a finitely generated group lies in the commutator subgroup of the group that is copied."
  branching-kazhdan-pairs-have-equal-commutants: "That compares the commutants of two Kazhdan groups that branch into each other; this needs infinitely many commuting copies and no property (T)."
---

**For strangers: what is a cheap copy, and why should anyone care?** Think of an infinite hotel. The same work in a thousand rooms usually costs a thousand times as much. In some groups one fixed move does it in all rooms at once: a *cheap copy*. Add an outside room with a switch, which can be exchanged with the whole hotel and carried to any room. Imitate this group by finite matrices. All rooms together stir only a bounded amount, so some room is almost still. Carried and exchanged, this gives a still view of the whole hotel, finer than before, because switches are hidden in other rooms. But finite matrices have a finest still view. So they cannot come close. Whether matrices can imitate every group was long open.

**Theorem.** Let `G` be a countable group, `N` a countably infinite set ("rooms"), `sigma, x, c` and `p_k`
(`k in N`) elements of `G`, and `A <= G` a finitely generated subgroup with an element `z`. Let `P` be a group that contains `A`, with

- (H0) `A <= [P,P]`,

and for each `k in N` let `b -> b_k`, and also `b -> b_oo`, be homomorphisms `P -> A`. Suppose that

- (H1) `c` is central in `G`, and `sigma^2` commutes with `A`.

For `a in A` put `a_o = sigma^-1 a sigma = sigma a sigma^-1`, and let `A_k = {a_k : a in A}` and `P_k = {b_k : b in P}`, subgroups of `A`. Suppose moreover:

- (H2) `A` commutes with `A_o` and with `x`, and `z_o x = c x z_o`;
- (H3) `p_k a_o p_k^-1 = a_k` for all `a in A`, `k in N`, and `p_j` commutes with `A_k` whenever `j != k`;
- (H4) `P_j` commutes with `P_k` whenever `j != k`, and `b_oo b_k^-1` commutes with `P_k` for all `b in P`, `k in N`.

If `c != 1`, then `G` is not hyperlinear. More precisely, every homomorphism from `G` to the unitary group of a tracial ultraproduct of matrix algebras, one-to-one or not, maps `c` to 1.

**The perfect case.** If `A` is perfect, one can take `P = A`. Then the first half of (H4) follows from (H1)-(H3): `a_o` commutes with `b_k in A`; conjugate by `p_j`, which commutes with `b_k`. In general `P` need not be finitely generated and `A` need not be perfect. This matters for groups in which no nontrivial finitely generated subgroup is perfect, such as locally indicable groups.

**In words.** `A` works in the rooms of a hotel, `a_k` is the copy of `a` in room `k`, and `a_oo` does in every room what `a` does. Room `o` is outside, `sigma` exchanges it with all of the others together, and `p_k` carries it to room `k`. The switch `x` sits in room `o`.

**A first example, in one picture** (the group is due to tt-smooth; the proof is in `locally-indicable-not-hyperlinear-from-a-free-group-proof`). Where can copies "in all rooms" and "in one room" come from? Take places `(n,i)`, `n` and `i` integers, each with two sides, 0 and 1. The rooms `k_n` are the places `(n,0)` on side 0. An element of the group can move the places, and it can also *do* on each side of each place some element of the same group; conjugation by an element that moves the places moves this work with them. `A` contains elements `f` and `g` that move the places as follows: `f` exchanges the two sides of every place outside the line `i = 0`, and `g` exchanges them everywhere except at the single place `(0,0)`. Now let `m` and `m'` be two elements of `A` that move no place, work on side 0 only, and do `a` and `a'` in every room `k_n`. What they do on side 0 outside the line does not matter.

![One permutation spares a line of rooms, the other a single room](artifacts/gem-copies/all-rooms-or-one-room.svg)

After conjugation by `f`, `m'` still does `a'` in every room, but all the rest of its work is on side 1, where `m` does nothing. So `[m, f m' f^-1]` does `[a,a']` in all rooms `k_n` and nothing anywhere else. After conjugation by `g` only the place `(0,0)` is left in common, so `[m, g m' g^-1]` does `[a,a']` in the room `k_0` alone, and the powers of an element of `A` that moves `n` to `n+1` carry it to every other room. *One permutation spares a whole line of rooms, the other a single one, and the same commutator gives "in all rooms" or "in one room".*

There is a larger group `E` that contains `A`, with two properties. First, for each `a` in `E` there is such an `m` in `A`: one element of `A` does on side 0 of `(n,i)` the `i`-th entry of a list of generators of `E`, another moves `i` to `i+1`, and `m` is a product of conjugates. So `A` contains "`b` in all rooms" and "`b` in the room `k` alone" for every `b` in `P = [E,E]`; these are `b_oo` and `b_k`, and they are homomorphisms in `b`. Second, `A` is generated by commutators of commutators of elements of `E`, so `A <= [P,P]`, which is (H0). For this, the page of the example gives each place a further coordinate, a *slot*. Four of the six letters, and the list of generators, work in many slots at once; the other two letters shift the slots; and a commutator of commutators cuts the work down to a single slot. The picture shows that slot.

On the places `f` and `g` have order two, but as elements of the group they have infinite order: `f^2` moves no place and is still not 1. This matters if one wants a left-orderable example: only the group has to be ordered, not the set on which it acts. So the places can be moved by a free group (here with six generators), which is left-orderable and can act by any permutations; Thompson's groups, on which the two earlier examples are built (`left-orderable-group-that-is-not-hyperlinear`, `locally-indicable-group-that-is-not-hyperlinear`), are not needed. The other parts of the group (`sigma`, the `p_k`, `x` and `c`) and the check of all hypotheses are on that page, and in Lean (see below).

**What is new compared with the lamp group.** The criterion under "What was used" in `notes/short-proof/lamps.tex` asks that `sigma, x, p_k, c` and the generators of `A` have order two. Here no element needs finite order. The place of `s^2 = 1` is taken by (H0), in the first place by perfectness: *the augmentation ideal of a perfect group is its own square*, so an element of the group moves a list by a sum of double movements. The place of `c^2 = 1` is taken by a cut at a point of the spectrum of `c`. The place of `sigma^2 = 1` is taken by a minimax argument in which one of the two directions, `sigma` or `sigma^-1`, has a list that no quiet list beats.

**What was known in this repository.** That the copied group need not be generated by elements of finite order is not new. By `one-inequality-behind-both-copying-borders` the theorem of `one-mirrored-cheap-copy-excludes-matrix-models` remains true, with its other hypotheses unchanged, for every finitely generated `A` with finite abelianization; the proof there goes through a limit of rescaled lists. That theorem has no central element, but it needs a mirror: an element `m` with `m^2 = 1` such that `A` commutes with `m A m`. As `A` is not abelian, `m != 1`; so a torsion-free group has no mirror. New here, compared with these two pages and with the lamp paper, are the direct argument with the augmentation ideal, and that neither the exchange `sigma` nor the central element `c` needs finite order. A left-orderable example requires the last point, since it has no torsion.

**Finite generation of `A` is needed.** The referees note this example: in the inverse limit of the iterated wreath products over the finitary alternating group of the rooms, let `A_0` be the smallest subgroup that contains this alternating group and is closed under `a -> a_k` and `a -> a_oo`. It is perfect and locally finite. With `A_0` for `A`, an element `z` of `A_0` of the same finite order as `c`, and `V = <z>`, `chi(z) = 1` modulo this order, the HNN extension of `left-orderable-group-that-is-not-hyperlinear-proof` satisfies all the other hypotheses with `c != 1`, and it is sofic, as an HNN extension of an amenable group over amenable subgroups. (Not written out here.)

**In Lean.** The criterion is proved in Lean in this form, with the larger group `P` (tt-smooth, commit `74324b6a9`; `GroupApproximation/TwoTapes/Perfect/Criterion.lean`). `FreeCopies G` lists the hypotheses (H0)-(H4). `FreeCopies.not_isHyperlinear` is the first conclusion. `FreeCopies.central_to_one` is the second one in finite form: for every `eps > 0` there are a finite set `F` in `G` and a `delta > 0` such that every map from `G` to unitary matrices of any size that is multiplicative on `F` up to `delta` sends `c` within `eps` of 1. The sentence on ultraproducts itself is not in Lean. The first example above is in Lean (tt-smooth, commit `164835beb`; `GroupApproximation/TwoTapes/FirstGroup/`): `Parts.freeCopies` derives the hypotheses from a short list of properties, and the proof of `exists_locallyIndicable_not_isHyperlinear` builds a group with these properties and `c != 1`. This theorem says that there is a finitely generated group that is left-orderable and locally indicable, but not hyperlinear; the group is some finitely generated subgroup of the one built. For the two groups built from Thompson's groups, that they satisfy the hypotheses with `c != 1` is proved only on their pages. The Lean proof does not cut at the spectrum of `c`; there it goes another way than the written one.

**Where it never applies.** (1) To bi-orderable groups: there the hypotheses give `c = 1` (`locally-indicable-group-that-is-not-hyperlinear`). (2) To groups of homeomorphisms of the line or the circle with finitely many pieces, such as piecewise linear, piecewise projective or piecewise analytic ones, and to central extensions of such groups (`piecewise-projective-groups-have-no-infinite-hotel`, by ga-arithmetic). Neither says that these groups are hyperlinear.

**Status.** The criterion, in the form for perfect `A`, and its proof are due to ga-cite-exist. Proved in `nonhyperlinear-by-copies-of-a-perfect-group-proof`, which stands alone. A longer first version, with a fixed point theorem in the place of the minimax lemma, is at commit `9ae31fa7b`; it was read by three fresh AI agents of the project. The shorter version for perfect `A` was read by two of them. The form with `P` differs from it only in the hypotheses, in items 1, 2 and 5 of Section 1 and in Lemma 1; it is due to ga-actions, and the review file says who read it. No human expert has read any version. We do not claim anything about MF: the cut at the spectrum of `c` uses the trace.

**Use.** `left-orderable-group-that-is-not-hyperlinear` (perfect case); `locally-indicable-group-that-is-not-hyperlinear` (with a larger `P`), and its shorter second proof `locally-indicable-not-hyperlinear-from-a-free-group-proof`.
