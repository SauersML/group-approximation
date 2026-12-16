---
rg: 2
id: nonhyperlinear-by-copies-of-a-perfect-group
kind: claim
title: "A finitely generated perfect group with free copies of itself, a swap and a hidden switch cannot be imitated by matrices"
distinct_from:
  kazhdan-compression-pairs-normalize-all-tracial-models: "That needs property (T); here no Kazhdan group occurs, and the hypothesis is that the group that is copied is finitely generated and perfect."
  branching-kazhdan-pairs-have-equal-commutants: "That compares the commutants of two Kazhdan groups that branch into each other; this needs infinitely many commuting copies and no property (T)."
---

**Theorem.** Let `G` be a countable group, `N` a countably infinite set ("rooms"), `sigma, x, c` and `p_k`
(`k in N`) elements of `G`, and `A <= G` a finitely generated *perfect* subgroup with an element `z`. For `a in A` put

    a_o = sigma^-1 a sigma,      a_k = p_k a_o p_k^-1   (k in N).

Suppose:

- (H1) `c` and `sigma^2` are central in `G`;
- (H2) `A` commutes with `A_o` and with `x`, and `z_o x = c x z_o`;
- (H3) `A_k <= A` for all `k in N`, and `p_j` commutes with `A_k` whenever `j != k`;
- (H4) there is a homomorphism `A -> A`, `a -> a_oo`, such that `a_oo a_k^-1` commutes with `A_k` for all `a in A`, `k in N`.

If `c != 1`, then `G` is not hyperlinear.

**In words.** `A` works in the rooms of a hotel, `a_k` is the copy of `a` in room `k`, and `a_oo` does in every room what `a` does. Room `o` is outside, `sigma` exchanges it with all of the others together, and `p_k` with room `k`. The switch `x` sits in room `o`.

**What is new compared with the lamp group.** The criterion under "What was used" in `notes/short-proof/lamps.tex` asks that `sigma, x, p_k, c` and the generators of `A` have order two. Here no element needs finite order. The place of `s^2 = 1` is taken by perfectness: *the augmentation ideal of a perfect group is its own square*, so an element of the group moves a list by a sum of double movements. The place of `c^2 = 1` is taken by a cut at a point of the spectrum of `c`.

**Finite generation of `A` is needed.** The referees note this example: in the inverse limit of the iterated wreath products over the finitary alternating group of the rooms, let `A_0` be the smallest subgroup that contains this alternating group and is closed under `a -> a_k` and `a -> a_oo`. It is perfect and locally finite. With `A_0` for `A`, an element `z` of `A_0` of the same finite order as `c`, and `V = <z>`, `chi(z) = 1` modulo this order, the HNN extension of `left-orderable-group-that-is-not-hyperlinear-proof` satisfies all the other hypotheses with `c != 1`, and it is sofic, as an HNN extension of an amenable group over amenable subgroups. (Not written out here.)

**Status.** Proved in `nonhyperlinear-by-copies-of-a-perfect-group-proof`; read by three fresh AI agents of the project, no human expert so far. We do not claim anything about MF: the cut at the spectrum of `c` uses the trace.

**Use.** `left-orderable-group-that-is-not-hyperlinear`.
