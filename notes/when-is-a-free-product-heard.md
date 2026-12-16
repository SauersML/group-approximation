# When is a free product heard?

**In one line.** Gluing two groups freely never does harm when unitary matrices are allowed. For finite permutations there is one condition that nobody can avoid: both groups must be heard on the same number of places. If both groups are amenable and residually finite, all is well.

"Heard" means: there is one sequence of finite networks (finite sets on which the group really acts, so all its relations hold) such that for each rule of walking, and more generally for each element of the group ring, the tone tends to the one of the group itself. The tone on a network is the norm on the functions with sum 0, and the tone of the group is the norm on `l^2` of the group. The table of known cases is on the page [Who is heard?](who-is-heard.md). Here we ask: if `G` and `H` are heard, is the free product `G * H` heard?

## What is known

| finite models | is `G * H` heard if `G` and `H` are? | source |
|---|---|---|
| unitary matrices | yes | Collins and Male; Hayes (as reported by Gao and others) |
| finite groups of unitary matrices | yes, if `G` or `H` is exact | Gao, Kunnawalkam Elayavalli, Manzoor and Patchell, arXiv:2603.24502, Corollary 1.2 |
| permutations, `G` and `H` amenable and residually finite | **yes** | [claim](../research/free-products-of-amenable-groups-are-heard.md) |
| permutations, `G` and `H` limit groups, for example free groups of finite rank and the groups of closed orientable surfaces | yes | Louder and Magee; free products of limit groups are limit groups |
| permutations, in general | **open**; there is a necessary condition | [claim](../research/nonamenable-subgroups-reach-all-places.md) |

"Open" means: we found no answer. So for permutations "strong convergence" is not known to be closed under free products, and the paper of Gao and others says why their method does not reach it.

## Why permutations are harder

Two unitary models of different size can be repeated until the sizes agree. With permutations this is not allowed, unless the group is amenable. If a network falls into two parts that a nonamenable group `K` does not connect, then a crowd that sits in one part never gets even, while the group `K` itself mixes. So:

**In a good sequence of networks each nonamenable subgroup reaches all places from some moment on.** The moment depends on the subgroup.

For a free product `G * H` of nonamenable groups this means: each piece of kind `G` is the whole network, and so is each piece of kind `H`. Both must be good by themselves, and they must have the same number of places. So gluing cannot repair pieces of a nonamenable group whose own tones are wrong: a rule that uses only one kind of piece does not notice the gluing.

With more than two kinds of pieces nothing changes.

*Example.* If `F` is the free group with two generators, then the good networks of `F x Z/2` have an even number of places, and those of `F x Z/3` a number that is divisible by 3. These two groups are heard on the same networks, since both lie in `F x Z/6`, which is heard. We know of no two groups that are both heard, but never on the same number of places. If there are such groups, then being heard by permutations is not closed under free products.

## A group that can be counted, but not heard

The same remark gives a new kind of group on the "no" side of the table. Take a finitely generated, residually finite group that is not amenable and in which the order of each element is a power of one prime number `p`; M. Ershov constructed such groups. By the section above, its good networks would have only one part from some moment on. Each network with one part and more than one place comes from a finite `p`-group, and so it lies over a network with `p` places: one can colour its places with `p` colours such that each generator moves the colours in the same way everywhere. There are only finitely many such small networks, so one of them lies under infinitely many large ones. A walker who only uses moves that keep all colours never changes the colour, though the group of these moves is not amenable. So this group is not heard, however one chooses the networks. The result holds for all nonamenable groups whose finite quotients are all nilpotent. There the argument with finitely many small networks can fail, and the [proof](../research/nonamenable-subgroups-reach-all-places-proof.md) uses the commutator subgroup instead.

This is the obstruction from the page [Networks from finite pieces](networks-from-finite-pieces.md), a small network that hides under large ones. There it could be avoided by random gluing. Here it cannot be avoided.

## Open, and what we tried

**Question 1.** Are there two groups that are heard by permutations, but never on the same number of places?

**Question 2.** Take good networks for `G` and for `H` with the same number of places, such that each element other than 1 has no fixed place from some moment on. Glue them by a uniformly random bijection. Is the result good for `G * H`? (Without the condition on fixed places the answer is no: if most places are fixed by `G` and most by `H`, then many are fixed by both.) For unitary matrices with the right norms and traces and a random unitary gluing the answer is yes (Collins and Male). For [rings and sheets](rings-and-sheets.md) it is yes. For fixed regular graphs of large girth V. L. Alev and S. Rao (arXiv:2611.13693) write that they were unable to show it; there one has to assume that the graphs are good themselves.

*Attempts on Question 2.* (1) Cutting the pieces, as for rings and sheets: impossible, since pieces of a nonamenable group have no small cuts. (2) The polynomial method: it needs the mean number of fixed points of long words as a rational function of the number of places. For fixed good pieces we only know that these numbers are small for each single word. (3) A detour through finite index: `G * Z/2` contains `G * G` with index 2. So even adding one edge at each place contains the question whether `G * G` is heard.

Gluing along larger parts than places (free products with amalgamation) is not discussed here.

## Who has checked this

One independent AI reader checked the two claims, their proofs and this page, and asked for repairs, which are made; the repaired text was not read again. No human expert has checked the page. The two claims follow quickly from known theorems, and experts may well know them; four short searches on 16 December 2026 found no statement of them. The first one rests on the preprint of M. Barbieri and U. Jezernik (arXiv:2602.11905), whose proof we did not check.
