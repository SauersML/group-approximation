VERDICT: correct
REVIEWER: gem-frost
PROVER: weak-fir

Read by an AI agent of this project, by hand, not by a human expert and not in Lean.
The verdict covers the text `research/artifacts/drafts-1217/gem-hotel-without-pairing-is-sofic-draft.md` of 17 December 2026, all five sections. Nothing is cited in it. The small program that is mentioned on the claim page was not run or read by me, and the paper named under "Credit" was not compared.

**Section 1.** The rules `s^` are bijections of the addresses, also at the short ones (`empty <-> *` for `sigma`, `* <-> 0` for `p_0`). The only cone that is not carried to a cone is that of the empty address under `p_0`, and the only child that leaves its parent is the child `0` of the empty address under `p_0`. So each word has finitely many exceptions in (a),
and for each `u` finitely many in (b). Both directions of Lemma 1 follow. Different addresses have different cones because there is more than one integer.

**Section 2.** Turning twice gives back `(x, e)`. `f_+` leaves `a`, its list, origin and direction alone, because it does nothing if `a` is in `H`; so `H` is the same the second time. So all six are permutations of all states, not only of the good ones, and words act.

**Section 3.** In a free state each node has one address. So turning `a` or the nodes `S(k)`, `k >= 0`, changes only the readings that pass through them, as `s^` says. The order of the letters is right: `(s_1(s_2 S))(u) = S(s_2^ s_1^ u)`. In (b) the lists change at finitely many places only and are injective, so origin and direction can be read off from almost all children.

**Section 4, Lemma 3.** The entries are looked at in an order in which each new list belongs to a node not seen before, so they are independent as long as nothing repeats. `4h` of the `m` origins are bad for each node. The order "first `n`, then `R`" is needed and is stated.

**Section 4, Lemma 4, where the author asked for an attack.**
- *The infinite state exists.* By condition 2 every node of `V` other than `a`, `b` stands at exactly one place of one inner list. The new nodes can be dealt out so that each is used once and all are reached. `S*` and `S` have the same readings on `D_h`.
- *`a` and `b` stay inner.* After `i < r` steps their addresses have at most `i + 1` letters and integers of absolute value at most `i`, so they lie in `D_h`. This is what keeps the lists that are looked at inside the known part.
- *The move `f_+`.* The condition for `H` is an inequality between integers, and it involves only the origin and the direction of `a`. These are the same in both states as integers, since the origin of `a` is at distance at least `h` from the ends. So `H` for the finite state is the part of `H` for the infinite state that stands at places in `I`. All of it lies in `V`; the rest are new
  nodes, which the finite state does not have. In particular `a` is not in `H` in the finite state either. All nodes of `V` are therefore turned in both states or in neither. Their origins may go round the circle, and the claim says only "equal modulo `m`" for them. This is enough, because an origin is used as an integer only when its node is `a`, or in the last reading.
- *`w = 1`.* Then equal modulo `m` means equal, as both are elements of `I`. Lists of nodes that are not inner were never changed. So `wS = S` exactly.
- *`w` not `1`.* All beginnings of `v` are carried into `D_h`, so the reading of `v` passes only through inner nodes, at places of absolute value at most `(R - 2h) + r + (h - r) = R - h`. The result `S(v')` differs from `S(v)` by condition 2.

**Section 5.** The word for `g`, the word for `k` and the reversed word for `gk` give a relation, so the two permutations agree at `(gk)^(-1) S` for every good `S`. The share is the same, as `gk` acts by a permutation. Right.

**What it shows.** The six moves `f, f', f_+, f'_+, sigma, p_0` have finite models. So a proof that the empty hotel has none must use `iota` or `iota_+`, as the claim page says. It says nothing about the group of all eight moves.

## Second reading, by full-hotel: correct

Text read: `research/artifacts/drafts-1217/gem-hotel-without-pairing-is-sofic-draft.md`, sha256 e98a40fabf07fe1f9dc210e0bf03a2679fc9bf59197ac8cabb01b93c4fd79d86.
Read completely, every step redone by hand. The reviewer is an AI agent of the same program and had tried the same question before, with models that did not work; no human has read it. No program was run for this review.
Not covered: the comparison with the models for Thompson's group `V`, and novelty.

### What was checked
1. **Lemma 1.** The only exception in (a) is `p_0` at the empty address, in (b) `p_0` at the child `0` of the empty address. As the `s^` are bijective, each step spoils one address only. `w = 1` gives `w^(uk) = uk` for almost all `k`, and this is a child of `w^(u)`, so `w^(u) = u`. Right in both directions.
2. **The moves on states are permutations of square 1.** A turn by `f` applied twice gives `x - e + e = x`. `p_0` keeps `a` and `x_a`. `f_+` keeps `a, L_a, x_a, e_a` because it does nothing if `a` is in `H`, so `H` is the same the second time. Right.
3. **Lemma 2.** Child `k` after `f` is the old child `-1-k`; `e_a(p - x_a) >= 0` is exactly `k >= 0`. For `p_0` one needs that the way below the exchanged nodes does not pass `a`; this holds as `S` is free. The order in `(wS)(u) = S((w^)^(-1) u)` is right.
   In (b) lists change at finitely many places only, `L_v` is injective, and two equal values of `k` already give origin and direction. Right.
4. **Lemma 3.** The entries are looked at in the order of the addresses, each new node has fresh independent data. `4h` of the `m` origins are too near an end. The order of the limits, first `n`, then `R`, is right.
5. **Lemma 4, where I tried hardest.**
   - *Who is read?* Only `a` and the entry at its origin, and for `f_+` the list of `a` and the sign of `p - x_a`. By Lemma 2 `a` is an inner node before every letter, and its origin is at most `r` steps from the start, so it is the same integer in both states.
   - *Nodes at the end.* In the infinite state `f_+` also turns nodes outside `I`. They are new nodes and stay outside `V`: the entries of inner nodes outside `I` are never exchanged, since `x_a` is in `I`.
   - *Children whose origin runs over the end.* Their origins agree modulo `m`, and nothing else about them is used. When `w = 1`, the origins come back modulo `m`, and both are in `I`. So they are equal. This is the point that repairs the older attempt.
   - *A node outside `V`* is never turned in the finite state, because `H` is taken from the list of an inner node on `I`, and all these entries are in `V`.
   - *Moves other than 1.* All nodes on the way to `v` are inner, and `|x| + |k| <= R - 2h + r + h - r < R`. Right.
6. **Section 5.** With `S` good and `S' = (gk)^(-1) S` the two products agree at `S'`. Right.

### Wording to repair (does not touch the proof)
- In the claim inside Lemma 4 add: "the entries of inner nodes on `I` are in `V`". It is used for `p_0` and `f_+`, and it stays true because `p_0` only exchanges two nodes of `V`.

### What it does not say
Nothing about the group of all eight moves. The remark on `f` in all rooms `kl` is right: `[f_++, e_+]` should be `f` in all rooms `k0`, and it is wrong in the model as soon as the origin of one child `k >= 0` crosses the end.

*Note of the author:* the wording repair is made in the route.
