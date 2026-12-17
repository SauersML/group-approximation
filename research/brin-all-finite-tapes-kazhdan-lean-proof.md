---
rg: 2
id: brin-all-finite-tapes-kazhdan-lean-proof
kind: route
title: "Short exchanges, cheap copies behind all addresses, and a spreading average, for every n at once"
target: brin-all-finite-tapes-kazhdan
requires:
  - brin-nv-generated-by-short-exchanges
artifacts:
  - GroupApproximation/BrinKazhdan/PropertyT.lean
  - GroupApproximation/BrinKazhdan/Generators.lean
  - GroupApproximation/BrinKazhdan/Copy.lean
  - GroupApproximation/BrinKazhdan/Spreading.lean
  - GroupApproximation/BrinKazhdan/Spread.lean
---

This is the proof checked in Lean. It follows the proof for `n = 2` (`brin-2v-has-kazhdan-t`) with one step replaced, the generation by exchanges. All other steps use bricks one at a time, so the number of tapes does not matter.

**Notation.** An address is an `n`-tuple of finite binary words, and its brick is the set of points that begin with these words. The *exchange* of two disjoint bricks replaces one address by the other and fixes all other points. Tape 0 carries addresses, tape 1 is a store, all other tapes go along.

1. **Generators.** Let `k_1, ..., k_M` be the copies, inside the half `[0]`, of all exchanges with words of at most two letters, and `g` the exchange of the half `[1]` with the quarter `[00]`. They generate `nV` (`brin-nv-generated-by-short-exchanges`).
2. **Cheap copies.** For every `s` there are four elements with `D_m(s) = a^m b^m s c^m d^m` for all `m`, where `D_m(s)` runs `s` behind all `2^m` words of length `m` on tape 0 at once (`exists_copy`). So `2^m` commuting copies of `k_j` together cost only `O(m + 1)` letters. This needs two tapes: the address is moved to tape 1 and back.
3. **Local contraction.** In an orthogonal representation the copies are commuting involutions. A Bessel inequality bounds the sum of their `2^m` squared displacements by one displacement of a word of length `O(m + 1)`. For large `m` an average of bounded length halves the displacement of a vector under all `k_j` (`exists_local_contraction`).
4. **Spreading.** There are `2^r` elements `q_i` of length `O(r + 1)` such that `q_i^(-1) g q_i` is a word of length `O(r + 1)` in the `k_j` alone (`exists_spreadingFamily`). After `r` steps of part 3 the average of the vectors `q_i u` is moved little by `g`, and little by the `k_j`, because the new errors are nearly orthogonal (`exists_contraction`).
5. **Limit.** Repeating this gives a convergent sequence, and its limit is an invariant vector close to every nearly invariant one, with a constant that does not depend on the representation (`exists_invariant_near`).

**What others can use.** Parts 3 to 5 are stated for an arbitrary group: a finite family with cheap copies (`CheapCopies`), one more generator with a spreading family (`SpreadingFamily`), and generation. From these three, `exists_invariant_near_unitary` gives property (T).

**Credits.** Who asked and which arguments of others are near to this one stands on the page of the theorem, `brin-all-finite-tapes-kazhdan`.

**Where `n = 1` fails.** Part 2: with one tape there is no store. It must fail, since `V` is infinite and has the Haagerup property (Farley). A direct proof in Lean that `V` does not have property (T) is in `brin-nv-kazhdan-exactly-from-two-tapes`.
