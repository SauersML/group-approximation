---
rg: 2
id: kazhdan-subgroups-of-contracting-groups-are-finite-proof
kind: route
title: "What an element of length r does to a word is determined by the image of the first O(log r) letters and one of finitely many sections, so balls grow polynomially; expansion makes them grow exponentially up to half of the orbit, so all orbits are bounded"
target: kazhdan-subgroups-of-contracting-groups-are-finite
requires: []
---

Notation as in the target. Products act from right to left, so `(gh)|v = g|h(v) h|v` and `g|(vw) = (g|v)|w`. If `X` has at most one letter, the tree has no automorphisms except the identity; so let `|X| >= 2`.

## 1. Balls are small

**A finite set that contains its sections.** Every `g in G` has only finitely many sections: those at long words are in the finite set `N`, and there are only finitely many other words. Let `A` be the set of all sections (at all words, the empty word included) of the elements of `S u N u {1}`. Then `A` is finite, it contains `S`, `N` and `1`, and a section of an element of `A` is in `A`.

**`H` need not be self-similar.** A section of an element of `H` is in `G`, but perhaps not in `H`. This does no harm: the set `A` is a subset of `G` and need not be in `H`, and halving and counting use about `H` only that its elements are products of elements of `S`, which are in `A`. So the count below holds for the points that `H` reaches, with the length in `H`.

**Halving.** There are only finitely many products `ab` with `a, b in A`. So there is `m >= 1` such that `(ab)|v` is in `N`, hence in `A`, for all `a, b in A` and all words `v` of length `m`. Let `g` be a product of `2^j` elements of `A`, with `j >= 1`. Group the factors in pairs: `g = g_1 ... g_q` with `q = 2^(j-1)`, each `g_i` a product of two elements of `A`. At a word `v` of length `m` the section `g|v` is the product of the sections of the `g_i` at words of length `m`, the images of `v` under the factors to the right. So `g|v` is a product of `2^(j-1)` elements of `A`. After `j` steps: *the section of `g` at every word of length `jm` is in `A`.* For `j = 0` this is clear.

**Counting.** Let `h in H` have length at most `r`, where `r >= 1`. Let `j` be the least integer with `2^j >= r`, and `k = jm`. As `1` is in `A`, `h` is a product of exactly `2^j` elements of `A`. Let `v` be a word.

- If `v` has at least `k` letters, write `v = uw` with `|u| = k`. Then `h(v) = h(u) h|u(w)`. There are at most `|X|^k` words `h(u)`, and `h|u` is in `A`. So there are at most `|X|^k |A|` words `h(v)`.
- If `v` has fewer than `k` letters, `h(v)` is one of at most `|X|^k` words of the same length as `v`.

As `j <= log2(r) + 1`, we have `|X|^k <= |X|^m r^D` with `D = m log2|X|`. This proves item 1 with `C = |A| |X|^m`. The numbers `C` and `D` do not depend on `v`.

## 2. Expansion bounds the orbits

Let `e` be as in item 2, let `O` be the orbit of a word `v`, and let `B_r` be the set of all `h(v)` with `h` of length at most `r`. All words in `O` have the same length, so `O` is finite. Since `B_r u S B_r` is contained in `B_(r+1)`, we get `|B_(r+1)| >= (1 + e)|B_r|` as long as `|B_r| <= |O|/2`. The sets `B_r` increase with `r`, and `B_0 = {v}` has one element. By induction on `r`

    |B_r| >= min( |O|/2, (1 + e)^r )     for all r >= 1.

Choose `r_0 >= 1` with `(1 + e)^(r_0) > C r_0^D`. By item 1 the minimum for `r = r_0` is not `(1 + e)^(r_0)`, so `|O|/2 <= C r_0^D`. So every orbit of `H` on `X*` has at most `M = 2 C r_0^D` elements, and `M` does not depend on the orbit.

The stabilizer in `H` of a word has index at most `M`. A finitely generated group has only finitely many subgroups of index at most `M`. So the intersection `K` of all these stabilizers is an intersection of finitely many subgroups of finite index, and it has finite index in `H`. An element of `K` fixes every word, so it is `1`. So `H` is finite. This proves item 2.

## 3. Property (T) gives expansion

Let `H` have property (T). Then `H` is finitely generated. Let `S = S^-1` be a finite generating set. There is `t > 0` such that in every unitary representation of `H` without invariant vectors except `0`, every vector `f` satisfies `|sf - f| >= t|f|` for some `s in S`.

Let `O` be an orbit of `H` on `X*`, and `B` a nonempty subset with `|B| <= |O|/2`. `H` acts on the functions on `O` with sum `0`. An invariant function is constant on `O`, so it is `0`. Take `f = 1_B - |B|/|O|`. Then

    |f|^2 = |B| (1 - |B|/|O|) >= |B|/2,      |sf - f|^2 = |sB \ B| + |B \ sB| = 2 |sB \ B|,

because `sB` and `B` have the same number of elements. So for some `s in S` the set `sB \ B` has at least `(t^2/4)|B|` elements. This is the hypothesis of item 2 with `e = t^2/4`. So `H` is finite. This proves item 3.

For the last sentence of the theorem take `H = G`: a faithful contracting action makes the group a contracting group of automorphisms of the tree, up to isomorphism.

## Remark on the example of Rozenman, Shalev and Wigderson

For all large enough `d` (Corollary 4.3 there) their Theorem 4.1 and Corollary 8.2 give a finitely generated group `H` of automorphisms of the `d`-regular rooted tree. Its image `G_n` on the first `n` levels is an iterated wreath product of alternating groups, and the Cayley graphs of the `G_n`, for the images of one finite generating set of `H`, have a common spectral gap. `G_n` is transitive on the words of length `n`, so the graph of the action on these words is a quotient of the Cayley graph, and it has at least the same gap (Claim 7.2 there). A common spectral gap gives a common `e` as in item 2. The orbits are the levels, so they are not bounded, and `H` is infinite. So `H` is not a subgroup of a contracting group of automorphisms of this tree.
