# The price of copying: a table

How many letters does a group need to do one and the same thing in `N` separate places at once? The first two columns name the group and the kind of copy, the third gives the price, the fourth says why. Prices are up to constants. "Never" means: not for more than a bounded number `N`.

Kinds of copy:
* **independent**: `N` conjugates of a subgroup that commute and generate their direct sum; letters of the whole group;
* **disjoint**: the conjugates act on disjoint images of a room; letters of the whole group. Disjoint copies are independent. The price is that of at least `N` copies;
* **inside**: the images lie in the room itself, and letters are counted in the group that is copied;
* **not conjugates**: the same thing is done in `N` places, but the maps from the original room, here the whole space, to the places are not in the group.

| Group | Kind | Price of `N` copies | Reason | Page |
|---|---|---|---|---|
| Baumslag-Solitar groups | independent, nonabelian subgroup | never, not even 2 | two axes in a tree would coincide | C1 |
| Higman's groups, 5 or more generators | independent, nonabelian subgroup | never, not even 2 | the same in a hyperbolic polygon complex | C2 |
| Solvable of finite Hirsch length `d` | independent, element of infinite order | never for `N > d` | rank | C3 |
| Grigorchuk's group; every group with a finite invariant measure on the places | disjoint, room of positive measure | never | the images fill up the measure | C4 |
| Grigorchuk's group | not conjugates; below all `N` vertices of one level | at least `N/2 + 1` | parts of an element are short | C5 |
| Lamplighters `L wr H`, every infinite `H` | disjoint | `N` | one letter, one lamp | C6 |
| `Z wr BS(1,2)` | independent, abelian | at most about `log N` | a telescope: `(1-x)(1+x+...) = 1 - x^N` | C7 |
| Houghton's groups | disjoint, finite room | `N` | a letter moves finitely many points out of step | C8 |
| Houghton's groups | disjoint, infinite support | never, not even 2 | all conjugates act on the same ray | C8 |
| Topological full group of `T` with a renormalization `z T = T^L z` | not conjugates; the maps `T^j z^n` | at least about `N` | displacement along orbits | C9 |
| Thompson's V, Röver-Nekrashevych groups | disjoint, room with an attracting element | at least about `N` | number of cones | V |
| Half-line lamps over `Z` (amenable) | disjoint, local group finite simple | `N` | travel | A |
| Half-line lamps over `Z^2` (amenable) | the same | `sqrt(N)` | a rectangle is the difference of two sides | A |
| Half-line lamps over a nilpotent group with distortion `l^c`, times `Z` (amenable) | the same | `N^(1/(c+1))` | the long side is distorted | A |
| Half-line lamps over a solvable group, times `Z` (amenable) | the same | `N^alpha` for any `alpha` in `(0,1/2]`, or slower than any given unbounded function | distortion as prescribed by Davis and Olshanskii | A |
| Half-line lamps over `BS(1,2)` (amenable) | the same | `log N` | exponential distortion | A |
| Lamps on `Z` inside `Z[1/2]`, moved by `BS(1,2)` (amenable) | disjoint, inside the room, not the full local group | constant | `Z` is the union of `N` images of itself | A |
| Functions on a Cantor set, moved by a Higman-Thompson group | separate copies of one element, as defined in `drift-bounds-the-price-of-separate-copies` | exactly `m^k` for `N = d^k`, any `1 <= m <= d` | `d` small copies are worth `m` large ones | P |
| Brin's 2V | inside, zoom and mirror | at most about `log N` | the second tape stores the address | H |

Pages: C1 to C9 are the parts of `copying-prices-of-some-classical-groups`; A is `cheap-disjoint-copies-in-amenable-groups`; V is `local-similarity-groups-pay-linear-copying-cost`; P is `copying-prices-log-m-over-log-d-occur`; H is `cheap-symmetric-copies-kill-matrix-models`. Lower bounds from geometry are in `drift-bounds-the-price-of-separate-copies`.

## Copies inside the copied group

Here the copies lie in the copied group `A` itself, letters are counted in `A`, and a further commuting factor is allowed. `A` is finitely generated and not abelian. This is the price `p(N)` of `copying-prices-multiply`. It is either infinite for all `N >= 2` or finite for all `N`. In the rows I1 to I5 and N1 to N3 the copies may be made by any injective homomorphisms (the intrinsic price); in the other rows by conjugations in the group `G` of the second column. This is the kind of price that matters for matrix models: see `one-mirrored-cheap-copy-excludes-matrix-models`.

| `A` | `G`, which makes the copies | `p(N)`, `N >= 2` | Reason | Page |
|---|---|---|---|---|
| every `A` in a Baumslag-Solitar group or in a Higman group on 5 or more generators | any | infinite | nonabelian subgroups never commute | I2 |
| solvable; elementary amenable of finite Hirsch length | any | infinite | a size that cannot double | I1 |
| linear over a field | any | infinite | chains of centralizers are bounded | I1 |
| every `A` in `L wr H`, `L` finite or abelian, `H` one of `Z`, a Baumslag-Solitar group, a Higman group on 5 or more generators | any | infinite | an element that moves lamps commutes with no lamp configuration | I3 |
| every `A` in a Houghton group | any | infinite | too few rays | I4 |
| a subgroup of index 16 in Grigorchuk's group | some `G`; the copies are given by injective homomorphisms | at most `C N^2` for `N = 2^n` | Lysenok's substitution | I5 |
| amenable (or with the Haagerup property), with finite abelianization | any, copies made with one zoom | at least `sqrt(N)` | a cheaper copying map would give a one-way calming machine | HG |
| commutator subgroup of the full group of a constant length substitution (simple, amenable) | generated by `A` and the substitution (amenable) | finite, at least `N/q` | `N` disjoint places on a line are `N` steps wide | I6, I7 |
| group generated by the 3-cycles of certain `Z^d`-actions, `d >= 3` (sofic, not Haagerup) | generated by `A` and a substitution (sofic) | between `c N^(1/d)` and `c' N^(1/d + epsilon)` | `N` places in `Z^d` are `N^(1/d)` steps wide; blocks change places by swaps of neighbours | Z |
| amenable (or with the Haagerup property), with finite abelianization | any | at least `sqrt(N)` | averages over the copies, repeated, against a proper action | N3 |
| the subgroup of Grigorchuk's group in the row I5 (amenable) | any | between `sqrt(N)` and `C N^2` for `N = 2^n` | the rows N3 and I5 | N3 |
| the groups `A_d` of bounded moves on a `d`-dimensional lattice pattern, `d >= 1` | any | between `N^(1/d)` and `132 N^(1/d)` | one copy lives on an `N`-th part of the space, and its orbits still grow like `l^d` | N1 |
| Thompson's V | any | between `N` and `C N` | a proper action on a cube complex | N2 |
| a finitely presented group that contains every finitely presented group | any | bounded | see the page | N2 |
| Thompson's F; F x Sym(3) | any | finite; infinite | see the page; commensurable groups can differ | N2 |
| the elements of Thompson's V supported in a room | V | between `N` and `cN` | number of attracting points | E |
| the elements of Brin's 2V supported in a room | 2V | about `log N` | the second tape stores the address | E |
| functions on the space of 2V together with 2V, in a room | functions on the whole space together with 2V | `N^r` up to constants, for every rational `r` strictly between 0 and 1 | pieces of a function of norm 1 in `L^q` add up to `N^(1/q)`, `r = 1/q` | R |
| alternating part of the area preserving elements of 2V in a square | generated by `A` and a map that doubles all areas (sofic) | at most `c log N` | the baker's map | S |
| functions on a square together with the group of the last row | functions are multiplied by `2^r` when the area is halved | `N^r` up to constants, for every rational `r >= 1` | a small copy carries a large function | X |

The price belongs to the pair `A < G`. In the row X one and the same `A` has the exponents `log_2 m`, `m = 2, 3, ...`, each in its own `G`, and the price `O(log N)` in a larger group.

Pages: I1 to I7 are the parts of `inner-copying-prices-of-classical-groups`; E is `exact-copying-prices-of-v-and-2v`; S is `cheap-copying-one-way-in-a-sofic-group`; R is `every-rational-copying-exponent-in-0-1-occurs`; X is `copying-exponents-above-one-occur`; HG is `haagerup-groups-pay-sqrt-n-for-copies`; Z is `full-groups-of-zd-copy-for-the-d-th-root-of-n`; N1 is `copying-price-n-to-the-1-over-d`; N2 is `intrinsic-copying-price-of-a-group`; N3 is `proper-actions-make-every-copying-expensive` (N1 to N3 are by ga-positive). Lower bounds from actions on cube complexes and CAT(0) spaces, for groups with finite abelianization, are in `geometry-forces-a-price-for-copying-groups`.

## What the tables say

1. **Fast distortion is cheap repetition, not cheap copying.** `a^(2^n) = t^n a t^(-n)` does something `2^n` times in one place. Independent places need room, and Baumslag-Solitar groups and Higman's groups have none for nonabelian subgroups.
2. **Distortion of the motion between places can help only when one letter reaches infinitely many places.** In lamp groups, if every letter switches lamps at no more than `C` places, `N` disjoint copies cost at least `N/C`. For half-lines it does help: `N` copies are the difference of two half-lines, and the price is that of moving one onto the other.
3. **Disjoint copies are not an obstruction to finite models**, if letters are counted in the whole group. In amenable groups, with a finite simple local group, their price can be `N^alpha` for every `alpha` in `(0,1/2]`, or `log N`, or grow more slowly than any given unbounded function. A square root law for hyperlinear groups must ask for more. `cheap-symmetric-copies-kill-matrix-models` asks where the copies lie, which group the moves and the letters come from, that this group is finitely generated, and for a mirror. To ask only that the copies lie in the room is not enough, by the row with constant price. Which of the conditions can be dropped is open here.
4. **With letters counted in the copied group, the classical groups with fast distortion cannot copy at all.** The examples in the table that can copy themselves do it because a part of them looks like the whole.
5. **Conserved quantities give lower bounds**: a finite measure, the number of cones, the displacement along orbits.

## Questions

* Which prices between `sqrt(N)` and `N` occur for disjoint copies in amenable groups?
* Is there an amenable group with a room whose local group is finitely generated and not abelian, and which has copies inside the room for `o(N)` letters of the local group? With finite abelianization at least `sqrt(N)` letters are needed, see N3 (and HG for copies made with one zoom). A sofic group with `O(log N)` exists, see S.
* Full groups of `Z^2`-actions: is `sqrt(N)` the price? For `Z^d`, `d >= 3`, is `c N^(1/d)` enough for one action? See Z. For the groups `A_d`, which are built in another way, it is enough, see N1.
* Which conserved quantities forbid cheap copies inside a room together with a mirror? Is there one for every hyperlinear group?
