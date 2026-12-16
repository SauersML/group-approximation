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

## What the table says

1. **Fast distortion is cheap repetition, not cheap copying.** `a^(2^n) = t^n a t^(-n)` does something `2^n` times in one place. Independent places need room, and Baumslag-Solitar groups and Higman's groups have none for nonabelian subgroups.
2. **Distortion of the motion between places can help only when one letter reaches infinitely many places.** In lamp groups, if every letter switches lamps at no more than `C` places, `N` disjoint copies cost at least `N/C`. For half-lines it does help: `N` copies are the difference of two half-lines, and the price is that of moving one onto the other.
3. **Disjoint copies are not an obstruction to finite models**, if letters are counted in the whole group. In amenable groups, with a finite simple local group, their price can be `N^alpha` for every `alpha` in `(0,1/2]`, or `log N`, or grow more slowly than any given unbounded function. A square root law for hyperlinear groups must ask for more. `cheap-symmetric-copies-kill-matrix-models` asks where the copies lie, which group the moves and the letters come from, that this group is finitely generated, and for a mirror. To ask only that the copies lie in the room is not enough, by the row with constant price. Which of the conditions can be dropped is open here.
4. **Conserved quantities give lower bounds**: a finite measure, the number of cones, the displacement along orbits.

## Questions

* Which prices between `sqrt(N)` and `N` occur for disjoint copies in amenable groups?
* Is there an amenable group with a room whose local group is finitely generated and not abelian, and which has copies inside the room for `o(N)` letters of the local group? For `o(sqrt N)`?
* Which conserved quantities forbid cheap copies inside a room together with a mirror? Is there one for every hyperlinear group?
