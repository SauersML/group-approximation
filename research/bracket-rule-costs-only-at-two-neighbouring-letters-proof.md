---
rg: 2
id: bracket-rule-costs-only-at-two-neighbouring-letters-proof
kind: route
title: Build the square from blocks and hide the group in the corner block; nearly associative squares have a finite group of nearly-translations; a letter in the middle commutes past everything
target: bracket-rule-costs-only-at-two-neighbouring-letters
requires:
  - sofic-groups-without-ergodic-centralizer
---
**Notation.** For a Latin square `Q` with `n` elements let `L_x` and `R_x` be the permutations `L_x(y) = x*y` and `R_x(y) = y*x`. For permutations `g, h` of `Q` let `d(g,h)` be the share of points `x` with `g(x) != h(x)`. This is a distance, and it does not change if both are multiplied by the same permutation from the left or from the right. Since columns contain each element once,

(1) `d(L_x, L_y) = 1` for `x != y`, and in the same way `d(R_x, R_y) = 1`.

`FF.` says that `L_a L_b` is close to `L_(ab)`, `.FF` says that `R_c R_b` is close to `R_(bc)`, and `F.F` says that `L_a` and `R_c` nearly commute.

**Three facts from combinatorics.**

- *(Evans 1960)* A partial Latin square of order `k` (some cells of a `k x k` table filled with `k` symbols, none twice in a row or column) can be completed to a Latin square of every order `n >= 2k`.
- *(M. Hall 1945)* A `k x n` table with `n` symbols, each once in every row and at most once in every column, can be completed to a Latin square of order `n`. The same holds for `k` columns.
- *(A corner with unit)* Let `F` be a finite subset of a group, `1` in `F`, `k = |F|`, and let `K` be a set with at least `2k` elements that contains `F`. Then `K` is a Latin square with unit `1` that contains the table of `F`. For take a Latin square `*` on `K` from Evans' theorem for the cells `(a,b)` with `a, b, ab` in `F`. Put `x o y = R_1^(-1)(x) * L_1^(-1)(y)`. This is a Latin square. For `a` in `F` we have `a*1 = a = 1*a`, so `R_1^(-1)(a) = a = L_1^(-1)(a)`, and `o` agrees with `*` on pairs from `F`. And `1 o y = 1 * L_1^(-1)(y) = y`, `x o 1 = R_1^(-1)(x) * 1 = x`.

**Blocks.** Let `K` be a finite set, `h >= 2`, and for all `i, j` in `Z_h` let `A_ij` be a Latin square on `K`. On `Q = K x Z_h` put

(2) `(x,i) * (y,j) = (A_ij(x,y), i+j)`.

*This is a Latin square, whatever the `A_ij` are.* For fixed `(x,i)` and `j` the map `y -> A_ij(x,y)` is a bijection of `K`, and different `j` give different second coordinates `i+j`. The same holds for columns. We identify `x` in `K` with `(x,0)`. So the corner `K x {0}` carries the square `A_00`.

## Part 1

Let `F` be given, `1` in `F`, `k = |F|`. Let `K` be a set of `2k` elements that contains `F`, let `A_00` be a corner with unit as above, and let `+` be a group law on `K` with neutral element `1`, for example a cyclic one. For `(i,j) != (0,0)` let `A_ij(x,y) = x + y`. Then `Q` contains the table of `F`, and `1 = (1,0)` is a unit.

If letters lie in the blocks `i, j, k` (from now on `k` is a block), the two sides of the bracket rule use the products of the blocks `(i,j)`, `(i+j,k)`, `(j,k)`, `(i,j+k)`. If none of these pairs is `(0,0)`, then all four products are taken in the group `K x Z_h`, and the rule holds. Letters from `F` lie in block 0. So a failure needs

- `...`: one of the pairs `(i,j)`, `(i+j,k)`, `(j,k)`, `(i,j+k)` is `(0,0)`: share at most `4/h^2`;
- `F..`: `j = 0` or `j + k = 0`; `.F.`: `i = 0` or `k = 0`; `..F`: `j = 0` or `i + j = 0`: share at most `2/h`;
- `F.F`: `j = 0`: at most `|K| = 2|F|` elements `b`, share at most `1/h`.

In `FFF` all products are in `F` and are those of `G`, so nothing fails. Let `h` be large. (In `FF.` we have `i = j = 0` always. There the rule fails for all `c` outside the corner if `ab` in `G` is different from `a + b`.)

## Part 2

*Squares give soficity.* Suppose that a Latin square contains the table of `F` and `FF.` fails at most with share `e`. Then the permutations `L_a`, `a` in `F`, satisfy `d(L_a L_b, L_(ab)) <= e` if `a, b, ab` are in `F`, and `d(L_a, L_b) = 1` for different `a, b` in `F` by (1). If this is possible for all `F` and `e`, then `G` is sofic. For `.FF` enlarge `F` so that `F = F^(-1)`, and take the permutations `R_(a^(-1))`: for `a, b, ab` in `F`, `R_(a^-1) R_(b^-1)` is close to `R_(b^-1 a^-1)`.

*Soficity gives squares.* Let `G` be sofic, `F` finite, `1` in `F`, `k = |F|`, `e > 0`.

**Lemma.** There are a finite set `X` and permutations `s(a)` of `X`, `a` in `F`, with `s(1) = 1`, with `s(a)x != s(b)x` for *all* `x` in `X` and all `a != b` in `F`, and with `d(s(a)s(b), s(ab)) <= e` if `a, b, ab` are in `F`.

*Proof.* Soficity gives for every `e' > 0` permutations `s'(a)`, `a` in `F`, of a finite set `X` with `d(s'(a)s'(b), s'(ab)) <= e'` for `a, b, ab` in `F` and `d(s'(a), s'(b)) >= 1 - e'` for `a != b`. (Different elements at distance near 1 can be had by taking powers of `X`.) We may take many disjoint copies of `X`, so let `n = |X|` be as large as we like. The first rule for `a = b = 1` gives `d(s'(1), 1) <= e'`. Put `s(1) = 1` and treat the other elements `a_2, ..., a_k` one after the other. Suppose that `s(a_1), ..., s(a_(i-1))` are found, `a_1 = 1`, and differ from `s'` at a share of at most `e_1, ..., e_(i-1)`. Keep the values of `s'(a_i)` at the points `x` with `s'(a_i)x != s(a_j)x` for all `j < i`. The other points are a share of at most `sum_(j<i) (e' + e_j)`. Drop some more points, so that the number `m` of dropped points is at least `2k`. Let `D` be the set of dropped points and `E` the set of values that are now missing, `|E| = |D| = m`. Allow the pair `(x,y)` in `D x E` if `y != s(a_j)x` for all `j < i`. Each `x`, and each `y`, is in at least `m - k >= m/2` allowed pairs. So by Hall's marriage theorem there is a bijection from `D` to `E` through allowed pairs. It completes `s(a_i)`, and `e_i <= sum_(j<i) (e' + e_j) + 2k/n`. For small `e'` and large `n` all `e_i` are as small as we like. QED

Take such a map `s` on a set `X`, and one for the set `F^(-1)` on a set `Y`; call it `s'`, and let `t(c) = s'(c^(-1))` for `c` in `F`. So `d(t(c)t(b), t(bc)) <= e` if `b, c, bc` are in `F`, and `t(1) = 1`. Let `K = X x Y`; replacing `X` by copies we may assume `|K| >= 2k`. Let `F` be a subset of `K`, in any way. Choose the blocks:

- `A_00` is a corner with unit that contains the table of `F`;
- `A_0j`, `j != 0`, is a Latin square on `K` whose row `a` is the permutation `s(a) x 1` of `X x Y`, for each `a` in `F`. It exists by Hall's theorem on rectangles, as these permutations differ at every point;
- `A_i0`, `i != 0`, is a Latin square on `K` whose column `c` is the permutation `1 x t(c)`, for each `c` in `F`;
- `A_ij`, `i, j != 0`, is one fixed group law on `K`.

The square (2) contains the table of `F`, and `1` in the corner is a unit, as `s(1) = 1` and `t(1) = 1`. Now

- `FF.`: for `c = (y,k)` with `k != 0`, `(a*b)*c = ((s(ab) x 1)y, k)` and `a*(b*c) = ((s(a)s(b) x 1)y, k)`. The rule fails at most with share `e + 1/h`;
- `.FF`: in the same way, for `a = (x,i)` with `i != 0`, `(a*b)*c = ((1 x t(c)t(b))x, i)` and `a*(b*c) = ((1 x t(bc))x, i)`, share at most `e + 1/h`;
- `F.F`: for `b = (y,j)` with `j != 0` both sides are `((s(a) x t(c))y, j)`, share at most `1/h`;
- `...`: if `i, j, k, i+j, j+k` are all different from 0, only the group law is used, share at most `5/h`;
- `FFF`: nothing fails.

For large `h` all shares are at most `2e`.

## Part 3

Let `Q` be a Latin square with `n` elements in which `...` fails at most with share `u^2`, where `u = 1/160`. So `u^2 = 1/25600`.

**The group.** `(y*w)*x = y*(w*x)` says that `L_(y*w)` and `L_y L_w` agree at `x`. So `d(L_y L_w, L_(y*w)) <= u` for all pairs `(y,w)` outside a set of at most `u n^2` pairs. Call the pairs with this property *normal*.

Let `g` be a permutation of `Q`, and let `B_g` be the set of all `y` for which there is a `y'` with `d(g L_y, L_(y')) <= 1/10`. By (1) there is only one such `y'`; write `y' = g[y]`. The map `y -> g[y]` is injective: if `g[y] = g[z]`, then `d(L_y, L_z) <= 2/10`, so `y = z`. Call `g` *good* if `|B_g| >= (9/10)n`. Call `g` *clean* if `d(g L_y, L_(y')) <= 2u` for some `y'`, for all but at most `8un` elements `y`. As `2u <= 1/10` and `8u <= 1/10`, clean permutations are good.

*(a) Near every good `g` there is a clean `g'`, with `d(g,g') <= 1/10`.* Fewer than `n/4` elements `y` have more than `4un` elements `w` such that `(y,w)` is not normal. As `|B_g| >= (9/10)n` and `y -> g[y]` is injective, there is a `y_0` in `B_g` such that neither `y_0` nor `g[y_0]` is one of these. Let `g' = L_(g[y_0]) L_(y_0)^(-1)`. For all but `8un` elements `w`, both `(y_0,w)` and `(g[y_0],w)` are normal, and then for `y = y_0 * w`

`g' L_y ~ L_(g[y_0]) L_(y_0)^(-1) L_(y_0) L_w = L_(g[y_0]) L_w ~ L_(g[y_0]*w)`,

where `~` means distance at most `u`. As `w` runs through `Q`, so does `y`. So `g'` is clean. And `d(g,g') = d(g L_(y_0), L_(g[y_0])) <= 1/10`.

*(b) Products and inverses of clean permutations are good.* Let `g, h` be clean. For all but `16un` elements `y` both `d(h L_y, L_(h[y])) <= 2u` and `d(g L_(h[y]), L_(g[h[y]])) <= 2u`, since `h[.]` is injective. So `d(gh L_y, L_(g[h[y]])) <= 4u`. As `16u = 1/10` and `4u <= 1/10`, `gh` is good. For the inverse, `d(g^(-1) L_(g[y]), L_y) <= 2u` for all but `8un` elements `y`, and the elements `g[y]` are different.

*(c) Two good permutations have distance at most `1/5` or at least `4/5`.* If `g[y] = h[y]` for one `y` in `B_g` and `B_h`, then `d(g,h) <= 2/10`. Otherwise take any `y` in both sets: `d(g,h) >= 1 - 2/10` by (1).

So "distance at most `1/5`" is an equivalence relation on the good permutations, since `2/5 < 4/5`. Let `T` be the finite set of classes. For two classes choose clean members `g, h`, by (a), and let the product of the classes be the class of `gh`, by (b). Another choice changes `gh` by at most `2/5`, so not its class. *`T` is a group.* The identity permutation is clean and gives a unit. If `m` is clean and in the class of `gh`, and `m'` clean and in the class of `hl`, for clean `g, h, l`, then `ml` and `gm'` both have distance at most `1/5` from `ghl`; so they have distance at most `2/5`, and the product is associative. If `g'` is clean and in the class of `g^(-1)`, then `d(gg',1) <= 1/5`; so there are inverses.

**The piece of `G`.** Now let `Q` contain the table of `F`, let `F..` fail at most with share `1/100` and `FF.` at most with share `1/2`. Let `a` be in `F`. By the first assumption `d(L_a L_y, L_(a*y)) <= 1/10` for all but at most `n/10` elements `y`. So `L_a` is good. For `a, b, ab` in `F` choose clean `g, h` with `d(g, L_a) <= 1/10` and `d(h, L_b) <= 1/10`. Then `d(gh, L_(ab)) <= 2/10 + d(L_a L_b, L_(ab)) <= 7/10 < 4/5`. By (c) the class of `L_(ab)` is the product of the classes of `L_a` and `L_b`. By (1) different elements of `F` have different classes. So the finite group `T` contains the table of `F`. If this holds for all `F`, then `G` is LEF.

## Part 4

If `G` is LEF, a finite group contains the table of `F`, and nothing fails. For the converse let `Q` be a Latin square with unit that contains the table of `F`, `1` in `F`.

*It is enough to treat `F.F`, `FF.` and `.FF`.* If the rule never fails at `F..`, then it does not fail at `F.F`, as we may choose the last letter in `F`. In the same way `..F` gives `F.F`, `.F.` gives `FF.`, and `...` gives everything.

*`FF.` never fails.* Then `L_a L_b = L_(ab)` if `a, b, ab` are in `F`, and `L_a != L_b` for `a != b`. So the finite group of all permutations of `Q` contains the table of `F`. For `.FF` the permutations `R_c` show this for the opposite group of `G`, which is isomorphic to `G` by `g -> g^(-1)`.

*`F.F` never fails.* Then `L_a R_c = R_c L_a` for all `a, c` in `F`. Let `P` be the group generated by the `R_c`, `c` in `F`, and `O = P(1)` the orbit of the unit. For `a` in `F` and `p` in `P`

`L_a p(1) = p L_a(1) = p(a) = p R_a(1)`,

so `L_a` maps `O` into `O`, and onto `O`, since `O` is finite. If `a, b, ab` are in `F`, then `L_a L_b(1) = a*b = ab = L_(ab)(1)`, and hence `L_a L_b p(1) = p L_a L_b(1) = p L_(ab)(1) = L_(ab) p(1)`. So on `O` we have `L_a L_b = L_(ab)`. The restrictions to `O` are different for different `a`, since `L_a(1) = a`. So the group of permutations of `O` contains the table of `F`.

If this holds for all `F`, then `G` is LEF.

## Part 5

Let `F_1, F_2, ...` be finite subsets with `1` in `F_1`, each contained in the next, with union `G`, and let `e_m > 0` with `|F_m| e_m^(1/2) -> 0`. Let `Q_m` contain the table of `F_m` such that `FF.` and `F..` fail at most with share `e_m`. Fix a nonprincipal ultrafilter. By Part 2 the classes of `L_a` (defined for large `m`) give a homomorphism `p` from `G` to the metric ultraproduct of the groups `Sym(Q_m)`, and different elements have distance 1. This is a sofic embedding.

Suppose that a set of measure strictly between 0 and 1 in the Loeb space is preserved up to null sets by everything that commutes with `p(G)`. Up to a null set it is given by subsets `A_m` of `Q_m`; let `|A_m| = r_m n_m`, `n_m = |Q_m|`, and let `r` be the limit of `r_m`, so `0 < r < 1`. For every `x` in `A_m`, `c -> x*c` is a bijection of `Q_m`. So the number of pairs `(x,c)` with `x` in `A_m` and `x*c` not in `A_m` is `|A_m|(n_m - |A_m|)`. Hence the mean over `c` of `|R_c(A_m) \ A_m| / n_m` is `r_m(1 - r_m)`.

For `a` in `F_m` and all but at most `e_m^(1/2) n_m` elements `c`, the rule `(a*b)*c = a*(b*c)` fails for at most `e_m^(1/2) n_m` elements `b`. This says `d(R_c L_a, L_a R_c) <= e_m^(1/2)`. So all but at most `|F_m| e_m^(1/2) n_m` elements `c` have this property for all `a` in `F_m`. This number is `o(n_m)`, so there is such a `c_m` with `|R_(c_m)(A_m) \ A_m| / n_m >= r_m(1 - r_m) - o(1)`. The class of the permutations `R_(c_m)` commutes with `p(G)` and does not preserve the set, a contradiction. So the centralizer is ergodic.

By `sofic-groups-without-ergodic-centralizer` there is a sofic group for which no sofic embedding has an ergodic centralizer. QED
