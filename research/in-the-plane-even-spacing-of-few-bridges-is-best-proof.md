---
rg: 2
id: in-the-plane-even-spacing-of-few-bridges-is-best-proof
kind: route
title: "Around few ends the sheet is a tree of resistors; in such a tree bridges at close ends disturb each other, by the maximum principle"
target: in-the-plane-even-spacing-of-few-bridges-is-best
requires: [rings-and-sheets-glued-at-random-converge-strongly, few-bridges-on-a-ring-best-in-groups-of-three-or-two]
---

`E(f)` is the form `<Lf, f>`, and `E_0(f)` is its part without the bridges. `C` stands for numbers that do not depend on `n`, `m`, `B` and the placement; `C_K` may depend on `K`. We use two standard facts on the grid.

**(R)** *Ring-shaped regions.* For `2 <= r < R/2`, `R < L/4`, and a place `c` there is a function `h` on the sheet with `0 <= h <= 1`, `h = 1` at distance at most `r` from `c`, `h = 0` at distance at least `R`, `|h(u) - h(v)| <= C/(|u - c| log(R/r))` for neighbours between, and `E_0(h) <= 2 pi/(log(R/r) - C)`: take a cut-off multiple of `log |u - c|`. For `r = 0` the same holds with `log R` in the place of `log(R/r)`.

**(M)** *Place and mean.* For a square of side `m` with its inner edges, a function `f` on it with mean `a`, and a place `x` at distance at most 1 from the middle, `(f(x) - a)^2 <= (log m/(2 pi) + C) E_square(f)`. (The best constant is the Green function with mean 0 at `x`.)

## Part 1. No placement is better

Fix a small `d > 0` and a large number `K`. Let `R1 = m^(1-d)` and `R2 = R1/(4K)`. We call the places where bridges end *ends*. There are at most `2B` of them.

**Crowds.** Join two ends if their distance is at most `R2`, and take the connected components. If a component contains an end `x` such that fewer than `K` ends have distance at most `R1` from `x`, then the component stays at distance less than `R1/4` from `x`, since a way with fewer than `K` steps of length at most `R2` cannot get further. So it has fewer than `K` ends; we call it *small*. In each other component each end has at least `K` ends within distance `R1`; we call these ends *crowded*. The crowded ends can be covered by at most `C B/K` discs of radius `R1` (take centres at distance more than `R1` from each other; each place is in at most `C` of the discs). For each of these discs take the function `h` from (R) with radii `4 R1` and `m^(1-d/2)`, and let `p` be the largest of these functions. Then `E_0(p)` is at most the sum of the energies, so

    E_0(p) <= C B/(K d log m).                                              (1)

`p = 1` near all crowded ends. On a disc of radius `R1` the function `p` changes by at most `C/(d log m)`.

**Slow waves.** Let `J >= 2` be an integer. Choose a random `j` in `{1, ..., J-1}` with chance proportional to `1 - j/J`, and a random angle `a`, uniform. Let `u(x) = sqrt 2 cos(2 pi j x_1/L + a)`. Then `u` has sum 0, `E_0(u) <= C J^2`, the mean of `u(x)^2` over `j` and `a` is 1, and the mean `k(x, y)` of `u(x) u(y)` is at least `-1/(J-1)`, since `1 + 2 sum (1 - j/J) cos(j t) >= 0` (Fejer). Let `v = u (1 - p)`. This is 0 at the crowded ends.

**The tree of a small component.** Let `Q` be a small component. Let `s` grow from 0 to `R2`, and join the ends of `Q` that have distance at most `s`. At first each end is alone; when `s` grows, the parts melt, and at `s = R2` there is one part. This gives a tree: its *nodes* are the parts `S` that occur, the leaves are the single ends, the parent of a part is the part into which it melts. A part `S` is born at some `s = b(S)` (for a leaf let `b(S) = 1`) and melts at `s = e(S) = b(parent)`; for the last part let `e = R2`, and let its parent be a further node, the *root*. `S` has diameter at most `K b(S)`, and all other ends have distance at least `e(S)` from `S`. If `e(S)` is large enough against `K b(S)`, let `h_S` be the function in (R) around a place of `S` with radii `2 K b(S)` (0 for a leaf) and `e(S)/3`, and give the tree edge from `S` to its parent the resistance

    z(S) = (log(e(S)/b(S)) - C_K)/(2 pi),

or 0, if this is negative or `h_S` is not defined. No edge of the grid meets the regions where `0 < h_S < 1` of two different `S`, also for different `Q`, and `h_P = 1` where `h_S > 0`, if `P` is the parent of `S`. On the way from an end to its root the logarithms add up to `log R2`, and there are fewer than `K` edges. So the sum of the resistances on this way is at least `(1 - 2d) log m/(2 pi) =: z_0`, for large `m`. Now make some resistances smaller: on each way from the root down, keep them until their sum is `z_0`, shorten the edge on which this happens, and replace all further ones by 0. Then each end has the distance exactly `z_0` from its root. (Smaller resistances only make the bound below larger. Where the resistance is 0, both nodes must have the same value, and the term with `h_S` is left out. The lemma below is needed only for parents `o` at distance less than `z_0` from the root, since otherwise `z_0 - G(x, y) = 0`. Below such an `o` each way to an end has a positive resistance. So the currents in the lemma stay bounded if very small resistances take the place of 0, and the lemma follows by a limit.)

For numbers `H(S)` on the nodes, with the value `H(root) = v_Q`, where `v_Q` is the value of `v` at some place of `Q`, let

    f = v + sum over S of (H(S) - H(parent of S)) h_S.

Then `f` is `H(x) + v(x) - v_Q` at each end `x` of `Q`, and the energy of the sum is at most the energy of the flow in the tree, `sum (H(S) - H(parent))^2/z(S)`.

**The network of trees and bridges.** Take the trees of all small components with their roots at the voltages `v_Q`, join the ends by the bridges, now with resistance 0, and put the crowded ends at voltage 0. Let `H` be the voltages in this network and `W(v)` its energy. Let `D` be the matrix whose columns are `1_p - 1_q` for the bridges between `p` and `q`, where rows of crowded ends are left out. Let `G` be the matrix with `G(x, y)` = the length (sum of resistances) of the common part of the ways from the root to `x` and to `y`, and 0 for different `Q`. Then

    W(v) = sum over ends x, y of  P(x, y) v_Q(x) v_Q(y),     P = D (D^t G D)^(-1) D^t

(pseudoinverse; `P(x, y)` is the current from the tree into the bridges at `y`, if the voltages of the sheet are 1 for `x` and 0 for all other ends). `P >= 0`, and the trace of `G P` is the rank of `D^t G D`, so at most `B`.

**Lemma (close ends disturb each other).** *Let `S` and `S'` be different nodes with the same parent, or let both be last parts of different components. Then the sum of `P(x, y)` over `x` in `S`, `y` in `S'` is at most 0.*

*Proof.* Let the voltage of the sheet be 1 for the ends in `S` and 0 for the others. This is the same as a battery of voltage 1 in the tree edge between the parent `o` and `S`, with all roots at 0. The sum in question is the current that flows from `o` down to `S'`. The battery drives a current `I >= 0` into `S` and takes it from `o`. If without this edge `S` is not connected with a root or a crowded end, then `I = 0` and all currents are 0. Otherwise let `g` be the Green function of the network without this edge, with all roots and the crowded ends at 0. The voltage at a node `c` is `I (g(c, S) - g(c, o))`. At `o` it is at most 0, as `g(o, S) <= g(o, o)`. By the maximum principle the smallest voltage is taken at `o` or at a node with voltage 0; so it is taken at `o`. (If `o` is a root, or if both are last parts, its voltage is 0, all voltages are at least 0, and the same holds.) So the current from `o` down to `S'` is at most 0. QED

**The mean of the energy.** The mean of `v_Q v_Q'` over `u` is `k(Q, Q') (1 - p_Q)(1 - p_Q')`. Let `P(Q, Q')` be the sum of `P(x, y)` over `x` in `Q`, `y` in `Q'`. For `Q` different from `Q'` it is at most 0 by the lemma. With `q_Q = 1 - p_Q` between 0 and 1 the sum of `P(Q, Q') q_Q q_Q'` over all pairs is at least 0, so the terms with `Q` different from `Q'` have together at most the size of the terms with `Q = Q'`. As `k >= -1/(J-1)`, the mean of `W(v)` is at most `(1 + 1/(J-1)) sum over Q of P(Q, Q)`. Now let `z(x, y) = G(x, y)`. For `x`, `y` in `Q` it is at most `z_0`, it is `z_0` for `x = y`, and for `x` different from `y` it is the distance from the root to the node `o` where the two ways part. Sum over the nodes `o` and the pairs of different children of `o`: by the lemma

    z_0 sum over Q of P(Q, Q) - trace(G P) = sum over x, y in the same Q of (z_0 - G(x, y)) P(x, y) <= 0.

So `sum of P(Q, Q) <= B/z_0`, and the mean of `W(v)` is at most

    (1 + 1/(J-1)) (2 pi B)/((1 - 2d) log m).                               (2)

**The end of the proof.** For a bridge between `p` and `q` we have `|f(p) - f(q)| <= C/(d log m) + C J R1/L`, since `v` changes by at most this much on a small component, and `f = v = 0` at the crowded ends. (No `h_S` reaches a crowded end.) So the bridges have together at most the energy `C B/(d log m)^2 + C B J^2 R1^2/n`, which is `o(B/log m)` for fixed `d` and `J`. The energy `E_0(v)` is at most `C J^2 + C B/(K d log m)`, by (1). As `B/log m -> infinity`, `C J^2` is `o(B/log m)`. With `E_0(v + g) <= (1 + t) E_0(g) + (1 + 1/t) E_0(v)` the mean of `E(f)` is at most `(1 + t)` times (2), plus `(1 + 1/t) C B/(K d log m)`, plus `o(B/log m)`. The function `f` is bounded by 2, as voltages lie between the smallest and the largest given one. It differs from `u` on at most `C B m^(2-d) = o(n)` places. So the mean of `|f|^2 - (sum of f)^2/n` is `(1 + o(1)) n`. As `w` times this number is at most `E(f)` for each `f`,

    w <= (1 + o(1)) ( (1+t)(1 + 1/(J-1))/(1-2d) + C(1 + 1/t)/(K d) ) 2 pi B/(n log m).

Choose `d`, `t`, `1/J` small and then `K` large. As `2B/n = 1/m^2`, this is part 1. QED

## Part 2. Evenly spaced ends reach the bound

Let `L = m M`. Cut the sheet into `M^2` squares of side `m` with one end `x_c` near the middle of each square `c`. Let `f` have sum 0, let `a_c` be the mean of `f` on `c`, and `0 < t < 1/8`. We use three parts of `E_0(f)`. The first part, `t E_0`, is at least `(C' t/m^2) sum |f - a_c|^2`, by the gap of the square. The second part, `t E_0`, is at least `C' t` times the sum of `(a_c - a_c')^2` over neighbouring squares. By (M) the rest, `(1 - 2t) E_0`, is at least the sum of `(1 - 3t)(2 pi/log m) (f(x_c) - a_c)^2`. For a bridge between `x_c` and `x_c'` the two terms for `c` and `c'` and the bridge are resistors in a row. Together they are at least `(1 - 4t)(pi/log m) (a_c - a_c')^2`, for large `m`. So with the matching `P` on the squares and the Laplacian `L_M` of the grid `(Z/M)^2`

    E(f) >= (C' t/m^2) sum |f - a_c|^2 + (1 - 4t)(pi/log m) ( <(1 - P) a, a> + s <L_M a, a> ),    s = C'' t log m -> infinity.

**Claim.** For each `e > 0` there is an `s_0` such that `1 - P + s_0 L_M >= 1 - e` on the functions with sum 0, with probability tending to 1 for `M -> infinity`. As `L_M >= 0`, the same then holds for all `s >= s_0`. Then `E(f) >= (C' t/m^2) sum |f - a_c|^2 + (1 - 4t)(1 - e)(pi/(m^2 log m)) m^2 |a|^2`. As `|f|^2 = sum |f - a_c|^2 + m^2 |a|^2`, this gives `w >= (1 - 4t)(1 - e) pi/(m^2 log m)` for large `m`. Together with part 1 this proves part 2.

*Proof of the claim.* By `rings-and-sheets-glued-at-random-converge-strongly` for `Z^2 * Z/2`, used for `P - s_0 L_M + 8 s_0 + 1 >= 0`, it is enough that the largest point of the spectrum of `P - s_0 D` on `l^2(Z^2 * Z/2)` is less than `e`, where `D` is the Laplacian of `Z^2`. Let `y = e/3`, and let `r = <(y + s_0 D)^(-1) 1_0, 1_0>` on `l^2(Z^2)`. The function `g = (y + s_0 D)^(-1) 1_0/r` is positive with `g(0) = 1`, `-s_0 D g = y g` except at 0, and at 0 it is `y - 1/r`. Let `b` in `(0, 1)` be the number with `1/b - b = 1/r`. The Cayley graph of `Z^2 * Z/2` is a tree of sheets and bridges. Let `F` be the function that is 1 at one place and is multiplied by `g` along each sheet, seen from the place where the way enters it, and by `b` along each bridge. At a place that is reached through a sheet, `(P - s_0 D) F/F = b + y`. At a place that is reached through a bridge it is `1/b + y - 1/r = b + y`. At the first place it is `b + y - 1/r`. As `F > 0`, the largest point of the spectrum is at most `b + y`. For `s_0 -> infinity` we have `r -> 0`, so `b -> 0`. QED

## Part 3. Groups of three

There are `2B/3` groups, one in the middle of each square of side `m_1 = m sqrt 3`; `log m_1 = (1 + o(1)) log m`. Let `V` be the set of the `2B` ends.

*From above.* Take `u` as in part 1 with `j = 1`, and `f = u (1 - q)`, where `q` is the sum of the functions `h` in (R) around the groups, with radii 2 and `m^(1-d)`. Then `f = 0` at all ends. The bridges have no energy, and `E(f) <= (1 + t) sum over the groups of u^2 (1 + 2d)(2 pi/log m) + (1 + 1/t) C + o(B/log m)`. The mean over the angle gives `w <= (1 + o(1)) (2B/3)(2 pi/log m)/n = (1 + o(1)) (2/3) pi/(m^2 log m)`.

*From below.* Let `K` be the graph on `V` whose edges are the bridges and the edges inside the groups. As in part 3 of the proof for the ring (`few-bridges-on-a-ring-best-in-groups-of-three-or-two-proof`), with probability tending to 1 the sum of `(f(x) - f(y))^2` over the edges of `K` is at least `c_1` times the sum of `(f(x) - b)^2` over `V`, where `b` is the mean of `f` on `V` and `c_1 > 0` is fixed. Use again `t E_0` for the squares, `t E_0` and the bridges for `K`, and the rest with (M) for the middle place `x_c` of each group. Then `E(f)` is at least

    (C' t/m^2) sum |f - a_c|^2 + sum over c of ( (1 - 3t)(2 pi/log m) (f(x_c) - a_c)^2 + c_1 t (f(x_c) - b)^2 ).

Each term of the last sum is at least `(1 - 4t)(2 pi/log m) (a_c - b)^2` for large `m`, since `1/log m -> 0`. If `f` has sum 0, so have the `a_c`, and the sum of `(a_c - b)^2` is at least the sum of `a_c^2`. So `w >= (1 - 4t)(2 pi/log m)/m_1^2 = (1 - 4t)(2/3) pi/(m^2 log m)`. QED
