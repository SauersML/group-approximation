---
rg: 2
id: a-crowd-goes-up-in-five-rounds-or-never-proof
kind: route
title: "Count who crosses a floor; trade between neighbouring columns along a flow; and a pattern with seven kinds of floors over a tree"
target: a-crowd-goes-up-in-five-rounds-or-never
requires: []
---

A *person* is named by the place where it stands at the beginning, its *home*. The *column* over `g` is `{g} x Z`. We call the change of places of two people on neighbouring floors of one column *vertical* and the other changes *horizontal*. In a product of rounds the first round acts first. We write `up` for the map `(g,n) -> (g,n+1)`.

## 1. A lower bound that needs a flow

Suppose that `r` rounds together give `up`. Let `U` be the set of places on the floors `n >= 1`. For each `g` and each time `t = 0, ..., r` let `E_t(g)` be the number of people in the column over `g` who are in `U` and have their home outside `U`, minus the number of people in this column who are outside `U` and have their home in `U`. The numbers are finite, since a person moves by at most one place in a round. `E_0(g) = 0`, and `E_r(g) = 1`: at the end exactly the person from `(g,0)` counts.

*Vertical changes do not change `E`.* Only a change between the floors 0 and 1 matters. The person who goes up adds 1: it is now counted if its home is outside `U`, and it is no longer counted negatively if its home is in `U`. In the same way the person who goes down subtracts 1.

*Horizontal changes.* A change between `(g,m)` and `(g',m)` changes `E(g)` by some `x` in `{-1,0,1}`, and `E(g')` by `-x`. If `x != 0`, one of the two people has crossed: its home is not on the same side of `U` as `m`. Let this happen in round `t`.
- If `m >= 1`, this person has its home on a floor `<= 0`. It went up at least `m` times in the `t-1` rounds before. At the end it is on a floor `<= 1`, so it goes down at least `m-1` times in the `r-t` rounds after. So `m <= min(t-1, r-t+1)`.
- If `m <= 0`, its home is on a floor `>= 1`, and at the end it is on a floor `>= 2`. So `1-m <= min(t-1, r-t-1)`.

So in round `t` at most `min(t-1, r-t+1) + max(0, min(t-1, r-t-1))` floors matter for the pair `g, g'`. The sum over `t = 1, ..., r` is at most `r^2/4 + (r-2)^2/4 <= r^2/2` for `r >= 2`; for `r = 1` it is 0. Let `f(g',g)` be the sum of all changes of `E(g)` by horizontal changes with the column over `g'`. Then `f(g',g) = - f(g,g')`, `|f| <= r^2/2`, and

    1 = E_r(g) - E_0(g) = sum over the neighbours g' of g of f(g',g).        (1)

Sum (1) over a finite set `F`. The terms for edges inside `F` cancel, so `|F| <= (r^2/2) |dF|`. Hence `h >= 2/r^2`. So `h > 0`, and `r >= sqrt(2/h)`. This proves part 1 and one half of the lower bound in part 3.

## 2. Fewer than five rounds are never enough

Suppose that `r <= 4` rounds give `up`. For a person let `u, d, e` be the numbers of its steps up, down and to the side. Then `u - d = 1`, `u + d + e <= 4`, and `e != 1`, since the person comes back to its column. If `d >= 1`, then `u + d >= 3`, so `e = 0`, `d = 1` and `u = 2`, and the person never leaves its column.

Fix a column. All steps down in it are made by people of this kind who live in it. Let `x` be the number of those of them whose home is on the floors `-l, ..., l`. Count the vertical changes in the column between floors in `[-l-4, l+4]`. The number of steps down in them is at most `x + 16`, since only people with home in `[-l-8, l+8]` can make them. The number of steps up in them is at least `2x`. Both numbers are equal. So `x <= 16` for all `l`. So in every column there are only finitely many steps down, and only finitely many steps up. But each of the infinitely many people who live in one column makes a step up, in its own column or in one of the finitely many columns at distance at most 3. This is a contradiction. So `r_S(G) >= 5`.

## 3. Trading along a flow

**Lemma 1 (the trade).** Let `g, g'` be neighbours and `k >= 1`. On the two columns over `g` and `g'` the map `(g,n) -> (g,n+k)`, `(g',n) -> (g',n-k)` is a product of `k + 2` rounds.

*Proof.* Round 0: `(g,n)` and `(g',n)` change for all odd `n`. Now the people from `g` stand on the even floors over `g` and on the odd floors over `g'`; the people from `g'` stand on the other places. Rounds 1 to `k`: in each round every person from `g` goes up one floor and every person from `g'` goes down one floor. This is possible: in each column the people from `g` stand on every second floor, and each of them changes with the person above, who is from `g'`; after the round the people from `g` again stand on every second floor. Now everybody is at the right height. The people who are in the wrong column started on odd floors, so they are on floors `n` with `n = k+1` mod 2, in both columns. In the last round `(g,n)` and `(g',n)` change for all these `n`. []

**Lemma 2 (the flow).** Let `h > 0` and let `K` be the least integer with `K >= 1/h`. There is an integer valued function `f` on the oriented edges of the Cayley graph with `f(g',g) = -f(g,g')`, `|f| <= K`, and `sum_(g') f(g',g) = 1` for every `g`.

*Proof.* That such a bounded flow exists for some `K` exactly if `G` is not amenable is due to Block and Weinberger (J. Amer. Math. Soc. 5 (1992), 907-918); we need the bound. Let `F` be a finite set in `G`. Contract the complement of `F` to one point `o`, where we ask for `-|F|` instead of 1. By the theorem of Gale and Hoffman there is an integer flow with `|f| <= K` on every edge and these demands if every set `B` of vertices satisfies: the demand of `B` is at most `K` times the number of edges that leave `B`. If `B` does not contain `o`, this is `|B| <= K |dB|`, which is true. If `B` contains `o`, the demand of `B` is at most 0. (If `F = G` is finite, then `h = 0`.) Now let `F` run through an increasing sequence of finite sets with union `G`. On each edge there are only finitely many values, so a subsequence converges on every edge, and the limit is as required. []

*The upper bound in part 3.* Let `h > 0`. By Vizing's theorem (for infinite graphs of bounded degree by compactness) the edges can be coloured with `|S| + 1` colours such that edges of the same colour do not meet. For each colour, make for all edges `{g,g'}` of this colour with `f(g',g) = k > 0` the trade in which the column over `g` goes up by `k` and that over `g'` goes down by `k`. The edges of one colour are disjoint, so this is possible at the same time, in `K + 2` rounds; a trade with `k < K` waits at the end. After all colours the column over `g` has moved up by `sum_(g') f(g',g) = 1`. So `r_S(G) <= (|S|+1)(K+2) <= (|S|+1)(1/h + 3)`.

In particular `r_S(G)` is finite for every `S` if `G` is not amenable.

## 4. Five rounds over a tree

**Lemma 3.** Let `Y` be a graph all of whose components are 3-regular trees. On `Y x Z` the map `up` is a product of five rounds.

*Proof.* Choose an end in each component. Then every vertex has one *parent*, the neighbour in the direction of the end, and two *children*; we call one of them the child 0 and the other the child 1. Choose `o : Y -> Z/7` such that `o` of the child 0 of `v` is `o(v) - 1` and `o` of the child 1 of `v` is `o(v) + 1`. This is possible, since the components are trees. Let the *mark* of the place `(v,n)` be `n - o(v)` in `Z/7`. On the same floor the child 0 has the mark of `v` plus 1, and the child 1 has the mark of `v` minus 1.

For `p` in `Z/7` let `R_p` be the following round:

| Mark of the place | changes with |
|---|---|
| `p` | the same floor over the parent |
| `p - 1` | the same floor over the child 0 |
| `p + 1` | the same floor over the child 1 |
| `p + 2` and `p + 3` | each other, one floor apart |
| `p + 4` and `p + 5` | each other, one floor apart |

This is a round: the place over the child 0 on the floor with mark `p - 1` over `v` has the mark `p`, and so has the place over the child 1 on the floor with mark `p + 1` over `v`. So the first three rows fit together. In each round everybody moves.

*The product of `R_0, R_3, R_6, R_2, R_5`, in this order, is `up`.* The steps of a person depend only on the mark of its home:

| Mark | round 1 | round 2 | round 3 | round 4 | round 5 |
|---|---|---|---|---|---|
| 0 | to the parent | down | home | up | up |
| 1 | to the child 1 | up | up | home | down |
| 2 | up | to the parent | down | home | up |
| 3 | down | to the child 0 | up | up | home |
| 4 | up | up | to the parent | down | home |
| 5 | down | to the child 1 | up | up | home |
| 6 | to the child 0 | up | up | home | down |

One checks each row with the rule for the marks. For example, a person with mark 0 at home, over `v`, goes to the parent. If `v` is the child 1 of its parent, it now stands on a place with mark 1, and if `v` is the child 0, on a place with mark 6. In the second round, `p = 3`, the marks 1 = p + 5 and 6 = p + 3 both go down, to the marks 0 and 5. In the third round, `p = 6`, the mark 0 = p + 1 goes to the child 1 and the mark 5 = p - 1 to the child 0: this is home, to the mark 6. In the fourth round, `p = 2`, the mark 6 = p + 4 goes up to 0, and in the fifth round, `p = 5`, the mark 0 = p + 2 goes up to 1. In every row each person comes home and has gone up twice and down once. (A small program also followed all seven kinds of people over 30 vertices, 3,780 checks without a failure.) []

*Part 2.* The lower bound is Section 2. Let `G` be the free group with letters `a, b` and `S = {a, b, a^(-1), b^(-1)}`. Remove from its Cayley graph every second edge on each line in the direction `a`, so that each vertex loses exactly one edge. What remains is a graph `Y` with all vertices of the Cayley graph, in which every component is a 3-regular tree. By Lemma 3, `r_S(G) = 5`. Now let `G` be any finitely generated group that is not amenable. By a theorem of Whyte (*Amenability, bilipschitz equivalence, and the von Neumann conjecture*, Duke Math. J. 99 (1999), 93-112, Theorem 6.1) the free group on two letters acts on `G` freely by permutations `g -> g.w`, such that the distance of `g` and `g.w` is bounded for each `w`. (Such an action is called translation-like.) Let `S` be a finite symmetric generating set that contains all the finitely many elements `g^(-1)(g.a)` and `g^(-1)(g.b)` other than 1, and their inverses. Then the Cayley graph of `G` for `S` contains, with all its vertices, a disjoint union of 4-regular trees, and so, as before, one of 3-regular trees. By Lemma 3, `r_S(G) = 5`.

## 5. Quantum circuits

A change of places is a gate, so part 3 gives circuits if `G` is not amenable. Conversely let `C` be a circuit of `r` rounds on `G x Z` that acts on local operators like the shift `sigma` by one floor. Let `F` be a finite set in `G`, and let `N` be the set of all `g` in `F` at distance at most `2r` from the complement of `F`. Leave out from `C` all gates that do not lie in `F x Z`. The rest `C_F` is a circuit of `r` rounds on `F x Z`, which we regard as a chain over `Z` with `q^|F|` levels at each place. Each round splits into three layers of disjoint gates on this chain: the horizontal gates, and the vertical gates with an even and with an odd lower floor. So `C_F` is a circuit of finite depth on the chain. For `g` in `F` outside `N`, `C_F` acts on the operators at `(g,n)` like `C`, since the gates left out never touch them. So `beta = sigma^(-1) C_F` is the identity on all operators over `F \ N`. Hence it maps the operators over `N`, which are the operators that commute with these, to themselves, and `beta` is the identity over `F \ N` and a cellular automaton `beta_N` over `N x Z`. It moves operators by at most `r + 1` floors.
The index of Gross, Nesme, Vogts and Werner (Comm. Math. Phys. 310 (2012), 419-454) is a positive rational number for cellular automata on chains. It is multiplicative for composition and for putting chains side by side, it is 1 for circuits of finite depth, and it is `q^|F|` or its inverse for the shift `sigma` on `F x Z`. For an automaton with range at most `R` floors on a chain with `D` levels at each floor it lies between `D^(-R)` and `D^R`. (Group `R` floors to one place; then the range is 1, the number of levels is `D^R`, and the index of an automaton with range 1 is a quotient of dimensions that lies between `D^(-R)` and `D^R`.) So

    |F| log q = |log ind(beta)| = |log ind(beta_N)| <= (r+1) |N| log q.

`N` has at most `|dF| (|S|+1)^(2r)` elements. So `|F| <= (r+1)(|S|+1)^(2r) |dF|` for all finite `F`, and `h > 0`. So `G` is not amenable. []
