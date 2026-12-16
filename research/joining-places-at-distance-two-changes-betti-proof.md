---
rg: 2
id: joining-places-at-distance-two-changes-betti-proof
kind: route
title: "In the square of the tree of wheels each branch acts like one resistor; so all resistances can be computed exactly; for unimodular groups both numbers are the trace of the same space"
target: joining-places-at-distance-two-changes-betti
requires: []
---

## 1. Resistances

All edges have resistance 1. For a finite connected graph and a function `f` on its vertices let `E(f)` be the sum of `(f(x)-f(y))²` over all edges `xy`. The resistance `R(x,y)` is defined by `1/R(x,y) = min { E(f) : f(x) = 1, f(y) = 0 }`. By Kirchhoff's theorem an edge `xy` lies in the uniform spanning tree with probability `R(x,y)`. For an infinite graph `X` take finite connected pieces (induced subgraphs) that grow to `X`. The resistances go down. The limit is the *free* resistance `R(x,y)`, and an edge `xy` lies in `F(X)` with probability `R(x,y)`. So the expected degree of `x` in `F(X)` is the sum of `R(x,y)` over the neighbours `y` of `x`.

## 2. The number of G

Finite pieces of `G` that consist of complete wheels are trees of wheels, any two of which share at most one vertex. So the uniform spanning tree is made of independent uniform spanning trees of the single wheels. Let `h` be the resistance between the hub and a rim vertex in one wheel, and `g` the resistance between two neighbours on the rim. A spanning tree of a wheel has 4 edges, so `4h + 4g = 4`. The Laplace matrix of the 4-cycle has the eigenvalues 0, 2, 2, 4. If we fix the value 0 at the hub, we get `h = (1/4)(1 + 1/3 + 1/3 + 1/5) = 7/15`. Each vertex is the hub of one wheel and lies on the rim of one other. So the expected degree is `4h + h + 2g = 2 + 3h = 17/5`, and `β(G) = 7/10`.

In the same way, if each vertex has `d` children, joined by a regular vertex-transitive graph `K` whose Laplace matrix has the eigenvalues `λ` (with multiplicity), then `h = (1/d) Σ_λ 1/(1+λ)`, the expected degree is `2 + (d-1)h`, and `β = (d-1)h/2`.

## 3. The square of G

We do the calculation for `d` children, whose graph `K` on the `d` siblings is `k`-regular and vertex-transitive. For `G` we have `d = 4`, `k = 2`, and `K` is the 4-cycle. *Rim neighbour* means neighbour in `K`. The neighbours of a vertex `x` in `G²` are:

* above: its parent, its grandparent, and the `k` rim neighbours of its parent (its *uncles*);
* on the same level: its `d - 1` siblings;
* below: its `d` children, its `d²` grandchildren, and the `kd` children of its rim neighbours.

The *branch* `D(x)` consists of `x` and all its descendants. Let `Z_x` be the set of the children of `x`. **Key fact:** only `x` and the vertices of `Z_x` have neighbours outside of `D(x)`, and all vertices of `Z_x` have the same neighbours outside of `D(x)`, namely the parent of `x` and the `k` rim neighbours of `x`.

As finite pieces we take the branch of an ancestor, down to some level, and let both the number of levels above and below go to infinity.

*The branch as a resistor.* Consider the edges inside `D(x)`, with a given value `f(x)` and one common value `z` on `Z_x`. The least energy is `s (f(x) - z)²` for some number `s`. Let `s_m` be this number for the branch with `m` levels below `x`. So `s_1 = d`. For `m + 1` levels let `f(x) = 1` and `z = 0`, and let `t` be the value on the grandchildren of `x`. By convexity and symmetry we may take the same `t` for all. The edges from `x` to the children give `d`, those to the grandchildren `d²(1-t)²`, those from the children to the children of their rim neighbours `kd² t²`, and the branches of the children `d s_m t²`. So

`s_(m+1) = d + min_t [ d²(1-t)² + d(s_m + kd) t² ] = d + d²(s_m + kd)/(s_m + kd + d)`.

The right side grows with `s_m` and is bounded, and `s_2 > s_1`. So `s_m` grows to the only positive solution `s` of

`s² + d(k-d)s - d²(k + 1 + kd) = 0`. For `d = 4`, `k = 2` this is `s² = 8s + 176`, so `s = 4 + 8√3`.

*The outside.* Now consider the edges that are not inside `D(x)`, with given values `f(x)` and `z_j` on `Z_x`. Let `z̄` be the mean of the `z_j`. For each vertex `y` outside we have `Σ_j (z_j - y)² = d(z̄ - y)² + Σ_j (z_j - z̄)²`, and there are `k + 1` such neighbours `y`. So the least energy is

`r (f(x) - z̄)² + (k+1) Σ_j (z_j - z̄)²`

for some number `r`. If the piece grows, then `r` grows, and it is bounded by the degree of `x` (take the value 1 at `x` and 0 elsewhere). So `r` has a limit, which is the same for all `x`, since an automorphism carries pieces of our kind to pieces of our kind. We do not need to compute it by itself. Put `σ = s + r`. In a finite piece the formulas below hold with the numbers `s_m` and `r` of this piece. They are continuous in these numbers, since all `q_λ` and `A` below stay positive. So we may use the limits from now on.

*One window.* Fix a vertex `p` with children `y_1, ..., y_d`. Let `f_i` be the value at `y_i`, and let `t_i` be the common value at the children of `y_i`. Set the value at `p` to 0. The least energy of the whole graph is

`r f̄² + (k+1) Σ_i (f_i - f̄)² + Σ_i f_i² + Σ_(i<j) (f_i - f_j)² + Σ_i [ d t_i² + d Σ_(l~i) (t_i - f_l)² + s (t_i - f_i)² ]`,

where `l ~ i` means that `y_l` and `y_i` are rim neighbours. Let `e_λ` be an orthonormal basis of eigenvectors of the Laplace matrix of `K`, with the eigenvalues `λ`; the first one is `λ = 0` with a constant vector. In the following "`λ = 0`" means this constant vector and "`λ ≠ 0`" all others. (If `K` is not connected, then the eigenvalue 0 occurs also among the others. This changes nothing.) Write `f = Σ a_λ e_λ` and `t = Σ b_λ e_λ`. Then the energy is the sum over `λ` of `P_λ a_λ² - 2 C_λ a_λ b_λ + A b_λ²` with

* `A = s + kd + d`, `C_λ = s + d(k - λ)`,
* `P_λ = B = s + kd + d + k + 2` for `λ ≠ 0`, and `P_0 = s + kd + 1 + r/d`.

Put `q_λ = P_λ - C_λ²/A`. For `λ = 0` the equation for `s` gives `q_0 = 1 + d(s+kd)/A + r/d = σ/d`. The inverse of the matrix with rows `(P_λ, -C_λ)` and `(-C_λ, A)` has the entries `1/q_λ`, `P_λ/(A q_λ)` and, off the diagonal, `C_λ/(A q_λ)`. Let `Q` be the sum of `1/q_λ` over all `λ ≠ 0`.

*The four resistances.* `K` is vertex-transitive, so we may average over `i`.

1. *Child and parent.* `R_1 = R(p, y_i) = (1/d) Σ_λ 1/q_λ = 1/σ + Q/d`.
2. *Siblings.* The sum of `R(y_i, y_j)` over all `j ≠ i` is `2Q`.
3. *Grandchild and grandparent.* Let `v` be a child of `y_i`. Send a unit current from `v` to `p`. Split it into a unit current that enters evenly at all `d` children of `y_i`, and a rest that enters at these children with sum 0. By (1), used for `y_i` and its children, the rest has the energy `Q/d`. Its potential is 0 at `y_i` and outside of `D(y_i)`, and its mean over the children of `y_i` is 0. So the two parts have no mixed energy. So `R_3 = Q/d + (1/d) Σ_λ P_λ/(A q_λ) = Q/d + P_0/(Aσ) + BQ/(dA)`.
4. *Child and uncle.* In the same way, the sum of `R(v, y_l)` over the `k` uncles `y_l` of `v` is `U = kQ/d + (1/d) Σ_λ [ k/q_λ + k P_λ/(A q_λ) - 2(k-λ) C_λ/(A q_λ) ]`, since the average over `i` of `Σ_(l~i) e_λ(l) e_λ(i)` is `(k-λ)/d`.

*The number σ.* Send a unit current from `y_i` evenly to its children. Seen from `y_i`, the whole graph is one resistor of strength `s + r` between `y_i` and the mean of its children. So the energy is `1/σ`. Computed in the window of `p` it is `(1/d) Σ_λ (A + P_λ - 2C_λ)/(A q_λ)`. For `λ = 0` we have `A - C_0 = d` and `P_0 = σ/d + C_0²/A`, so this term is `1/(dA) + d²/(A²σ)`. So

`σ = d(A² - d²)/(A t)` with `t = 1 + Σ_(λ≠0) (A + B - 2C_λ)/q_λ`.

*The expected degree.* By the list of neighbours it is `(1+d)R_1 + 2Q + (1+d²)R_3 + (1+d)U`. In the last term `U` belongs to the uncles, and `dU` to the children of the rim neighbours: the sum of `R(v, y_l)` over all children `v` of the rim neighbours of `y_l` does not depend on `l`, and the sum over all `l` counts each of the `d²` vertices `v` with its uncles, so it is `d² U`.

*The numbers.* Let `d = 4`, `k = 2`, so `λ = 0, 2, 2, 4`. Then

`A = 16 + 8√3`, `B = 20 + 8√3`, `C_0 = 12 + 8√3`, `C_2 = 4 + 8√3`, `C_4 = -4 + 8√3`,

`q_2 = 18√3 - 8`, `q_4 = 50√3 - 56`, `t = 1 + 56/q_2 + 44/q_4`, and

| quantity | exact | value |
|---|---|---|
| `σ` | `(23509152 - 1197704√3)/887123` | 24.162002 |
| `R_1` | `146955/3219541 + (142115/9658623)√3` | 0.071130 |
| `2Q` | `(15084 + 25313√3)/247657` | 0.237940 |
| `R_3` | `(304888 + 15213√3)/3219541` | 0.102884 |
| `U` | `977658/3219541 - (491948/9658623)√3` | 0.215444 |

So the expected degree is `5R_1 + 2Q + 17R_3 + 5U`, and

`β(G²) = (4563171 + 4635√3)/6439082 = 0.7099147138…`.

This is irrational, so it is not `7/10`. This proves item 1. The program `wheels.py` does this arithmetic exactly. The program `finite.py` does not use the formulas: it computes the resistances in finite pieces by eliminating vertices. (Its pieces lack the rim edges on the lowest level; the limit is the same.) QED

## 4. Unimodular groups

This is known (see the claim page); here is a direct proof. Let `X`, `Y` and the group `Γ` be as in item 2. Let `ℓ²(X)` be the space of the antisymmetric functions on the directed edges of `X` with finite sum of squares, where each edge counts once. Let `H(X)` be the subspace of the differences `df(x,y) = f(y) - f(x)` of all functions `f` on the vertices for which `df` is in `ℓ²(X)`. It is the orthogonal complement of the finite cycles. So the resistance `R(x,y)` of an edge `e = xy` is `<Π χ_e, χ_e>`, where `Π` is the projection onto `H(X)` and `χ_e` is the unit vector of `e` (R. Lyons and Y. Peres, *Probability on Trees and Networks*, Chapter 10). Fix a vertex `o`. For a bounded operator `T` on `ℓ²(X)` that commutes with `Γ` let `tr T` be half the sum of `<T χ_e, χ_e>` over the edges `e` at `o`. So `β(X) = tr Π - 1`.

*The same functions.* Since `Γ` is transitive and the degrees are finite, there is an `m` such that neighbours in `Y` have distance at most `m` in `X`. For an edge `xy` of `Y` the difference `f(y) - f(x)` is a sum of at most `m` differences along edges of `X`, and each edge of `X` is used for a bounded number of edges of `Y`, if we always take shortest paths. So `df` has a finite sum of squares over `Y` if it has one over `X`, with a constant factor, and conversely. So the map `S : H(X) -> H(Y)` that sends the differences of `f` along `X` to the differences of the same `f` along `Y` is bounded, has a bounded inverse, and commutes with `Γ`. By the polar decomposition there is a unitary map `W : H(X) -> H(Y)` that commutes with `Γ`. Extend `W` by 0 on the complement of `H(X)`. Then `W*W` is the projection onto `H(X)`, and `WW*` the projection onto `H(Y)`.

*The trace.* For vertices `x`, `y` let `M(x,y)` be one quarter of the sum of `<W χ_e, χ_e'>²` over all edges `e` of `X` at `x` and `e'` of `Y` at `y`. Then `M` is invariant under `Γ` and nonnegative. The sum of `M(o,y)` over all `y` is half the sum of `|W χ_e|²` over the edges `e` of `X` at `o`, that is, `tr W*W`. The sum of `M(x,o)` over all `x` is `tr WW*` in the same way. For a unimodular group the two sums are equal (mass transport principle). So `β(X) = β(Y)`. A Cayley graph has the group itself, which is discrete and so unimodular, and it acts on `X²` as well. This proves item 2. QED

If the group is not unimodular, then the mass transport principle holds only with weights, and this last step fails.

## 5. Three graphs with one group

The wheels are the blocks of `G`: the largest connected pieces that stay connected if one removes any one vertex. So the automorphism group of `G` keeps the wheels, and in each wheel the hub, since the hub has degree 4 in the wheel and the others have degree 3. So it keeps the relation "parent". So it acts on the 5-regular tree of the relation "parent", and on the graph in which each vertex and its children are completely joined. It is transitive on the vertices: one can map any vertex to any other and extend the map wheel by wheel. The tree is its own spanning forest, so its number is `5/2 - 1 = 3/2`. In the third graph each vertex lies in two complete graphs with 5 vertices, in which each edge has the resistance `2/5`. So the expected degree is `8 · 2/5 = 16/5` and the number is `3/5`. This proves item 3. QED

## 6. The grandparent graph

*The number of `P`.* Let every vertex have `d ≥ 2` children; in item 4 we have `d = 2`. The *lower part* of a vertex `x` consists of all edges inside the branch `D(x)` and of the edges from the children of `x` to the parent `p` of `x`. It meets the rest of the graph only in `x` and `p`. So it acts like one resistor between `x` and `p`, with some strength `s`. Each child `y` of `x` gives a path from `x` to `p`: from `x` to `y` with strength `1 + s` (the edge and the lower part of `y`), and from `y` to `p` with strength 1. So `s = d(1+s)/(2+s)`, that is, `s² + (2-d)s - d = 0`, and `s = √2` for `d = 2`. As in Section 3 the finite pieces give an increasing sequence that tends to the positive solution.

Let `σ` be the strength of the whole graph between `x` and `p`. Let `u` be the strength between `p` and its parent `g` of the graph without the branch `D(x)`. The branch `D(x)` with its edges to `p` and `g` gives the part `(1+s)/(2+s) = s/d` of the strength between `p` and `g`. So `u = σ - s/d`, since the graph looks alike at `x` and at `p`. Between `x` and `p` we have the edge, the lower part of `x`, and the path over `g` with the strengths 1 and `u`. So `σ = 1 + s + u/(1+u)`. The only solution with `u > 0` is `u = 1 + s`, `σ = 1 + s + s/d`: the equation for `u` is quadratic, and the product of its two solutions is `s/d - 1 - s < 0`. Between `x` and `g` we have the edge, and the path over `p` with the strengths `1 + s` and `u = 1 + s`. So the strength is `1 + (1+s)/2 = (3+s)/2`. A vertex has 1 parent, `d` children, 1 grandparent and `d²` grandchildren. So the expected degree is

`(1+d)/(1 + s + s/d) + 2(1+d²)/(3+s)`.

For `d = 2` this is `3/(1 + (3/2)√2) + 10/(3 + √2) = (24 - √2)/7`, and `β(P) = (10 - √2)/14 = 0.61327…`.

*An upper bound for `P²`.* Free resistances go down if the piece grows, and also if one makes a conductance larger. So the resistances in any finite piece of `P²`, in which all conductances may in addition be rounded down, are upper bounds. In `P²` two vertices are joined if, seen from their lowest common ancestor, they have the depths (1,0), (2,0), (3,0), (4,0), (1,1), (2,1) or (2,2). For `d = 2` a vertex has `3, 5, 9, 17, 1, 3, 2` neighbours of these kinds, 40 in all. A branch `D(x)` meets the rest of `P²` only in the vertices of depth at most 3 below `x`. So one can go up and down from level to level with networks on 15 vertices, eliminating 16 vertices in each step. The program `grandparent.py` does this with whole numbers (conductances are multiples of `10^-15`, always rounded down). With 8 levels up and down it gives `β(P²) ≤ 0.603492`, and with 30 levels `β(P²) ≤ 0.602302`. So `β(P²) < 0.6024 < β(P)`. This proves item 4. QED
