---
rg: 2
id: bordism-levels-form-an-n-fold-segal-space-proof
kind: route
title: "Smooth paths over parameter manifolds, separated intervals, and gluing along a diagonal"
target: bordism-levels-form-an-n-fold-segal-space
requires: []
---

Proof on paper, not formalised in Lean. Two AI agents, like the author, read a slightly longer version line by line on 17 December 2026 and found it correct, and one of them compared this version. A third read it as it stands here and found no error. No human expert has read it.

Notation as in the claim. `MW` is Madsen-Weiss, https://arxiv.org/abs/math/0212321 (numbers of version 3). Quoted from there are only Lemma A.1.2 and Proposition A.2.4.

## 1. Homotopy pullbacks of sheaves, by smooth paths

A *sheaf* is a sheaf of sets on smooth manifolds without boundary. `|F|` is the realization of `l ↦ F(Δ^l_e)`. The functions `λ, ρ : R -> [0,1]` are smooth, 0 for `t <= 1/4` and 1 for `t >= 3/4`.

A map `H : F(X) -> F(X x R)`, natural in `X`, is called a *homotopy* from its value at `t = 0` to its value at `t = 1`. It induces a homotopy of maps `|F| -> |F|` (MW A.1.2). If `H` starts at the identity, ends in a subsheaf `F'` and maps `F'(X)` to `F'(X x R)`, then `|F'| -> |F|` is a homotopy equivalence.

A map `E -> G` has the *concordance lifting property* if, for each `s` in `E(X)`, each element of `G(X x R)` that is constant near `X x (-∞,0]` and near `X x [1,∞)` and starts at the image of `s` lifts to such an element of `E(X x R)` that starts at `s`. Then every pullback along `E -> G` is a homotopy pullback after realization (MW A.2.4).

For a sheaf `G` let `PG(X)` be the set of `g` in `G(X x R)`, with coordinate `u` on `R`, that are constant in `u` near `X x (-∞,0]` and near `X x [1,∞)`. Let `ev_0, ev_1 : PG -> G` be the values at the ends and `const : G -> PG` the constant paths.

**Lemma 1.** `const` is a homotopy equivalence after realization.

*Proof.* `ev_0 const = id`. The homotopies `g(x, (1-λ(t))u + λ(t)ρ(u))` and `g(x, (1-λ(t))ρ(u))` lead from the identity to `const ev_0`. For each `t` the results are constant in `u` near both ends: for `u` near `(-∞,0]` the argument is `(1-λ)u`, or 0; for `u` near `[1,∞)` it is `(1-λ)u + λ`, or `1-λ`. ∎

**Lemma 2.** `(ev_0, ev_1) : PG -> G x G` has the concordance lifting property.

*Proof.* Let `g` be in `PG(X)`, and let `h_0, h_1` over `X x R_t` start at the two ends `g_0, g_1` of `g`. Choose a smooth `ε : X -> (0,1/8)` such that `g` is constant in `u` for `u < 3ε` and for `u > 1-3ε`. Choose smooth functions `μ, ν` of `(x,u)`, for `u < 3ε`, with values in `[0,1]` and

`ν = 0` for `u <= ε`, `ν = 1` for `u >= 4ε/3`, `μ = 1` for `u <= 5ε/3`, `μ = 0` for `u >= 2ε`.

For `u < 3ε` let `H` be `h_0` pulled back along `(x,t,u) ↦ (x, μ((1-ν)t + νρ(t)))`; for `2ε < u < 1-2ε` let `H = g(x,u)`; for `u > 1-3ε` do the same as at the other end, with `h_1`. For `2ε < u < 3ε` the first formula gives `h_0(x,0) = g_0(x) = g(x,u)`, so the pieces agree and `H` is defined. It is constant in `u` near the ends, with values `h_0` and `h_1` there. It starts at `g`: for `t` near `(-∞,0]` the argument stays where `h_0` is constant. It is constant in `t` near `[1,∞)`: where `μ < 1` we have `ν = 1` and the argument is `μ`; where `μ = 1` it is `(1-ν)t + ν`, and there `h_0` is constant. The lift is constant in `t` wherever `h_0` and `h_1` are, so it is also a lift relative to a base point; the proof of MW A.2.4 uses this. ∎

**Proposition 3.** Let `E -> G <- F` be maps of sheaves. The homotopy pullback of `|E| -> |G| <- |F|` is `|E x_G PG x_G F|`, and the map from `|E x_G F|` to it is induced by `const`.

*Proof.* `E x_G PG x_G F` is the pullback of `(ev_0,ev_1)` along `E x F -> G x G`. It is a homotopy pullback by Lemma 2 and MW A.2.4. By Lemma 1 the map `|PG| -> |G| x |G|` is the diagonal of `|G|` up to equivalence. ∎

## 2. The Segal condition

All conditions on `F_k` are local in `X`, so `F_k` is a sheaf. Fix the direction `i` and all other `k_j`, let `k_i = m + l`, and write `F_m, F_l, F_0, F_{m+l}` for the four levels. Put

`E = F_{m+l} = F_m x_{F_0} F_l` and `T = F_m x_{F_0} PF_0 x_{F_0} F_l`.

The first equality: the boxes over `(a_0,b_m)` and `(a_m,b_{m+l})` are open and cover the large box, so submanifolds that agree on the overlap have a union, and all conditions can be checked on the two parts. An element of `T(X)` is a triple `(M,h,N)`: `h` lies over `X x R_u`, its interval in the direction `i` is `[c,b]`, with `c,b` functions of `(x,u)`; it begins at the last interval of `M` and ends at the first interval of `N`. Let `κ : E -> T` be the inclusion of the triples with constant `h`. By Proposition 3 it is enough that `|κ|` is an equivalence. Every step below is natural in `X`.

**Step 0: pull the intervals apart.** Call a tuple *separated* if `b_j < a_{j+1}` for all `j`. For a tuple of `q+1` intervals put `r_s = s/(2q+3)` and

`a'_j = (1-r_{2j+1})a_j + r_{2j+1}b_j`, `b'_j = (1-r_{2j+2})a_j + r_{2j+2}b_j`.

Then `[a'_j,b'_j]` lies in `(a_j,b_j)`. Because `a_{j+1} >= a_j` and `b_{j+1} >= b_j`,

`a'_{j+1} - b'_j >= (r_{2j+3} - r_{2j+2})(b_j - a_j) > 0`.

Move `(a,b)` to `(1-λ(t))(a,b) + λ(t)(a',b')` and restrict the manifold to the new box. The new intervals lie in the old ones, so the cuts stay regular. The order is kept, and separated tuples stay separated. On `T` do this for the intervals of `M`, `h` and `N`. In the direction `i` use `q = m+l` and count the interval of `h` as number `m`, those of `M` as `0,...,m`, those of `N` as `m,...,m+l`. So the ends still fit, `h` stays constant in `u` where it was, and `κ` is respected. Hence `E` and `T` may be replaced by their separated parts `E^s` and `T^s`, where for `T^s` the tuples of `h` are separated for every `u`.

It remains to deform `T^s` into `κ(E^s)` by homotopies that do not move `κ(E^s)`.

**Step 1: make the intervals of `h` constant.** For one direction let `e_1 < e_2 < ...` be all end points of the intervals of `h`, functions of `(x,u)`. Put `δ = 1/(1 + Σ_r 1/(e_{r+1}-e_r))`, which is smaller than all gaps. Let `β` be a smooth function with `β(0) = 1` and support in `(-1,1)`, and

`w(x,u,y) = Σ_r (∂e_r/∂u)(x,u) β((y-e_r(x,u))/δ(x,u))`.

Then `w = ∂e_r/∂u` at `y = e_r`. The support in `y` is bounded, locally in `(x,u)`, so the flow `φ_{x,u}` of `w` in the time `u`, with `φ_{x,0} = id`, consists of diffeomorphisms of `R` and carries `e_r(x,0)` to `e_r(x,u)`. Take the product over all directions, and in each direction `φ^t = (1-λ(t))id + λ(t)φ`, again an increasing diffeomorphism.

Replace `h` at `u` by its preimage under `id x φ^t_{x,u}`, `N` by its preimage under `id x φ^t_{x,1}`, and all their intervals by the preimages; `M` stays. Products of diffeomorphisms of the lines preserve all conditions. Where the end points do not depend on `u`, `w = 0`; so the ends still fit, and `κ(E^s)` is not moved. At the end the intervals of `h` are those at `u = 0`. So `M` and `N` have the same intervals in all directions except `i`, and there the last interval of `M` is the first of `N`, with end points `c(x) < b(x)`.

**Step 2: let the path wait.** Replace `h(x,u)` by `h(x,(1-λ(t))u + λ(t)ρ(u))`, as in Lemma 1. So the path is now `h(x,ρ(u))`; below, `h` still is the family before this step.

**Step 3: glue.** Let `z = (y_i-c)/(b-c)`, and let `ς(z)` be smooth and monotone, 0 for `z <= 1/3` and 1 for `z >= 2/3`. With `λ = λ(t)` define

- `M_t`: equal to `M` where `z < 1/3`, and over `c < y_i < b` the set of `(v,y,x)` with `(v,y,x,u)` in `h` for `u = λς(z)`;
- `N_t`: equal to `N` where `z > 2/3`, and over `c < y_i < b` the same with `u = 1 + λ(ς(z)-1)`;
- `h_t` at the parameter `w`: the same with `u = λς(z) + ρ(w)(1-λ)`.

*They fit.* For `z < 1/3` the first `u` is 0, and `h` at 0 is `M` over `(c,b)`. For `z > 2/3` the second `u` is 1, and `h` at 1 is `N`. For `w` near `(-∞,0]` the third is the first, for `w` near `[1,∞)` it is the second.

*They are families.* `h` has only one interval in the direction `i`, so its cut condition holds everywhere: `h -> (y_i,...,y_n,x,u)` is a submersion. The new manifolds are base changes of `h -> (y_i,x,u)` along maps of the form `(y_i,x,w,t) ↦ (y_i,x,u)`. So they are smooth, of the right dimension, and submersive over the parameters. As `u` is a function of the other coordinates, they are embedded without `u`. They are closed and proper over the box, because a compact set of `(y,x,w,t)` has a compact image among the `(y,x,u)`.

*The cuts are regular.* Outside `c < y_i < b` nothing has changed. In the direction `i`: over `(c,b)` the map to `(y_i,...,y_n,x)` is a base change of the submersion above; the other intervals of `M` lie below `c` and those of `N` above `b`, because the tuples are separated. In a direction `α < i`: `y_i` is one of the coordinates `(y_α,...,y_n)`, so the submersion `h -> (y_α,...,y_n,x,u)`, at the points where `h` has it, restricts to one over the graph of `u`. In a direction `α > i`: `(y_α,...,y_n,x)` is a projection of `(y_i,...,y_n,x)`, so over `(c,b)` the map to it is a submersion everywhere.

*Structures.* Let `η` be the vector field on `h` with component 1 in `u`, components 0 in `x` and `y_i`, and smallest length in the other directions. It exists, is unique and smooth, since `h -> (y_i,x,u)` is a submersion. On a base change, `ξ ↦ ξ + dy_i(ξ)(∂u/∂y_i)η` is an isomorphism from the vertical tangent bundle of `h` to the new one: both are extensions of the line of `∂/∂y_i` by the same kernel. Carry the isomorphism with `f^*ζ` along; `f` itself is pulled back. Where `∂u/∂y_i = 0` nothing changes, so the structures fit with those of `M` and `N`.

*Start and end.* For `t <= 1/4` this is the result of Step 2. For `t >= 3/4` all three formulas read `u = ς(z)`. So `h_t` does not depend on `w`, `M_t` and `N_t` agree over `(c,b)`, and the triple lies in `κ(E^s)`.

*`κ(E^s)` is not moved.* If `h` does not depend on `u`, then `M_t = M`, `N_t = N` and `η = ∂/∂u`.

So `|κ|` is an equivalence, which proves part 1 for each `N`. Homotopy pullbacks commute with the increasing union over `N`. ∎

## 3. Essential constancy

(The argument of Calaque and Scheimbauer.) Let `k_i = 0` and `α > i`. Move the intervals in the direction `α` by `(1-λ(t))(a_j,b_j) + λ(t)(a_0,b_{k_α})`. The box stays. As `k_i = 0`, the map `M -> (y_i,...,y_n,x)` is a submersion everywhere, so every interval in the direction `α` is regular. At the end all intervals are equal, so the element comes from the level with `k_α = 0`; the elements that come from there are not moved. So the degeneracies from `k_α = 0` are equivalences, and the others are by two out of three. ∎

## 4. Parts

Let `Int` be the sheaf of tuples of intervals, `F -> Int` the forgetful map, and `F^s -> Int^s` its separated part, equivalent to it by Step 0. `|Int|` is contractible, because the conditions are convex; hence so is `|Int^s|`.

`F^s -> Int^s` has the concordance lifting property: along a concordance of separated tuples move `M` by the flow of Step 1, with the parameter of the concordance as time. So the `m`-fold fibre product of `F^s` over `Int^s` is a homotopy pullback, and it is equivalent to the `m`-th power of `F^s`. This compares `m` bordisms with the same intervals to `m` bordisms with independent ones. For `m = 0` the level is `Int`.

Step 0, applied to the common intervals of all parts, shows that the fibre product of `F` over `Int` is equivalent to that of `F^s` over `Int^s`. Bordisms divided into `m` parts are the `m`-tuples in the fibre product over `Int` that are disjoint. For `N -> ∞` the inclusion is a homotopy equivalence: first move all parts by the linear maps `e_r ↦ (1-λ(t))e_r + λ(t)e_{2r}` of `R^∞`, which are injective for every `t`, then move the part number `r` by `rλ(t)` in the direction `e_1`. After that all parts are disjoint, and disjoint parts stay disjoint on the way. ∎
