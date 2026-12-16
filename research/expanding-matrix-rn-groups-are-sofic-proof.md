---
rg: 2
id: expanding-matrix-rn-groups-are-sofic-proof
kind: route
title: Pointer structures whose cells are finite tori of frames give permutation models of V_d(Z^r)
target: expanding-matrix-rn-groups-are-sofic
requires: []
---

Notation: `L = Z^r`, `A`, `d`, `X`, `Lhat` as in the claim; `W = X*`; `|w|` is the length of a word. Products of group
elements act right to left.

## 0. Words, translations, local data

For `w = w_1...w_t` in `W` put `[w] = sum_(i=1..t) A^(i-1) w_i` in `L`. Then `[wx] = [w] + A^|w| x`, and the `[w]` with
`|w| = t` represent `L/A^t L`. A word `p` is a *prefix* of `b` in `Lhat` if `b` is in `[p] + A^|p| Lhat`.

For `k` in `L` and `w` in `W` define `k(w)` in `W`, `|k(w)| = |w|`, and `k|_w` in `L` by

- (0.1) `k + [w] = [k(w)] + A^|w| k|_w`.

For `x` in `X`: `k(wx) = k(w) k|_w(x)` and `k|_(wx) = (k|_w)|_x`. If `y = k(x)`, then `(-k)(y) = x` and
`(-k)|_y = -(k|_x)`.

Let `g` be in `V_d(L)`. `Dom(g)` is the set of words `p` for which there are `P_g(p)` in `W` and `kappa_g(p)` in `L` with

- (0.2) `g([p] + A^|p| y) = [P_g(p)] + A^|P_g(p)| (kappa_g(p) + y)` for all `y` in `Lhat`.

They are unique. By (0.1), if `p` is in `Dom(g)` then so is `px`, with `P_g(px) = P_g(p) kappa_g(p)(x)` and
`kappa_g(px) = kappa_g(p)|_x`. By the definition of `V_d(L)` all sufficiently long words are in `Dom(g)`. `g` has *width* at most `C`
if all words of length `>= C` are in `Dom(g)` and in `Dom(g^-1)` and `P_g`, `P_(g^-1)` change the length of words of `Dom(g)`,
`Dom(g^-1)` by at most `C`. Every `g` has finite width.

If `g` has width `<= C`, `C >= 1`, let `I = {v : |v| < C}` and `I_g = {v' : v' is not in P_g({|v| >= C})}`. The words
`P_g(p)`, `|p| = C`, form a complete prefix code with `d^C` elements; `I_g` is the set of its proper prefixes. So
`|I_g| = (d^C - 1)/(d-1) = |I|`, the empty word is in `I_g`, and `P_g` maps `{|v| >= C}` bijectively onto `W \ I_g`.

## 1. The action on positions

If `b` is in `L`, then `g(b)` is in `L` by (0.2). Let `s_g(b) = |P_g(p)| - |p|` for any prefix `p` of `b` in `Dom(g)`; this
does not depend on `p`, and `s_(hg)(b) = s_h(g(b)) + s_g(b)`. So `V_d(L)` acts on `L x Z` by `g.(b,t) = (g(b), t + s_g(b))`.
The map `(v,o) -> ([v] + A^|v| o, |v|)` is a bijection from `W x L` onto `L x {t >= 0}`. Hence every `g` gives a partial
bijection `g^` of `W x L`, defined at `(v,o)` iff `|v| + s_g([v] + A^|v| o) >= 0`, and

- (1.1) if `g^(v,o)` and `h^(g^(v,o))` are defined, then so is `(hg)^(v,o)`, and they agree: `(hg)^(v,o) = h^(g^(v,o))`;
  the inverse of `g^` is `(g^-1)^`;
- (1.2) if `v` is in `Dom(g)`, then `g^(v,o) = (P_g(v), o + kappa_g(v))` for all `o`;
- (1.3) let `g` have width `<= C`, `|v| < C`, `g^(v,o) = (v',o')` and `o_1 - o` in `A^C L`. Then
  `g^(v,o_1) = (v', o' + o_1 - o)`.

For (1.3): `b = [v] + A^|v| o` and `b_1 = [v] + A^|v| o_1` have the same prefix `p` of length `C`, so by (0.2)
`g(b_1) - g(b) = A^s (b_1 - b) = A^(s+|v|)(o_1 - o)` with `s = |P_g(p)| - C = s_g(b) = s_g(b_1)`, and `s + |v| = |v'|`.

Let `M >= C` and `K = L/A^M L`. By (1.2) and (1.3) `g^` induces a partial bijection of `W x K`, again written `g^`, and
(1.1), (1.2) hold for it (for elements of width `<= C`). It maps `{v} x K` onto `{P_g(v)} x K` if `|v| >= C`, so it maps its
domain in `I x K` bijectively onto the domain of `(g^-1)^` in `I_g x K`. The *holes* of `g` are the elements of `I x K` where `g^` is
not defined. More precisely, for `p` with `|p| = C` and a prefix `v` of `p`, `|v| < C`, `|v| + |P_g(p)| - C >= 0`, let `v'` be the prefix of
`P_g(p)` of length `|v| + |P_g(p)| - C`. Then

- (1.4) `g^` maps `{(v,o) : [v] + A^|v| o in [p] + A^C L}` onto the set of `(v',o')` with `[v'] + A^|v'| o'` in
  `[P_g(p)] + A^|P_g(p)| L`. In the second coordinate both sets are cosets of the image of `A^(C-|v|) L` in `K`.

## 2. A fundamental domain

`S = L ∩ A^M [0,1)^r` represents `K = L/A^M L`. For a finite set `B` in `L` let `beta_M(B)` be the fraction of the `s` in `S`
with `s + b` not in `S` for some `b` in `B`. Then `beta_M(B) -> 0` as `M -> infinity`: for such `s` the unit cube
`s + [0,1)^r` lies in `A^M N`, where `N` is the set of points at distance at most `||A^-M|| (max|b| + sqrt r)` from the boundary of `[0,1]^r`; so
there are at most `d^M vol(N)` of them, and `||A^-M|| -> 0`.

Let `lambda : K -> S` be the inverse of the reduction. For `sigma` in `K` let `delta(sigma)` in `X` and `eta(sigma)` in `L`
be given by `lambda(sigma) = delta(sigma) + A eta(sigma)`. Then

- (2.1) if `lambda(sigma) + A l` is in `S` for an `l` in `L`, then `delta(sigma + A l) = delta(sigma)` and
  `eta(sigma + A l) = eta(sigma) + l`.

## 3. States

Let `n` and `N` be positive integers. Elements of `[n]` are *cells*, elements of `[n] x K` are *frames*; `L` and `K` act on frames by
`(c,o) + k = (c,o+k)`. Elements of `[N]` are *tokens*. A *state* is a triple `z = (rho, loc, T)` with `rho` in `[n] x K`,
`loc : [N] -> [n] x K` and `T : [n] x X -> [n] x K`. It is *full* if every cell contains a token, that is, `loc(tau)` is in
`{c} x K` for some `tau`, for every `c`. In a full state let `e_c` in `K` be the second coordinate of `loc(tau)` for the smallest token
`tau` in `c`.

For a frame `a = (c,o)` and `x` in `X` put

- (3.1) `a·x = T(c, delta(sigma)) + eta(sigma)`, `sigma = o + x - e_c`.

For fixed `a` the map `x -> delta(o + x - e_c)` is a bijection of `X`, because `delta(sigma)` represents `sigma` mod `AL`.
Put `rho·(empty) = rho` and `rho·(wx) = (rho·w)·x`.

**Relabeling.** The group `R` of all bijections of `[n] x K` that commute with `K` acts on states: it is applied to `rho`, to
`loc` and to the values of `T`, and `T` is transported in its first argument along the induced permutation of `[n]`. This
preserves fullness and commutes with (3.1), since `sigma` in (3.1) does not change. `R` acts freely on full states: an element fixing all `loc(tau)`
fixes a frame in every cell. Let `Sbar` be the finite set of `R`-orbits of full states. All these orbits have `|R|` elements.

**Charts.** Let `z` be full. Put `j_z(v,o) = rho·v + o` for `v` in `W`, `o` in `K`, and let `c_v` be the cell of `rho·v`. `z` is
*D-tree-like* if the cells `c_v`, `|v| <= D`, are distinct. Then `j_z` is injective on `{|v| <= D} x K`. Let `B` be a
finite subset of `L`. `z` has *B-room* (up to depth `D`) if for all `|v| < D` and `x` in `X`, with `rho·v = (c,o)`,
`lambda(o + x - e_c) + b` is in `S` for all `b` in `B`.

- (3.2) Let `z` have `B`-room, `|v| < D`, `k` in `L`, `y` in `X`, `A(k|_y)` in `B`. Then
  `(rho·v + k)·y = rho·(v k(y)) + k|_y`.

Indeed let `rho·v = (c,o)`, `x = k(y)`. By (0.1) `o + k + y - e_c = (o + x - e_c) + A k|_y`; use (2.1) and (3.1).

## 4. The move

Let `g` have width `<= C`, `1 <= C <= M`, let `z` be full and `D`-tree-like, `D > C`. A cell `c` is *inner* if `c = c_v` with
`|v| < C`, otherwise *outer*. `z` is *g-admissible* if

- (a) no `loc(tau)` and no `T(c,x)` with `c` outer is of the form `j_z(v,o)` with `(v,o)` a hole of `g`;
- (b) for every `v'` in `I_g` there is a token `tau` with `loc(tau) = j_z(v,o)`, `|v| < C`, and `g^(v,o)` in `{v'} x K`.

Then define the state `z' = g.z = (rho', loc', T')`, up to relabeling, as follows. Choose a bijection from `I_g` to the set of inner cells,
`v' -> c'_(v')`. Put

```text
j'(v',o)     = (c'_(v'), o)                       for v' in I_g,
j'(P_g(v),o) = j_z(v,o) - kappa_g(v)              for C <= |v| <= D.
```

- `rho' = j'(empty, 0)`.
- If `loc(tau) = j_z(v,o)` with `|v| < C`, then `loc'(tau) = j'(g^(v,o))`. Otherwise `loc'(tau) = loc(tau)`.
- For outer `c`: if `T(c,x) = j_z(v,o)` with `|v| < C`, then `T'(c,x) = j'(g^(v,o))`. Otherwise `T'(c,x) = T(c,x)`.
- For inner `c = c'_(v')`: by (b) the new `c` contains a token; let `e'` be the coordinate of the smallest one. For `y` in `X` let
  `sigma = y - e'` and `T'(c, delta(sigma)) = j'(v'y, 0) - eta(sigma)`.

The last line makes sense: `v'y` is in `I_g` or `v'y = P_g(v)` with `|v| = C`. The tokens in outer cells are the same before and after.
So `z'` is full. Another choice of the bijection gives a relabeled state, and relabeling `z` relabels `z'`. So `g.` is a
map from `g`-admissible orbits to `Sbar`. Note that by (1.2) `j'(g^(v,o)) = j_z(v,o)` for `C <= |v| <= D`.

**Lemma 1.** Let `z` be as above and have `B`-room, where `B` contains all `A((-kappa_g(v))|_y)`, `C <= |v| < D`, `y` in `X`. Then
`j_(z')(v',o) = j'(v',o)` for all `v'` in `I_g` and all `v' = P_g(v)` with `C <= |v| <= D`. In particular this holds for `|v'| <= D - C`,
and `z'` is `(D-C)`-tree-like. Moreover, if an object (a token, or a pointer `(c,x)` with `c` outer) is at `j_z(v,o)` in `z` with `|v| <= D`, then it is at
`j_(z')(g^(v,o))` in `z'`.

*Proof.* It is enough to show `rho'·v' = j'(v',0)`, by induction on `|v'|`. It holds for the empty word. Let it hold for `v'` in `I_g`. By (3.1) for `z'`
and the definition of `T'`, `rho'·v'y = T'(c,delta(sigma)) + eta(sigma) = j'(v'y,0)`. Let it hold for `v' = P_g(v)`, `C <= |v| < D`, and let
`k = kappa_g(v)`, so `rho'·v' = rho·v - k`. The cell `c_v` is outer, its tokens are unchanged, and its pointers
lead to the cells `c_(vx)`, which are outer, so they are unchanged too. By (3.2), with `x = (-k)(y)`,
`rho'·v'y = (rho·v - k)·y = rho·vx - k|_x`. As `k(x) = y`, this is `rho·vx - kappa_g(vx) = j'(P_g(vx),0)` and `P_g(vx) = v'y`.
If `|v'| <= D - C` and `v'` is not in `I_g`, then `v' = P_g(v)` with `|v| <= D`. The cells of `j'(v',0)` for different `v'` are different.
The last statement is the definition of `loc'`, `T'` for `|v| < C` and (1.2) for `|v| >= C`. ∎

**Lemma 2 (composition).** Let `g, h, hg` have width `<= C <= M` and `D >= 6C`. Let `z` be full, `D`-tree-like, with `B`-room, `g`- and
`hg`-admissible. Let `z' = g.z` also be `D`-tree-like with `B`-room and `h`-admissible. Here `B` contains the vectors of Lemma 1 for `g`, `h`
and `hg`. Then `h.(g.z)` and `(hg).z` are the same element of `Sbar`.

*Proof.* Let `z'' = h.z'` and `z* = (hg).z`. Let `U` be the set of cells `c_v`, `|v| < 2C`, of `z`, and `J = W \ P_(hg)({|v| >= 2C})`. For
`|v| >= 2C`, `P_(hg)(v) = P_h(P_g(v))` and `|P_g(v)| >= C`. By Lemma 1, applied twice, resp. once, and (1.2), for `2C <= |v| <= D - 2C`

```text
(4.1)   j_(z'')(P_(hg)(v), o) = j_z(v,o) - kappa_(hg)(v) = j_(z*)(P_(hg)(v), o).
```

*The cells at the addresses in `J` are the cells in `U`, for `z''` and for `z*`.* In `z'` the inner cells of `z` sit at the addresses in `I_g`,
and `c_v` with `C <= |v| < 2C` sits at `P_g(v)`; so `U` is the set of cells of `z'` at the addresses in `W \ P_g({|v| >= 2C})`. This set of addresses contains all
words of length `< C`. The same argument for `h` and `z'` shows that `U` is the set of cells of `z''` at the addresses in `W \ P_h P_g({|v| >= 2C}) = J`. For `z*` argue as for
`z'`.

Words in `J` have length `< 3C`, since they are proper prefixes of words `P_(hg)(v)`, `|v| = 2C`. So there is a unique relabeling `Theta` in `R` with
`Theta(j_(z'')(w,o)) = j_(z*)(w,o)` for `w` in `J`, which is the identity on the cells outside `U`. We claim `Theta z'' = z*`.

- *Root.* `rho'' = j_(z'')(empty,0)` and `rho* = j_(z*)(empty,0)`, and the empty word is in `J`.
- *Tokens, and pointers from cells outside `U`.* These cells are outer for `g`, `h` (in `z'`) and `hg`. An object that is not in `U` in `z` stays where it is under
  all three moves, and `Theta` fixes it. If it is at `j_z(v,o)` with `|v| < 2C`, then by Lemma 1 it is at `j_(z'')(h^(g^(v,o)))` in `z''` and at
  `j_(z*)((hg)^(v,o))` in `z*`. These positions agree by (1.1), and they lie in `J x K` as the object stays in `U`.
- *Pointers from cells in `U`.* Let `c` be the cell of `z''` at `w` in `J`. By the previous point `Theta` maps the tokens in `c` to the tokens of `z*` in the cell at `w`, so
  the smallest tokens correspond. By (3.1), for `y` in `X`, `T''(c, delta(sigma)) = j_(z'')(wy,0) - eta(sigma)`, where `sigma` is `y` plus the coordinate of `rho''·w` minus the
  coordinate of the smallest token of `c`. The same formula holds for `z*`, with the same `sigma`. Either `wy` is in `J`, or
  `wy = P_(hg)(v)` with `|v| = 2C`; in both cases `Theta` maps `j_(z'')(wy,0)` to `j_(z*)(wy,0)`, by definition or by (4.1). As `y` runs through
  `X`, so does `delta(sigma)`. ∎

**Lemma 3 (injectivity).** Let `z_1, z_2` satisfy the hypotheses of Lemma 1 for `g`, with the same `D` and `B`. If `g.z_1 = g.z_2` in `Sbar`, then `z_1 = z_2` in `Sbar`.

*Proof.* Let `Theta'` be a relabeling with `Theta' z_1' = z_2'`. It maps `rho_1'·v'` to `rho_2'·v'` for all `v'`. So by Lemma 1 it maps
`j_1'(v',o)` to `j_2'(v',o)` for `v'` in `I_g` and for `v' = P_g(p)`, `|p| = C`. In particular it maps inner cells to inner cells. Let `Theta` in `R` map `j_(z_1)(v,o)` to
`j_(z_2)(v,o)` for `|v| < C`, and let `Theta = Theta'` on the outer cells of `z_1`. Then `Theta(j_(z_1)(p,o)) = j_(z_2)(p,o)` for `|p| = C`, because
`j_(z_i)(p,o) = j_i'(P_g(p), o + kappa_g(p))`. We check `Theta z_1 = z_2`. The root is clear. An object (token, or pointer from an outer cell) that is in an inner cell of `z_i'` is there at
`j_i'(v',o')` with `(v',o')` independent of `i`, and it is at `j_(z_i)((g^)^-1(v',o'))` in `z_i`; the other objects have not moved. So `Theta` matches the objects. A pointer from
the inner cell `c_v` is determined, by (3.1), by the frames `rho_i·v` and `rho_i·vy`, `y` in `X`, and the smallest token in `c_v`; `Theta` matches all of these. ∎

**Lemma 4 (no fixed points).** Let `z` satisfy the hypotheses of Lemma 1 for `g`, with `D >= 3C`. If `g.z = z` in `Sbar`, then `P_g(v) = v` and
`kappa_g(v)` is in `A^M L` for all `|v| = C`.

*Proof.* A relabeling from `z'` to `z` maps `j_(z')(v,o)` to `j_z(v,o)` for `|v| <= D - C`. Let `|v| = C` and let `tau` be a token in `c_v`, at `j_z(v,o)`. By Lemma 1 it is at
`j_(z')(P_g(v), o + kappa_g(v))` in `z'`, and `|P_g(v)| <= 2C <= D - C`. So `(P_g(v), o + kappa_g(v)) = (v,o)` in `W x K`. ∎

## 5. Good states are typical

Let `E` be a finite symmetric subset of `V_d(L)` containing `1`. Fix `C_0 >= 1` such that all elements of `E` have width `<= C_0`. Let `x_0` be in `X`; for
`ell >= C_0` let `u` be the word `x_0^ell`, and for `g` in `V_d(L)` let `g_ell` be the element that acts by `[u] + A^ell y -> [u] + A^ell g(y)` and is the identity outside
`[u] + A^ell Lhat`. The map `g -> g_ell` is an injective homomorphism. For `g` in `E`, `g_ell` has width `<= C = ell + C_0`:

- if `|q| >= C_0`, then `P_(g_ell)(uq) = u P_g(q)` and `kappa_(g_ell)(uq) = kappa_g(q)`; if `v` is not a prefix of `u` and does not begin with `u`, then `P_(g_ell)(v) = v`,
  `kappa_(g_ell)(v) = 0`.

*Holes.* If `(v,o)` is a hole of `g_ell`, then `b = [v] + A^|v| o` is in `[u] + A^ell L` and `|v| < C_0`, as `s_(g_ell)(b) >= -C_0`. For given `v`, these `o` lie in one coset of the
image of `A^(ell-|v|) L`, so they make up at most a fraction `d^(C_0 - ell)` of `K`.

*Condition (b).* Call `loc` *dense* if for every cell `c` every coset of the image of `A^(2C_0) L` in `{c} x K` contains some `loc(tau)`. We take `M >= 2C_0`. If `loc` is dense and `z` is
`D`-tree-like, `D > C`, then (b) holds for every `g_ell`, `g` in `E`. Let `v'` be in `I_(g_ell)`. If `v'` is a proper prefix of `u`, then all `(v',o)` with `[v'] + A^|v'| o` not in
`[u] + A^ell L` are fixed by `g_ell^`; they contain a coset of `AL`. Otherwise `v'` is a proper prefix of some `P_(g_ell)(p)`, `|p| = C`. If `p` does not begin with `u`, then
`P_(g_ell)(p) = p` and `g_ell` fixes `[p] + A^C Lhat` pointwise; choose the shortest prefix `q` of `p` that is not a prefix of `u`. It has length `<= ell`. As `v'` is not a prefix of `u`, `v'` begins with `q`, and
`g_ell^` fixes `{v'} x K`. If `p = u q`, `|q| = C_0`, then `v' = u w'` with `w'` a proper prefix of `P_g(q)`, as `v'` is not a proper prefix of `u`. Let
`t = |v'| - |P_g(q)| + |q|`. Then `t >= ell - C_0 >= 0` and `t < C`. By (1.4), for the prefix `v` of `p` of length `t`, `g_ell^` maps a set `{v} x (coset of A^(C-t) L)`
into `{v'} x K`, and `C - t = |P_g(q)| - |w'| <= 2C_0`. In every case a token is available by density.

**Choice of parameters.** Given `n`, so large that `ell >= C_0` below, let

- `N = ceil(2 n d^(2C_0) ln(n d^(2C_0)))`, `ell = ceil(2 log_d ln n)`, `C = ell + C_0`, `D = 6C`;
- `B` the finite set of all `A((-kappa_f(v))|_y)`, `f = g_ell` with `g` in `E`, `C <= |v| < D`, `y` in `X`;
- `M >= C`, `M >= 2C_0`, so large that `|W_(<D)| d beta_M(B) <= 1/n` and that no nonzero `kappa_(g_ell)(v)`, `g` in `E`, `|v| = C`, lies in `A^M L`.

Let `Good` be the set of full states with `loc` dense that are `D`-tree-like, have `B`-room and satisfy (a) for all `g_ell`, `g` in `E`. It is invariant under relabeling, and its elements
are `g_ell`-admissible for all `g` in `E`.

**Lemma 5.** The probability that a uniformly random state is in `Good` tends to 1 as `n -> infinity`.

*Proof.* A given coset in a given cell contains no `loc(tau)` with probability `(1 - 1/(n d^(2C_0)))^N <= (n d^(2C_0))^-2`; so `loc` is dense, and `z` full, with probability at least
`1 - 1/n`. Fix a dense `loc`; `rho` and `T` are still uniform and independent. Compute `rho·v` for `|v| <= D` in order of length, and stop if a cell occurs twice. Each new frame is
`rho·vx = T(c_v, delta) + eta`, where `eta`, `delta` are determined by what is known and the pointer `(c_v, delta)` has not been used before. So, given the past, `rho·vx` is uniform in
`[n] x K`. With `H = |W_(<=D)|`:

- a cell occurs twice with probability at most `H^2/n`;
- for sets `Q_v` of frames that depend only on `loc`, the probability that no cell is repeated and some `rho·v` is in `Q_v` is at most `sum_v |Q_v|/(n|K|)`.

*Room.* `Q_v` is the set of `(c,o)` such that `lambda(o + x - e_c) + b` is not in `S` for some `x` in `X`, `b` in `B`. Its density is at most `d beta_M(B)`. The sum over `|v| < D` is at most
`1/n`.

*Tokens in holes.* For `g` in `E` and `|v| < C_0`, `Q_v` is the set of `(c,o)` such that some `loc(tau) = (c, o + o_1)` with `(v,o_1)` a hole of `g_ell`. Its density is at most
`(N/n) d^(C_0 - ell)`.

*Pointers in holes.* If no cell is repeated, the pointers from the cells `c_v`, `|v| < D`, all have been used, and those with `|v| >= C` lead to the cells `c_(vx)`, which are not inner. The at most `dn` other
pointers are still uniform and independent. Each of them is `j_z(v,o)` with `(v,o)` a hole of `g_ell` with probability at most `|W_(<C_0)| d^(C_0-ell)/n`.

So (a) fails with probability at most `|E| |W_(<C_0)| (N/n + d) d^(C_0-ell)` in addition. As `N/n = O(ln n)` and `d^ell >= (ln n)^2`, this tends to 0. And
`H <= 2 d^D = O((ln n)^c)` for a constant `c`, so `H^2/n -> 0`. ∎

## 6. Conclusion

Let `0 < eps < 1`. Take `n` so large that at least `(1-eps)` of all states are in `Good`. All `R`-orbits of full states have the same size, so the image `Goodbar` of `Good` in `Sbar` has at least
`(1-eps)|Sbar|` elements. For `g` in `E` let `Phi(g)(z) = g_ell.z` for `z` in `Goodbar`. By Lemma 3 this is injective; extend it to a permutation `Phi(g)` of `Sbar`, with `Phi(1) = id`.
(Indeed `1.z = z`: for `g = 1` we have `I_g = I`, and with `c'_(v) = c_v` the relabeling that shifts `rho·v` to `(c_v,0)` on each inner cell and is the
identity on the outer cells matches the root, the tokens and the pointers of `z` and `z'`, by (3.1).)

- *Almost multiplicative.* Let `g, h, hg` be in `E`. The set of `z` in `Goodbar` with `Phi(g)(z)` in `Goodbar` has at least `(1-2 eps)|Sbar|` elements. On it `Phi(h)Phi(g)z = Phi(hg)z`, by Lemma 2.
- *Almost free.* Let `g != 1` be in `E`. Then `g_ell != 1`, so `P_(g_ell)(v) != v` or `kappa_(g_ell)(v) != 0` for some `|v| = C`. By Lemma 4 and the choice of `M`, `Phi(g)` has no fixed point in `Goodbar`.

`E` and `eps` were arbitrary, so `V_d(L)` is sofic. ∎

**Credit.** The random pointer model for Thompson's group `V`, and the idea of letting the group rewire a random map near a root, are due to Chaudkhari, Juschenko and Muliarchyk, arXiv:2610.25415.
