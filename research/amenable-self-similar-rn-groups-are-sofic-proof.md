---
rg: 2
id: amenable-self-similar-rn-groups-are-sofic-proof
kind: route
title: Pointer structures with tokens, whose cells are oriented through an approximately equivariant map to G
target: amenable-self-similar-rn-groups-are-sofic
requires: []
---

`X`, `d`, `G` are as in the claim, `W = X*`, `|w|` is the length of a word. Products act right to left. For `k, l` in `G`: `(kl)|_w = k|_(l(w)) l|_w`, and
`(k^-1)|_(k(w)) = (k|_w)^-1`.

## 0. Local data and positions

Let `f` be in `V_d(G)`. `Dom(f)` is the set of words `p` such that `f(pu) = p' k(u)` for all `u` in `X^omega`, for some `p'` in `W`, `k` in `G`. Then `p'` and `k` are unique; write
`P_f(p) = p'`, `kappa_f(p) = k`. If `p` is in `Dom(f)`, then so is `pw`, with

- (0.1) `P_f(pw) = P_f(p) kappa_f(p)(w)`, `kappa_f(pw) = kappa_f(p)|_w`.

If `p` is in `Dom(f)` and `P_f(p)` in `Dom(h)`, then `p` is in `Dom(hf)`, `P_(hf)(p) = P_h(P_f(p))` and `kappa_(hf)(p) = kappa_h(P_f(p)) kappa_f(p)`. And `P_f(p)` is in
`Dom(f^-1)`, with `P_(f^-1)(P_f(p)) = p`. `f` has *width* at most `C` if all words of length `>= C` lie in `Dom(f)` and in `Dom(f^-1)` and `P_f`, `P_(f^-1)` change the length of the words in
`Dom(f)`, `Dom(f^-1)` by at most `C`. Every `f` has finite width.

**Positions.** Fix `M >= 1` such that all words of length `>= M` lie in `Dom(f)` and `Dom(f^-1)`, for the elements `f` considered. Let `Z = X^M`. A *position* is an element `(v,q)` of `W x Z`. Let
`f^` be the partial map of `W x Z` given by

- (0.2) `f^(v,q) = (v',q')` if `P_f(vq) = v'q'` with `|q'| = M`; it is undefined if `|P_f(vq)| < M`. The undefined `(v,q)` are the *holes* of `f`.

Then:

- (0.3) if `f^(v,q)` and `h^(f^(v,q))` are defined, then `(hf)^(v,q)` is defined and equal to `h^(f^(v,q))`; and `f^` is injective with inverse `(f^-1)^`;
- (0.4) if `v` is in `Dom(f)`, then `f^(v,q) = (P_f(v), kappa_f(v)(q))` for all `q` in `Z`.

## 1. Approximately equivariant maps to G

**Lemma 1.** Let `E'` be a finite subset of `G` and `eps' > 0`. There are a finite set `F'` in `G \ {1}` and `delta > 0` such that for every finite `G`-set `Y` with
`|{y : fy = y for some f in F'}| <= delta |Y|` there is a map `theta : Y -> G` with

```text
|{ y : theta(ky) != theta(y) k^-1 for some k in E' }| <= eps' |Y|.
```

*Proof.* Suppose not. Let `F_1, F_2, ...` be increasing finite sets with union `G \ {1}`, and let `Y_j` be a counterexample for `F_j` and `delta = 1/j`. Let `Y` be the ultraproduct of the `Y_j` along a
nonprincipal ultrafilter, with its Loeb probability measure `mu`. `G` acts on `Y` preserving `mu`, and for every `f != 1` the set of fixed points of `f` is null. For `f != 1` the permutation of `Y_j` given by `f` has its non-fixed points
divided into three sets that are disjoint from their images; this gives three measurable sets `A` in `Y` with `fA` disjoint from `A` which cover almost all of `Y`. Take these sets for all `f != 1`, and
their translates. They define a factor map from `Y` to a standard probability space `Y'` with a measure preserving action of `G`, and this action is essentially free. In the next lines `y` is a point of `Y'`. By the theorem of Ornstein and Weiss the orbit relation of `Y'` is, up to a null set, an increasing union of
Borel equivalence relations `R_1, R_2, ...` with finite classes. Choose `i` such that the set of `y` with `(ky, y)` in `R_i` for all `k` in `E'` has measure `> 1 - eps'/3`, and a Borel map
`t` that is constant on the classes of `R_i`, with `t(y)` in the class of `y`. For almost all `y` let `theta(y)` be the unique element of `G` with `theta(y) y = t(y)`. If `(ky,y)` is in `R_i`, then
`theta(ky) k y = t(ky) = t(y) = theta(y) y`, so `theta(ky) = theta(y) k^-1`. Change `theta` on a set of small measure so that it has finitely many values and the relation still holds for all `k` in `E'` off a set of measure
`< 2 eps'/3`. Pull `theta` back from `Y'` to `Y` and approximate its level sets by internal sets that partition `Y`. For ultrafilter-many `j` this gives a map `theta_j : Y_j -> G` for which the relation fails on less than `eps' |Y_j|` points. This is a contradiction. ∎

**Token configurations.** `G` acts on `Z = X^M`, and for a finite set `S` diagonally on `Z^S`.

**Lemma 2.** Let `E'` and `eps'` be as in Lemma 1. There are `m_0` and `M_0` such that for all `M >= M_0` and all finite sets `S` with `|S| >= m_0` there is a map `theta_S : Z^S -> G` with
`theta_S(kP) = theta_S(P) k^-1` for all `k` in `E'`, for all `P` in `Z^S` outside a set of at most `eps' |Z^S|` elements.

*Proof.* Take `F'`, `delta` from Lemma 1. For each `f` in `F'` there is a word `r_f` with `f(r_f) != r_f`. Let `M_0` be the largest `|r_f|`, or `1` if `F'` is empty. If `M >= M_0`, then `f` moves every `q` in `Z` that begins with `r_f`. So `f` fixes at most the
fraction `(1 - d^(-|r_f|))^|S|` of `Z^S`. For `|S| >= m_0`, with `m_0` large, the sum over `f` in `F'` is at most `delta`. ∎

From now on let `theta_S : Z^S -> G` be some map for every finite set `S` of positive integers; which one is said in Section 5.

## 2. States

Let `K = Sym(Z)` and let `iota : G -> K` be the action of `G` on `Z`. Fix `q_0` in `Z`, let `K_0` be the stabilizer of `q_0` in `K`, and for `q` in `Z` fix `s_q` in `K` with `s_q(q_0) = q`.

Let `n, N >= 1`. Elements of `[n]` are *cells*, elements of `[n] x K` are *frames*, and `K` acts on frames from the right by `(c,kappa) kappa' = (c, kappa kappa')`. If `a, b` are frames of the same cell, `a^-1 b` is the element of `K` with
`a (a^-1 b) = b`. Elements of `[N]` are *tokens*. A *state* is a triple `z = (rho, loc, T)` with `rho` in `[n] x K`, `loc : [N] -> [n] x K`, `T : [n] x X -> [n] x K`. For a cell `c` let `S_c` be
the set of tokens `tau` with `loc(tau)` in `{c} x K`. `z` is *full* if no `S_c` is empty.

**View of a frame.** Let `a` be a frame of the cell `c`. Its view is `P_a` in `Z^(S_c)`, `P_a(tau) = (a^-1 loc(tau))(q_0)`. Put `theta_a = theta_(S_c)(P_a)` in `G`. For `k` in `G`

- (2.1) `P_(a iota(k)^-1) = k P_a`.

The frame `a` is *k-regular* if `theta_(a iota(k)^-1) = theta_a k^-1`, that is, `theta_(S_c)(k P_a) = theta_(S_c)(P_a) k^-1`.

**Children.** For `x` in `X` put

- (2.2) `a·x = T(c, theta_a(x)) iota(theta_a|_x)`.

For fixed `a` the map `x -> theta_a(x)` is a bijection of `X`. Put `rho·(empty) = rho`, `rho·(wx) = (rho·w)·x`.

- (2.3) If `a` is `k`-regular, `x` in `X` and `y = k(x)`, then `(a iota(k)^-1)·y = (a·x) iota(k|_x)^-1`.

Indeed `theta_a k^-1(y) = theta_a(x)` and `(theta_a k^-1)|_y = theta_a|_x (k|_x)^-1`.

**Coordinates.** Let `a, b` be frames of the same cell. Put `[b]_a = (q,w)` in `Z x K_0` with

- (2.4) `q = (a^-1 b)(q_0)`, `w = s_(theta_a(q))^-1 iota(theta_a) (a^-1 b)`.

`w` fixes `q_0`, because `iota(theta_a)(a^-1 b)(q_0) = theta_a(q)`. For fixed `a` the map `b -> [b]_a` is a bijection from the frames of the cell onto `Z x K_0`, with inverse
`(q,w) -> a iota(theta_a)^-1 s_(theta_a(q)) w`. For a token `tau` in the cell of `a`, the first coordinate of `[loc(tau)]_a` is `P_a(tau)`.

- (2.5) If `a` is `k`-regular and `[b]_a = (q,w)`, then `[b]_(a iota(k)^-1) = (k(q), w)`.

Indeed `(a iota(k)^-1)^-1 b = iota(k)(a^-1 b)`, so the first coordinate is `k(q)`. With `theta = theta_a k^-1` we have `theta(k(q)) = theta_a(q)` and `iota(theta) iota(k) = iota(theta_a)`, so `w` is the same.

**Relabeling.** The group `R` of all bijections of `[n] x K` that commute with the right action of `K` acts on states: it is applied to `rho`, `loc` and the values of `T`, and `T` is transported in its first argument along the induced
permutation of `[n]`. Views, `theta_a`, regularity, children and coordinates are preserved. `R` acts freely on full states, since an element that fixes a frame in every cell is the identity. Let
`Sbar` be the set of `R`-orbits of full states; each has `|R|` elements.

## 3. The elements to be modelled, and the relevant words

Let `E` be a finite symmetric subset of `V_d(G)` with `1` in `E`. Fix `C >= 1` such that all elements of `E` have width `<= C`. Let `D = 6C`. Fix `x_0` in `X`; for `ell >= C` let `u = x_0^ell`. For `g` in `V_d(G)` let `g_ell` be
the homeomorphism with `g_ell(uy) = u g(y)` that is the identity outside `u X^omega`. The map `g -> g_ell` is an injective homomorphism of `V_d(G)` into itself. For `g` in `E`:

- (3.1) `P_(g_ell)(uq') = u P_g(q')`, `kappa_(g_ell)(uq') = kappa_g(q')` for `|q'| >= C`; and `P_(g_ell)(v) = v`, `kappa_(g_ell)(v) = 1` if `v` neither begins with `u` nor is a prefix of `u`.

Call the proper prefixes of `u` *path words*, and the words `v x` with `v` a path word that neither begin with `u` nor are prefixes of `u` *side words*. For `j >= 1` let

```text
I_j = {path words} ∪ {uq' : |q'| < j},        Q_j = {side words} ∪ {uq' : |q'| = j},        V_j = I_j ∪ Q_j.
```

`Q_j` is a complete prefix code, and `I_j` is the set of its proper prefixes. `W \ I_j` is the set of words that begin with an element of `Q_j`. Write `I = I_C`, `Q = Q_C`.

Let `f = g_ell`, `g` in `E`, and `j >= C`. Then `Q_j` is in `Dom(f)`. `P_f(Q_j)` is a complete prefix code with `|Q_j|` elements, `P_f` maps `W \ I_j` bijectively onto `W \ J` where `J` is the set of proper prefixes of `P_f(Q_j)`, and
`|J| = (|Q_j|-1)/(d-1) = |I_j|`. For `j = C` write `I_f` for this `J`. By (3.1) `I_f` consists of the path words and words `u w` with `|w| < 2C`; `u` itself is in it since the code `{P_g(q') : |q'| = C}` has more than one element.

We take `M >= ell + C`; then all words of length `>= M` are in `Dom(f)` and `Dom(f^-1)`. By (0.4) `f^` maps `{v} x Z` onto `{P_f(v)} x Z` for `v` not in `I`. Hence it maps the elements of `I x Z` that are not holes bijectively onto the elements of `I_f x Z` that are not
holes of `f^-1`.

- (3.2) If `(v,q)` is a hole of `f`, then `vq` begins with `u` and `|v| < C`. For given `v` this holds for at most the fraction `d^(C-ell)` of the `q` in `Z`.

Indeed, if `vq` does not begin with `u`, then `P_f(vq) = vq`. And `|P_f(vq)| >= |vq| - C = |v| + M - C`.

## 4. The move

Let `z` be a full state. Write `c_v` for the cell of `rho·v`. `z` is *j-tree-like* if the cells `c_v`, `v` in `V_j`, are distinct.

Let `f = g_ell`, `g` in `E`, and let `z` be `C`-tree-like. A cell is *inner* if it is `c_v` with `v` in `I`, otherwise *outer*. The *objects* are the tokens, with frame `loc(tau)`, and the pointers `(c,x)` with `c` outer, with frame
`T(c,x)`. An object with frame `b` in `c_v`, `v` in `V_j`, `z` `j`-tree-like, is *at* `(v,q,w)` if `[b]_(rho·v) = (q,w)`. `z` is *f-admissible* if

- (a) no object is at `(v,q,w)` with `v` in `I` and `(v,q)` a hole of `f`;
- (b) for every `v'` in `I_f` there is a token at some `(v,q,w)` with `v` in `I` and `f^(v,q)` in `{v'} x Z`.

Then define `z' = f.z = (rho', loc', T')`, up to relabeling, as follows. Choose a bijection `v' -> c'_(v')` from `I_f` to the set of inner cells.

- *Frames.* For `v'` in `I_f` let `rho'_(v') = (c'_(v'), 1)`. For `v` in `Q` let `rho'_(P_f(v)) = rho·v iota(kappa_f(v))^-1`.
- *Tokens in inner cells.* For `v'` in `I_f` let `S'` be the set of tokens at some `(v,q,w)` with `v` in `I` and `f^(v,q) = (v',q')`; let `P'` in `Z^(S')` have the value `q'` at such a token, and `theta' = theta_(S')(P')`. By (b) `S'` is not
  empty.
- *Objects in inner cells.* If an object is at `(v,q,w)`, `v` in `I`, and `f^(v,q) = (v',q')`, then its new frame is `rho'_(v') iota(theta')^-1 s_(theta'(q')) w`, with the `theta'` of `v'`. Objects in outer cells keep their frame.
- *Pointers from inner cells.* For `v'` in `I_f`, `y` in `X` let `T'(c'_(v'), theta'(y)) = rho'_(v'y) iota(theta'|_y)^-1`. Here `v'y` is in `I_f` or in `P_f(Q)`.
- `rho' = rho'_(empty)`.

By (2.4) the view of `rho'_(v')` in the new state is `P'`, so `theta_(rho'_(v')) = theta'`, and an object that was at `(v,q,w)` now has coordinates `(q',w)` with respect to `rho'_(v')`. The tokens in outer cells are the same as before. So `z'` is full. Another choice of the bijection `v' -> c'_(v')`, or a relabeling of `z`, only relabels
`z'`. So `f.` is a map from admissible orbits to `Sbar`.

`z` is *E-regular* if it is `D`-tree-like and `rho·uq'` is `kappa_g(q')`-regular for all `g` in `E` and `C <= |q'| <= D`.

**Lemma 3.** Let `z` be full, `E`-regular and `f`-admissible, `f = g_ell`, `g` in `E`, and `z' = f.z`. For `v` in `V_D \ I` put `rho'_(P_f(v)) = rho·v iota(kappa_f(v))^-1`. Then `rho'·v' = rho'_(v')` for all `v'` in
`I_f ∪ P_f(V_D \ I)`, and these frames lie in distinct cells. An object (a token, or a pointer `(c,x)` with `c` outer for `z`) that is at `(v,q,w)` in `z`, `v` in `V_D`, is at `(f^(v,q), w)` in `z'`; that is, its frame in `z'` has the coordinates `(q',w)` with respect to `rho'·v'`,
where `(v',q') = f^(v,q)`.

*Proof.* Induction on `|v'|`. The set of `v'` in question is closed under prefixes. The empty word is in `I_f`. Let `v'` be in `I_f` and `rho'·v' = rho'_(v')`. By (2.2) for `z'`, `rho'·v'y = T'(c'_(v'), theta'(y)) iota(theta'|_y) = rho'_(v'y)`. The other `v'y` in question have `v' = P_f(v)` with
`v = uq'`, `C <= |q'| < D`. Let `rho'·v' = rho'_(v') = rho·v iota(k)^-1` with `k = kappa_f(v) = kappa_g(q')`. The cell `c_v` is outer, so its tokens are unchanged; its pointers lead to the cells `c_(vx)`, which are outer, so they are unchanged too. So the view and the children of the
frame `rho·v iota(k)^-1` are the same in `z'` as in `z`. By (2.3), with `y = k(x)`, `rho'·v'y = (rho·vx) iota(k|_x)^-1 = rho'_(P_f(vx))`, and `P_f(vx) = v'y`. The cells are distinct, as `f.` permutes the names of the inner cells and keeps those of the
others.

For `v` in `I` the last statement was shown above. For `v = uq'` with `|q'| >= C` it is (2.5) and (0.4). For side words `v` nothing changes at all. ∎

**Lemma 4 (composition).** Let `g, h, hg` be in `E`. Let `z` be full, `E`-regular and admissible for `g_ell` and `(hg)_ell`. Let `z' = g_ell.z` be `E`-regular and `h_ell`-admissible. Then `h_ell.(g_ell.z) = (hg)_ell.z` in `Sbar`.

*Proof.* Write `f = g_ell`, `f_1 = h_ell`, `f_2 = f_1 f = (hg)_ell`; `z'' = f_1.z'`, `z* = f_2.z`. Let `v` be in `V_(4C) \ I_(2C)`. Then `P_f(v)` is a side word, or `uq'` with `C <= |q'| <= 5C`; so it is in `V_D \ I`. By Lemma 3 for `f` and `z`, `f_1` and `z'`, and for `f_2` and `z`,

- (4.1) `rho''·P_(f_2)(v) = rho·v iota(kappa_(f_2)(v))^-1 = rho*·P_(f_2)(v)`.

Let `U = {c_v : v in I_(2C)}` and let `J` be the set of proper prefixes of the code `P_(f_2)(Q_(2C))`; so `P_(f_2)` maps `W \ I_(2C)` onto `W \ J`, and `J` contains only path words and words `u w` with `|w| < 3C`.

*`U` is the set of cells of `rho''·w`, `w` in `J`, and also of `rho*·w`, `w` in `J`.* In `z'` the inner cells of `z` are the cells of `rho'·v'`, `v'` in `I_f`, and `c_v` with `v` in `I_(2C) \ I` is the cell of `rho'·P_f(v)`. So `U` is the set of cells of `rho'·v'` for `v'` in `J_1 = W \ P_f(W \ I_(2C))`. The set `J_1`
contains `I`, because `P_f(v)` is not in `I` for `v` not in `I_(2C)`. In the same way, the cells of `z'` in `U` are, in `z''`, the cells of `rho''·w` for `w` in `I_(f_1) ∪ P_(f_1)(J_1 \ I) = W \ P_(f_1)(W \ J_1) = W \ P_(f_1) P_f(W \ I_(2C)) = J`. For `z*` the argument is the one for `z'`. All words
used are in the range of Lemma 3: `J_1` contains only path words and words `u w` with `|w| < 3C`.

So there is a unique `Theta` in `R` with `Theta(rho''·w) = rho*·w` for `w` in `J` which is the identity on the frames of the cells outside `U`. We show `Theta z'' = z*`.

- *Root.* The empty word is in `J`.
- *Tokens, and pointers from cells outside `U`.* These are objects for all three moves. If such an object is not in `U` in `z`, it keeps its frame under all three moves. If it is at `(v,q,w)` in `z` with `v` in `I_(2C)`, then by Lemma 3 it is at `(f_1^(f^(v,q)), w)` in `z''` and at `(f_2^(v,q), w)` in `z*`. These are equal
  by (0.3); call them `(v'',q'',w)`. Here `v''` is in `J`, because `f_2^` maps `{v} x Z` onto `{P_(f_2)(v)} x Z` for `v` not in `I_(2C)` and is injective. So for every `v''` in `J` the same tokens are in the cells of `rho''·v''` and `rho*·v''`, with the same view. So `theta_(rho''·v'') = theta_(rho*·v'')`, and `Theta` maps the frame with
  coordinates `(q'',w)` with respect to `rho''·v''` to the frame with these coordinates with respect to `rho*·v''`.
- *Pointers from cells in `U`.* Let `w` be in `J`, `c` the cell of `rho''·w`, and `theta = theta_(rho''·w) = theta_(rho*·w)`. By (2.2) `T''(c, theta(y)) = (rho''·wy) iota(theta|_y)^-1` for `y` in `X`, and the same formula holds for `z*`. Either `wy` is in `J`, or `wy = P_(f_2)(v)` with `v` in `Q_(2C)`. In both cases
  `Theta` maps `rho''·wy` to `rho*·wy`, by definition or by (4.1), as in the second case the cell `c_v` is not in `U`. ∎

**Lemma 5 (injectivity).** Let `z_1, z_2` be full, `E`-regular and `f`-admissible, `f = g_ell`, `g` in `E`. If `f.z_1 = f.z_2` in `Sbar`, then `z_1 = z_2` in `Sbar`.

*Proof.* Let `Theta'` in `R` map `z_1' = f.z_1` to `z_2' = f.z_2`. Then `Theta'(rho_1'·v') = rho_2'·v'` for all `v'`. By Lemma 3, `Theta'` maps the inner cells of `z_1` to the inner cells of `z_2`, and maps `rho_1·v` to `rho_2·v` for `v` in `Q`. Let `Theta` in `R` map `rho_1·v` to `rho_2·v` for `v` in `I`, and let `Theta = Theta'` on the frames of the
outer cells of `z_1`. We show `Theta z_1 = z_2`. The root is clear. Objects in outer cells have not moved. An object that is in an inner cell has in `z_i'` coordinates `(v',q',w)` that do not depend on `i`; so in `z_i` it is at `((f^)^-1(v',q'), w)`. So for `v` in `I` the tokens in the cell of `rho_i·v` and their view do not depend on `i`, hence
`theta_(rho_i·v)` does not depend on `i`, and `Theta` matches the frames of the objects. The pointers from the cell of `rho_i·v`, `v` in `I`, are given by `theta_(rho_i·v)` and the frames `rho_i·vy`, `y` in `X`, by (2.2); as `vy` is in `I ∪ Q`, `Theta` matches them too. ∎

**Lemma 6 (moved states).** Let `z` be as in Lemma 3. If `f.z = z` in `Sbar`, then for every `q'` with `|q'| = C` and every token in the cell `c_(uq')`, at `(uq',q,w)`, we have `P_g(q') = q'` and `kappa_g(q')(q) = q`.

*Proof.* A relabeling from `z'` to `z` maps `rho'·v'` to `rho·v'` for all `v'` and preserves coordinates. By Lemma 3 the token is at `(u P_g(q'), kappa_g(q')(q), w)` in `z'`, and it is at `(uq',q,w)` in `z`. After the relabeling, the first
statement says that in `z` the token is in the cell of `rho·u P_g(q')`, with first coordinate `kappa_g(q')(q)`. Both `uq'` and `u P_g(q')` are in `V_D`, as `|P_g(q')| <= 2C`; if they were different, the token would be in two different cells. So they are equal, and then the first
coordinates agree. ∎

## 5. Good states are typical

Let `0 < eps < 1`. Choose in this order:

- `E`, `C`, `D = 6C` as in Section 3. For each `g` in `E` with `g != 1` choose, if possible, `q'_g` with `|q'_g| = C` and `P_g(q'_g) != q'_g`. Otherwise there is `q'_g` with `|q'_g| = C` and `k = kappa_g(q'_g) != 1`, and we choose a word `r_g` with `k(r_g) != r_g`.
- `e >= 2C`, `e >= |r_g|` for all these `r_g`.
- `E' = {kappa_g(q') : g in E, C <= |q'| <= D}`, a finite subset of `G`, and `eps' = eps / (8 d^(D+1))`; then `m_0` and `M_0` from Lemma 2.
- `n` large. Then `N = ceil(2 d^e n ln n)`, `ell = ceil(2 log_d ln n)`, and `M >= max(M_0, e, ell + C)`. For `|S| >= m_0` let `theta_S` be as in Lemma 2 for `E'` and `eps'`. For `|S| < m_0` let `theta_S` be constant `1`.

Note that `C, D, e, m_0, M_0` do not depend on `n`. Let `Good` be the set of states `z` with:

1. `z` is full, `D`-tree-like and `E`-regular;
2. (a) holds for all `g_ell`, `g` in `E`;
3. for every `v` in `V_D` and every word `r` with `|r| = e` there is a token at some `(v,q,w)` such that `q` begins with `r`.

It is invariant under relabeling.

**Good states are admissible for all `g_ell`, `g` in `E`.** We check (b). Let `f = g_ell` and `v'` in `I_f`. If `v'` is a path word, take a token at `(v',q,w)` such that `q` begins with a letter for which `v'q` does not begin with `u`; then `f^(v',q) = (v',q)`. Otherwise `v' = u w'` with `w'` a proper prefix of `P_g(q')` for
some `|q'| = C`. Write `P_g(q') = w' r'`; then `1 <= |r'| <= 2C`. Write `uq' = v r_1` with `|r_1| = |r'|`; this is possible, as `ell >= C`, and `v` is in `I`. If `q` begins with `r_1`, `q = r_1 q_2`, then `P_f(vq) = P_f(uq') kappa_g(q')(q_2) = v' r' kappa_g(q')(q_2)`, so `f^(v,q)` is in `{v'} x Z`. By 3. there is a token at such a `(v,q,w)`,
because `|r_1| <= 2C <= e`.

**Good states are moved.** Let `g != 1` be in `E`, `z` in `Good`. If `g_ell.z = z`, then by Lemma 6 and 1. `P_g(q') = q'` for all `|q'| = C`, so `r_g` was chosen; by 3. there is a token at `(uq'_g, q, w)` with `q` beginning with `r_g`, and `kappa_g(q'_g)(q) != q`. This contradicts Lemma 6.

**Lemma 7.** If `n` is large enough, a uniformly random state is in `Good` with probability at least `1 - eps`.

*Proof.* `rho`, the `loc(tau)` and the `T(c,x)` are independent and uniform in `[n] x K`. Some cell has no token with probability at most `n (1-1/n)^N <= 1/n`.

Fix `loc`. Compute `rho·v` for `v` in `V_D` in order of length, and stop if a cell occurs twice. For `vx` in `V_D` with `v` in `I_D`, `rho·vx = T(c_v, theta(x)) iota(theta|_x)` with `theta = theta_(rho·v)`, which is known; the pointer `(c_v, theta(x))` has not been used before. So, given the past, `rho·vx` is uniform in `[n] x K`. With
`H = |V_D| <= d ell + d^(D+1)`, a cell occurs twice with probability at most `H^2/n`. If `A_v` are sets of frames that depend only on `loc`, the probability that no cell occurs twice and some `rho·v` is in `A_v` is at most `sum_v |A_v| / (n|K|)`. So, taking the mean over `loc`:

- (5.1) if `A_v` depends only on `loc`, the probability that no cell occurs twice and some `rho·v` is in `A_v` is at most the sum over `v` of the probability that a uniform frame `a`, independent of `loc`, is in `A_v`.

Let `a` be a uniform frame independent of `loc`, in the cell `c`. Every token is in `c` with probability `1/n`, independently, and given `S_c`, the view `P_a` is uniform in `Z^(S_c)`.

*Condition 3.* For given `r`, no token `tau` in `c` has `P_a(tau)` beginning with `r` with probability `(1 - d^-e / n)^N <= n^-2`. By (5.1) condition 3 fails with probability at most `H d^e n^-2`.

*Regularity.* `a` is not `k`-regular for some `k` in `E'` with probability at most `eps' + Prob(|S_c| < m_0)`. The number `|S_c|` is binomial with mean `N/n -> infinity`, so the last term tends to 0. There are at most `d^(D+1)` words `uq'` with `|q'| <= D`. So `E`-regularity fails with probability at most `eps/8 + o(1)`.

*Tokens in holes.* Let `g` be in `E` and `v` in `I`, `|v| < C`. The probability that a given token `tau` is in `c` and `(v, P_a(tau))` is a hole of `g_ell` is at most `d^(C-ell)/n`, by (3.2). So the total probability is at most `|E| C (N/n) d^(C-ell)`.

*Pointers in holes.* Suppose that no cell occurs twice. The pointers from `c_v` with `v` in `I_D` have been used. Those with `v` in `I_D \ I` lead to cells `c_(vx)` with `vx` not in `I`, which are not inner. All other pointers, at most `dn`, are uniform and independent given what has been computed. For a uniform frame `b`, a given `v` in `I` and
`g` in `E`, the probability that `b` is in `c_v` and `(v,q)` is a hole, where `q = ((rho·v)^-1 b)(q_0)`, is at most `d^(C-ell)/n`. So some pointer from an outer cell is in a hole with probability at most `|E| C d d^(C-ell)`.

As `n -> infinity`, `N/n = O(ln n)`, `d^ell >= (ln n)^2` and `H = O(ln ln n)`. So all terms tend to 0, except `eps/8`. ∎

## 6. Conclusion

Take `n` as in Lemma 7. All `R`-orbits of full states have the same size, and `Good` consists of full states and is invariant, so the image `Goodbar` of `Good` in `Sbar` has at least `(1-eps)|Sbar|` elements. For `g` in `E` let `Phi(g)(z) = g_ell.z` for `z` in `Goodbar`. By Lemma 5 this is injective; extend it to a permutation `Phi(g)` of `Sbar`. For `g = 1` this gives `Phi(1) = id` on `Goodbar`: with
`f = 1` we have `I_f = I`, `f^ = id`, and `rho·v -> rho'_v` for `v` in `I`, together with the identity on the outer cells, is a relabeling from `z` to `z'` by (2.2) and (2.4). We take `Phi(1) = id`.

- *Almost multiplicative.* Let `g, h, hg` be in `E`. The set of `z` in `Goodbar` with `Phi(g)(z)` in `Goodbar` has at least `(1-2 eps)|Sbar|` elements, since `Phi(g)` is a permutation. On it `Phi(h)Phi(g)z = Phi(hg)z` by Lemma 4.
- *Almost free.* For `g != 1` in `E`, `Phi(g)` has no fixed point in `Goodbar`.

`E` and `eps` were arbitrary; given a finite subset `F` of `V_d(G)`, take for `E` a finite symmetric set that contains `1`, `F` and `FF`. So `V_d(G)` is sofic. ∎

**Credit.** The random pointer model for Thompson's group `V`, and the idea of letting the group rewire a random map near a root, are due to Chaudkhari, Juschenko and Muliarchyk, arXiv:2610.25415. The theorem used in Lemma 1, that the orbit relation of a measure
preserving action of a countable amenable group on a standard probability space is hyperfinite up to a null set, is due to D. Ornstein and B. Weiss, *Ergodic theory of amenable group actions I: The Rohlin lemma*, Bull. Amer. Math. Soc. 2 (1980), 161-164; see also A. Connes, J. Feldman and
B. Weiss, *An amenable equivalence relation is generated by a single transformation*, Ergodic Theory Dynam. Systems 1 (1981), 431-450.
