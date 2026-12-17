---
rg: 2
id: gem-weakly-sofic-by-sofic-footprints-pf
kind: route
title: Write down the walk in a finite group with one generator per edge, erase the far edges, and use the criterion for the kernel
target: gem-weakly-sofic-by-sofic-is-weakly-sofic
requires: [glebsky-rivera-w-sofic-criterion]
---

**The criterion.** (`glebsky-rivera-w-sofic-criterion`) Let `H` be a free group of finite rank and `N` normal in `H`. `H/N` is weakly sofic if and only if for all `n_1, ..., n_k in N` and `h in H \ N` there is a homomorphism `q` from `H` to a finite group such that `q(h)` is not of the form
`q(a_1 n_1 a_1^-1 ... a_k n_k a_k^-1)` with `a_i in H`. We say that `q` *separates `h` from `(n_1, ..., n_k)`*. If `q` separates, so does every homomorphism to a finite group through which `q` factors.

**Set-up.** Weak soficity and soficity only concern finitely generated subgroups, and pass to subgroups. So let `E = F/R` with `F` free on a finite set `Y`, let `S` be the preimage of `K` in `F`, and `Q = F/S`. So `R <= S`, `S/R = K` is weakly sofic and `Q` is sofic. Let `r_1, ..., r_k in R` and `c in F \ R`.
We look for a finite quotient of `F` that separates `c` from `(r_1, ..., r_k)`. If `c` is not in `S`, there is one, because `Q` is weakly sofic and all `r_i in S`. So let `c in S`. Let `L = 1 + |c| + |r_1| + ... + |r_k|`.

**Step 1: the ball.** Let `B` be the ball of radius `L` around `1` in the Cayley graph of `Q`: its vertices are the `q in Q` of length at most `L`, its edges are the edges `(q, y)` from `q` to `qy` between such vertices. It is a finite connected graph. Let `A` be the free group on the set of edges of `B`. A walk in `B` gives an element of `A`, the product of its edges, with exponent `-1` for an edge crossed backwards.
Let `H` be the group of the elements of `A` given by closed walks at `1`. It is the fundamental group of `B`, a free group of finite rank. For every vertex `v` choose a walk in `B` from `1` to `v`, the empty walk for `v = 1`, and let `t_v in A` be its element. Let

```text
rho : A -> H,     rho(e) = t_v e t_w^-1   for an edge e from v to w.
```

For a walk from `v` to `w` with element `a` this gives `rho(a) = t_v a t_w^-1`, because the inner factors cancel. So `rho` is the identity on `H`, and `rho(b) = t_v b t_v^-1` for a closed walk at `v` with element `b`.

Let `lambda : A -> F` send the edge `(q, y)` to `y`. It maps the element of a walk to the word that the walk spells. A closed walk at `1` spells an element of `S`. So `lambda(H) <= S`. Let `N` be the set of `h in H` with `lambda(h) in R`. It is normal in `H`, and `H/N` embeds in `S/R = K`. So `H/N` is weakly sofic.

**Step 2: a finite quotient of `H`.** Let `c' in H` be the element of the walk that starts at `1` and spells `c`. It is closed because `c in S`, and `lambda(c') = c`, so `c' not in N`. For a vertex `v` of `B` such that the walk from `v` that spells `r_i` stays in `B`, let `b_(i,v) in A` be its element. The walk is closed, and
`n_(i,v) = rho(b_(i,v)) = t_v b_(i,v) t_v^-1` is in `H`. Moreover `lambda(n_(i,v)) = u r_i u^-1` with `u = lambda(t_v)`. It is in `R`, because `R` is normal in `F`. So `n_(i,v) in N`.

For every subset `I` of `{1, ..., k}` and every choice of such vertices `v_i`, `i in I`, there is by the criterion for `H/N` a homomorphism from `H` to a finite group that separates `c'` from the list of the `n_(i,v_i)`, `i in I`. For the empty set `I` this only says that the image of `c'` is not `1`, which is possible because `c' != 1` and free groups are residually finite. There are finitely many choices. So there is one homomorphism `mu : H -> D` to a finite group that does this for all of them. Let `pi = mu rho : A -> D`.

**Step 3: the finite quotient of `F`.** As `Q` is sofic, there is a finite set `X` on which `F` acts from the right, such that all points except at most `|X|/(2k + 2)` are *good*: the ball of radius `L` around `p` in the graph of the action, with edges `(p, y)` from `p` to `py`, is isomorphic to `B` as a labelled graph with base point. Let `J` be the set of pairs `(p, W)`, where `p` is a good point and `W` a set of edges of `B`.
Let `G` be the free group on the edges of the graph of the action, and `phi : G -> D^J` the homomorphism whose component at `(p, W)` sends an edge `e` to `pi(e')`, if `e` lies in the ball around `p` and corresponds there to an edge `e'` in `W`, and to `1` otherwise.

For `w in F` and `p in X` let `f_w(p) in D^J` be the image under `phi` of the walk from `p` that spells `w`. Then `f_(vw)(p) = f_v(p) f_w(pv)`. So `w -> (f_w, action of w)` is a homomorphism from `F` to the finite wreath product of `D^J` by `Sym(X)`. We show that it separates `c` from `(r_1, ..., r_k)`.

**Step 4: one good point.** Suppose that `c` and `g_1 r_1 g_1^-1 ... g_k r_k g_k^-1` have the same image. In the walk of the second word from `p` let `p_i` be the point where the part `r_i` begins. Each map `p -> p_i` is a permutation of `X`. So for at least half of all `p` the points `p, p_1, ..., p_k` are all good. Fix such a `p`.
As `p_i` is good and `r_i in S` is shorter than `L`, the walk from `p_i` that spells `r_i` is closed. So the walk along `g_i^-1` after it goes back along the walk of `g_i` before it, and starts and ends at `p`. With `a_i = f_(g_i)(p)` and `b_i = f_(r_i)(p_i)` in `D^J` this gives

```text
(1)   f_c(p) = a_1 b_1 a_1^-1 ... a_k b_k a_k^-1.
```

**Step 5: erase what is far.** Let `V_0` be the set of points on the walk `c` from `p`, and `V_i` the set of points on the walk `r_i` from `p_i`. Let `I` be the set of the `i >= 1` that are connected to `0` by a chain in which consecutive sets meet. All points of `V_0` and of the `V_i`, `i in I`, have distance less than `L` from `p`. Let `W` be the set of the edges
crossed by the walk `c` from `p` or by one of the walks `r_i` from `p_i`, `i in I`, read in `B` through the isomorphism at `p`. Take the component of (1) at `(p, W)`.

- The left side is `pi(c') = mu(c')`.
- For `i not in I` the walk `r_i` from `p_i` crosses no edge of `W`, because `V_i` meets neither `V_0` nor any `V_j` with `j in I`. So the component of `b_i` is `1`, and the factor `a_i b_i a_i^-1` disappears.
- For `i in I` let `v_i` be the vertex of `B` that corresponds to `p_i`. The component of `b_i` is `pi(b_(i,v_i)) = mu(n_(i,v_i))`. The component of `a_i` is in `pi(A) = mu(H)`, say `mu(s_i)` with `s_i in H`. Nothing more is needed about it.

So `mu(c')` is the product of the `mu(s_i n_(i,v_i) s_i^-1)`, `i in I`, in the order of the indices. This contradicts the choice of `mu` in Step 2. []

**Where the assumptions are used.** Soficity of `Q` in Step 3 and at the start of Step 4: a relator closes up at most points. Weak soficity of `K` only in Step 2, for the finitely generated subgroup `H/N`. No theorem about finite simple groups is used.

**Why this does not make `E` sofic.** The finite quotient only separates `c` from products of `k` conjugates of the relators. The relators themselves do not act almost trivially on the wreath product: their walks are closed, but they are recorded. They become small only for the distance that counts conjugates.
