---
rg: 2
id: almost-symmetries-of-a-sofic-group-are-sofic-proof
kind: route
title: Almost symmetries permute the finite networks with a starting point, because they rearrange finitely many arrows and keep the kind of the network
target: almost-symmetries-of-a-sofic-group-are-sofic
requires: []
---

Notation as in the claim. All sets with an action are right sets: `p(st) = (ps)t`. If `M_i` is a group and `s in T_i`, then `ps^-1` is defined too. `FSym(P)` is the group of permutations of `P` that move only finitely many points.

## 0. Preparations

**Alm(P) is a group.** Let `g, g'` be almost symmetries. If `p` is not in `Exc_s(g')` and `g'(p)` is not in `Exc_s(g)`, then `gg'(ps) = g(g'(p)s) = gg'(p)s`. And `g^-1(ps) = g^-1(p)s` holds if `g^-1(p)` is not in `Exc_s(g)`. If `g(ps) = g(p)s` holds up to finitely many `p` for `s` in a generating set of a group `M_i`, it does so for all `s in M_i`, and if it holds for all `s in T`, then for all `s in M`, as each `s` is a finite product. So the choice of `T` does not matter.

**Lengths.** `P` is a graph with the edges `{p, ps}`, `s in T`. Each element of `P` is connected with exactly one element of `D`; let `|p|` be the distance to it, and `K_R = {p : |p| <= R}`, a finite set. A point `p` with `|p| = k` is the end of a path `p_0 in D, p_1, ..., p_k = p` with `|p_j| = j`.

**Islands.** If `M_i` is a group, call the sets `pM_i` *i-islands*. The action of `M_i` on `P` is free, so an i-island is a copy of `M_i`. By the normal form in free products each i-island `I` has a unique point `q` with least length, and `|qw| = |q| + |w|` for `w in M_i`, where `|w|` is the length in `M_i`. Two different islands (for the same or different `i`) have at most one common point.

**The converse.** `M_i` acts on `P = D x M` by left multiplication on `M`. These are automorphisms of `P`, and the action is faithful. So `M_i` is a subgroup of `Alm(P)`, and it is sofic if `Alm(P)` is.

From now on let all factors of kind (E) be sofic.

## 1. For a finite or one-ended factor an almost symmetry changes the arrows only by renaming finitely many points

**Lemma 1.** Let `M_i` be of kind (F) or (E) and `g in Alm(P)`. There is `tau in FSym(P)` such that for all `p in P` and `s in T_i`

    g^-1( g(p) s ) = tau( tau^-1(p) s ).

*Proof.* The left side is a second free action of `M_i` on `P`, `p * s := g^-1(g(p)s)`. For `s in T_i` the points `p` with `p * s != ps` are those with `g(ps) != g(p)s`, so they are finitely many. Let `F` be the set of all of them, for all `s in T_i`.

*(F).* Let `W` be the union of the i-islands of the points of `F`, a finite set. It is invariant under the first action. Outside `W` the two actions agree, so the complement of `W` is invariant under the second action, and hence `W` is too. Both actions on the finite set `W` are free, so they are isomorphic: there is a permutation `tau` of `W` with `p * s = tau(tau^-1(p)s)` for `p in W`. Extend `tau` by the identity.

*(E).* We look for an automorphism `h` of the `M_i`-set `P` such that `sigma = h^-1 g` is in `FSym(P)`. Then `g = h sigma` and `g^-1(g(p)s) = sigma^-1 h^-1(h(sigma(p))s) = sigma^-1(sigma(p)s)`, and `tau = sigma^-1` is as desired.

On an i-island `I` that contains no point of `F`, `g(ps) = g(p)s` for all `p in I` and `s in T_i`. So `g` carries `I` to an i-island and commutes there with `M_i`. Let `h = g` on `I`. Let `I_1, ..., I_m` be the other i-islands. Take from the graph of `I_j`, a Cayley graph of `M_i`, the finitely many edges `{p, ps}` with `p in F`, `s in T_i`. As `M_i` has one end, exactly one component `C_j` of the rest is infinite, and `I_j - C_j` is finite. Along the edges in `C_j` the map `g` commutes with the generators. Choose `p_j in C_j` and put `h(p_j w) = g(p_j) w` for `w in M_i`. This maps `I_j` bijectively to an i-island, commutes with `M_i`, and agrees with `g` on `C_j`.

So `h` commutes with `M_i` and agrees with `g` up to finitely many points. *`h` is a bijection.* The image under `h` of each i-island is an i-island. Two different i-islands have different images: up to finitely many points the image of `I_j` is `g(C_j)`, and the image of any other i-island `I` is `g(I)`; these sets are infinite and pairwise disjoint, as `g` is injective. So `h` is injective. Its image is a union of i-islands. As `g` is surjective and agrees with `h` up to finitely many points, the complement of the image of `h` is finite; as i-islands are infinite, it is empty. QED

## 2. Finite networks

Let `n` be a number and `[n]` a set with `n` elements. For each `i` of kind (F) let `n` be a multiple of the order of `M_i`, and `alpha_i` a free right action of `M_i` on `[n]`. For each `i` of kind (E) let `alpha_i` be a family of permutations `x -> x alpha_i(s)`, `s in T_i`, of `[n]`. For a number `R` call `x in [n]` an *`R`-good point* of `alpha_i` if there is an injective map `f` from the ball of radius `R` in `M_i` to `[n]` with `f(1) = x` and `f(ws) = f(w) alpha_i(s)` whenever `w` and `ws` are in this ball, `s in T_i`. (For (F) all points are `R`-good for all `R`.) As `M_i` is sofic, for given `R` and `delta > 0` there are such families with at least `(1-delta)n` points that are `R`-good. By taking several disjoint copies of a family we can use the same `n` for all `i`, and `n` can be as large as we like.

A *network* on `[n]` is a family `pi` of maps `x -> x.s` from `[n]` to itself, `s in T`, such that

- (F), (E): there is a permutation `beta_i` of `[n]` that carries `alpha_i` to `(x -> x.s)_(s in T_i)`, that is, `beta_i(x) . s = beta_i(x alpha_i(s))`;
- (Z): `x -> x.s` is a permutation; (N): any map.

A *pointed network* is a pair `w = (pi, e)` with a network `pi` and a map `e : D -> [n]`. Let `Omega` be the finite set of all pointed networks on `[n]`. A pointed network is *`R`-good* if there is an injective map `phi : K_R -> [n]` with `phi = e` on `D` and

    (1)   phi(ps) = phi(p).s   for all s in T and p with p, ps in K_R.

This `phi` is unique: go along the path to `p` in section 0; for a step back along an arrow note that `x -> x.s` is a permutation for `s` in a group, and steps along arrows of kind (N) never go back on such a path.

**Lemma 2.** For each `R` and `eps > 0` one can choose `n`, arbitrarily large, and the `alpha_i` such that at least `(1-eps)|Omega|` pointed networks are `R`-good.

*Proof.* Choose a pointed network at random: independent and uniformly distributed `beta_i` for (F) and (E) (each network then has the same probability, as the fibres of `beta_i -> beta_i alpha_i beta_i^-1` are cosets of one group), uniformly distributed permutations for (Z), maps for (N), and a map `e`. We find `phi` step by step and look only at the values that we need. The number of steps and of values that we look at is at most a number `c` that depends only on `R`.

Start with the values `e(d)`, `d in D`. With probability at least `1 - c^2/n` they are different. Now go through the finitely many pairs `(q, i)` such that `q in K_R` and `M_i` is a group and `q` is the point of least length of its i-island, and pairs `(q,i)` with `q in K_R` and `M_i` of kind (N), in the order of growing `|q|`. At the time of a pair, `x = phi(q)` is already found, all values of `phi` found so far are different, and nothing that we have seen of the i-th part of the network involves the point `x`: all points of `[n]` seen there are values of `phi` at points of other i-islands (for (N): the values `x'.s` have been asked only for other points `x'`).

- *(F), (E).* Let `y = beta_i^-1(x)`. Given what we have seen, `y` is uniformly distributed among the points of `[n]` that are not yet seen as values of `beta_i^-1`. The number of points `y` that are not `R`-good is at most `delta n`. The number of points `y` whose `R`-ball (the image of the map `f` above, for `y`) meets the points already seen as values of `beta_i^-1` is at most `c^2`, because the maps `alpha_i(s)` are permutations. So with probability at least `1 - (delta n + c^2)/(n-c)`, `y` is `R`-good and its ball is new. Then look at `beta_i` at the points `f(w)` with `w != 1` in the `R`-ball of `M_i` and `qw in K_R`; for `w = 1` the value is `x`. The values are uniformly distributed among the points of `[n]` that are not yet seen as values of `beta_i`, different from each other, and with probability at least `1 - c^2/(n-c)` also different from all values of `phi` found so far. Put `phi(qw) = beta_i(f(w))` for these `w`.
- *(Z).* The same with the points `x.s^j` for which `qs^j in K_R`: each new value or preimage of a random permutation is uniformly distributed among the points that are still possible.
- *(N).* The value `x.s` is uniformly distributed in `[n]`, so with probability at least `1 - c/n` it is new. Put `phi(qs) = x.s`, if `qs in K_R`.

In the end, with probability at least `1 - c'(delta + 1/n)`, where `c'` depends only on `R`, `phi` is defined and injective on `K_R`. And (1) holds, since `p` and `ps` lie in the same i-island, with the point `q` of least length, and `p = qw`, `ps = qws` with `|w|, |ws| <= R`; for (N) it is clear. Choose `delta` small and `n` large. QED

## 3. Almost symmetries act on pointed networks

Let `g in Alm(P)`. Choose a number `r` such that `K_r` contains the sets `Exc_s(g)` and `Exc_s(g^-1)` for `s in T`, and such that

    (2)   g(K_k) and g^-1(K_k) are contained in K_(k+r)   for all k >= 0.

This is possible: let `K_j` contain all exceptional points `p` of `g` and all `ps` for them. Take a path as in section 0 from `D` to `p`, `|p| = k > j`. Its part from `p_j` on has only edges `{p', p's}` with `p'` or `p's` outside `K_j`, so `p'` is not exceptional, and `g` commutes with the steps of this part. So `|g(p)| <= |g(p_j)| + k`. The same holds for `g^-1`.

Let `tau_i` be the permutations of Lemma 1 for `g`, for all `i` of kind (F) and (E). Let `a >= r + 1` be so large that `K_a` contains all points moved by some `tau_i`, all `ps` and all `ps^-1` (if `s` lies in a group) for such points `p`, and `g^-1(K_(r+1))`. Let `R >= 2a + r + 2`.

**Definition.** Let `w = (pi, e)` be `R`-good, with the map `phi`. Put `phi' = phi g^-1` on `K_(R-r)`; this is defined by (2) and injective. Let `gw = (pi', e')`, where `e' = phi'` on `D`, and

    x .' s = phi'(ps)   if x = phi'(p) with p in Exc_s(g^-1),        x .' s = x.s   for all other x.

As `phi` is unique, `gw` does not depend on the choice of `r`, `a` and `R`.

**(a)** `phi'(p) .' s = phi'(ps)` *for all `s in T` and `p` with `p, ps in K_(R-r)`.* For `p in Exc_s(g^-1)` this is the definition. Otherwise `phi'(p)` is not of the form `phi'(p')` with `p'` in this set, and `phi'(p) .' s = phi(g^-1(p)).s = phi(g^-1(p)s) = phi(g^-1(ps)) = phi'(ps)`, by (1).

**(b)** *`gw` is a pointed network.* For (N) there is nothing to show.

For (Z), and in fact for all `s` in a group: the bijections `p -> g^-1(ps)` and `p -> g^-1(p)s` of `P` agree outside the finite set `Exc = Exc_s(g^-1)`. So they carry `Exc` to the same set. By (1), the points `phi'(p) .' s = phi(g^-1(ps))` and the points `phi'(p).s = phi(g^-1(p)s)`, `p in Exc`, form the same set. So `x -> x.'s` arises from the permutation `x -> x.s` by exchanging the values at finitely many points, and it is a permutation.

For (F) and (E) let `t` be the permutation of `[n]` with `t(phi(u)) = phi(tau_i(u))` for `u in K_a`, and `t(x) = x` for all other `x`. We show

    (3)   x .' s = t( t^-1(x) . s )   for all x in [n] and s in T_i.

Then `pi'` is carried to `alpha_i` by a permutation if `pi` is, and (b) is proved. *Let `x = phi(u)` with `u in K_a`.* Then `t^-1(x) = phi(tau_i^-1(u))`, and `t^-1(x).s = phi(tau_i^-1(u)s)`, since the points are in `K_(a+1)`. The map `t` satisfies `t(phi(v)) = phi(tau_i(v))` for `v in K_(a+1)` too, as `tau_i` moves only points of `K_a`. So the right side of (3) is `phi(tau_i(tau_i^-1(u)s)) = phi(g^-1(g(u)s))` by Lemma 1. If `g(u)` is in `Exc_s(g^-1)`, this is `phi'(g(u)s) = x.'s` by definition. If not, `g^-1(g(u)s) = us`, and `phi(us) = phi(u).s = x.s = x.'s`. *Let `x` be not in `phi(K_a)`.* Then `t^-1(x) = x`. If `x.s` were moved by `t`, it would be `phi(v)` with a point `v` moved by `tau_i`. By the choice of `a`, `vs^-1 in K_a` and `phi(vs^-1).s = phi(v)`, so `x = phi(vs^-1)`, as `x -> x.s` is injective. This is a contradiction. So the right side of (3) is `x.s`. And `x` is not of the form `phi'(p) = phi(g^-1(p))` with `p in Exc_s(g^-1)`, as `g^-1(p) in K_a`. So `x.'s = x.s`.

**(c)** By (a) and (b), `gw` is an `(R-r)`-good pointed network with the map `phi' = phi g^-1` (restricted to `K_(R-r)`).

**(d)** *For `g, g' in Alm(P)` there is a number `R_0` such that `g(g'w) = (gg')w` for all `R_0`-good `w`.* Both sides are defined for large `R_0`. The maps that belong to them are both `phi g'^-1 g^-1`, on some `K_l`, where `l` tends to infinity with `R_0`. So by (a) both networks have the same arrows at the points `phi g'^-1 g^-1(p)`, `|p| < l`. At all other points both have the arrows of `w`: the points where the arrows of `w` were changed are images under `phi g'^-1 g^-1` of finitely many points of `P` that do not depend on `w`, and these lie in `K_(l-1)` if `R_0` is large.

**(e)** *If `g != 1`, then `gw != w` for all `R_0`-good `w`, if `R_0` is large.* Let `p` be a point with `g^-1(p) != p`. If `gw = w`, then by uniqueness of the map that belongs to a good pointed network `phi g^-1 = phi` on `K_(R_0-r)`. If this set contains `p`, then `phi(g^-1(p)) = phi(p)`, and as `phi` is injective, `g^-1(p) = p`, a contradiction.

## 4. The end

A group is sofic if for each finite subset `E` that contains 1 and each `eps > 0` there are a finite set `Omega`, not empty, and permutations `g^` of it, `g in E E`, with `1^ = 1`, such that `g^ g'^ = (gg')^` on all but `2 eps |Omega|` points for `g, g' in E`, and `g^` moves all but `eps |Omega|` points for `g != 1`.

Let `E` be a finite subset of `Alm(P)` that contains 1, and `eps > 0`. Choose `R` such that `gw` is defined and (d) and (e) hold for all `R`-good `w`, for all `g, g'` in the set of all products of at most two elements of `E` and their inverses. By Lemma 2 choose `Omega` such that the set `Good` of the `R`-good pointed networks has at least `(1-eps)|Omega|` elements. (Its elements may depend on `n`; the numbers `R_0` do not.)

By (d) with `g^-1` and `g`, the map `w -> gw` is injective on `Good`. Extend it to a permutation `g^` of `Omega`, for each `g in E` and each product `gg'` of two elements of `E`; let `1^ = 1`. If `w` and `g'w` are both in `Good`, then `g^ g'^ w = g(g'w) = (gg')w = (gg')^ w`. As `g'^` is a permutation, this is so for at least `(1-2 eps)|Omega|` elements `w`. If `g != 1`, `g^` moves all elements of `Good`. So `Alm(P)` is sofic. QED

## 5. The corollary

A torsion-free finitely generated group is a free product of finitely many groups that are not trivial and not free products themselves (Grushko). Each of them is infinite cyclic or has one end (Stallings). If all of these factors are sofic, `Alm(G)` is sofic by the theorem, with `D` a point; by section 0 the group in the corollary is `Alm(G)`. If `G` is sofic, its subgroups are sofic. If `Alm(G)` is sofic, so is its subgroup `G`, acting by left multiplication. (For `G = 1` there is nothing to show.)
