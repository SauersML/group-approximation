---
rg: 2
id: near-actions-of-nilpotent-groups-proof
kind: route
title: Far up the lines of a central element a near action is a true action, and far down it is another one; compare the two
target: near-actions-of-nilpotent-groups
requires: []
---

Notation and definitions as in the claim. "Near" always means: up to finite sets. For a near `G`-set `X` and `g in G` we choose a map `X -> X` that represents the near permutation of `g`, and write it `u -> gu`; so `(gg')u = g(g'u)` for all `u` outside a finite set that depends on `g, g'`. A subset `M` of `X` is *commensurated* if `gM` and `M` are nearly equal for all `g`. `X` is *one-ended* if it is infinite and each commensurated subset is finite or has a finite complement.

Facts on a finitely generated nilpotent group `G`, with Hirsch length `h(G)`: subgroups are finitely generated; subgroups `M <= K` have the same Hirsch length exactly if `[K:M]` is finite; if `G` is infinite, its center contains an element of infinite order; if `M` has infinite index, there is a homomorphism from `G` onto `Z` that is trivial on `M`.

## 1. A central element of infinite order

In this section `G` is any finitely generated group, `z` a central element of infinite order, and `X` a near `G`-set of finite type. We may choose the map of `z` as a bijection between two sets with finite complements. Its orbits are cycles, lines (infinite in both directions), finitely many half-lines and finitely many finite segments. Let `X_c` be the union of the cycles and segments, and `X_l` the union of the lines and half-lines.

**(1.1)** *`X_c` and `X_l` are commensurated. Some power `z^K`, `K >= 1`, acts nearly trivially on `X_c`.* Let `g in G`. As `gz = zg` outside a finite set, `g` maps each orbit of `z` that does not meet a certain finite set onto an orbit of the same length. The finitely many other cycles are finite sets, and the two ends of the finitely many other infinite orbits go to ends of infinite orbits. So `g X_c` is nearly in `X_c`, and `g X_l` nearly in `X_l`. So both are commensurated, and of finite type. The length of the cycle is a function on `X_c` that is constant along all edges of the graph with finitely many exceptions. As the graph has finitely many components, also after finitely many edges are removed, this function has finitely many values. Let `K` be a common multiple.

*From now on in this section let `X = X_l`.*

**The upper and the lower action.** Let `Y^+` be the set of the pairs `(u,n)`, `n in Z`, `u` a point whose orbit under `z` is infinite upwards, where `(u,n)` and `(u',n')` are identified if `z^(n+N) u = z^(n'+N) u'` for all large `N`. (So each upper end of an orbit is completed to a full line.) For `g in G` let `g(u,n) = (g z^N u, n - N)` for a large `N`. As `gz = zg` and `(gg')u = g(g'u)` outside finite sets, and as the points `z^N u` leave each finite set, this is well defined, and it is a true action of `G` on `Y^+`. `z` acts by `(u,n) -> (u,n+1)`, without finite orbits. Let `Y^-` be the same for the lower ends.

Let a *line* of `Y^+` or `Y^-` be an orbit of `z`. `G` permutes the lines of `Y^+`, and those of `Y^-`. An orbit `O` of `z` in `X` that is infinite in both directions is identified with a line of `Y^+` and with a line of `Y^-`. This gives a map `phi` from lines of `Y^+` to lines of `Y^-`, compatible with `z`:

    (1)   phi is a bijection between all but finitely many lines of Y^+ and all but finitely many lines of Y^-;
          for each g in G we have phi g = g phi on all but finitely many lines.

For the second statement take the lines `O` in `X` that do not meet the finite set where `gz = zg` fails for a suitable choice of the maps; on them `g` is a bijection onto another such orbit.

Conversely, let `Y^+` and `Y^-` be true `G`-sets on which `z` has no finite orbits, and `phi` a map with (1). Take the lines in the domain of `phi`, an upper half of each other line of `Y^+`, and a lower half of each other line of `Y^-`. On this set `G` acts nearly: cut each line at some point, and let `g` act above as in `Y^+` and below as in `Y^-`. By (1) a line is broken by `g` only in finitely many cases, and there only finitely many points are in doubt.

**(1.2)** *`X` is determined up to near isomorphism by `(Y^+, Y^-, phi)`. A near isomorphism from `X` to `X_1` induces isomorphisms `f^+ : Y^+ -> Y_1^+` and `f^- : Y^- -> Y_1^-` of true `G`-sets with `phi_1 f^+ = f^- phi` on all but finitely many lines, and each such pair comes from a near isomorphism.* This is clear from the definitions: a near isomorphism commutes nearly with `z`.

**(1.3)** *`Y^+` and `Y^-` have finitely many `G`-orbits.* Let `S` be a finite generating set. All but finitely many lines of `Y^+` lie in the domain of `phi`, and `phi s = s phi` on them for all `s in S`. If there were infinitely many orbits of `G`, then infinitely many of them would consist of such lines only. In `X` each of them would be a union of components of the graph, up to finitely many edges in all, and `X` would not have finite type.

**(1.4)** *The commensurated subsets of `X`, up to finite sets, are given by the pairs `(P^+, P^-)`, where `P^+` is a union of `G`-orbits of `Y^+` and `P^-` one of `G`-orbits of `Y^-`, such that `phi(P^+)` and `P^-` have the same lines with finitely many exceptions.* Let `M` be commensurated. As `zM` and `M` are nearly equal, each end of an orbit of `z` lies nearly in `M` or nearly outside, and all but finitely many orbits lie in `M` or outside. Let `P^+` be the set of the lines of `Y^+` whose upper end lies in `M`. As `gM` is nearly `M`, `P^+` is invariant under `G`. In the same way define `P^-`. Conversely such a pair defines `M` up to a finite set, and `M` is commensurated.

So `X` has at most as many ends as `Y^+` and `Y^-` together have `G`-orbits. In particular it has finitely many ends. This proves Theorem 1 of the claim.

*The graph `C`.* Its vertices are the `G`-orbits of `Y^+` and of `Y^-`. Join an orbit `Q^+` in `Y^+` with an orbit `Q^-` in `Y^-` if `phi` maps infinitely many lines of `Q^+` to lines of `Q^-`. By (1.4) the one-ended commensurated subsets of `X`, up to finite sets, are given by the components of `C`.

## 2. Two lemmas on nilpotent groups

Let `G` be a finitely generated nilpotent group.

**Lemma 1.** Let `M <= G` have infinite index, and let `t : G -> Z` be onto and trivial on `M`, with kernel `I`. Let `S` be a finite symmetric set that contains generators of `I` and an element `c` with `t(c) = 1`. Consider the graph on `G` with the edges `{g, sg}`, `s in S`.

(a) For each `N` the sets `{g : t(g) > N}` and `{g : t(g) < -N}` are connected.

(b) If `[I:M]` is infinite and `F` is a finite subset of `G`, there is a finite set `F'` such that all points outside `F'M` can be connected by paths outside `FM`.

*Proof.* (a) `{g : t(g) = n} = I c^n` is connected by edges with letters in `I`, and the letter `c` connects neighbouring levels.

(b) As `t(M) = 0`, there is `N` with `|t| <= N` on `FM`. By (a) the sets `{t > N}` and `{t < -N}` are connected outside `FM`. Let `F'` be the union of the sets `c^-k F`, `|k| <= 2N + 1`, a finite set that contains `F`. Let `g` be outside `F'M` and `|t(g)| <= N`. Then all points `c^k g`, `|k| <= 2N+1`, are outside `FM`. So `g` is connected outside `FM` with both sets. Such a `g` with `t(g) = 0` exists: `F'M` meets `I` in finitely many cosets `uM`, `u in I`, and `[I:M]` is infinite. So the two sets are connected with each other. QED

**Lemma 2.** Let `S` be a finite symmetric subset of `G`, let `L, L' <= G`, and let `D_0` be a non-empty subset of `G` with `D_0 L = D_0` that is connected by edges with letters in `S`. Let `phi` be an injective map from the set of all `gL`, `g in D_0`, to `G/L'` such that `phi(sgL) = s phi(gL)` for `s in S` whenever `g` and `sg` are in `D_0`. Suppose also that for each `l in G` there is `g` with `g` and `gl` in `D_0`. Then there is an isomorphism `psi : G/L -> G/L'` of `G`-sets with `phi = psi` on all `gL`, `g in D_0`.

*Proof.* Fix `g_0 in D_0` and let `v = phi(g_0 L)`. Along paths in `D_0` we get `phi(gL) = g g_0^-1 v` for all `g in D_0`. For `l in L` the point `g_0 l` is in `D_0`, so `g_0 l g_0^-1` fixes `v`. So `psi(gL) = g g_0^-1 v` is a well-defined map of `G`-sets from `G/L` onto `G/L'`. The stabilizer of `v` is `g_0 L'' g_0^-1` with `L'' >= L`. If `l in L''`, take `g` with `g` and `gl` in `D_0`. Then `phi(gL) = phi(glL)`, and so `l in L`, as `phi` is injective. So `L'' = L`, and `psi` is injective. QED

## 3. The classification

Let `G` be a finitely generated nilpotent group and `X` a one-ended near `G`-set of finite type. Let `N` be the normal subgroup of all `g in G` that act nearly trivially on `X`. We replace `G` by `G/N` and write `G` again. `G` is infinite: for a finite group the balls around points far away have at most `|G|` points, so `X` would be finite. Let `z` be a central element of infinite order. We fix one such `z` for each normal subgroup `N` for which `G/N` is infinite. As `X` is one-ended, it is nearly `X_c` or nearly `X_l`. In the first case some power of `z` would act nearly trivially, but `N = 1` now. So we may suppose that `X = X_l`, and use Section 1. `X` is given by one component of the graph `C`. Each `L` that occurs below contains no normal subgroup of `G` except 1: such a subgroup acts trivially on the orbits isomorphic to `G/L`, and we shall see that these are all orbits of the component; so it acts nearly trivially on `X`. So in terms of the original group `N` is the largest normal subgroup in `L`, and `L` determines which `z` was used.

Let `G/L` be one of the orbits in this component. As `z` acts without finite orbits, `L cap <z> = 1`. Let `M = L<z>`. The lines of `G/L` are the sets `gM/L`; so they correspond to the elements of `G/M`.

**First case: `[G:M]` is finite.** Then the orbit has finitely many lines, it is an isolated vertex of `C`, and `X` is nearly the union of the upper halves (or the lower halves) of its lines. So `X` is nearly a commensurated subset of the true `G`-set `G/L`, one of its two halves (the upper one, where `Y^-` is empty, or the lower one, where `Y^+` is empty). Here `h(L) = h(G) - 1`.

If `[G:M]` is infinite, let `t : G -> Z` be onto and trivial on `M`, with kernel `I`.

**Second case: `[I:M]` is infinite.** Suppose that the orbit is in `Y^+`; for `Y^-` use the inverse of `phi`. Choose a finite set `F` such that for all `g` outside `FM` the line of `gL` lies in the domain of `phi`, and `phi s = s phi` on it for all `s in S`. Let `D_0` be the complement of `F'M` together with all points of the paths of Lemma 1(b) and their translates by `M` from the right; all of this is outside `FM`. As `D_0` is connected, `phi` maps all `gL`, `g in D_0`, into one orbit `G/L'`. For `l in G` there is `g` with `g` and `gl` outside `F'M`: otherwise `G` would be a finite union of cosets of the subgroups `M` and `lMl^-1`, which have infinite index, against a lemma of B. H. Neumann. By Lemma 2 `phi` agrees with an isomorphism `psi` of true `G`-sets on all but finitely many lines. So `phi` maps nearly all lines of the orbit to nearly all lines of one orbit in `Y^-`, and these two orbits are a component of `C`. If we identify them by `psi`, `phi` is the identity on all but finitely many lines. By (1.2) `X` is nearly isomorphic to the true `G`-set `G/L`. Here `h(L) = h(M) - 1 <= h(G) - 3`.

**Third case: `[I:M]` is finite.** Here `h(L) = h(G) - 2`. By the first two cases all orbits in the component of `C` are now of this third kind. `I` is the set of all `g in G` with `g^k in M` for some `k >= 1`; it is normal, and it is the same for all conjugates of `L`. So `t` is determined up to its sign, and it is the same for all conjugates of `L`; we fix one sign for each conjugacy class of subgroups `L`. There are `d = [I:M]` lines in `G/L` with a given value of `t`. Let the *right end* of the orbit consist of the lines with large `t`, and the *left end* of those with very negative `t`. The set `D_0 = {g : t(g) > N}` satisfies the hypotheses of Lemma 2, if `N` is large, by Lemma 1(a) and because `t(gl) = t(g) + t(l)`. So on the right end `phi` agrees with an isomorphism `G/L -> G/L'` of `G`-sets. So `L'` is a conjugate of `L`, the isomorphism changes `t` only by a constant, and `phi` maps the right end of `G/L` nearly onto the right end of `G/L'`. The same holds for left ends.

So all orbits in the component are isomorphic to `G/L`. Identify each with `G/L`. The group of automorphisms of the `G`-set `G/L` is `A = N_G(L)/L`, where `nL` acts by `gL -> gnL`. The component is a cycle: from an orbit `Y_1` in `Y^+` go by the left ends to an orbit in `Y^-`, from there by the right ends to an orbit `Y_2` in `Y^+`, and so on, until one comes back to `Y_1` after `m >= 1` rounds. The product of the isomorphisms along the cycle is an automorphism of `Y_1`, an element `s in A`. Another identification of the orbits with `G/L` or another starting orbit changes `s` to a conjugate in `A`.

*Conversely* let `L` be a subgroup of `G` with `h(L) < h(G)`, let `K_0` be the largest normal subgroup of `G` in `L`, and let `z` be the element that was fixed for `K_0`, a central element of infinite order in `G/K_0`. `<z> cap L/K_0` is normal in `G/K_0`, so it is trivial, and `z` has no finite orbits on `G/L`. For the true `G`-set `G/L` we have `Y^+ = Y^- = G/L` and `phi = 1`.

- If `h(G) - h(L) = 1`, there are finitely many lines, and `C` consists of two isolated vertices. So `G/L` has two ends, an upper and a lower half. By (1.2) they are not nearly isomorphic, since `Y^-` is empty for the first and `Y^+` for the second.
- If `h(G) - h(L) >= 3`, `C` is one edge, and `G/L` is one-ended.
- If `h(G) - h(L) = 2`, let `m >= 1` and `s in N_G(L)/L`. Take `m` copies of `G/L` for `Y^+`, `m` for `Y^-`, and `phi` on right ends and left ends as described, with the product `s`; on the finitely many lines in the middle let `phi` be undefined. This has the property (1). Call the resulting near `G`-set `X(L; m, s)`. Its graph `C` is a cycle, or one edge for `m = 1`, so it is one-ended, and of finite type.

In all cases the subgroup `N` of the elements that act nearly trivially is `K_0`: such an element fixes the upper (or lower) ends of the lines, so it acts trivially on `Y^+` or `Y^-` and lies in all conjugates of `L`; the converse is clear. So `z` is the element that belongs to `N`, as it was used above.

*Different data give different near `G`-sets.* Nearly isomorphic sets have the same `N`, so the same `z`. By (1.2) a near isomorphism induces isomorphisms of `Y^+` and `Y^-`, compatible with `phi` on nearly all lines. So `L` is determined up to conjugation, `m` is the number of orbits in `Y^+`, and `s` is determined up to conjugation in `A`, as isomorphisms keep right ends and left ends. If `L, m` and the class of `s` agree, one finds the isomorphisms one after another along the cycle. The three cases differ in `h(L)`.

This proves Theorem 2, except the last statement.

**Which ones are true actions?** Let `X = X(L; m, s)` be nearly isomorphic to a commensurated subset `X'` of a true `G`-set `W`, and let `N` be the normal subgroup of the elements that act nearly trivially on `X`. The set `W^N` of the fixed points of `N` is invariant under `G`. As `N` is finitely generated, `X'` lies nearly in `W^N`. So we may replace `W` by `W^N`, a true `G/N`-set, and `G` by `G/N`. All but finitely many orbits of `W` lie in `X'` or outside, since only finitely many edges leave `X'`; as `X` has finite type, only finitely many orbits meet `X'`. So we may suppose that `W` has finitely many orbits. As `z` has only finitely many points in finite orbits on `X`, `X'` is nearly in `W_l`. For the true `G`-set `W_l` we have `Y^+ = Y^- = W_l` and `phi = 1`. So each component of `C` with infinitely many lines consists of an orbit in `Y^+` and the same orbit in `Y^-`, and `phi` is the identity between them. `X'` is given by one of these components. So `(m,s) = (1,1)`. Conversely `X(L; 1, 1)` is nearly isomorphic to `G/L`. In the first and second case we have seen that `X` is nearly a commensurated subset of `G/L`. QED

## 4. Ends and growth

**Finitely many ends.** Let `G` be finitely generated and nilpotent, `X` a near `G`-set of finite type. We show by induction on `h(G)` that `X` has finitely many ends. If `G` is finite, `X` is finite, as above. If not, take `z` as in Section 1. `X_l` has finitely many ends by (1.4). `X_c` is nearly a near `G/<z^K>`-set of finite type, and this group has smaller Hirsch length. If `G` is virtually nilpotent, let `G_0` be a nilpotent subgroup of finite index. `X` is of finite type also for `G_0` (Proposition 4.E.5 in *Near actions*), and commensurated subsets for `G` are commensurated for `G_0`. So `X` has finitely many ends.

**Growth.** Let first `G` be nilpotent. By what was shown, `X` is nearly the union of finitely many one-ended sets `X_1, ..., X_q`. Each of them is of one of the three kinds. We define for all but finitely many `v in X` an index and a point `e(v) in G/L`, where `L` depends on the index. If `X_i` is nearly a commensurated subset of `G/L`, let `e(v)` be the corresponding point, and the index `i`. If `X_i = X(L; m, s)`, take it as it was constructed: `phi` is defined on right ends and left ends, there are finitely many lines in the middle, and of these `X_i` contains upper halves (in `Y^+`) and lower halves (in `Y^-`). So each `v` lies on a line or an upper half of `Y^+`, or on a lower half in `Y^-`. Let `e(v)` be its name in the copy of `G/L` that belongs to this orbit; the index is the number of this orbit. The identifications along the cycle are chosen such that all are the identity except one, which is `s`. So an index and `e(v)` determine `v`.

Let `S` be a finite symmetric generating set. Outside a finite set `D subset X` we have for all letters `s_1 in S`: if `v` and `s_1 v` are both named in `Y^+`, or both in `Y^-`, and `s_1` does not lead from a right end down below the middle to a left end or back, then `e(s_1 v) = s_1 e(v)`. In the other cases the step goes in the lower action between a right or left end, where names are taken from `Y^+`, and the middle or the other end; then the name changes by one of the identifications for the right ends, by one for the left ends, or by both. These are different members of the list of the `2m` identifications, also for `m = 1`, and only one member of the list is not the identity. So for all `v` outside `D`

    (2)   e(s_1 v) = s_1 e(v) s^j   with j in {0, 1, -1},

where `s in A` acts from the right (and `j = 0` for the sets of the first and second kind). Let `D` also contain the end points of the finitely many edges that were added to make the graph connected, the finitely many points where an edge cannot be passed backwards with the inverse letter, and the base point `x_0`.

Let `v` be at distance at most `r` from `x_0`, and let `p in D` be the last point of `D` on a shortest path from `x_0` to `v` (for `v` in `D` there is nothing to count). The first step after `p` leads to one of finitely many points `p'`. By (2) `e(v) = w e(p') s^j` with a word `w` of length at most `r` and `|j| <= r`. Let `e(p') = g L` and `s = nL`. Then `e(v) = w g n^j L`. So `e(v)` is the image of an element of `G` of length at most `r + C + C r`, where `C` does not depend on `v`. The number of indices and of points `p'` is finite. So

    b_X(r) <= C' b_G(C' r + C')   for a constant C'.

Now let `G` be virtually nilpotent, `G_0` nilpotent of finite index, `G` the disjoint union of `G_0 t_1, ..., G_0 t_k`, `t_1 = 1`, and `S` a finite symmetric generating set of `G`. For `v in X` let `P(v) = {t_1 v, ..., t_k v}`. For each `i` and `s_1 in S` there are `g in G_0` and `j` with `t_i s_1 = g t_j`. So `t_i s_1 v = g t_j v` for all `v` outside a finite set. Let `d_0` be the distance in a connected graph of `X` for `G_0`. So there is `C` such that for `v` outside a finite set each point of `P(s_1 v)` has `d_0`-distance at most `C` from `P(v)`. As above, going from the last exceptional point on a shortest path, we see that all points at distance at most `r` from the base point in the graph for `G` have `d_0`-distance at most `C'(r+1)` from it. So `b_X(r)` is at most the number of these points, which is at most `C'' b_(G_0)(C'' r + C'')`, and the growth of `G_0` is asymptotically bounded by that of `G`. QED

## 5. The Heisenberg group and the walk around a square

Let `G` be generated by `x, y, z` with `z` central and `xy = zyx`. The subgroups `L` with `h(L) = 1` are the infinite cyclic groups `<g>` with `g` not central, and the groups `<z^k>`, `k >= 1` (`G` has no torsion). For `g` not central the centralizer of `g` is `N_G(<g>)`, since `ugu^-1 = g z^i`, and this is in `<g>` only for `i = 0`. It is isomorphic to `Z^2` and contains `<g>`. So `A` is `Z` times a finite cyclic group, and it is `Z`, generated by `z`, for `g = x`. For `L = <z^k>` we have `A = G/<z^k>`.

*Square walks.* Let `X = X(L; m, s)`, `z` and `t` as in Section 3, and `c in G` with `t(c) = 1`. As `z` is central, `z^-k c^-k z^k c^k = 1`; so in a true action the walk "`k` steps with `c`, `k` with `z`, `k` with `c^-1`, `k` with `z^-1`" comes back to its starting point. In `X` choose the starting point as follows. Let `u` be a fixed point on a line in the middle of one of the orbits `Q` of `Y^-`, let `a` and `b` be close to `k/2`, and let `k` be large. Start at the point `p` in the left end with the name `c^-a z^-b u` in `Y^-`.

The first part of the walk goes through the points `c^i z^-b u`, `-a <= i <= k - a`, of `Y^-`. Only for boundedly many `i` they lie on lines in the middle, and there they are far below. So the walk takes place in the lower action and comes to the right end. Let `l` and `r` be the isomorphisms by which `phi` identifies left ends and right ends of the orbits that the walk meets. In `Y^+` the name of the point is now `r^-1 c^(k-a) z^-b u`. The third part goes through the points `c^i z^(k-b) r^-1 u`, which meet the lines in the middle far above. So it takes place in the upper action and comes to the left end. On the right and left ends the height does not matter, since `phi` commutes there with all letters. At the end the name in `Y^-` is `l r^-1 p`, since `l` and `r` commute with `G`.

So one walk goes once around the cycle of Section 3 and changes the orbit in `Y^-` by one step. The new point has the same form, with `l r^-1 u` for `u`. After `m` walks one is again in `Q`, at the point `s p`, where `s` is the product of the identifications along the cycle, written for `Q`. An automorphism of a transitive `G`-set that is not the identity has no fixed point. So `m` walks come back to the starting point if and only if `s = 1`, and one walk does if and only if `m = 1` and `s = 1`.

*Why the starting point matters.* For `L = <x>` one can take `c = y`, which does not change the height, and start at `(-k/2, -k/2)`. With `c = yx^-1` the height changes by about `k^2/8` on the way to the middle, and from the same starting point the walk passes above the bad place both ways and comes back at once.
