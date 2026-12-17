---
rg: 2
id: simpson-iff-colimits-universal-proof
kind: route
title: "If gluing is compatible with pullback, truncated objects are colimits of points over their own space of points, and Postnikov towers do the rest"
target: simpson-iff-colimits-universal
requires: []
---

(H) marks what is taken from S. Henry, *Regular polygraphs and the Simpson conjecture*, arXiv:1807.02627. Its theorems are used, not proved, here. AI proof, AI review, no human expert. The references at the end were found by a search and seen only in excerpts.

**Notation.** `P+` is the category of polygraphs without units (Henry: positive polygraphs), `M` the homotopy theory of his weak model structure on
it, equivalently of non-unital strict infinity-categories (H, 6.1.6, 6.1.7, 6.2.5). `*` is the polygraph with one 0-cell, `D_n` the `n`-globe, `bd D_n` its
boundary, `S` the homotopy theory of spaces, `O : S -> M` the colimit-preserving functor with `O(pt) = *`, and `G = Map_M(*, -) : M -> S` its right adjoint.
The derived functor of Street's orientals preserves colimits and sends the point to `*`, so it is `O`. The conjecture (H, 6.4.1) says that `O` is an
equivalence. *Colimits are universal* means: for each map `C -> D` in `M`, pullback `M/D -> M/C` preserves colimits.

**Theorem.** `O` is an equivalence if and only if colimits in `M` are universal.

"Only if" is clear, since colimits of spaces are universal. For "if" we use four facts.

## Four facts

- **(a) `*` generates `M` under colimits, and `M` is presentable.** Each polygraph is built in strict categories by pushouts along the cofibrations
  `bd D_n -> D_n`, and the inclusion `D_{n-1} -> D_n` is anodyne (H, 6.1.1). So `D_n = *` in `M` and `bd D_n = O(S^{n-1})`, and `*` generates. `M` is cocomplete, by
  homotopy colimits of cofibrant objects, as for every combinatorial weak model structure [1, 2]. The object `*` is compact: horns are finite,
  so filtered colimits of fibrant objects are fibrant and commute with `pi_j`. So `M` is compactly generated, hence presentable. It follows
  that `G` is conservative. Also, `C` is `n`-truncated if and only if `G(C)` is: the `A` for which `Map(A, C)` is
  `n`-truncated are closed under colimits, and `*` is one of them when `G(C)` is `n`-truncated.
- **(b) `*` is the terminal object `1` of `M`.** The terminal polygraph is fibrant. For regular polygraphs the cone in the proof of H, 6.3.8, shows that it is
  contractible. The same proof works for `P+`: by H, 5.4.6, the new cell `Tx` of the cone has source and target with non-zero part in the top
  dimension when `x` is positive, so the cone stays in `P+`; and `x` occurs once in the target of `Tx` and not in its source, so H, 6.1.3 applies.
- **(c) `G(empty) = empty`, and `G` preserves coproducts,** because plexes and horns are non-empty and connected.
- **(d) Attaching cells of high dimension does not change low homotopy.** Let `C` be a fibrant polygraph and let `C'` arise from `C`, in `P+`, by attaching
  copies of `D_k` along maps `bd D_k -> C` with `k >= n+2`. (As `C` is fibrant, every map `bd D_k -> C` in `M` comes from a map of polygraphs.) Then `C'` has a
  fibrant replacement with the same `pi_j` for `j <= n`. Indeed `C'` has the same arrows as `C` in dimensions below `k`. Add fillers only for horns that have
  none. A horn of a cell of dimension at most `k` has only cells of dimension at most `k-1`, so it lies in `C` and has a filler. So only cells of
  dimension at least `k` are ever added, and `pi_j` sees only arrows of dimension at most `j+1 <= k-1`.

## Step 1. If colimits are universal, then `e : O G(C) -> C` is an equivalence for each truncated `C`

Induction on `n`, for `n`-truncated `C`. If `C` is a subobject of `1`, then `G(C)` is empty or a point, and by conservativity and (c) `C` is empty or `1`. Now
let `C` be `n`-truncated, `n >= 0`, and `x : 1 -> C`. Write `P(c,x) = 1 x_C 1` for the object of paths from `c` to `x`; it is `(n-1)`-truncated. Since
`O G(C) = colim_{c in G(C)} 1`, universality gives

    1 x_C O G(C)  =  colim_c P(c,x)  =  colim_c O G P(c,x)  =  O( colim_c Path_{G(C)}(c,x) )  =  O(pt)  =  1.

The second equality is the induction hypothesis, which is natural in `c` because `e` is a natural transformation. The third holds because `O` preserves
colimits and `G` preserves pullbacks. So each fibre of `G(e)` is `G(1)`, a point. Hence `G(e)` is an equivalence, and so is `e`.

Consequence: on truncated objects `G` is fully faithful, as `Map(C,D) = Map(O G(C), D) = Map(G(C), G(D))`.

## Step 2. Each truncated space `Y` is `G(C)` for a truncated `C`

By (c) let `Y` be connected, and let `Q = pi_1(Y)`.

*Strict infinity-groupoids.* With their units forgotten they are fibrant: undo whiskerings by strict inverses and fill with an identity. The left
adjoint `F` of "forget the units" is left Quillen for the model structure of R. Brown and M. Golasinski on strict infinity-groupoids [3]. To see this we
show that forgetting units is right Quillen. It keeps trivial fibrations, because `F` sends `bd D_n -> D_n` to the generating cofibration of the same
name. Let `p : B -> B'` be a fibration of strict infinity-groupoids. Given a horn of a cell `c` with missing face `a` in `B`, and a filler of its image, with
top cell `t'` and face `a'`, let `s(a)` be the side of `c` that contains `a`, and `t` the other side, which is already in `B`. Lift `t'` to a cell of `B` with end `t`. Its
other end `u` is parallel to `t` and lies over `s(a')`. As `a` occurs once in `s(a)`, the equation `s(a) = u` has exactly one solution `a`, found by undoing the
whiskerings, and by uniqueness `p(a) = a'`. So the filler lifts.

`F` sends `*` to the point, so `F O` is the fundamental crossed complex, and `G` of a strict infinity-groupoid is its classifying space in the sense of R. Brown and
P. Higgins, with the known homotopy groups and action of `pi_1`. So `BQ` and, for a `Q`-module `A` and `n >= 2`, the space `K(A,n+1)//Q` with its projection
to `BQ` and its zero section are values of `G` on truncated objects.

*Induction on `n`.* If `Y` is 1-truncated, then `Y = BQ`. If `Y` is `n`-truncated with `n >= 2` and `pi_n = A`, then `Y` is the pullback of
`Y_{n-1} -> K(A,n+1)//Q <- BQ`. All three are values of `G` on truncated objects, by Step 1 the maps are too, and `G` preserves pullbacks.

So for truncated `Y = G(C)` we have `O(Y) = C` by Step 1, and the unit `Y -> G O(Y)` is an equivalence, being a section of the equivalence `G(e)`.

## Step 3. The unit `Y -> G O(Y)` is an equivalence for all `Y`

The truncation `Y_n` arises from `Y` by attaching cells of dimension at least `n+2`, in countably many stages. Start from a fibrant polygraph for `O(Y)`, apply
(d) at each stage, and take the union; horns and the `D_j` are finite, so the union is fibrant with the same `pi_j` for `j <= n`. So `G O(Y) -> G O(Y_n)` is an
isomorphism on `pi_j` for `j <= n`. So is `Y -> Y_n`, and `Y_n -> G O(Y_n)` is an equivalence by Step 2. By naturality of the unit, `Y -> G O(Y)` is an isomorphism on
`pi_j` for `j <= n`. This holds for each `n`.

So `O` is fully faithful, and by (a) it is essentially surjective. This proves the theorem.

## What is really used, and a test

Only this case of universality enters: for truncated `C` and a point `x` of `C`, pullback along `x` commutes with the colimit `O G(C) = colim 1`. In topology this is
M. Mather's second cube theorem for the path fibration.

*Strict units.* There the four facts hold and the conjecture is false, so universality must fail. It fails visibly. Let `C` be the free strict
infinity-groupoid on one 2-cell with trivial boundary. With strict units `C = O(S^2) = K(Z,2)`, glued as `* <- O(S^1) -> *`. Pulled back along a point the pieces are
`O(S^1) <- O(S^1 x S^1) -> O(S^1)`, and they glue to `O(S^3)`, which has `pi_3 = Z`. The pullback of `C` itself is a point. The case that is really used fails for the
same `C`: there `O G(C) = O(CP^infinity)`, and its fibre over `C` has `pi_4 = Z`.

## References

[1] S. Henry, *Weak model categories in classical and constructive mathematics*, arXiv:1807.02650. [2] S. Henry, *Combinatorial and accessible weak model
categories*, arXiv:2005.02360. [3] D. Ara, F. Metayer, *The Brown-Golasinski model structure on strict infinity-groupoids revisited*, arXiv:1010.2599.
Related: D. Gepner, J. Kock, *Univalence in locally cartesian closed infinity-categories*, arXiv:1208.1749. Truncated spaces show that universal
colimits and generation by the terminal object do not suffice in general to give all spaces; here Step 2 excludes such cases.
