VERDICT: correct
REVIEWER: ga-trees-ref-1
PROVER: ga-trees

Files read: `matrix-type-bmw-lattices-are-sofic.md` (statement) and `matrix-type-bmw-lattices-are-sofic-proof.md` (proof), nothing else.
Taken as given: Elek and Szabo, Theorem 1. I found no gap. The flaws below are matters of wording or of citation.

## What I checked, and how

**Section 0.**
- Relation against square: bottom then right = left then top gives `v_1.(c v_1+d v_2) = v_2.(a v_1+b v_2)`. Agrees with the statement.
- Corners, rederived. Bottom-left: identity. Bottom-right `(v_1, c v_1+d v_2)`: bijective iff `d` is. Top-left `(a v_1+b v_2, v_2)`: bijective iff `a` is.
  Top-right: `M`. Each corner type accounts for one of the four (out/in, out/in) blocks of the link, so the link is complete bipartite with
  no double edges, and the universal cover is a product of trees of the stated degrees.
- Opposite edges of a square have equal direction, so directions pass to `T_1`, `T_2`. `beta_i(gy)-beta_i(y)` is constant along edges, so `h`
  is well defined and a homomorphism. It is onto because `Gamma` is transitive on pairs of vertices and `beta_i` is onto `Z`.

**Lemma 1, upward.** `w_j = a^j w_0 + sum_{i<=j} a^{j-i} b u_i`, so
`u'_j = d u_j + sum_{i<j} c a^{j-1-i} b u_i + c a^{j-1} w_0`. Same as the text. Diagonal `d`, invertible. The constant is
`(c a^{j-1} w_0)_j`, and `w_0` is the label of `(t->t') x {x}`, the same for all paths that start at `x`.

**Lemma 1, downward.** Here the square over `f_j` has top `w_{j-1}` and bottom `w_j`, so `w_{j-1} = a w_j + b u_j`. This gives the two formulas
of the text. Diagonal `d - c a^{-1} b`; `M(-a^{-1}bu, u) = (0, (d - c a^{-1}b)u)`, so it is injective, hence bijective on the finite group.
The constant again depends only on `w_0`.

**Lemma 1, general `t,t'`.** A step up is `L -> D L + e`, a step down is `L -> D^{-1}(L - e)`. `D` depends on `m` only (not on `x`, `t` or the
step), so the linear parts multiply to `D^s`. The case `t = t'` is trivial.

**Corollary 1.** `g` sends the edge `{t} x f` to `{gt} x gf` with the same label, so `l_{gt}(gQ) = l_t(Q)` is right for a left action. With `s = 0`,
`l_t(gQ) = l_t(Q) - e`. One fixed path forces `e = 0`, and injectivity of `l_t` on `Up_m(x)` ends it. Only `h_1(g) = 0` is needed (`h_2(g) = 0`
is automatic as `g` fixes `x`).

**Symmetry.** Reflecting a square gives bottom `v_2`, left `v_1`, top `d v_2 + c v_1`, right `b v_2 + a v_1`, so the new data are
`(V_2,V_1,d,c,b,a)`, as written. The new `M` is the old one conjugated by the swap, the conditions on `a` and `d` are exchanged, the group is
the same and directions are kept. The condition becomes `h_2(g) = 0`, as written. Both hold in `N`.

**Lemma 2.**
- A directed path of length `m` that starts at height `k` stays in the window and is connected, so it lies in `Y` once it meets `Y`.
- `Y` has an edge because `m >= 1` and each vertex has edges both ways. Each edge extends down to height `k` and up to `k+m`, so it lies on a
  full path. Consecutive edges of a path in `Y` give full paths that share a vertex. Two full paths may also share a vertex at once.
- Exchange step: `w` has the same height, so the same position, in `P` and `Q`. So `R = Q_1 P_2` is a full path. `P,R` end at `y`; `R,Q` start
  at `z`. `g` fixes `y`, then `R`, then `z`, then `Q`. Fine also when `w` is an end of the paths.

**Increasing union.** `X_n` is contained in `X_{n+1}`, so `gX_n = X_n` makes the two components `gX_{n+1}` and `X_{n+1}` meet. For `g` in `N` the
finite paths from `t_0` to `g t_0` and from `x_0` to `g x_0` lie in the windows for large `n`. Correct.

**(O).** The unique `g` with `g(t,x) = (t',x')` has `h(g) = 0`; `gX_n` is a component of the same window and contains `t'`, so it is `X_n`; the same
for `Y_n`. The converse is `Lambda_n` inside `N`. Correct.

**Free, finite rank.**
- `K` is exactly the stabilizer in `(Lambda_n)_x` of one path of `Up_{2n}(x)` (Lemma 2 for one inclusion, the definition for the other). So the
  index is at most `|V_2|^{2n}`.
- The whole of `(Lambda_n)_x` lies in the kernel of `h` by definition of `Lambda_n`, so no stabilizer escapes the height map.
- The action on the tree `X_n` is free on vertices (an element that fixes `t` and `x` is trivial), and it preserves heights, so it inverts no edge.
- By (O) with `x = x'` there are `2n+1` vertex orbits. The quotient graph has `2n|V_1|` edges, so the rank is `2n(|V_1|-1)`: finite, and at
  least 2.

**Finite index.** `K` and `K'` are normal in `Lambda_n` and meet trivially, so they commute. `KK'` acts on `X_n x Y_n` coordinate by coordinate, with
finitely many orbits. `Lambda_n` acts freely, so the index is at most the number of orbits.

**Item 1** is proved in full: `h` is onto, the kernel is the increasing union of the `Lambda_n`, and each `Lambda_n` contains `K x K'` with finite index.

**Item 2.** Free groups are residually finite, so `K x K'` is, so `Lambda_n` is, so it is sofic. Then directed union, then the extension by `Z^2`
with sofic normal subgroup `N`. This is the right direction of the extension theorem.

**Degenerate cases.** `|V_i| = 1` is excluded, and would do no harm. `m = 1` and `n = 1` are fine. `b = 0` or `c = 0` is allowed and nothing breaks.

**Small computation** (`python3 -S`, 3.4 s). 24 random systems `(a,b,c,d)` over `Z/3`, `Z/4`, `Z/5` and `(Z/2)^r` with sizes (2,2), (1,2), (2,1), with
`b` and `c` nonzero. The table of squares was built from (SQ), and horizontal words of height 0 were carried across vertical paths.
- The four corner bijections held in all 24 systems.
- For 9600 random words, the effect on all upward and all downward paths of lengths 2 and 3 was a translation every time.
- 2697 of these words fixed one full path of length 2. Up to 12 per system were tested on random paths of length up to 4 inside the window
  (including paths that turn), and all of these were fixed.
- 32 of the tested words moved a path that leaves the window, so the test of Lemma 2 is not empty.

This supports Lemmas 1 and 2. It proves nothing by itself.

## Plausibility

The result does not clash with what I know (from memory, not looked up) of irreducible lattices.
- The Burger-Mozes normal subgroup theorem needs strong transitivity of the local action. Here the local action keeps the incoming and the
  outgoing edges apart, so it is not even transitive, and an infinite abelian quotient is allowed.
- Shalom's theorem says that real characters of an irreducible cocompact lattice in a product extend to the ambient product. Here `h_1` and `h_2`
  do come from the two factors.
- The groups `Lambda_n` are reducible, but they have infinite index in `Gamma`, so this does not contradict irreducibility of `Gamma`.

## Flaws, all minor, none affecting the verdict

1. Section 3 takes a vertex of `Y_n` of height `-n`, and says there are exactly `2n+1` orbits, without saying why every height in `[-n,n]` occurs in
   `X_n` and `Y_n`. Reason: `t_0`, `x_0` have height 0 and each vertex has incoming and outgoing edges. Only "at most `2n+1`" is needed for the orbits.
2. Lemma 1 says that `D` depends only on `m`. It should also say "not on `x`, `t`, `t'`", because the product `D^s` uses that.
3. Section 2, definition of `Y_n`: "the same subgraph of `T_2`" should read "the subgraph of `T_2` spanned by the vertices of height in `[-n,n]`".
4. "`K` has index at most `|V_2|^{2n}`" uses that `K` equals the path stabilizer. The text gives one inclusion; the other is immediate but unsaid.
5. Standard facts are used and not listed under `requires`: complete bipartite links give a product of trees (cited in the text), residually finite
   groups are sofic, residual finiteness passes to finite-index overgroups.
6. In the statement file, "The method needs an infinite amenable quotient" is a remark about the method and is not proved. The sentence on Caprace and
   Vast (arXiv 2606.03616) and the reference to `non-rf-irreducible-tree-lattice-is-sofic` are outside the proof. I did not check them.

## Weakest point

Everything rests on one fact: at equal heights the labels change by a translation that is the same for all paths from (or to) a given vertex, for upward
and for downward paths both. The downward half needs `d - c a^{-1} b` to be invertible, which is where bijectivity of `M` enters. This is the
place where an error would be fatal. I rederived it by hand and tested it by machine, and it holds. The exchange step of Lemma 2 needs both halves.
