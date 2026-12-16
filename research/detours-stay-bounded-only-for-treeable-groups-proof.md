---
rg: 2
id: detours-stay-bounded-only-for-treeable-groups-proof
kind: route
title: Tight labellings of a group by detours have invariant limits, a broken 2-cell is seen by finitely many labels, and every subset of a free group carries a natural tree
target: detours-stay-bounded-only-for-treeable-groups
requires:
  - amenable-kernels-keep-tree-defect-zero
  - broken-2-cells-at-least-second-l2-betti-number
  - defect-zero-does-not-imply-approximately-treeable
  - commuting-directions-force-long-detours
---

Let `F = F(S)` with `S` finite, and `q : F -> G`. Words are read from right to left. A rerouting over a free action of `G` on `(X, mu)` is a measurable map `a : F x X -> F` with `a(uv, x) = a(u, vx) a(v, x)` and `q(a(u, x)) = q(u)`. As `F` is free on `S`, it is given by the maps `a(s, .)` with `s` in `S`, and these can be any measurable maps with `q(a(s, x)) = s`.

## 1. A tree on every subset of a free group

**Lemma.** For every nonempty subset `D` of `F` there is a tree `T(D)` with vertex set `D`, such that `T(Du) = T(D)u` for all `u` in `F`. Whether `d` and `d'` are joined in `T(D)` depends on `D` in a Borel way.

*Proof.* Let `C` be the Cayley tree of `F` with the edges `{v, sv}`. Fix an order on the finite set of the letters and their inverses. If `v` is not in `D`, let `n(v) = sv` for the first letter or inverse `s` such that `sv` is closer to `D` than `v`. Starting at `v` and applying `n` again and again we get to a point of `D`. The *cell* of `d` in `D` is the set of all `v` that end at `d`. It contains with `v` the path from `v` to
`d`, so it is connected. The cells are disjoint and cover `C`. Contract each cell to a point. The result is a tree with vertex set `D`. Right translation by `u` is an automorphism of `C` that keeps the letters on the edges, so it carries the construction for `D` to that for `Du`. The cell of `v` depends only on a finite ball around `v`, so everything is Borel. (Such trees are the usual way to show that subrelations of treeable relations are treeable; see Gaboriau, and Jackson, Kechris and Louveau.) QED

## 2. Labellings and their limits

Let `D_s` be the set of all words in `F` with value `s` in `G`, and `D_s* = D_s + {*}` its one-point compactification, where `D_s` is discrete. Let `L*` be the product of the spaces `D_s*` over all pairs `(g, s)` in `G x S`. It is compact and metrizable. The group `G` acts on it by homeomorphisms, `(hp)(g, s) = p(gh, s)`.

For `p` in `L*` let `C(p)` be the graph with vertex set `G` and an edge from `g` to `sg` with label `p(g, s)` for each pair with `p(g, s)` different from `*`. If it is run through backwards, the label is inverted. For a path in `C(p)` let its *value* be the product of the labels, the first one on the right. The value of a path from `g` to `hg` is a word with value `h` in `G`. For a word `w` let `A(w, p)` be the value of the path
from 1 that spells `w`, if this path lies in `C(p)`; otherwise it is not defined.

A rerouting `a` over `X` gives the equivariant map `x -> p_x` with `p_x(g, s) = a(s, gx)`. Here `*` does not occur, and `A(w, p_x) = a(w, x)`. The image of `mu` is an invariant probability measure on `L*`.

Let `a_n` be reroutings and `m_n` their measures on `L*`. After passing to a subsequence they converge weakly to an invariant probability measure `m`. We use two facts.

1. *Few labels are lost.* Let `m_n{|p(1, s)| > l} < c` for all `n`. The set of all `p` such that `p(1, s)` is a word of length at most `l` is open and closed, because there are finitely many such words. So `m{p(1, s) = *} <= c`.
2. *Broken 2-cells pass to the limit.* Let `w` be a word in `ker q`. The set of all `p` for which `A(w, p)` is defined and different from 1 is a countable union of sets on which finitely many coordinates have given values in the sets `D_s`. Each of these is open and closed. So `m` of the whole set is at most the lower limit of the `m_n` of it. If `m{p(g, s) = *} = 0` for all `g` and `s`, the same holds for the set where `A(w, p) = 1`. So
   in this case `m{A(w, .) is not 1}` is the limit of `m_n{A(w, .) is not 1}`.

## 3. Statement 1

If the detours are tight, then by fact 1, for every `c > 0`, `m{p(1, s) = *} <= c`; so this measure is 0, and by invariance it is 0 for all coordinates `(g, s)`. Take a free action of `G` on `(Y, nu)`. On `X = L* x Y` with the product measure `G` acts freely, and `a(w, (p, y)) = A(w, p)` is a rerouting. Sum fact 2 over the relators: it has exactly `d` broken 2-cells.

## 4. Forests from labellings

**Lemma.** Let `m` be an invariant probability measure on `L*` such that for every `w` in `ker q` and almost all `p`: if `A(w, p)` is defined, it is 1. Let `G` act freely on `(Y, nu)`. Then there is a measurable forest in the orbit relation of `G` on `L* x Y` such that `(p, y)` and `(sp, sy)` are in the same component whenever `p(1, s)` is not `*`.

*Proof.* By invariance, for almost all `p` every closed path in `C(p)` has value 1, from every vertex. Let `K(p)` be the set of vertices in the component of 1 in `C(p)`. For `g` in `K(p)` let `b(p, g)` be the value of a path from 1 to `g`; it does not depend on the path. It has the value `g` in `G`, so `g -> b(p, g)` is injective. Let `D(p)` be its image in `F`. It contains `b(p, 1) = 1`.

For `h` in `K(p)` the graph `C(hp)` is the image of `C(p)` under `g -> gh^(-1)`, with the same labels. So `K(hp) = K(p) h^(-1)`, and

    (1)  b(hp, gh^(-1)) = b(p, g) b(p, h)^(-1),        D(hp) = D(p) b(p, h)^(-1).

Join `(p, y)` and `(gp, gy)` if `g` is in `K(p)` and `1` and `b(p, g)` are joined in `T(D(p))`. By (1) and the first lemma this does not depend on which of the two points we start from, and on the points `(gp, gy)` with `g` in `K(p)` we get a copy of the tree `T(D(p))`. If `p(1, s)` is not `*`, then `s` is in `K(p)`. QED

## 5. Statement 2

Let the detours be tight, and let the errors tend to 0. As in Section 3 no coordinate is `*`, and by fact 2 `A(w, p) = 1` for all `w` in `ker q` and almost all `p`. In the forest of Section 4 `x` and `sx` are always in the same component, so each orbit is one tree. So `G` is treeable.

Let `G` be treeable, and take a free action with a treeing of its orbit relation. We label every oriented edge of the treeing from `y` to `gy` by a word over `g`, such that the reversed edge has the inverse word: orient the edges in a measurable way, choose for each `g` a word over `g`, use it in the chosen direction, and its inverse in the other one. Let `a(s, x)` be the product of these words along the path in the tree from `x` to
`sx`. For `w` in `ker q` the word `a(w, x)` is the product along a closed path in a tree, so it is 1. The constant sequence `a, a, ...` has tight detours.

## 6. Statement 3

Let `c > 0`, and let `l` be as in the assumption. Take increasing finite sets `W_n` with union `ker q`, numbers `e_n` that tend to 0, and reroutings `a_n` for them. By fact 2 the limit `m` satisfies the assumption of the lemma in Section 4. By fact 1 `m{p(1, s) = *} <= c` for `s` in `S`. So there are a free action of `G` and a forest in its orbit relation such that `x` and `sx` are in one component with probability at least `1 - c`,
for each `s` in `S`.

The product of these actions for `c = 1/2, 1/3, ...` is one free action, and the forests can be lifted to it, because its projections are equivariant maps between free actions. Let `H` be a finite subset of `G`, and write its elements as words of length at most `k` in `S`. Then `x` and `hx` are in one component with probability at least `1 - kc`, for `h` in `H`. So `G` is approximately treeable.

## 7. The examples

*The semidirect product of `Z^2` with `SL_2(Z)`.* It is not approximately treeable (`defect-zero-does-not-imply-approximately-treeable`). So the assumption of 3 fails: there is a `c > 0` such that for every `l` there are a finite subset `W` of `ker q` and `e > 0` such that for every rerouting with errors less than `e` on `W` we have `mu{x : |a(s, x)| > l} >= c` for some `s` in `S`. Each `w` in `W` is a product of finitely many conjugates of relators
and their inverses. So its error is at most a multiple of the number of broken 2-cells.

*A free group of rank two times `Z`.* It is approximately treeable (Goldbring, Seward and Tucker-Drob), because it has a free normal subgroup with amenable quotient. It is not treeable (Pemantle and Peres). By `commuting-directions-force-long-detours`, in every rerouting with a small share `e` of broken 2-cells, for a fixed share of all points some generator has a detour longer than `l`, for every `l` up to a constant times `1/e`. So for one of the three generators the share is at least a third of this fixed share. So the
assumption of 3 fails for it, although it is approximately treeable. QED
