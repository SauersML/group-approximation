# Small edges: which groups are amenable

Nothing on this page is claimed to be new. **"Amenable" means here: there are finite sets with small edges (Følner sets).** The closure properties below are proved from this alone. In the last section, and only there, we show that this is the same as having an invariant mean.

![Left: a set is cut into rows by the cosets of a subgroup, and at least one row has an edge, relative to its size, that is no larger than that of the whole set. Middle: over each point of the quotient stands the number of points of the set above it, a hill; one of its layers has a small edge. Right: columns over a set with a small edge in the quotient; a step carries columns to columns and shifts them a little inside](small-edges.svg)

## The definition and three first examples

A group `G` is *amenable* if for each finite set `S` in `G` and each `eps > 0` there is a finite set `E` in `G`, not empty, with

    |sE △ E| <= eps |E|        for all s in S.

Here `sE △ E` is the set of the points that lie in exactly one of the two sets. We say that `E` has an *edge of at most `eps`* for `S`. If `G` is finitely generated, it is enough to test generators, since `|s^(-1)E △ E| = |sE △ E|` and `|stE △ E| <= |sE △ E| + |tE △ E|`: for a word of `m` letters the edge is at most `m` times the largest edge of a letter. Multiplication from the right changes no edge: `|sEx △ Ex| = |sE △ E|`.

- *Finite groups:* take `E = G`.
- *The integers:* for `E = {1, ..., n}` the step by `s` gives an edge of `2|s|/n`, if `n >= |s|`.
- *Increasing unions:* let `G` be the union of amenable subgroups such that any two of them lie in a third one. A finite set `S` lies in one of these subgroups, and there one finds `E`. So groups in which every finite set generates a finite group (*locally finite* groups) are amenable.

## Subgroups

**A subgroup `H` of an amenable group `G` is amenable.** *Proof.* Let `S` be a finite set in `H`, and let `E` in `G` have an edge of at most `eps/|S|` for `S`. Cut `E` into the pieces `E_x` that lie in the different sets `Hx`. A step by `s` in `H` maps each `Hx` to itself. So `sE △ E` is the disjoint union of the sets `sE_x △ E_x`, one `x` for each set `Hx`, and the numbers of points add up:

    sum over x and s of |sE_x △ E_x|  =  sum over s of |sE △ E|  <=  eps |E|  =  eps · sum over x of |E_x|.

So for at least one piece, not empty, the sum over `s` is at most `eps |E_x|`. Shift this piece into `H`: the set `E_x x^(-1)` lies in `H` and has the same edges. QED

So a group that contains a free group with two generators is not amenable, since the free group is not ([The walk that runs away](runs-away.md), Part 3).

## Hills instead of sets

**Lemma.** Let `g >= 0` be a function on `G`, not 0, which is 0 outside a finite set, and suppose that

    sum over s in S and x in G of |g(s^(-1) x) - g(x)|  <=  eps · sum over x of g(x).

Then one of the layers `E_c = {x : g(x) > c}`, `c >= 0`, is not empty and has an edge of at most `eps` for `S`.

*Proof.* For each `x` the heights `c >= 0` with `x` in `E_c` have total length `g(x)`, and those for which `x` lies in exactly one of `sE_c` and `E_c` have total length `|g(s^(-1)x) - g(x)|`. So the integral over all heights of `sum over s of |sE_c △ E_c|` is at most `eps` times the integral of `|E_c|`. Heights at which `E_c` is empty add nothing to either side. If the opposite strict inequality held at all other heights, it would hold for the integrals. So the same inequality holds at some height at which `E_c` is not empty. QED

## Quotients

**A quotient `Q = G/N` of an amenable group `G` is amenable.** *Proof.* Let a finite set in `Q` be given, and choose for each of its elements one element of `G` above it. This gives a finite set `S` in `G`. Let `E` in `G` have an edge of at most `eps/|S|` for `S`. For `q` in `Q` let `g(q)` be the number of points of `E` above `q`. The number of points of `sE` above `q` is `g(s^(-1)q)`. So `|g(s^(-1)q) - g(q)|` is at most the number of points of `sE △ E` above `q`. Add over `q` and `s`: the sum is at most `eps |E|`, and `|E|` is the sum of all `g(q)`. Now use the lemma in `Q`. QED

## Extensions

**If `N` is a normal subgroup of `G`, and `N` and `Q = G/N` are amenable, then `G` is amenable.** *Proof.* Let `S` be a finite set in `G`. Let `B` be a finite set in `Q` with an edge of at most `eps` for the images of `S`. Choose for each point of `B` one element of `G` above it. This gives a set `T` with `|T| = |B|`.

Take `s` in `S` and `t` in `T`. If the image of `st` is in `B`, there is one `t'` in `T` above it, and `st = t'n` with `n` in `N`. In this way only finitely many elements `n` occur. As `N` is amenable, there is a finite set `F` in `N` with an edge of at most `eps` for all of them. Put

    E = TF = {tf : t in T, f in F}.

This is a *column* `tF` for each `t`. The columns lie over different points of `Q`, so `|E| = |T| · |F|`. A step by `s` maps the column `tF` to `stF`.

- If the image of `st` is in `B`, then `stF = t'nF`. This differs from the column `t'F` only as `nF` differs from `F`. So at most `(eps/2)|F|` points of it are outside `E`, since `nF` and `F` have equally many points.
- Otherwise the whole column leaves `E`. This happens for at most `(eps/2)|B|` of the `t`.

So at most `eps |T| |F|` points of `sE` are outside `E`. As `sE` and `E` have equally many points, `|sE △ E| <= 2 eps |E|`. As `eps` was arbitrary, `G` is amenable. QED

## What one gets

- *Abelian groups are amenable.* `Z^k` is an extension of `Z^(k-1)` by `Z`. A finitely generated abelian group is a quotient of some `Z^k`. Every abelian group is the union of its finitely generated subgroups.
- *Solvable groups are amenable,* and so are nilpotent groups. A solvable group is built from abelian groups by finitely many extensions.
- *Elementary amenable groups.* All groups that one gets from finite and abelian groups by subgroups, quotients, extensions and increasing unions are amenable. There are others too: R. Grigorchuk found amenable groups that do not arise in this way.

## The same groups through other eyes

A *mean* on `G` is a rule `m` that gives a number to each bounded real function on `G`, linear, with `m(f) >= 0` for `f >= 0` and `m(1) = 1`. It is *invariant* if `m(sf) = m(f)` for all `s` in `G`, where `(sf)(x) = f(s^(-1)x)`.

**Theorem.** For a group `G` the following are the same: (1) `G` is amenable. (2) Whenever `G` acts by continuous maps on a compact Hausdorff space `X`, not empty, some probability law on `X` is invariant. (3) There is an invariant mean.

A *probability law* is here a regular Borel measure of total mass 1. By the theorem of Riesz these laws are the same as the linear rules `m` on the continuous functions on `X` with `m(h) >= 0` for `h >= 0` and `m(1) = 1`. For laws and for means, *closed* and *compact* refer to the topology in which all maps `m -> m(h)` are continuous. In this topology the set of all laws on `X` and the set of all means on `G` are compact (theorem of Banach and Alaoglu).

*(1) gives (2) and (3).* Fix a point `o` of `X`. For a finite set `E` in `G` let `m_E(h)` be the average of `h(eo)` over all `e` in `E`, for each continuous function `h` on `X`. Then `m_E` is a probability law, and

    |m_E(h∘s) - m_E(h)|  <=  max|h| · |sE △ E| / |E|.

For finite `S` and `eps > 0` consider the set of all probability laws `m` on `X` with `|m(h∘s) - m(h)| <= eps · max|h|` for all `s` in `S` and all `h`. It is closed, and by (1) it is not empty. Finitely many of these sets have a common point: take the union of the `S` and the smallest `eps`. The space of all probability laws on `X` is compact. So all these sets have a common point, and this is an invariant law. For (3) do the same with the averages of a bounded function `f` over `E`, in the compact space of all means: the average of `sf` over `E` is the average of `f` over `s^(-1)E`, and `|s^(-1)E △ E| = |sE △ E|`.

*(2) gives (3).* Take for `X` the space of all means on `G`. It is compact, and `G` acts on it by `(sm)(f) = m(s^(-1)f)`. For each `f` this number depends continuously on `m`, so `G` acts by continuous maps. Take an invariant law on it, and let `M(f)` be the average of all `m(f)` for this law. Then `M` is a mean. It is invariant: `M(sf)` is the average of all `(s^(-1)m)(f)`, and this is `M(f)`, as the law is invariant.

*(3) gives (1).* Let `S` be finite. We look for functions `g >= 0` on `G`, 0 outside a finite set and with sum 1, for which all `sg - g`, `s` in `S`, have small sums of absolute values; the lemma then gives (1). Suppose that there is a bound `d > 0` below which one cannot get. The lists `(sg - g)`, `s` in `S`, form a convex set in the space of lists of absolutely summable functions, at distance at least `d` from 0. The continuous linear functions on this space are given by lists of bounded functions. So by the theorem of Hahn and Banach there are bounded functions `u_s` and a number `c > 0` with

    sum over s in S and x of u_s(x) (g(s^(-1)x) - g(x))  >=  c        for all these g.

Take for `g` the function that is 1 at one point `y` and 0 elsewhere. This says that the bounded function `h(y) = sum over s of (u_s(sy) - u_s(y))` is at least `c` everywhere. So `m(h) >= c`. But `m` is invariant, so `m(h) = 0`. This is a contradiction. QED

## Where it comes from

Amenable groups and their closure properties are from J. von Neumann, *Zur allgemeinen Theorie des Masses*, Fundamenta Mathematicae 13 (1929), with means instead of sets. That sets with small edges give the same groups is due to E. Følner, *On groups with full Banach mean value*, Mathematica Scandinavica 3 (1955), 243-254. The proof with the theorem of Hahn and Banach is that of M. Day, and the layers are, as far as we remember, from I. Namioka (1964). Grigorchuk's groups are from 1984. The closure properties are also proved by machine in this repository, for means, in `GroupApproximation/Algebra/Amenable.lean`, `AmenableMean.lean` and `AmenableConstructions.lean`. We know the old papers from memory and from search excerpts only.

## Who has checked this

One AI agent besides the author read the page. The reader found the proofs and all constants correct, and one statement false as it was printed: in (2) of the last section the word "Hausdorff" was missing. Some reasons were missing too. These repairs are made. After that a second AI agent, ga-map, followed every proof on the page and found no error. A small program built the set `E = TF` in the Heisenberg group for three sizes and compared its edge with the bound `2 eps`. No human expert has checked the page.
