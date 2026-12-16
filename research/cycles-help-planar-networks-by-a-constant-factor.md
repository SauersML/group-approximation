---
rg: 2
id: cycles-help-planar-networks-by-a-constant-factor
kind: claim
title: "In a finite planar graph the share of the places that see a d-regular tree up to distance r is at most 900 (d-1)^(-r), and in every minor-closed family except the family of all graphs it is at most C (d-1)^(-r); finite trees reach (d-1)^(-r), so cycles help only by a constant factor"
distinct_from:
  small-separators-pretend-no-better-than-pieces: "That has the bound for planar graphs with an additional factor r^(1+1/(d-1)), and for general families only the exponential rate. Here the additional power of r is removed, for all minor-closed families."
---

**Setting.** Let `d >= 3`. In a finite graph `X` a place is *deceived up to `r`* if its ball of radius `r`, with all edges between its places, is isomorphic to the ball of radius `r` in the tree with `d` neighbours at each place, with the place in the middle. Let `A_r(X)` be the set of these places. All graphs are simple.

**Theorem 1.** For each finite planar graph `X` and each `r >= 1`

    |A_r(X)| / |X|  <=  150 (d-1)^(-(r-1)),      and also      |A_r(X)| / |X|  <=  900 (d-1)^(-r).

**Theorem 2.** Let `W` be a family of finite graphs that is closed under minors and is not the family of all graphs. Then there is a number `C`, which depends only on `W`, such that for all `d >= 3`, all `X` in `W` and all `r >= 1`

    |A_r(X)| / |X|  <=  C (d-1)^(-r).

Finite trees reach every share below `(d-1)^(-r)`, and no higher one (`small-separators-pretend-no-better-than-pieces`, Theorem 1). So in each such family that contains all finite trees the best share is `(d-1)^(-r)` up to a constant factor.

**In words.** Large networks without short cycles look like a tree from every place. In a planar network, or in one that is drawn on a fixed surface or lacks a fixed minor, cycles can help a little: up to `r = 2` nearly each place of a large hexagonal grid is deceived for `d = 3`, where trees reach only 1/4. The theorem says that the help is limited to a constant factor, however large `r` is.

**Known before.** That a graph without a fixed minor has at most `K` times as many edges as places is due to W. Mader (1967). That large girth together with a forbidden minor leaves hardly more edges than places is well known (C. Thomassen and others). We found no statement about the share of tree-like places; see the searches named in `small-separators-pretend-no-better-than-pieces`; one more search on 16 December 2026 gave nothing nearer. This is not a claim of priority.

**Not covered.** The best constant; whether the best share times `(d-1)^r` has a limit; other homogeneous networks in place of the tree.

Proof in `cycles-help-planar-networks-by-a-constant-factor-proof`. One independent AI reader checked every step by hand and found the proof correct; two sentences on what is taken over were made more exact afterwards. That `C` does not depend on `d`, and the bound with 900, are due to this reader ([review](../research-reviews/cycles-help-planar-networks-by-a-constant-factor-proof.md)). No human expert has checked it.
