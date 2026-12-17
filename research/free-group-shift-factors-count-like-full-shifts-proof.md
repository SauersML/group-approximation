---
rg: 2
id: free-group-shift-factors-count-like-full-shifts-proof
kind: route
title: A local rule projects almost-colourings to true colourings, so the exact count gives every sofic entropy
target: free-group-shift-factors-count-like-full-shifts
requires:
  - direct-factors-of-full-shifts-over-free-groups
---
For a finite `G`-set `V` let `X(V)` be the set of equivariant maps `V -> X`, that is, of the colourings of `V` that obey the local rules of `X`, and `N(V) = |X(V)|`. By `direct-factors-of-full-shifts-over-free-groups`, `N(V) = b^|V|`. The homeomorphism gives a bijection `A^V = X(V) x X'(V)`.

**Sofic entropy.** For a free group every sofic approximation can be changed, for each group element at `o(n)` points, into a sequence of true `G`-sets as above. A fixed point of `X'` embeds `X` in `A^G`, and then `X` is the set of points fixed by a local rule `A^G -> X`. We take "`x` is fixed by it" as the rules of `X`. The same rule projects `A^V` onto `X(V)` and fixes `X(V)`. A colouring of `V` that obeys the rules of `X` except at `dn` points is moved by it into `X(V)` with at most `const dn` changes. So the number of
such colourings, up to small Hamming distance, is at most `N(V) exp(o(n))` as `d -> 0`: the topological sofic entropy is at most `log b`. The image of a uniform `a` in `A^V` is uniform on `X(V)`, and by locality its statistics are close to those of the measure on `X` with probability tending to 1. So the measure entropy is at least `log b`. The measure entropy is at most the topological one. []
