---
rg: 2
id: shifts-with-moving-alphabet-have-poulsen-measures
kind: claim
title: "If the letters allowed at time g depend on where g moves a point of a uniquely ergodic system of an amenable group, the shift has one invariant measure or the Poulsen simplex of them"
---

**ESTABLISHED (2026-12-16)** by `shifts-with-moving-alphabet-have-poulsen-measures-pf`.

**Setting.** Let `G` be a countably infinite amenable group. Let `W` be a compact metrizable space with a free continuous action of `G`,
and let `K` be a compact metrizable space, the alphabet. Let `D` be a closed subset of `W × K` such that `D(w) = {k : (w,k) ∈ D}` is not empty
for any `w`. The *shift with moving alphabet* is

    X_D = { (w, y) ∈ W × K^G : y_g ∈ D(gw) for all g ∈ G },     h(w, y) = (hw, (y_gh)_g).

So the point `w` decides which letters are allowed at each place, and nothing else is asked of `y`.

**Theorem.** Let `m` be an ergodic invariant probability measure on `W`, and let `M_m` be the set of invariant probability measures on
`X_D` that project to `m`.

1. The ergodic measures are dense in `M_m` in the weak\* topology.
2. If `D(w)` is a single point for `m`-almost every `w`, then `M_m` is a single point. Otherwise `M_m` is the Poulsen simplex, the only
   metrizable Choquet simplex with more than one point whose extreme points are dense.
3. Let `m` be the only invariant probability measure on `W`. Then the set of all invariant probability measures of `X_D`, and of every
   factor of `X_D`, is a single point or the Poulsen simplex.

**Corollary (nested blocks).** Let `l_1 | l_2 | ...` be integers that tend to infinity. For each `n` let `D_n,j` (`j` in `Z/l_n`) be non-empty closed
subsets of `K`, such that `D_n+1,j` lies in `D_n,i` whenever `j` reduces to `i`. Let `X` be the set of all `x` in `K^Z` such that for each `n` there is
a phase `p` in `Z/l_n` with `x_k ∈ D_n,p+k` for all `k`. Then the shift on `X` has one invariant probability measure, or its invariant measures
form the Poulsen simplex. The second case holds if and only if the share of the `j` in `Z/l_n` for which `D_n,j` has diameter at least `ε` stays away
from zero as `n` grows, for some `ε > 0`.

This covers the minimal subshifts of Giol and Kerr (*Subshifts and perforation*, J. Reine Angew. Math. 639, 2010), in both of their sections. There
`D_n,j` is, up to a small interval that keeps the time, either the whole space `Y` or a point, and it is `Y` for a share of more than `d > 0` of the
places.

**What this is good for.** The systems of Giol and Kerr can have large mean dimension, and they are minimal. They look as if they were built with great
care, but from the side of invariant measures they are all the same. This is the one step that was missing for a question on
C\*-algebras, see `giol-kerr-and-villadsen-share-one-tracial-completion`. The other steps are in print. In particular Elliott and Niu ([arXiv 2611.40364](https://arxiv.org/abs/2611.40364), Remark 8.9)
identify the tracial completion for a system of Giol and Kerr with that of an AF algebra with the same trace simplex, without saying which simplex it is.

**What was known.** For the full shift over an amenable group, and more generally over any group without property (T), density of the ergodic measures
is classical (Parthasarathy; Glasner and Weiss). For finite alphabets that do not move, density over a fixed ergodic measure `m` follows from a theorem of
Downarowicz, Thouvenot and Weiss ([arXiv 2601.02939](https://arxiv.org/abs/2601.02939), Theorem 1.3). They show more: for each possible `c > 0` the measures that are Bernoulli
relative to `m` with relative entropy `c` are generic among those with relative entropy at least `c`. For the moving alphabets `{0}` and `{0,1}` over a uniquely
ergodic subshift of the integers, part 3 is a theorem of Kułaga-Przymus, Lemańczyk and Weiss on hereditary subshifts
([arXiv 1507.00714](https://arxiv.org/abs/1507.00714), Corollaries 1 and 3). It contains the square-free subshift, which is a case of the corollary on nested blocks. Elliott, Li and Niu ([arXiv 2209.10649](https://arxiv.org/abs/2209.10649), Remark 4.7) compare the systems of Giol and Kerr with the full
shift. We found no earlier statement for general `D` and `K`, for other amenable groups in this setting, or for the systems of Giol and Kerr.

**A question.** Which simplices are the invariant measures of a minimal homeomorphism with positive mean dimension? Not all: Bauer simplices are
excluded (Elliott and Niu, [arXiv 2406.09748](https://arxiv.org/abs/2406.09748), Theorem 4.6; for boundaries of finite dimension also Kerr, Kopsacheilis and Petrakos,
[arXiv 2404.04634](https://arxiv.org/abs/2404.04634)). We have not searched for this question.
