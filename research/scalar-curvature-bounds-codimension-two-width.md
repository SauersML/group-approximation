---
rg: 2
id: scalar-curvature-bounds-codimension-two-width
kind: claim
title: Complete n-manifolds with scalar curvature at least one map to a space of dimension n - 2 with uniformly bounded fibres (OpenAI)
distinct_from:
  positive-scalar-curvature-is-inessential: that says that the fundamental class dies rationally in the homology of the group; this gives a map to a space of dimension n - 2 with small fibres.
  scalar-curvature-bounds-simplicial-volume: that is an integral inequality with simplicial volume; this is a bound on the width.
---

**ESTABLISHED (literature import)** by `scalar-curvature-bounds-codimension-two-width-citation`. The result is OpenAI's, not ours.

All manifolds here are connected and smooth, without boundary. `Delta` is the Laplacian (divergence of the gradient), and an inequality
`-4 Delta + Scal >= c` is meant for quadratic forms on compactly supported functions. It holds whenever `Scal >= c` at every point.

1. For every `n >= 4` there is a constant `C_n` such that every complete Riemannian `n`-manifold with `-4 Delta + Scal >= 1` has a
   continuous map to a simplicial complex of dimension at most `n - 2` all of whose fibres have diameter at most `C_n`.
2. For `n = 3` the same holds with a complex of dimension at most one: if `-4 Delta + Scal >= c > 0`, the fibres have diameter at most
   `500 / sqrt(c)`.
3. Let `M` be a closed `n`-manifold with positive scalar curvature, `n >= 2`. Then its universal cover has a continuous map to a simplicial
   complex of dimension at most `n - 2` with uniformly bounded fibres (macroscopic dimension at most `n - 2`).

A fibre means the whole inverse image of a point, with all its components, and diameters are taken in the given metric.

**What it gives us.**

This is Gromov's conjecture that positive scalar curvature takes away two dimensions at large scale. In dimension three it can be read off in
the group, with a short proof.

*The fundamental group of a closed three-manifold `M` with positive scalar curvature is virtually free* (known; short proof here). Let `X` be the
universal cover. By part 3 there is a map `f` from `X` to a graph with fibres of diameter at most `C`. Since `X` is simply connected, `f`
lifts to the universal cover of the graph, which is a tree `T`, and the fibres only become smaller; write `f` again for the lifted map. Let `m` be the midpoint of a shortest
path from `x` to `y`. Let `q` be the point of the arc from `f(x)` to `f(y)` in `T` that is nearest to `f(m)`. Both halves of the shortest path meet the
fibre over `q`, so `m` lies between two points of this fibre, and its distance to one of them is at most `C/2`. Every path from `x` to `y` meets the same
fibre, so it comes within `3C/2` of `m`. By Manning's bottleneck criterion `X` is quasi-isometric to a tree. The group acts on `X` properly
and cocompactly, so it is finitely generated and quasi-isometric to a tree, and such groups are virtually free (Stallings, Dunwoody).

By a corollary in the first paper, which uses an argument of Gromov, no closed aspherical manifold of dimension at least four has
positive scalar curvature; the page `positive-scalar-curvature-is-inessential` has this in all dimensions.

**What it does not say.** The introductions give no explicit value of `C_n` for `n >= 4`. Part 3 gives a bound for each manifold and is not a statement about
Lipschitz maps, which is a different notion of macroscopic dimension.

Source: OpenAI, *Positive scalar curvature and uniform codimension-two width*, 23 September 2026, https://github.com/openai/math/tree/main/preprints/Positive-scalar-curvature-and-uniform-codimension-two-width-September-23-2026

Source: OpenAI, *Spectral scalar curvature and uniform Urysohn width*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Spectral-scalar-curvature-and-uniform-Urysohn-width-October-5-2026

Source: OpenAI, *Spectral scalar curvature and Urysohn width in dimension three*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Spectral-scalar-curvature-and-Urysohn-width-in-dimension-three-October-5-2026
