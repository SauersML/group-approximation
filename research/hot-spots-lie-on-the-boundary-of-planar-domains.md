---
rg: 2
id: hot-spots-lie-on-the-boundary-of-planar-domains
kind: claim
title: "On a smooth bounded simply connected planar domain the first nonconstant Neumann eigenfunctions have no critical point inside, so their extrema lie on the boundary (OpenAI)"
---
**ESTABLISHED (literature import)** by `hot-spots-on-the-boundary-of-planar-domains-via-openai`. The theorem is due to
OpenAI, [*Strict hot spots and absence of interior critical points on smooth simply connected planar domains*](https://github.com/openai/math/tree/main/preprints/Strict-hot-spots-and-absence-of-interior-critical-points-on-smooth-simply-connected-planar-domains-September-24-2026), 24 September 2026.

**In plain words.** Heat a flat plate somewhere, insulate its edge, and wait. After a long time the hottest and the coldest point move towards certain places, except for very special beginnings. If the plate has a smooth edge and no holes, these places are on the edge, not inside.

**Statement.** Let `D` be a nonempty bounded simply connected open subset of the plane with smooth boundary, `m` the smallest positive eigenvalue of the Laplace operator on `D` with Neumann boundary conditions, and `u` a nonzero real eigenfunction for `m`. Then the gradient of `u` is nonzero at every point of `D`. So `u` takes
its maximum and its minimum over the closure of `D` only on the boundary. The space of eigenfunctions for `m` may have dimension more than one.

**History, as told in the paper.** The question comes from Rauch. For domains with holes the answer is no: Burdzy and Werner had an example with two holes, Bass and Burdzy examples with both extrema inside, Burdzy such an example with a single hole. Banuelos and Burdzy separated the different forms of the question and brought in the method of coupling. Among the known cases were convex domains with two orthogonal axes of symmetry (Jerison and Nadirashvili), lip domains (Atar and Burdzy), some nearly circular convex domains (Miyamoto) and all
triangles (Judge and Mondal, after Siudeja for some acute ones). For convex domains with one axis of symmetry Pascu treated the antisymmetric eigenfunctions. The proof starts from a variational principle of Rohleder. The statement for simply connected planar domains is a conjecture in a paper of Burdzy.

**What it gives us.** No page here depends on it yet.

**Not said.** The boundary is assumed to be smooth, so domains with corners are not covered. Later eigenfunctions and higher dimensions are not treated.
