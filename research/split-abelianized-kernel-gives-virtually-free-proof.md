---
rg: 2
id: split-abelianized-kernel-gives-virtually-free-proof
kind: route
title: "The class of the split extension is zero, so degree-two cohomology of G injects into that of B, and Dunwoody's theorem finishes"
target: split-abelianized-kernel-gives-virtually-free
requires: []
---

**Part 1.** Let `M` be a `G`-module. The five-term sequence of `1 -> R -> B -> G -> 1` contains the exact piece

    Hom_G(R/[R,R], M) -> H^2(G;M) -> H^2(B;M).

The first map sends `f` to plus or minus `f_*(e)`, where `e` in `H^2(G; R/[R,R])` is the class of the extension `1 -> R/[R,R] -> B/[R,R] -> G -> 1`. This extension splits, so `e = 0` and the first map is zero. By exactness the second map is injective.

**Part 2.** Let `B` be finitely generated and virtually free, and let `M` be a module over the rational group ring of `G`. A free subgroup `B_0` of finite index in `B` has `H^2(B_0;M) = 0`. Restriction to `B_0` followed by transfer is multiplication by the index, which is invertible on `M`, so `H^2(B;M) = 0`. By part 1 `H^2(G;M) = 0`. This holds for all rational `M`, and shifting dimensions along embeddings into injective modules gives `H^j(G;M) = 0` for all `j >= 2`. So `G` has rational cohomological dimension at most 1.

By Dunwoody's theorem (M. J. Dunwoody, *Accessibility and groups of cohomological dimension one*, Proc. London Math. Soc. (3) 38, 1979, quoted from later papers) `G` is the fundamental group of a graph of finite groups. As a quotient of `B` it is finitely generated. A finitely generated fundamental group of a graph of finite groups is the fundamental group of a finite such graph, and so virtually free (Karrass, Pietrowski and Solitar, 1973, from memory). Finitely generated virtually free groups are residually finite. QED
