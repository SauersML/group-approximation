---
rg: 2
id: residually-solvable-kernels-over-defect-zero-proof
kind: route
title: Divide by the derived series of the kernel, use the theorem on amenable kernels, and note that residually sofic groups are sofic
target: residually-solvable-kernels-over-defect-zero
requires:
  - amenable-kernels-keep-tree-defect-zero
---

Let `N` be normal in the countable group `G`, let `G/N` have defect zero, and let `N_1 > N_2 > ...` be subgroups of `N` that are normal in `G`, with trivial intersection and all `N/N_k` amenable.

1. `G/N_k` has the amenable normal subgroup `N/N_k` with quotient `G/N`. So it has defect zero (`amenable-kernels-keep-tree-defect-zero`, part 1), and a group with defect zero is sofic (Section 3 of the proof there).
2. Let `E` be a finite subset of `G`. The finitely many elements `g h^(-1)` with different `g, h` in `E` are not trivial. The `N_k` decrease and have trivial intersection, so some `N_k` contains none of these elements. So the map from `E` to `G/N_k` is injective. The same is true for `E` together with all products of two elements of `E`. So finite permutation models of `G/N_k` give finite permutation models for `E`, and `G` is sofic.

*Residually solvable kernels.* Let `N_k` be the `k`-th derived subgroup of `N`. It is characteristic in `N`, so normal in `G`, and `N/N_k` is solvable, so amenable. If each nontrivial element of `N` survives in some solvable quotient of `N`, it lies outside some `N_k`. So the intersection is trivial.

*The examples.* Free groups are residually nilpotent (Magnus), and so are right-angled Artin groups (Duchamp and Krob). The fundamental group of a closed orientable surface is residually free, and that of a closed nonorientable surface of genus 1 or 2 is solvable. For a closed nonorientable surface of genus at least 3 the group `N` has an orientable surface group `H` as subgroup of index 2. The derived subgroup number `k + 1` of `N` lies in the derived subgroup number `k` of `H`, so `N` is residually solvable. For all other surfaces the group is free. Let `N` be a free product of solvable groups `A_i`. The kernel `K` of the map from `N` to the direct sum of the `A_i`
meets no conjugate of a factor, so it is free (Kurosh). If only finitely many `A_i` occur, the direct sum is solvable, of derived length `d` say, so the derived subgroup number `d + k` of `N` lies in the derived subgroup number `k` of `K`, and the intersection is trivial. In general an element of `N` lies in the free product of finitely many `A_i`, which is a retract of `N`. So `N` is residually solvable.

*Finitely generated residually finite kernels.* Let `N_k` be the intersection of all subgroups of index at most `k` in `N`. There are finitely many of them, so `N/N_k` is finite. The group `N_k` is characteristic in `N`, so normal in `G`. The intersection of all `N_k` is trivial, because `N` is residually finite.

*The other statements on the claim page.* A free group of rank two has defect zero, and the product of two such groups has positive defect, because its second L2-Betti number is 1 (`broken-2-cells-at-least-second-l2-betti-number`). Let the kernel of `G -> Q` be a free product of cyclic groups; then it is residually solvable by the above. QED
