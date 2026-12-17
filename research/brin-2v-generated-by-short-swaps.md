---
rg: 2
id: brin-2v-generated-by-short-swaps
kind: claim
title: "Finitely many short swaps generate Brin's 2V, and one half needs just one more swap; simplicity is not used"
artifacts:
  - GroupApproximation/TwoTapes/Generate.lean
  - GroupApproximation/TwoTapes/RowColumn.lean
---

**Status (2026-12-16).** Proved in Lean 4, for `n = 2` only. Both parts compile without `sorry` in the package in the folder `palomar-packages/brin-2v-kazhdan`, commit `754ea567e` ([build](https://github.com/SauersML/group-approximation/actions/runs/49733511591)). No human expert has read it.

**Statement.** For finite binary words `p, q` let `[p, q]` be the rectangle of all points `(pu, qv)` of the square. The *swap* of two disjoint rectangles exchanges `(pu, qv)` and `(au, bv)` and fixes everything else; its square is 1.
1. The swaps of `[p, q]` and `[a, b]` with all four words of length at most 3, and `q = b` or `p = a`, generate `2V`. This is a finite set.
2. Let `K` be the subgroup that fixes the half `D = [1, -]` pointwise (`-` is the empty word), and `g` the swap of `D` with `[00, -]`. Then `K` and `g` generate `2V`. As `K` is a copy of `2V`, finitely many swaps inside the other half, given by part 1, and the one swap `g` generate `2V`.

**Why it is useful.** Proofs about `2V` often quote finite generation and simplicity to get a finite generating set of involutions, of which all but one live in one half. This gives such a set directly. The proof that `2V` has property (T) uses it in this way (`brin-2v-has-kazhdan-t`).

**Proof.**
- *All swaps generate.* On a fine enough grid an element `f` replaces prefixes on every cell. The cells and their images are two tilings with equally many rectangles. Swaps carry one tiling to the other, cell by cell as `f` does ([Generate.lean](https://github.com/SauersML/group-approximation/blob/754ea567e/Brin2vKazhdan/Generate.lean), `exchGroup_eq_top`).
- *Short swaps suffice.* A short swap conjugates a long swap in a row, or in a column, to a shorter one. Any swap is a product of at most two conjugates of such swaps (`closure_stepSwitches`; [RowColumn.lean](https://github.com/SauersML/group-approximation/blob/754ea567e/Brin2vKazhdan/RowColumn.lean)).
- *One half and `g`.* A swap inside `[0, -]` lies in `K`. A swap inside `D` becomes one inside `[00, -]` when conjugated by `g`. So does the swap of a rectangle in `[01, -]` with one in `D`, since `g` fixes `[01, -]`. For a rectangle in `[00, -]` conjugate first by the swap of `[00, -]` and `[01, -]`, which lies in `K` and fixes `D`. If a first word is empty or equal to `0`, split the swap by the next digit: it is the product of two commuting swaps of the halves of the rectangles ([Generators.lean](https://github.com/SauersML/group-approximation/blob/754ea567e/Brin2vKazhdan/Generators.lean), `exch_mem_of_half`, `closure_range_withExtra`).

**Every `n >= 2`.** The page `brin-nv-generated-by-short-exchanges` has the same result for all `nV` with `n >= 2`, also proved in Lean, and there words of at most two letters are enough. Its proof does not compare tilings. So it avoids the difficulty that for `n >= 3` a tiling need not come from repeated halving.
