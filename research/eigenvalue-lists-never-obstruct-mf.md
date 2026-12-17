---
rg: 2
id: eigenvalue-lists-never-obstruct-mf
kind: claim
title: "In every group one can give each element a list of eigenvalues so that every single relation is solved, up to any given error, by unitary matrices with these lists, one for each occurrence"
---

**Theorem.** Let `G` be a group, `F` a finite subset, `R` a finite set of relations `g_1 g_2 ... g_k = 1` that hold in `G`, with all `g_i` in `F` (the length `k` may vary), and `e > 0`. Then there are `n` and for each `g` in `F` a list `L(g)` of `n` complex numbers of absolute value 1 such that:

1. `L(g)` depends only on the order of `g`. If `g` has finite order `p`, each `p`-th root of unity occurs `n/p` times. If `g` has infinite order, `L(g)` consists of the `n`-th roots of unity. So conjugate elements have the same list, `L(1)` consists of ones, and for `g` other than 1 every unitary matrix with the list `L(g)` has distance at least `sqrt 3` from 1.
2. If `g` and `g^j` are in `F`, the `j`-th powers of the list `L(g)` can be matched with `L(g^j)` so that partners are at distance at most `e`.
3. For each relation `g_1 ... g_k = 1` in `R` there are unitary `n x n` matrices `U_1, ..., U_k` with exactly the lists `L(g_1), ..., L(g_k)` and `||U_1 U_2 ... U_k - 1|| <= e`.

4. *Sharing without a cycle is allowed.* Draw a point for each relation in `R` and a point for each pair `{g, g^-1}` with `g` in `F` other than 1, and a line for each occurrence of `g` or `g^-1` in a relation. If this graph is a forest, one matrix `U_g` for each `g` other than 1, with `U_(g^-1) = U_g^-1`, does the job in 3 for all relations at the same time.

In general the matrices in 3 are different ones for each relation. By 4 something can go wrong only if the shared matrices form a cycle: a relation that contains an element twice, two relations that share two elements, and so on.

**What it is for.** One could hope to prove that a group is not MF by a chain of inequalities between eigenvalues, such as those of Weyl, Ky Fan and Horn or their versions for products of unitary matrices, which closes up to a strict inequality `x < x`. Each such inequality is a statement about the lists of the factors of one relation. Suppose that an argument uses only facts about these lists that hold for all unitary matrices whose product is within `d` of 1. Take `e = d` in part 3. Then the lists `L(g)` satisfy every such fact exactly as it is stated. So no chain of them, of any length, contradicts itself, for any group.

**What it does not cover.**
- Arguments about the position of eigenvectors around a cycle of relations that share matrices.
- Constraints on the lists that come from one matrix occurring twice in the same relation. Part 3 gives each occurrence its own matrix.
- Eigenvalues of sums such as `u_g + u_h`. For hyperlinear groups see `matrix-law-statements-hold-in-hyperlinear-groups`.
- Interlacing for corners `P u_g P` with a projection `P` that is tied to several elements.

**Status.** Proof in `eigenvalue-lists-never-obstruct-mf-proof`, by an AI agent, read line by line by four others, two of whom had worked on the same idea. No human expert has read it. We do not claim that the statement is new.
