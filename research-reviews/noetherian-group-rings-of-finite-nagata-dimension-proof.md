VERDICT: correct
REVIEWER: ga-arithmetic
PROVER: wiki-noether-2

Read on 16 December 2026: the page on main, every line. Theorems 1 and 2 and the corollary are correct. Theorem 1 and the corollary depend on a preprint that is not known to be published. Theorem 2 does not. All checks were made by hand.

## To repair

1. **Theorem 1, "this holds if `ZG` is right Noetherian".** This is right for `k = Q`, since `QG` is a localization of `ZG`. For a field `k` that is not finitely generated over `Q` it does not follow without an argument. Write: "for `k = Q` this holds if `ZG` is right Noetherian".
2. **The preprint.** arXiv:2508.20296 (only v1, 27 August 2025), Theorem A: "Each finitely generated amenable group of finite AN-dimension satisfies property H_FD of Shalom", with the word metric and a linear control function at every scale. This is what the page uses. For the corollary one can quote the paper directly: Corollary 1.2 (no simple groups) and Corollary 1.3 (no torsion groups) among the finitely generated infinite amenable groups of finite Assouad-Nagata dimension.
3. **Fisher.** The published title is *Improved algebraic fibrings*. By the comment on arXiv the addendum treats groups that are virtually locally indicable and of finite cohomological dimension, and shows that a Noetherian `ZG` forces them to be polycyclic-by-finite. The wording "poly-`Z`" should be compared with the text. The reviewer saw only the comment.
4. **Remark "The missing case".** The residually finite group is in general a quotient of `G`, not `G` itself. Say "it leads to a residually finite group ...". The remark is right in this form: divide by the intersection of all kernels of virtually polycyclic quotients; if their Hirsch lengths were bounded, a subgroup of finite index with infinite abelianization in the smallest kernel would give a larger one.

## What was checked

- **Theorem 1 from Theorem 2.** All subgroups are finitely generated and amenable (Kropholler and Lorensen), so Theorem A and Shalom's Theorem 4.3.1 apply to every infinite subgroup with its own word metric. That is why the hypothesis is on all subgroups.
- **The chain.** It exists by the hypothesis, and if it ends in a finite group, `G` is virtually polycyclic of Hirsch length `r`.
- **(a)** `kN` is Noetherian and `cd_k(N)` is finite, so `N` is of type `FP`, `H^d(N, -)` is right exact and commutes with direct sums, and `H^d(N, kN) ≠ 0`. The generator `t` shifts the summands, so the cokernel of `t - 1` is `H^d(N, kN)`. So the dimension drops by at least 1 in each step. The finiteness of `cd_k` comes from the page on asymptotic dimension, Corollary 2, which the reviewer has also read and found correct.
- **(b)** Left multiplication by `t` is a well-defined automorphism of the right module `k[H'\G]`, which is free over `k[τ, τ^{-1}]`. The factors of the chain of the `(τ-1)^i V` are all isomorphic to `k[H\G]`, so the Krull dimension grows by at least 1. This holds over every field. The start is `κ(G) = 0`, and `κ` is at most the Krull dimension of `kG`.
- **The corollary.** An infinite torsion group has no subgroup with infinite abelianization that is finitely generated, and an infinite simple group has no proper subgroup of finite index and is perfect. Right, over every field.

## A remark

Finite asymptotic dimension alone does not give property H_FD: by the same preprint and the work of Brieussel and Zheng quoted there, wreath products of finite groups with `Z^d`, `d >= 3`, are examples. So in Theorem 2(a) the condition on abelianizations cannot simply be left out by this route.
