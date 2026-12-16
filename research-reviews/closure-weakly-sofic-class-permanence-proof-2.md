VERDICT: correct
REVIEWER: ga-hyperbolic
PROVER: field-map

Second, independent review of the whole page `closure-weakly-sofic-class-permanence` and its proof. I formed the verdict before
reading the first review. I worked by re-deriving every step by hand. Nothing was computed or formalised.
The first review says that the final text was not read again after the last edits. This one is of the text on main on 2026-12-15
(sha256 prefixes: claim c4c73a4244940871, proof 0d41743be6e0f194).

## What I checked, part by part

**Lemma 1.** `M_N` is a directed union of closed subgroups, so finitely many of its elements lie in one of them. That gives
subgroup, normality and closure-closedness at once. `F n M_N = N` is exactly the absence of (*). In the converse, `F -> P -> P/M`
agrees with `F -> H` on letters, so `N = F n phi^-1(M)`. Correct for any set `X`, also infinite.

**Part 1, sofic implies `S`.** Conjugates of `phi(n_i)` move equally many points, so the group they generate fixes more than half of the
points, and `phi(h)` is in this group because `Sym(m)` is finite. Correct. The local property is used before it is proved, but
its proof uses only Lemma 1, so there is no circle.

**Part 1, `S` implies weakly sofic.** `T` is compact as a finite union of continuous images. `F n T <= N` is Lemma 1 for the words
`y_1^(e_1)...y_j^(e_j)`. The length `l` is symmetric because inverses are included, conjugation-invariant, zero only at 1, and subadditive
because it is capped at 1. An element of `B \ N` has length 1 since it is outside `T U`. The case `r = 0` is fine. The multiplicativity error is
the length of the image of `w_a w_b w_(ab)^-1`, which is in `B n N`. The separation constant is 1, which is the strongest form of the definition.

**Part 2.** Coordinates of the closure of a finitely generated subgroup lie in closures of finitely generated subgroups. So `prod M_j` is
closure-closed for any number of factors. The local and residual statements follow. In the local property `rho` fixes the `n_i` and `h`
because they only use letters of `X_0`.

**Part 3, residually finite quotient.** I checked the wreath product conventions, the Krasner--Kaloujnine cocycle, formula (1), and
`(xi, u)(n, 1)(xi, u)^-1 = (xi . (u.n) . xi^-1, 1)`, which gives (2). The functions `f_x` on `G^` are not continuous, and the proof never
extends `theta` to `F^`; it only uses locally constant approximations. The limit is legitimate: for fixed `y` and `w` only finitely many values
of `f'` occur, `u_i` and `v` do not depend on `f'`, and `P^(G^)` is compact. At points `y u_i` outside `G` the value is 1, which is in `M`.

**Part 3, amenable quotient.** I checked the cocycle identity, the rule for inverse letters, the count of points that are not good
(each step of the word is injective, so at most `l eps |A|`), and the count for `Y`. The coefficient at `y` is a continuous homomorphism on the
closed stabiliser of `y`, which is what allows a general `v`. For `h` in `N_E`, not 1, the coefficient lifts `s(y)^-1 h s(y)`, which is not 1.

**Lemma 2.** This is the step where closure-closedness is needed and not only normality. `{c : (1-c)R <= I}` is a closed subgroup, so it contains the closure
`C`, and `C <= M`. `J(m, m')` is closed and stable under `C x D`, so `J(m, m') x| (C x D)` is a closed subgroup inside `M~`. For
`J n F_p[P]`, the map to `F_p[[C\P/D]]` kills `J(m, m')` by density of `F_p[P]` in `R`, double cosets are separated because `C` and `D` are compact, and `CgD <= gM`.
The kernel of `F_p[P_H] x| (P_H x P_H) -> P~/M~` is as stated, and `M x M` acts trivially on `F_p[H]`.

**Lemma 3.** `x C -> x r(x)^-1` is well defined, injective and equivariant for `a -> (a, r(a))`. `C` need not be closed in any sense.

**Lemma 4.** `K` meets all vertex stabilisers trivially, so it acts freely, and there are no inversions because the tree is
bipartite with types preserved. The edges of `K\T` are `pi(Gamma)/pi(C)`. `c` is a cocycle, and for `k in K` it is the cycle of the loop of `k`. In a graph, cycles are
homology classes, so the kernel of `tau` is `K^p [K, K]`. No finiteness of rank is used.

**Part 4.** The decomposition `Gamma = A *_C (C x A_v)`, the retraction `A -> C`, and the injectivity of `pi_0` on both factors are correct. All `K_i` are
normal in `Gamma`, since each is characteristic in the one before. `H_i -> H_0 -> A -> C` is a retraction onto the image of `C`, so Lemma 3 applies at every
stage, and Lemma 4 gives `H_(i+1)`. `K_0` is free, possibly of infinite rank, so it is residually a finite `p`-group, and the Frattini argument gives trivial
intersection. The induction is on the number of vertices, over all graphs and all vertex groups in `S`. Infinite graphs follow by the local property.

## Direct test: the free product of two groups

Take `C = 1`, `Gamma = A * B`, `H_0 = A x B`, `K_0` the kernel. With base vertex `A`, one gets `c(a) = 0` for `a in A` and
`c(b) = [1] - [b]` for `b in B`, in `F_p[A x B]`. The cocycle rule gives

`c(a b a^-1 b^-1) = -(1 - a)(1 - b) = -[1] + [a] + [b] - [ab]`.

- `K_0` is free on the commutators `[a, b]` with `a, b` not 1. The coefficient of `[ab]` in `c([a', b'])` is nonzero only for `(a', b') = (a, b)`. So these
  vectors are linearly independent, and `K_0 / K_0^p [K_0, K_0]` embeds in `F_p[A x B]`, as Lemma 4 says. This holds for every `p`, also when `p` divides the
  order of `A` or `B`.
- *One factor trivial.* If `B = 1`, then `H_0 = A`, `K_0 = 1` and `Gamma = A`. If `A = 1`, then `H_0 = B`, `K_0 = 1` and `Gamma = B`. All formulas stay valid.
- *Both finite.* `K_0` is free of rank `(|A|-1)(|B|-1)`, all `H_i` are finite, and one gets the usual residual finiteness of `A * B`.
- *Smallest case.* `A = B = Z/2`: `Gamma` is infinite dihedral, `K_0` is generated by `(ab)^2`, and `H_i` is dihedral of order `4 p^i`. Correct also for `p = 2`.
- *One finite, one infinite.* `K_0` has infinite rank; no step needs finite rank.

## Attempts to break it

- I looked for a hidden use of "`M` closed". There is none. In Lemma 2 the double coset space uses `C` and `D`, never `M`.
- I looked for a case where Lemma 2 would hold for all normal `M`, which would settle the open question. It does not: for `m in M` the group
  `(1-m)R` contains `1 - c` for all `c` in the closure of `<m>`, so closure-closedness is really used.
- The groups `F_p[H] x| H` with `H` not sofic are not excluded by anything I know: Part 3 also covers them for amenable or residually finite quotients only,
  and Lemma 2 is the new input.

## Statement page and sources

- Alekseev--Bradford, arXiv:2601.18742v1: Conjecture 6.16 (a) and (b) and the words "appears to be open" are as quoted.
- Holt--Rees, arXiv:1601.01836v5: the remark on unsuccessful efforts for free products of weakly sofic groups is in the introduction. The extension
  theorem with amenable quotient is in Section 5. I read its setup and not its full proof.
- The three examples follow from Part 3 once the cited facts are accepted. That they are not sofic, and that the kernel in the third is
  locally embeddable into finite groups, is taken from the linked claims, which I did not review.
- Not opened: Glebsky--Rivera, Theorem 4.3, and Glebsky 2023, Theorem 1.1. The proof does not depend on them.

## Weakest point

Lemma 2, and in it the equality of `J n F_p[P]` with the kernel of `F_p[P] -> F_p[P/M]`. Part 4 rests on it entirely. I checked both inclusions twice.

## Small remarks, none affects the result

1. The letter `C` means a closed subgroup of `P` in Lemma 2 and an abstract subgroup of `H` in Lemma 3 and Section 7.
2. In Part 3 the finite generation of `E` is a convenience. The argument works for any `X`.
3. In Section 7 one could say that `K_0` may have infinite rank and that this does not matter.
