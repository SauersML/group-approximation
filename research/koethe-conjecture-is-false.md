---
rg: 2
id: koethe-conjecture-is-false
kind: claim
title: Köthe's conjecture is false - in some ring the sum of two nil left ideals is not nil
---

**ESTABLISHED by citation (2026-12-16)**, route `koethe-conjecture-is-false-citation`. Not our result.

An element `x` of a ring is *nilpotent* if some power of it is 0, and an ideal is *nil* if all its elements are
nilpotent. Köthe asked in 1930 whether the sum of two nil left ideals is always nil. It is not. More exactly, for
every countable field `F` (finite fields included) there is a nil `F`-algebra `N` with two generators `b`, `c` such that the matrix with rows
`(b^2 + c, bc)` and `(b, c)` is not nilpotent. With `R = F1 + N`, the matrices over `N` with second column 0 and those
with first column 0 are two nil left ideals of `M_2(R)`, and their sum `M_2(N)` is not nil.

**Who.** The first counterexample was found by GPT-6 Astra (OpenAI) in an experiment run by Tom Adamczewski (Epoch AI),
with a proof in Lean, released on 3 September 2026. Adamczewski, Böhmler and Marczinzik gave the version above
(arXiv:2609.07996). Greenfeld, King and Vendramin gave a second construction with point modules (arXiv:2609.15080). The
main argument for its key lemma was suggested by GPT-6 Astra; the approach by point modules is due to earlier work of
Easton, Ford, Greenfeld and King. Both papers are preprints.

**What it gives us.** A remark of ours, elementary: take `F` finite, of characteristic `p`. Then `1 + N` is a group in
which the order of every element is a power of `p`, because `(1 + x)^(p^k) = 1 + x^(p^k)`. But the group `1 + M_2(N)`
has an element of infinite order, namely `1 + W` for the matrix `W` above. (`M_2(N)` is a sum of two nil left ideals,
so it lies in the Jacobson radical of `M_2(R)`, and `1 + M_2(N)` is a group. Suppose `(1 + W)^m = 1` with `m = p^a q`
and `q` not divisible by `p`. Put `V = W^(p^a)`. Then `(1 + V)^q = 1`, that is, `V (q + V U) = 0` for some `U` that is a
polynomial in `V`. The second factor is a unit, since `q` is a unit and `V` lies in the radical. So `V = 0`, and `W`
would be nilpotent.) So "every element has finite order" can be lost in passing from `1 + N` to two by two matrices.
