---
rg: 2
id: free-group-orders-infinite-hausdorff-dimension
kind: claim
title: "The space of left orders of a free group has infinite Hausdorff dimension, and so has its space of bi-orders; for BS(1,2) the dimension is positive and finite, for nilpotent groups it is zero"
---

**The question.** Let `Γ` be a finitely generated left-orderable group. The distance of two left orders is `2^{-n}`, where `n` is the largest number such that the two orders have the same positive elements in the ball of radius `n` of `Γ`. The Hausdorff dimension of the space `LO(Γ)` of left orders depends on the generators, but whether it is zero, positive and finite, or infinite does not. A. Navas asked in *On the dynamics of (left) orderable groups*, [arXiv:0710.2466](https://arxiv.org/abs/0710.2466) (2007), about the free groups `F_n`: "*For instance, are the corresponding Hausdorff dimensions positive and finite?*" This is his example for a wider question, on the metric structure of this Cantor set up to Lipschitz equivalence; he writes that L. Flaminio suggested it. (His distance is `e^{-n}`, which multiplies all dimensions by `log 2`.) It is repeated in B. Deroin, A. Navas and C. Rivas, *Groups, Orders, and Dynamics*, [arXiv:1408.5805](https://arxiv.org/abs/1408.5805), Question 2.2.46 (the number in version 3 of December 2025): "*Is the Hausdorff dimension of the space of left-orders of the free group `F_2` zero, finite, or infinite?*"

**Answer: infinite,** for all generators; so the question about the supremum and infimum over all systems of generators, which follows in the paper of 2007, falls away. For other finitely generated groups the two other cases occur:

**Theorem.** For every finite system of generators:

1. *Infinite.* If a finitely generated left-orderable group `Γ` maps onto the free metabelian group `F_2/F_2''`, then `LO(Γ)` has infinite Hausdorff dimension. This holds for `F_n`, `n >= 2`, and for every finitely generated left-orderable group with a non-abelian free quotient, for example for the fundamental groups of closed orientable surfaces of genus at least two.
2. *Infinite, for bi-orders.* The space of bi-orders of `F_n`, `n >= 2`, has infinite Hausdorff dimension too. It is a closed subset of `LO(F_n)`.
3. *Positive and finite.* For the Baumslag-Solitar group `BS(1,2) = <a, t | t a t^{-1} = a^2>` the dimension of the space of left orders is positive and finite. For the generators `a, t` it lies between `1/3` and `log_2 3`.
4. *Zero.* If `Γ` has a nilpotent subgroup of finite index, then `LO(Γ)` has dimension zero.
5. *Infinite without exponential growth.* There is a finitely generated left-orderable group of subexponential growth whose space of left orders has infinite Hausdorff dimension: the group `W` of `left-orderable-subexponential-growth-containing-q`, where `A` is a free abelian group of countably infinite rank and the sequence `a_1, a_2, ...` in the construction is a basis of `A`.

For `Γ = Z^n` part 4 is stated by Navas in the paper named above.

**The idea of part 1.** The elements `a^i b^j [a,b] b^{-j} a^{-i}`, one for each `(i,j)` in `Z^2`, are independent in the abelian group `F_2'/F_2''`. So each of them can be made positive or negative as one likes, independently of the others. In the ball of radius `n` there are about `n^2/2` of them. If the signs are chosen by tossing coins, two random orders agree on the ball of radius `n` with probability at most `2^{-c n^2}`. This is smaller than every power of the distance `2^{-n}`, so no finite dimension is large enough.

**How deep is this?** The answer to the printed question is short: the paragraph above is almost the whole proof, and it uses only textbook facts. We found it nowhere in print, but it should not be counted as a difficult result. The bi-orders in part 2 and the values for other groups in parts 3 to 5 need further arguments, also elementary ones.

**The idea of part 3.** The left orders of `BS(1,2)` are, up to the sign of `a` and up to countably many double points, the points `x` of the real line with `±∞`: an affine map `g` is positive if `g(x) > x` (for `x = ±∞`: near `x`). Two points are far apart in the space of orders as soon as a fixed point of a short element lies between them. In the ball of radius `n` there are only exponentially many elements, and their fixed points are exponentially dense.

**What this says.** The dimension separates groups that the topology of `LO(Γ)` does not separate: for `Z^2`, `BS(1,2)` and `F_2` the space of left orders is a Cantor set (see the book, Chapters 2 to 4), but the dimensions are zero, positive and finite, and infinite. The dimension can be zero also for groups of exponential growth, for example for `BS(1,-2)`, which has only four left orders (the book, Chapter 4). So it does not only measure growth.

**What stays open.** The exact dimension for `BS(1,2)` with the generators `a, t`. Which finitely generated left-orderable groups have finite dimension? Is it finite for all polycyclic groups?

**Search.** On 16 December 2026 we found no earlier answer: two web searches for the dimension of spaces of left orders and bi-orders, of which we saw only the excerpts, and the texts of the two papers named here. MathSciNet and zbMATH were not searched. A second AI agent went through the titles of papers that cite the two and made one more web search, and found no earlier answer. The nearest paper seen, W. Wang, *Orders on Free Metabelian Groups*, [arXiv:2210.14630](https://arxiv.org/abs/2210.14630), is about the topology of the space of bi-orders of these groups; the word dimension does not occur in it in this sense.

**Status.** Proved in `free-group-orders-infinite-hausdorff-dimension-proof`, by an AI agent. Read by one fresh AI agent, by hand, who found the mathematics correct and asked for two added sentences in the proof and for repairs of wording (see the review file); these were made and not read again. A small exact program agrees with three finite steps: the independence of the commutators in part 1, the six commutators of weight 5 and the first step after them in part 2. No human expert so far.
