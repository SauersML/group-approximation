# Random walks on triangulations and on evolutionary trees are slower than n^(3/2)

Cut a convex polygon with n corners into triangles. Again and again, pick one of the diagonals at random, take it out, and put in the other diagonal of the quadrilateral that is left. How long does it take until the triangulation has forgotten how it looked? The same can be asked for evolutionary trees with n species (cladograms): cut a random branch and glue it back one place further. David Aldous describes both walks in item 4 of his list *Some Open Problems* ([text of May 2003](https://www.stat.berkeley.edu/~aldous/Research/OP/clad-mix.pdf)), and notes there that the problem has been posed since around 2000. The relaxation time is 1/(1 - λ₂), where λ₂ is the second largest eigenvalue of the walk:

> In each chain it is easy to show (by the usual technique of applying the variational characterization of λ2 to a suitable test function) that the relaxation is at least order n^{3/2} as n → ∞. PROBLEM. For each chain, show that the relaxation time is at most order n^{3/2}.

**The answer here is a larger lower bound:** both relaxation times are larger than n^(3/2) by a power of n. So the slowest motion of these trees is not the one that the length of a path shows.

## The theorems

**Triangulations.** There are c > 0 and ε > 0 such that for all large n the walk on the triangulations of the polygon with n corners has a relaxation time of at least c n^(3/2 + ε).

**Cladograms.** There are c > 0 and ε > 0 such that for all large n the walk on the cladograms with n leaves has a relaxation time of at least c n^(3/2 + ε). One step cuts one of the 2n - 2 edges below the root edge, each with the same chance, and glues the part to one of the at most four edges next to the place where it was, each with the chance 1/4; with the remaining chance nothing changes.

The bounds also exclude the order n^(3/2) times any power of log n. The theorems name no value for ε; the one that the proof gives is extremely small and was not worked out.

## The idea

The usual way to see how slowly a tree changes is to watch the length of a path in it. But this length trembles more than necessary: tiny side branches come and go all the time. A better ruler counts each side branch by a number that depends on its shape. It trembles less, so the real motion is seen to be slower. And a better ruler can be used to build a still better one, again and again, on about log n scales.

1. *Trees.* A triangulation is a plane binary tree, and a flip is a rotation of this tree. A cladogram is a binary tree without an order of the two branches at a node, and one step exchanges one of its clusters, each possible exchange with the probability 3/(8(n - 1)).
2. *The test function.* Let ψ ≥ 0 be a function of trees. For a leaf of the tree let Y be the sum of ψ over the branches that hang on the path from the root to this leaf. The relaxation time is at least the variance of Y divided by the mean squared change of Y in one step.
3. *The variance.* It has at least the order n if ψ has the mean 1 over critical random trees and its mean square is not too large. This comes from an exact formula: summed over all plane binary trees with m inner nodes, the binomial coefficient (k + 2 choose 2), where k is the depth of the leaf number h, is a quadratic polynomial in h whose coefficients are explicit in the Catalan numbers.
4. *The changes.* A step changes Y only if two side branches are joined to one, or if it takes place inside a side branch. So with D for the mean squared change of ψ in these two cases, the relaxation time is at least of order n^(3/2)/D. For ψ = 1, the length of the path, D has the order 1, and this is the known bound.
5. *A better ruler.* Begin with ψ = 1 and take the scales K, K², K³, … one after the other. Measure the height of each leaf of a tree with the present ψ: add up ψ over the branches that hang on the path to the leaf. At the scale r count the leaves with a weight that falls like exp(-height/r) and ends at the height 3r, and divide by the mean of this number. Replace a small fixed share θ of ψ by the result.
6. *Each scale helps.* The mean of ψ stays 1 and its mean square is at most of the order of the last scale. The squared changes fall by the factor 1 - θ at every scale. The reason is that the old and the new part of ψ react to different steps: the new part changes only with leaves at a height of about r, and r is much larger than all scales before. In the proof exponential weights carry the few trees with unusually many leaves at one height through all scales at once.
7. *The end.* There is room for about log n scales. So D is at most a negative power of n.
8. *Cladograms.* All the functions ψ are the same for a tree and its mirror images, and the shape of a uniform random cladogram is distributed like that of a uniform random plane binary tree. So the same ψ serve for the second walk.

## What this builds on

**What was known.**

* *Lower bounds.* The order n^(3/2) for both relaxation times is due to Aldous. S. M. Cioabă and V. Gupta ([arXiv:2210.08516](https://arxiv.org/abs/2210.08516), Theorem 5.1) write out a proof for triangulations. For the mixing time of the triangulation walk the lower bound n^(3/2) is due to M. Molloy, B. Reed and W. Steiger (*On the mixing rate of the triangulation walk*, 1999, Theorem 2), who also gave the first polynomial upper bound. The search for larger lower bounds is not finished: MathOverflow and OpenAlex have not been searched yet.
* *Numerical values pointing to a larger exponent.* R. Gotlieb's thesis [*Counting Catalan*](https://digitalcommons.calpoly.edu/theses/2933/) (Cal Poly San Luis Obispo, 2024) concludes from experiments that the mixing time for triangulations is likely higher than n^(3/2). G. Barbalinardo ([arXiv:2612.21123](https://arxiv.org/abs/2612.21123), December 2026) computes eigenvalues for the triangulation walk and for trees without labels, proves the lower bound n^(3/2) with an explicit constant, and asks again whether it is the right order.
* *Upper bounds.* For triangulations V. L. Alev, D. Frishberg, M. Sarantis and P. Tetali ([arXiv:2605.02067](https://arxiv.org/abs/2605.02067), 2026) have n² up to logarithms. Before them there are bounds of L. McShine and P. Tetali (1999) and of D. Eppstein and D. Frishberg ([arXiv:2207.09972](https://arxiv.org/abs/2207.09972)). For cladograms D. A. Spade, R. Herbei and L. S. Kubatko (Statist. Probab. Lett. 84, 2014) have an upper bound.
* *The question in print.* J. Schweinsberg (Random Structures Algorithms 20, 2002, 59–70) mentions it, in a paper on another walk, which moves single leaves. E. Cohen's thesis (Georgia Tech, 2016) and A. Caraceni and A. Stauffer ([arXiv:1809.05092](https://arxiv.org/abs/1809.05092)) discuss forms of it with logarithms.

**Whose ideas these are.**

* A lower bound for the relaxation time from the variance and the energy of a test function is the method that Aldous names in the problem. The length of a path, step 4 with ψ = 1, gives his bound.
* That triangulations of a polygon are binary trees and flips are rotations is well known; D. D. Sleator, R. E. Tarjan and W. P. Thurston (J. Amer. Math. Soc. 1, 1988) study the distances in this graph.
* Catalan numbers, their generating function and the list of binary trees with a given number of nodes are in Mathlib.
* Lean 4 and Mathlib, with the work of all their contributors.

Of Gotlieb's thesis only the abstract was read, and the paper of Spade, Herbei and Kubatko is known to us from its abstract alone. The paper of Molloy, Reed and Steiger was read in part, in the authors' copy, and that of Sleator, Tarjan and Thurston was not opened. We claim no approval by anybody cited here.

## What can be used elsewhere

* `gap_mul_variance_le`: let P be a symmetric matrix with row sums 1 and no negative entry off the diagonal, for which only constant functions are fixed. Then (1 - λ₂) · Σ (f(x) - c)² is at most the energy of f, for every function f with mean c.
* `treeEquiv`, `isFlip_iff` and `mem_nb_iff`: a bijection from the binary trees with m nodes to the triangulations of the polygon with m + 2 corners, under which the flips are the rotations.
* `sum_clads`: a sum over all cladograms with the leaves S, split at the root: the sum over the branch without a marked leaf, and over the cladograms on both parts.
* `sum_bin_two`: the exact formula of step 3.

## What is not covered

The theorems are about relaxation times, not about mixing times. They do not give the true exponents, and they give no upper bounds.

AI agents, directed by Sauers, found and formalized the argument and wrote this text. The AI systems used are not named here. The package has not been compiled as a whole yet. No human expert has checked this work.

Released under the Apache License 2.0.
