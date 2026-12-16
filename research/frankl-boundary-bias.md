---
rg: 2
id: frankl-boundary-bias
kind: claim
title: In the cube, edge boundary plus the sum of all coordinate imbalances is at least the size plus the edge boundary of an initial segment, for sets of at most half the cube
artifacts: [research/artifacts/frankl/README.md]
---
Statement. Let A be a subset of {-1,1}^n with |A| = k <= 2^(n-1). Let d_i = |{x in A : x_i = 1}| - |{x in A : x_i = -1}|, let ∂A be the set of cube edges with exactly one end in A, and let b(k) be the number of boundary edges of the first k vertices in binary order. Then

    |∂A| + sum_i |d_i| >= k + b(k).

Equivalent forms. (1) Let e(A) be the number of edges inside A and e(k) = (nk - b(k))/2, which is the maximum of e over k-sets (Harper). Then 2 e(A) + k <= 2 e(k) + sum_i |d_i|. (2) With f = 2·1_A - 1, density beta = k/2^n, total influence I(f), degree-one coefficients b_i = E[f x_i], F(x) = sum_{j>=0} 2^(1-j) dist(2^j x, Z) and g(x) = 2x + F(x): I(f) + sum_i |b_i| >= g(beta).

Status: OPEN, a conjecture made here on 2026-12-15. We found no earlier statement of it in the papers on dense union-closed families that we read (Karpas, Wan, Long) or in Ellis and Leader.

If A = -A then all d_i vanish and the statement is the theorem of Ellis and Leader (frankl-ellis-leader-antipodal), with equality for two opposite initial segments. So it says that their bound for antipodal sets survives for every set, at the exact price sum |d_i| for imbalance.

Use: it gives Frankl's conjecture for families with at least a third of all subsets (frankl-dense-one-third).

Known cases. (i) frankl-boundary-bias-small-cases: n <= 6; densities 1/2, 1/4 and 1/8 in every dimension. (ii) All A with r <= sum |d_i|, where r = |A∖(-A)|. This follows from |∂A| >= b(k) + k - r (Ellis and Leader, Theorem 3), which one gets from the antipodal case by doubling: A' = A x {1} ∪ (-A) x {-1} is antipodal in dimension n + 1, has 2k points and 2|∂A| + 2r boundary edges, and the bound for it is 2k + 2b(k).

## Attempts

- Largest imbalance in place of the sum. False: replacing sum_i |d_i| by max_i |d_i| fails for n = 4, k = 7. Two squares sharing one vertex, A = {0000, 0001, 0010, 0011, 0100, 1000, 1100}, have e(A) = 8, all d_i = -3 and e(7) = 9, and 16 + 7 > 18 + 3.
- Induction on one coordinate i. It works up to an error sum_l max(0, |f^({i,l})| - |b_l|). Splitting along x_i = x_j against x_i ≠ x_j gives the error sum_l max(0, |f^({i,j,l})| - |b_l|). Neither error vanishes in general. An induction needs a stronger statement that controls these.
- Averaging over coordinates (the proof of frankl-boundary-bias-small-cases). With r = |A∖(-A)| it loses (n-6) r, so it stops at n = 7. It can really fail to give the bound: for n = 9 let A be the union of the three 3-cubes (***,1,1), (1,***,-1), (-1,-1,***), where 1 stands for 111. Then k = 24, all d_i = 0, r = 18, and every coordinate loses 4 in (E2) there, although |∂A| = 144 is above k + b(k) = 136. What is missing is a bound for sets whose non-antipodal part has many inner edges in all directions while r is too small for (E3).
- Decision trees. If a set splits along a coordinate into halves of sizes p >= q, with s points of the smaller half missing from the larger, then e(A) = e(half 1) + e(half 2) + q - s, while e(p+q) >= e(p) + e(q) + q. So 2e(k) - 2e(A) >= 2 tau(A), where tau(A) is the largest sum of the numbers s over a decision tree on the coordinates. We hoped for 2 tau(A) >= k - sum |d_i|, which would imply the inequality. This is false from n = 6 on, even for A = -A. Take coordinates x_0, ..., x_4 (indices mod 5) and y, and let Y = {i : x_i = 1}. Let A consist of the points where Y is a cyclic arc of length 2 or 3, or |Y| >= 4 and y = 1, or |Y| <= 1 and y = -1. Then |A| = 32, A = -A, all d_i = 0 and tau(A) = 12, so 2 tau(A) = 24 < 32 (exact computation, tree_counterexample.py). The inequality itself holds at this A: |∂A| = 72 and k + b(k) = 64.
- What could revive it: let the tree stop at any node X and collect ct(X) = min(|X ∩ -X|, |X^c ∩ -X^c|) there, X^c being the complement in the subcube of the node. By the known case (ii) below this still bounds 2e(k) - 2e(A) from below. Whether the best such tree always reaches k - sum |d_i| is open. An induction has to control that the imbalances of the two halves can add up to more than those of A.

Evidence, not proof (research/artifacts/frankl/): all sets with n = 3, 4, and annealing for n = 5, 6. These dimensions are now covered by a proof. There was no systematic search for n >= 7.
