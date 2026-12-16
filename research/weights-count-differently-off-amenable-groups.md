---
rg: 2
id: weights-count-differently-off-amenable-groups
kind: claim
title: Solecki's two densities, with and without weights, agree on all subsets of a group exactly when the group is amenable - on every other group some set has density zero with weights and density above 0.99 without
artifacts: []
distinct_from:
  subadditive-density-forces-amenability: that shows that the density with weights is not subadditive on a non-amenable group; this compares it with the density without weights.
  every-colour-rarer-than-its-share: that is about all cells of a partition and only one density; this is about one set and two densities.
---
How large is a subset A of an infinite group G? S. Solecki uses two ways to count. Stand at a point y and look at finitely many places.

- *Without weights.* The places are Fy for a finite set F, and all of them count the same: σ^R(A) = inf_F sup_y |A ∩ Fy| / |F|.
- *With weights.* The places have weights: σ_R(A) = inf_μ sup_y μ(Ay), where μ runs through the probability measures on G with finite support.

Every finite set is a list of places with equal weights, so σ_R <= σ^R. Can weights make a difference?

**Theorem.** Let G be a group.

1. (Solecki) If G is amenable, then σ_R(A) = σ^R(A) for every subset A.
2. If G is not amenable, then for every ε > 0 there is a subset B with σ_R(B) = 0 and σ^R(B) >= 1 - ε.

So **a group is amenable if and only if the two densities agree**. In part 2 every finite set F has a translate Fx of which B takes at least the part 1 - ε. But for suitable weights B never gets more than a millionth, wherever one stands. The value σ^R(B) = 1 is not possible in part 2: it means that B contains a translate of every finite set, and then σ_R(B) = 1 as well.

**Why weights help.** Take finite sets of places E_1, E_2, ..., E_L, each very much larger than the one before, and give each of them the same total weight 1/L (inside one E_l the weights need not be equal). In a group that is not amenable one can choose them so that every finite set F can be repaired: after we remove at most the part ε of F, no translate sees it well through two of these sets at once. So it never gets more than about 1/L. A finite set without weights cannot do this, because there the largest E_l would count for nearly everything.

**What was known.** Part 1 is Solecki's. For part 2 he has groups that contain a free group of rank 2: σ_R(A) < ε and σ^R(A) > 1 - ε for every such group, and σ_R(A) = 0 if the group is countable (*Size of subsets of groups and Haar null sets*, Geom. Funct. Anal. 15 (2005); quoted as Theorem 3.1 in T. Banakh, arXiv 1211.0717v6, which is where we read it; we could not see the text of Solecki's paper). In T. Banakh, I. Protasov, S. Slobodianiuk, arXiv 1303.4612, one reads before Problem 10.11: "Also we do not know if amenability of groups can be characterized via extremal densities or packing indices". The theorem is one such characterization; another one is subadditive-density-forces-amenability. The second AI agent also tried to derive part 2 in a few lines from printed theorems, and did not succeed. A non-amenable group without free subgroups of rank 2 still has a free action of F_2 by maps of bounded displacement (Whyte), but this action does not respect the translates Fy, so Solecki's sets cannot be carried over by it. The narrowest honest claim is: for groups with a free subgroup of rank 2 part 2 was known, and the general case is one page from the theorem of Kesten and Day. We found no earlier version of part 2 for all groups (searches on 2026-12-16, one of them by a second AI agent). Of Solecki's paper we could open only the abstract, so we cannot exclude that it has more than Banakh quotes.

**What it is good for.** Results about densities with weights do not carry over to finite sets by themselves, on any group that is not amenable. This is why part (d) of Protasov's question is harder without weights: see small-sets-that-cover-a-group.
