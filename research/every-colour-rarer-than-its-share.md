---
rg: 2
id: every-colour-rarer-than-its-share
kind: claim
title: A group can be painted with n colours, for some n, so that every colour is rarer than 1/n everywhere, exactly when it is not amenable - and then the densities of the colours can add up to as little as one likes (part (a) of a question of Protasov)
artifacts: [research/artifacts/rare-colours/two_rare_colours.svg, research/artifacts/rare-colours/rare.py]
distinct_from:
  subadditive-density-forces-amenability: that uses weighted lists of places, where two cells of density 0 are enough by a theorem of Kennedy, Raum and Salomon; this counts in finite sets of places without weights, where that argument does not apply.
  one-set-paradox-in-every-nonamenable-group: that asks for one set with more disjoint copies than are needed to cover the group; this is about densities of all cells of a partition and says nothing about disjoint copies.
---
![Two colours of the free group, each hardly ever seen in its own window](artifacts/rare-colours/two_rare_colours.svg)

Paint every element of a group with one of n colours. One would think that some colour must be used for at least the part 1/n of all elements. How could every colour be rarer than that? On an infinite group it depends on how one counts, and the answer tells exactly which groups are amenable.

**How we count.** Let A be a subset of the group G. A *window* is a non-empty finite set F in G; seen from x in G it shows the places Fx. The **density** of A is

    d(A) = inf over all windows F of sup over all x in G of |A ∩ Fx| / |F|.

So d(A) < c means that there is a window through which A is always seen with a part less than c, wherever one stands. This is the right Solecki density σ^R(A) in the notation of T. Banakh. For a finite group d(A) = |A|/|G|. Different sets may be looked at through different windows.

**Theorem.** Let G be a group.

1. If G is amenable, then d(A_1) + ... + d(A_n) >= 1 for every partition of G into sets A_1,...,A_n.
2. If G is not amenable, then for every ε > 0 there are a number n and a partition of G into n sets A_1,...,A_n with d(A_i) < ε/n for every i.

So the least possible sum of the densities of the cells of a finite partition is 1 for amenable groups and 0 for all others (as an infimum); nothing in between occurs.

**The printed question.** I. V. Protasov asked (Problem 12.6 in T. Banakh, *The Solecki submeasures and densities on groups*, arXiv 1211.0717): "Is a group G amenable if for each partition G = A_1 ∪ ... ∪ A_n there is a cell A_i of the partition satisfying one of the conditions: (a) σ^R(A_i) >= 1/n, (b) pack(A_i) <= n, (c) cov(A_i A_i^(-1)) <= n, (d) σ^R(A_i) > 0, (e) pack(A_i) < ω?" Part 2 with ε = 1 answers (a): yes.

In T. Banakh, I. Protasov, S. Slobodianiuk, *Densities, submeasures and partitions of groups*, arXiv 1303.4612, Problem 10.11, the same list is printed with a smaller density, in which the places in the window may have weights. There (a) and (d) both have the answer yes already with two cells, by the theorem of Kennedy, Raum and Salomon (see subadditive-density-forces-amenability).

**What is not answered.** (d) for the density without weights: is there, in every group that is not amenable, a partition into finitely many cells of density 0? Our number n may grow when ε gets small. For many groups the answer is yes, for example for all groups that are not amenable modulo an infinite normal subgroup; in general it is open: small-sets-that-cover-a-group, where the state of all five parts is listed. Parts (b), (c) and (e) are not answered here either. For (b) and (e), about the number pack(A) of disjoint copies of A, see one-set-paradox-in-every-nonamenable-group and two-translates-three-disjoint-iff-free-subgroup.

*The picture.* In the free group with generators a and b let A be the set of words that begin with a or a^(-1), and B the rest. The window {b, bb, ..., b^n} shows at most one point of A, wherever one stands, and the window {a, aa, ..., a^n} at most one point of B. So d(A) = d(B) = 0: two colours, and both are hardly ever seen. This example is Banakh's (arXiv 1211.0717, Example 3.2). Some groups without a free subgroup of rank 2 also have two colours of density 0, for example the product of Z with a free Burnside group that is not amenable: small-sets-that-cover-a-group. The theorem here does not give them.

**What was known.** Part 1 (Solecki; Banakh, Theorem 3.5 and Corollary 3.6), and part 2 for groups that contain a free group of rank 2, by the example, copied to every right coset of the free subgroup. We found no answer for all groups (three web searches on 2026-12-16, excerpts only). The proof uses H. Furstenberg's boundary: a group that is not amenable moves the points of some compact space so strongly that every probability measure on it can be squeezed towards a single point.
