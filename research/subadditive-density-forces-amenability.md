---
rg: 2
id: subadditive-density-forces-amenability
kind: claim
title: A group whose right Solecki density is subadditive is amenable - in every non-amenable group some set and its complement both have density zero (a question of Solecki, from a theorem of Kennedy, Raum and Salomon)
artifacts: []
---
Let G be a discrete group and A a subset. Take a finite list g_1,...,g_k in G (repetitions allowed) and look at the copies g_1 A,...,g_k A. A point x sees the share #{i : x in g_i A}/k of the copies. The **share** of A is

    s(A) = inf over all lists of sup over all x of #{i : x in g_i A} / k.

This is the right Solecki density σ_R(A) = inf_μ sup_y μ(Ay), where μ runs through the finitely supported probability measures on G. For a finite group s(A) = |A|/|G|. For an amenable group s(A) is the largest value m(A) of a left-invariant mean m (T. Banakh, arXiv 1211.0717, Theorem 3.5), so s(A ∪ B) <= s(A) + s(B) (Solecki).

**Theorem.** For every discrete group G the following are equivalent.
1. G is amenable.
2. s is subadditive: s(A ∪ B) <= s(A) + s(B) for all A, B.
3. There is no set A with s(A) = 0 and s(G \ A) = 0.

**What was asked.** Banakh calls a group *Solecki amenable* if σ_R is subadditive, and writes: "It is not known if each Solecki amenable group is amenable (see [55, §7])" (arXiv 1211.0717, before Theorem 3.7). In arXiv 1312.5078 the question is Problem 4.22 and is credited to Solecki. Banakh proves the equivalence with Z x G, or F x G for larger and larger finite groups F, in the place of G in (2). The theorem says that G itself is enough.

**Where the proof comes from.** The main step is not ours. M. Kennedy, S. Raum and G. Salomon (arXiv 2012.07276, Theorem 7.5) prove that G is non-amenable if and only if there is a set A such that A and its complement are both *strongly completely syndetic*. By von Neumann's minimax theorem, a set is strongly completely syndetic exactly when its complement has share 0. That is the whole proof. We found the connection written nowhere (five web searches on 2026-12-16; none of the papers listed as citing these three is about it by its title, but only one of them was read), so the question may still have been answered elsewhere.

**What it does not say.** The density σ^R, in which μ must be uniform on a finite *set*, can be much larger than σ_R, for example in every group that contains a non-abelian free subgroup (Solecki), and in fact in every group that is not amenable: weights-count-differently-off-amenable-groups. Nothing is claimed about it. So parts (a) and (d) of Protasov's Problem 12.6 in arXiv 1211.0717, which ask whether G must be amenable if in each partition into n cells some cell has σ^R >= 1/n, or σ^R > 0, are answered here only with σ_R in the place of σ^R. In that form they are printed in arXiv 1303.4612, Problem 10.11, (a) and (d), and the answer is yes. Part (a) with σ^R also has the answer yes, by another proof: every-colour-rarer-than-its-share.

*Example.* In the free group with generators a, b let A be the set of reduced words that begin with a. The copies A, bA, bbA, ... are disjoint, so s(A) = 0. The set a^(-1)A consists of all words that do not begin with a^(-1), so the complements of its copies by 1, b, bb, ... are disjoint. Moving a set does not change its share, so s(G \ A) = 0. (This set is Example 3.20 of Kennedy, Raum and Salomon. That the free group is the union of two sets of density zero is older: Banakh, arXiv 1211.0717, Example 3.2, takes the words that begin with a or a^(-1) and the rest, and proves it even for σ^R.)

A use: fair-votes-on-infinite-groups.
