---
rg: 2
id: op-hadwiger-one-symmetric-citation
kind: route
title: The main theorem of Sun and Vritsiou on 1-symmetric bodies
target: op-hadwiger-one-symmetric
requires: []
---
Source: W. R. Sun, B.-H. Vritsiou, *On the illumination of 1-symmetric convex bodies*, https://arxiv.org/abs/2407.10314 ; quoted from the arXiv version (the journal version, Pure Appl. Funct. Anal. 10 (2025), may number the theorems differently).

**Theorem E** (quoted; it is Theorem 23 in Section 5). "Let n ≥ 3 and let B ∈ S^n with dist(B,[−1,1]^n) > 1. Then we can slightly modify the set I^n from Theorem D to get an illuminating set for B as follows: we completely remove one pair of directions from I^n, and also slightly alter the 'small' coordinates of another pair […]. It follows that I(B) ≤ 2^n − 2."

In the paper `S^n` is the set of convex bodies in `R^n` that are invariant under coordinate permutations and sign changes and have `e_i` on the boundary for all `i`. Every body in the claim has a dilate in `S^n`. For `B ∈ S^n`, `dist(B,[−1,1]^n) = inf{α >= 1 : [−1,1]^n ⊆ αB}`, which is 1 iff `B = [−1,1]^n`. So the hypothesis says that the body is not a cube, and this is the claim.
