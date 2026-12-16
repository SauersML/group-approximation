---
rg: 2
id: peelable-tiles-survive-random-sections-proof
kind: route
title: Peel a finite set and tile it greedily, then lift a finite set of the quotient by the random section
target: peelable-tiles-survive-random-sections
requires: []
---
**1.** Let B ⊂ H be finite. Remove a free element from B, then a free element from the rest, and so on. This gives an order x_1, …, x_n of B (the element removed first is x_n) and indices i(m) such that x_mQ_{i(m)} contains none of x_1, …, x_{m−1}. Go through m = 1, …, n. If x_m lies in a translate of T that was chosen before, do nothing. Otherwise choose cT with c = x_mz_i⁻¹, i = i(m). It contains x_m.

*This translate is disjoint from each translate c'T chosen before.* Here c' = x_lz_j⁻¹ with l < m. Suppose that ct = c't' with t, t' in T. As x_m was not covered, ct ≠ x_m, so z_i⁻¹t ≠ 1. And x_l = c'z_j = ct t'⁻¹z_j = x_mz_i⁻¹t t'⁻¹z_j lies in x_mQ_i, a contradiction.

So every finite set B is covered by disjoint translates of T. The sets C ⊂ H for which the translates cT, c in C, are disjoint and cover B form a closed nonempty subset of {0, 1}^H, and these subsets decrease when B grows. By compactness some C works for all B. So T is a tile.

**2.** Write ḡ = π(g), F̄ = π(F), Z̄ = {z̄_1, …, z̄_k}, T̄ = π(T), and let Q̄_i be the sets for (F̄, Z̄) in Ḡ. If z̄_i⁻¹t̄ ≠ 1 then z_i⁻¹t ≠ 1. So every element of Q̄_i is π(q) for some q in Q_i.

Let B ⊂ Ḡ be finite and nonempty, and suppose that no element of B is free in B. Take any value of the random section s. The set s(B) has |B| elements, so it has at least κ|B| free elements s(x), x in B. Let s(x) be one of them, with index i. Since x is not free in B, there is q in Q_i with xq̄ in B and xq̄ ≠ x; in particular q ≠ 1. If s(xq̄) = s(x)q, then s(x)q would be an element of s(B) in s(x)Q_i different from s(x), a contradiction. So s(xq̄) ≠ s(x)q.

Hence there are always at least κ|B| pairs (x, q), with x in B and 1 ≠ q in ∪Q_i, such that s(xq̄) ≠ s(x)q. Writing q as a word of length |q| in A we see that this happens for a given pair with probability at most |q|η. So the expected number of pairs is at most |B| · η · Σ|q| < κ|B|, a contradiction. So every nonempty finite subset of Ḡ has a free element, and T̄ is a tile by part 1.

**3.** Choose the two random sections s : H' → H and s' : H'' → H' independently and take s ∘ s'. If s(s'(gā)) ≠ s(s'(g))a, then s'(gā) ≠ s'(g)ā, or s(hā) ≠ s(h)a for h = s'(g). Since s is independent of h, the probabilities are at most η' and η. ∎
