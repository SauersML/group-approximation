---
rg: 2
id: lin-grid-puzzles-exclude-no-group-proof
kind: route
title: "In a finite von Neumann algebra every element is a limit of invertible ones, so the distance to normal elements is governed by the self-commutator alone"
target: lin-grid-puzzles-exclude-no-group
requires: []
---

**Quoted.** I. Kachkovskiy and Y. Safarov, *Distance to normal elements in C\*-algebras of real rank zero*, J. Amer. Math. Soc. 29 (2016), arXiv:1403.2021, Theorem 1.1: there is a constant `C` such that for every unital C\*-algebra `A` of real rank zero and all `a` in `A`

    dist(a, N_f(A))  ≤  C ( ||[a, a*]||^(1/2) + d_1(a) ).

Here `N_f(A)` is the set of normal elements with finite spectrum, and `d_1(a)` is the supremum over complex `λ` of the distance from `a - λ` to the connected component `GL_0(A)` of the invertible elements. By Remark 1.2 there, every von Neumann algebra has real rank zero, and all its invertible elements lie in `GL_0`. *(Read in the arXiv version by a reading agent.)*

**Proposition 1.** Put `a = X + iY`. Then `[a, a*] = -2i [X,Y]`. In a finite von Neumann algebra every element is `b = u|b|` with a unitary `u`, because the partial isometry of the polar decomposition extends to a unitary. So `b` is the limit of the invertible elements `u(|b| + e)` for `e -> 0`, and `d_1(a) = 0`. Since `[X,Y]` is not 0, there is `N` in `N_f(M)` with `||a - N|| ≤ 2C ||2[X,Y]||^(1/2)`. Let `X'` and `Y'` be the real and imaginary part of `N`. They commute because `N` is normal, they have finite spectrum, and each of `||X - X'||` and `||Y - Y'||` is at most `||a - N||`. QED

**Proposition 2.** Let `G = <F | R>`, `M = L(G)` and `f` the left regular representation. Then `f(r) = 1` for all `r` in `R`. If `w` is not trivial in `G`, then `f(w)` sends the unit vector at 1 to a unit vector orthogonal to it. So `||f(w) - 1|| ≥ √2`, against the assumption. QED
