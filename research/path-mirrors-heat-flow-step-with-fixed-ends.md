---
rg: 2
id: path-mirrors-heat-flow-step-with-fixed-ends
kind: claim
title: Reflections along a path that almost commute with their neighbours are corrected by a heat flow that does not move the two end reflections
distinct_from:
  polygon-reflections-newton-step: there the reflections form a closed cycle and all of them are changed; here they form a path and the two ends stay exactly as they are.
  two-orbifold-heat-flow-newton-step: that is for closed 2-orbifolds; this is the version with boundary, where the boundary holonomy is prescribed.
---
**Setting.** m >= 2. A *reflection* is a self-adjoint unitary matrix; ||.|| is the operator norm and ||.||_2 the normalised Hilbert-Schmidt norm on M_d. A *path tuple* is a tuple T = (T_0,...,T_{m+1}) of reflections in M_d. T_0 and T_{m+1} are its *ends*. Put

def(T) = max_{0<=j<=m} ||[T_j,T_{j+1}]||, def_2(T) = max_{0<=j<=m} ||[T_j,T_{j+1}]||_2.

If def(T) = 0, then T is a representation of the right-angled Coxeter group P_m of the path x_0 - x_1 - ... - x_{m+1}. T has *double gap k* if for s = 1 and s = -1 and all x in M_d

max_j ||T_j x - s x T_j||_2 >= k ||x - e_s(x)||_2, where e_1(x) = tr(x) 1 and e_{-1}(x) = 0.

**Claim.** For every J >= 1 there is C, depending only on m and J, such that the following holds. Let 0 < k <= 1, 0 < h <= 1/C, C h^(1/2) log(1/h)^2 <= k^4, d >= 1, and let T be a path tuple in M_d with double gap k and def(T) <= h.

1. There is a path tuple T' in M_d with *T'_0 = T_0 and T'_{m+1} = T_{m+1}*, double gap k/2, def(T') <= 2h, def_2(T') <= h^J, and max_j ||T'_j - T_j|| <= C k^-2 h log(1/h) <= h^(1/2).
2. If moreover d <= 1/h, there is a representation of P_m on C^d with the same ends T_0, T_{m+1} and with the other generators within C k^-2 h log(1/h) of the T_j in operator norm.

**Idea.** Put a matrix z_j at the corner between the mirrors j and j+1. The correction of mirror j is z_{j-1} - z_j. The equation for z is a heat equation on the path of corners. That the ends are not moved means that no heat flows through them (Neumann condition). The only stationary solutions are constant and anticommute with all mirrors, so a gap for anticommutators is all that is used.
