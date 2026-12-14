# Elementary shortcuts for two tapes

I did not get a no-spectral-comparison packing proof. Three alternatives to parts of the one-scale argument follow; the first is especially short. No property T is used. Not formally checked.

## Continuity by a Gram inequality, no triangular estimate

Use `choi-final-audit.md` notation: $S=BB^*, T=DD^*$, $h_a(x)=a/(x+a)$, $W_a\ge0$, $\sum_a W_a=I$. The resolvent identity gives the payoff difference $-\operatorname{Tr} C(S-T)$ where $C=\sum_a h_a(T) W_a h_a(S)$. Put $c_a(x)=\sqrt{ax}/(a+x)$. Exactly

$$C\sqrt S=\sum_a W_a h_a(S)\sqrt S-\sqrt T K,\qquad K=\sum_a c_a(T) W_a c_a(S).$$

The first term has HS norm at most one: on each unit $S$-eigenvector of value $x$ it acts by $\sqrt x$ times the positive contraction $\sum_a h_a(x)W_a$. And $\|K\|_{op}\le1/4$: the column map $v\mapsto (W_a^{1/2} c_a(S)v)_a$ has norm at most $1/2$, likewise for $T$, and $K$ is their cross Gram. Indeed Cauchy–Schwarz in the integral $c_a(S)=\int_0^\infty\sqrt a e^{-at}\sqrt S e^{-St}\,dt$ gives

$$\sum_a\|W_a^{1/2} c_a(S)v\|^2\le\tfrac12\int_0^\infty\|\sqrt S e^{-St}v\|^2\,dt\le\tfrac14\|v\|^2.$$

Consequently $\|CB\|_{HS}=\|C\sqrt S\|_{HS}\le5/4$, and by symmetry $\|C^*D\|_{HS}\le5/4$. Expand $S-T=B(B-D)^*+(B-D)D^*$ for list Lipschitz constant $5/2$.

## No minimax optimizer required

Let $F_A(X)$ be the average of the $n$ **completed**, pulled-back, leave-one-out tests in the opposite good set for a good $A$ input $X$. It is continuous: use the canonical columns of the positive square root of the state throughout, and the explicit smoothing, mixture, multiplication and completion maps. Brouwer on the two compact convex good sets gives $X_K,X_J$ satisfying $F_K(X_K)=X_J$, $F_J(X_J)=X_K$. In one orientation $U(X_A,F_A(X_A))\ge1/2$ by antisymmetry. Convexity in the second slot gives the same lower bound on the **average** against completed tests. Transfer back by continuity and conjugation, then use concavity as before. This swaps one standard theorem for another, not a game-free elementary proof.

## Identity in the test

**Simplest:** just add $Y$ to the original test, $D_*=(Y+Y^2+YQY+Y^3)/4$. This retains all original families, is self-adjoint with no extra bookkeeping, and $z=I$ gives $F_h(T)\simeq F_h(S)$ directly in summed HS. Thus (C) in `one-scale.md` is immediate after $L_C F_h(S)\simeq0$; no commutator transfer through $v_l v_j$ is needed there.

Alternatively one can take $D_*=(Y+BY+B^*Y+Y^3)/4$ (here $B$ denotes its one-unitary channel). For chart transport use its adjoint symmetrization: replacing $YB$ by $BY$ and $YB^*$ by $B^*Y$ costs $o(1)$ by the common mark commutator bound, also on leave-one-out lists. The unsymmetrized state is still legitimate in the payoff and Jensen identity. The $z=I,B$ terms give $F_h(T)\simeq F_h(S)$ and $[F_h(S),L_B]\simeq0$ directly in summed HS. Thus after $L_C F_h(S)\simeq0$ the same holds for $T$ immediately, without the second transfer through $v_l v_j$ in (C) of `one-scale.md`. Use $z=v_l v_j$ for the remaining reflected-path estimate unchanged. This is a small trade of chart bookkeeping for operator bookkeeping.

The direct MF angle reversal still fails on rank-concentrated matrices: a relator differing from identity by a sign on one line has normalized HS defect $2/\sqrt d$, while its conjugation moves an off-diagonal matrix unit meeting that line by twice the unit's norm. Restricting to row/column-bounded lists repairs the word estimates but not the square-subspace singular-value reversal. I found no way of making a maximal packing of such lists stable under the reverse transport.