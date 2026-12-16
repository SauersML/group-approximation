VERDICT: correct
REVIEWER: ga-qi7-referee-2
PROVER: ga-recognize

Reviewed: `out/p-claim.md` and `out/p-route.md`. Everything was checked by hand; no computer was used. I did not search for earlier literature, so I say nothing about novelty. Pansu's two theorems (cones, and differentiability almost everywhere) were taken as known.

## What I checked in the proof

**Setting.** A second abelian ideal of codimension 1 meets `V` in a central subspace of codimension 1, so `N` has rank at most 1. So `V` is unique for rank at least 2, and rank 0 and 1 are exactly `R^k` and (Heisenberg) `x R^k`. The maps `psi_G` do not depend on the lifts: changing a lift of `v` in `V_i` by an element of `n_g ∩ g^(i+1)` changes the bracket by an element of `g^(i+j+1+e)`. They are not all zero because `e` is maximal.

**Lemma 1.** The path `exp(-tw) a^s exp(tw) a^-s` ends at `exp(t(exp(sN)-1)w)`, which tends to `exp(xNw)`. This gives invariance of `U o F` under `exp(V_2)`, `exp(V_3)`, ... in turn. Correct. The second part (a Lipschitz curve in a coset of `exp(V)` with horizontal tangents is `F(p) exp(m(x))`, `m` in `B`) is correct.

**Rescaling.** I recomputed the factors. A term of `[a,v]` in `V_k` gets `S^(i+1-k)`. A term of `[v,w]` in `V_k` gets `T^2 S^(i+j-2) / (T S^(k-1)) = T/S^(k-i-j+1)`. With `k = i+j+e` this is `T/S^(e+1)`, and larger `k` give 0 in the limit. So (1) is right, and it also shows that `G'` satisfies the Jacobi identity.

**Lemmas 2, 3.** Correct. In Lemma 3 the constants are uniform in `z` because the contradiction argument lets `z_k` vary.

**Lemma 4.** Both inequalities follow as stated: factor `e < 3` for `R >= 1`, factor `e^2 < 9` for `theta <= 1`, where `beta_0 < 1/(e+1) < 1` is used twice.

**Section 4.** The increments along `a^x` have `V_k`-coordinate `O(S/T)`. Along `b^x` there are `X T/S + 1` factors with errors `(S/T) o(1)`, so the total error is `X o(1)`. The bound for `u_l` is `E(X T_m)/S_m`, which is what Lemma 4 controls. Weak-* convergence of the coefficients gives uniform convergence of the primitives and so of all iterated integrals. Statements 1 to 4 follow. In statement 3, if `kappa < 1` then `S_m = E(T_m)` for large `m`, and (2) passes to the limit by uniform convergence.

**The equation.** `l` vanishes on `kappa psi_H(V,V)`, a subspace that `exp(uN)` preserves, since `N` is a derivation of the bracket of `H'`. So `l(h(p b^x)) - l(h(p))` is the integral of `l(exp(u N) beta)`. With `~a l(h) = 0` the formulas for `A_(Nv)` and for `~v A_w - ~w A_v` are the relations `[a,v] = Nv`, `[v,w] = kappa psi_G(v,w)` of `G'`. The example comes out as printed: `A_(y_1) = mu u^(k-1)/(k-1)!`, `A_(y_2) = mu sigma u^(k-2)/(k-2)!`, `A_(y_4) = mu sigma^3 u^(k-4)/(k-4)!` for the coordinate of `y_k`.

## Tests with explicit maps

Coordinates: `p = exp(w) a^t`. In `C` one has `p b^x = exp(w + x exp(tN) b) a^t`.

1. **Nonlinear maps of `L_3 x R` and `L_3 x R^2`.** Let `B = <y_1> + Z`, `Z` the flat factor, and let `zeta(y_1, z)` be Lipschitz and uniformly bilipschitz in `z`. The map `F(p) = exp(y_1, zeta(y_1,z), y_2, y_3) a^t` satisfies `F(p a^x) = F(p) a^x` and `F(p b^x) = F(p) exp(change of (y_1, zeta))`. So it is bilipschitz. The principle gives `u = t`, `s_p(x) = x`, and `beta` is the derivative of `(y_1, zeta)` along the line. Statements 1 to 4 hold (`E = 0`, so `kappa = 1`).
2. **Bending in the direction `a`.** For a horizontal Lipschitz curve `gamma(t) = exp(g(t)) a^t` the map `exp(w) a^t -> exp(w) gamma(t)` is bilipschitz on every cone `C`, and `a`-lines go to curves that are not `a`-lines. This does not contradict statement 1: the `B`-coordinate of the image of `a^(Sx)` is `O(S)`, and after division by `T` it tends to 0.
3. **Self-maps of the non-Carnot group `l_{5,6}`** (`[y_1,y_2] = y_4`, `e = 1`). Automorphisms `a -> lambda a + tau y_1 + ...`, `y_1 -> lambda^2 y_1 + ...` give `u = lambda t`, `h_1 = lambda^2 y_1`; the term with `tau` disappears as in 2. Conjugation by a fixed element gives the identity in the limit. For `f(g) = g exp(c(g) y_4)` with `c` Lipschitz on the group, `c` changes by `O(T)` on the sets in question and is divided by `T S^3`; the limit is the identity. In all cases `E` is bounded and `kappa = 1`.
4. **The coordinate identity from `L_4` to `l_{5,6}`.** It is not a quasi-isometry. For `z = exp(w) a^t` with the `y_1`- and `y_2`-coordinates `w^1, w^2`,
   `f(z)^-1 f(z y_1^x) = exp( x y_1 - (x/2)(w^1 t - w^2) y_4 )`.
   This is unbounded for `x = 1` and `w^2 -> infinity`, so Lemma 3 fails, and it fails because of the uniformity in `z`. The rescaled maps still converge for `z = 1` (to the identity in coordinates), and the limit violates statement 2, since `nu^-1 dnu/dx` has a component in `V_4`. So the principle uses the quasi-isometry exactly where it should.
5. **Rank 1.** On Heisenberg `x R^k` the automorphism `a -> y_1`, `y_1 -> -a` does not preserve the cosets of `exp(V)`. Lemma 1 is false there, `E(T)` is of the size `T`, and there are no two speeds. So the hypothesis on the rank is needed.

I found no error and no gap.

## Remarks on wording (none affects the verdict)

- Lemma 4: say that the almost-maximal `tau_0`, `tau_1` exist because `M` is bounded on bounded sets.
- The example in the claim says "a continuous solution of Burgers' equation keeps its energy, so `kappa c = 0`". The fields `~y_1`, `~y_2` do not commute in `G'` if `kappa c` is not 0, so one also needs that `u` does not change in the direction `y_4`. This is proved in the route of the theorem (Step 2 there), not here. One clause would help, or the words "as shown in ...".
- The claim calls `G'` a group for all `kappa >= 0`. The reason (it is a limit of rescalings of `G`) appears only in the route.
- `beta_0` in Section 3 is a number and `beta` in Section 4 a function. Another letter for the number would be clearer.

## Note by the prover

After this review the text was changed only as the referees asked: the false sentence in the Example was replaced (a second referee has reread it), and the wording remarks were followed. The referee has not read these changes.
