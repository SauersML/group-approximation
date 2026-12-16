VERDICT: correct
REVIEWER: ga-actions-ref-1
PROVER: ga-actions

I read the statement and the proof, and no other file of this folder. I re-derived each step by hand. The only source I opened is arXiv 1410.2518. The other standard facts (Hulanicki's theorem, continuity of induction, the tensor formula for induced representations) I checked from memory, not against a source. No computer check was made.

## The cited theorem

arXiv 1410.2518 (Breuillard, Kalantar, Kennedy, Ozawa), latest version v3, 26 October 2016. Theorem 4.1 there: for a discrete group `G`, every tracial state `tau` on `C*_r(G)` concentrates on the amenable radical, that is, `tau(lambda_s) = 0` for `s` outside it. In v2 it is also Theorem 4.1, in the form `tau = tau o E` with `E` the conditional expectation onto the algebra of the radical. The quotation is accurate, and the number is right in both versions. There is no countability or other hypothesis that the proof misses.

## Part (a)

* Lifting. A projection of the corona lifts to projections, and a unitary lifts to unitaries (polar decomposition for large `i`, the value 1 for small `i`). `alpha(1)` is not 0, so infinitely many `e_i` are nonzero. After the indices with `e_i = 0` are dropped, the corner of the corona is the corona of the corners, and `alpha` is unital.
* Traces. `lim_w tr` kills sequences that tend to 0 in norm, so it is a tracial state on the corona, and it pulls back to a tracial state because `alpha` is unital. Theorem 4.1 gives the value 0 at each `g != 1`. This holds for every nonprincipal `w`, so the ordinary limit is 0.
* Norms. `limsup ||alpha_i(x)|| = ||x||` gives the upper bound for all large `i`, and the lower bound for infinitely many `i`, for each `x` in `F`. A finite direct sum takes the maximum of the norms, the maximum of the defects and a convex combination of the traces. All three estimates survive.
* Diagonal choice. The group ring over `Q(i)` is countable and `l^1`-dense in `C[G]`, and both sides of condition 2 are 1-Lipschitz for the `l^1` norm. Correct.

## Part (b)

* Step 1. `lambda_S o q = Ind_N^E(1)`, and `Ind(1) (x) rho = Ind(rho|_N)`. `rho` is a true unitary representation of `E` on `H`, because it is a homomorphism into `U(Q_D)`. `H` may be nonseparable; this does no harm. Amenability of `N` gives `rho|_N` weakly contained in `lambda_N`, and induction gives weak containment in `lambda_E`. The norm on `l^2(S) (x) H` is the minimal tensor norm. The direction of the inequality is the right one.
* Step 2. The product state exists on the minimal tensor product. Its values at `Phi(g)` are as stated in all three cases (`g` outside `N`, `g != 1` in `N`, `g = 1`). It agrees with `tau_E` on `C[E]`, so on `C*_r(E)` by continuity. `tau_E` is faithful, so `Phi` is injective. No faithfulness of `t_w` or of `rho` is used.
* Step 3. Exactness of `A` is used exactly where it is needed, to identify the kernel with `A (x) sum M_(D_i)`. The map onto `A (x)_min Q_D` is surjective, so the quotient norm is the norm there. `1 (x) p_m` is a central approximate unit of `J`. The norm of `y(1 - 1 (x) p_m)` is the supremum of `||y_i||` over `i > m`, so the limit is the limsup.
* Step 4. Condition 2 for `S` makes the map from `A` to the corona over any infinite set of `j` isometric. It is a *-homomorphism: `alpha_j(1) -> 1`, so `alpha_j(s^-1)` is asymptotically `alpha_j(s)*`. `M_(D_i)` is fixed and finite-dimensional, so it commutes with product and sum. A sequence whose limsup along every infinite set is the same number converges to it. So the limit over `j` exists.
* Step 5. The order of choices is sound: first `I`, then `j(i)` for each of the finitely many `i` in `I`. The norms are within `2 eps`. The defect of a tensor product of unitaries is at most the sum of the two defects. The normalized trace of a tensor product is the product. For `g` outside `N` the first factor is small, and for `g != 1` in `N` the second is.

## Tests of the statement

* `N` trivial: the trace condition on `rho_i` is empty, `rho_i = 1` is allowed, and the claim is the hypothesis on `S`.
* `S` trivial, `E = N` amenable: the claim is that `rho` is faithful on `C*(E) = C*_r(E)`. True, because the limit trace is the canonical one.
* `E = Z`, `N = 2Z`, `S = Z/2`, chosen so that `rho_i` alone fails. Let `rho_i(1)` be diagonal with entries `exp(pi sqrt(-1) k / i)`, `0 <= k < i`. The traces at nonzero even integers tend to 0, but `tr rho_i(1) -> 2 sqrt(-1) / pi`, and for `x = 1 + sqrt(-1) u` the norms tend to `sqrt 2`, while `||x|| = 2`. After tensoring with the regular representation of `Z/2` the spectrum fills the circle, the norm tends to 2 and the odd traces vanish. So the remark that nothing is assumed about `rho_i` against the regular representation is right.
* `E = N x S`: `rho_i` pulled back from `N` works. The first factor of the trace handles every `g` outside `N`.
* `E` amenable with any `N`: `S` is amenable, so `A` is nuclear, and nothing conflicts.
* The second hypothesis of (b) is also necessary for the conclusion (take `rho_i = theta_i`). So the statement cannot fail because the `rho_i` are too weak.
* Hypotheses. Countability of `E` is stated and passes to `N` and `S`. No separability of `Q_D` is used. I found no counterexample.

## Weakest point

Step 3. It is the only place where exactness of `C*_r(S)` enters. Without it the kernel may be larger than `J`, and then only `limsup ||x_i|| >= ||x||` follows, not the upper bound. With exactness assumed, the step is complete. The next weakest is Step 1, which uses three standard facts with no reference.

## Smaller corrections (none affects the verdict)

1. Step 1: give references for the tensor formula for induced representations, for Hulanicki's theorem and for continuity of induction.
2. "We may take `rho_i(1) = 1`" deserves its reason: `||rho_i(1) - rho_i(1)^2|| -> 0` and unitarity give `rho_i(1) -> 1` in norm, so the change keeps both hypotheses.
3. Statement (a) should say that `G` is countable; now this comes only from the Definition. Statement (b) should say that `(rho_i)` is a sequence.
4. Notation: `e_i` is a projection in Part (a) and `e_j` a matrix size in Part (b); `i` is an index and also the imaginary unit in `Q(i)`; `Q_D`, `Q_e` and `Q(i)` are close to each other.
5. Part (a): say that infinitely many indices stay after the dropping, because `alpha(1) != 0`.
6. Possible simplification. The hypotheses pass to every infinite set of indices `i`. So Steps 1 to 3 show that `||x_i||` converges to `||x||`, and the finite direct sum over `I` is not needed. The same holds in Part (a): over every infinite index set the limit trace is `tau_G`, which is faithful, so `alpha` stays injective there and the norms converge.
