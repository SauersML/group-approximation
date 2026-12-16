VERDICT: correct
REVIEWER: ga-wreath-referee-1
PROVER: ga-recognize

This review is about the second version of the route, with the amalgam `H *_K (K x Z)` and `A` in a separate tensor factor. It was checked from the start, not as a change to the first version. Every step was recomputed by hand, and the claim follows. No gap was found.

## What was checked

**Step 0.** Brown--Dykema--Jung, arXiv:math/0609080, Corollary 4.5 was opened: `M1 *_B M2` is embeddable in `R^omega` if `B` is hyperfinite and each `M_i` has separable predual and is embeddable. Its Section 4 also assumes that `B` sits unitally in both factors, that the traces agree on `B`, and that the free product is taken for the trace-preserving expectations. All hold here:
- `L(H)` and `L(K x Z) = L(K) (x) L(Z)` are embeddable with separable preduals, and both traces restrict to the canonical trace of `L(K)`.
- `L(K)` is hyperfinite for amenable `K` (Connes). Finite `K` is included.
- `L(G1 *_K G2)` is the amalgamated free product with its canonical trace, because a reduced word in letters outside `K` is not in `K`.

Pestov, arXiv:0804.3968, Theorem 8.5 says what is quoted. `N`, the tensor product of `L(Lambda)` and `L(A)`, is embeddable. The formula `tau(y u_a) = tau(y) tau(u_a)` is the product trace.

**Step 1.** `p_x` depends only on `x`, because `p` in `L(Z)` commutes with `u_k`. Conjugating by `u_g*` reduces the pair `(p_x, p_y)` to `(p, u_h p u_h*)` with `h = g^(-1) g'` not in `K`. With `p = t + d`, the two mixed terms vanish and `tau(d u_h d u_h*) = 0` by freeness over `L(K)`. This gives `t^2`.

**Step 2.**
- `b_x` is a homomorphism into the unitaries, because `p_x` and `u_a` lie in different tensor factors.
- `u_h b_x(a) u_h* = b_(hx)(a)`, because `u_h` commutes with `u_a`. So `b_o(a)` commutes with `u_k`, and `rho_t` is well defined on `H *_K (K x A)`.
- `pi` is well defined because `K` fixes `o`, and onto because the conjugates of the lamp at `o` give every place.
- `a^x` depends only on the coset, and `rho_t(a^x) = b_x(a)`.

**Step 3.**
- The normal form and the bounds (4) are right.
- The list of sets `I` is complete: one place; two elements at two places; at least three elements at two or more places.
- *One place.* The sum over nonempty `I` inside `{i : x_i = x}` is the ordered product of the `b_x(a_i)` minus 1, that is `b_x(f(x)) - 1`, with trace `t(tau(u_f(x)) - 1)`. Every `x` with `f(x) != 1` occurs among the `x_i`, so the total is `-s t`.
- *Two elements, two places.* `u_(a_i)` commutes with `p_(x_j)`, so `tau(c_i c_j) = t^2 tau((u_(a_i) - 1)(u_(a_j) - 1))`, at most `4 t^2` in absolute value.
- *At least three elements.* Two cyclic neighbours with different places exist, in the order `i, j`, and rotation is allowed by the trace property. Then `|c_i c_j|_2 <= 4 |p_(x_i) p_(x_j)|_2 = 4t` and `|r|_2 <= 2^(|I|-3) 2 t^(1/2)`. Cauchy--Schwarz gives the stated bound.
- *`h != 1`.* The telescoping estimate is right, also for `h` in `K`.

**Step 4.** For fixed `lambda`, `(1 - s lambda/k + O(k^(-3/2)))^k -> exp(-lambda s)`, also with complex errors, and `O(k^(-1/2))^k -> 0`. The order of limits is `k` first, `lambda` second. The diagonal choice over the countable group `G` is fine. The kernel of `pi` goes to 1 in the ultraproduct, `sigma` descends to `W` with trace `delta_1`, and `L(W)` is embeddable because each `M_n` is.

**Steps 5 and 6.** Injectivity for finitely many orbits, the increasing union for infinitely many, and the converse are right.

**The general statement.** After step 0 only hyperlinearity of `A` and of `H *_K (K x Z)` is used, for any subgroup `K`. This is what the claim says.

**Hand tests.**
- `H = 1`: `tau(b_o(a)) = 1 - t` exactly, and the powers tend to `exp(-lambda)`.
- `A = 1`: `b_x = 1` and `s = 0`.
- `K = H`: one place, `W = A x H`, and `tau(b_o(a) u_h) = 0` for `h != 1`.
- `H` finite, `A = Z/2` and `H = Z`: `tau(b_x(a) b_y(a)) = (1 - t)^2`, and the commutator of two lamps has trace `1 - O(t^2)`.
- Exact rational computation for `H = Z/3` and the nonabelian lamp group `A = S_3`: six words at `t = 1/100` and `1/10000`. All agree with (3), with error of order `t^2`.

**Citations in the claim.**
- Hayes--Sale Theorem 4.3, arXiv:1608.02610; Theorem 3.8 of arXiv:2401.04945; and Theorem 1.7 of arXiv:2408.15470 say what is used. Theorem 1.7 is for transitive actions. Several orbits follow by the argument of step 5.
- Alekseev--Bradford, arXiv:2601.18742: the paragraph before Theorem 6.11 does state the regular case for two hyperlinear groups and credits Hayes--Sale.
- Burton--Juschenko: the abstract matches.
- The description of what was on main is right. Item 3 of `binary-free-and-ordinary-coset-wreaths-share-hyperlinearity` gives all abelian lamps, since the dual of a countable abelian group with Haar measure is a factor of a Gaussian space.

## Problems

None. The corrections from my first review are in the text.

## Weakest point

The one deep input is Corollary 4.5 of Brown--Dykema--Jung, for infinite amenable stabilizers. For `K = 1` the older free product case is enough. Inside the proof the most delicate line is the third kind of set in step 3, and it holds.

## What was not checked

- The proof of Corollary 4.5.
- Novelty. No search was made, to avoid sending the statement out.
- The sources behind the "Limits" paragraph and the proof of Burton--Juschenko. The route does not use them.

## Edited nodes

The changed lines of `perm.md`, `reg.md` and `central.md` are right. In `perm.md` the new entry for amenable stabilizers replaces the wrong one that I reported.
