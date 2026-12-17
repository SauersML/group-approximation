VERDICT: correct
REVIEWER: ref-counting
PROVER: strike-1

# Review: a group fits into its own coins at every density or at none below 1

The verdict stands for the repaired pages `self-fit-at-every-density-or-none-below-one` (sha256 e084be59b158) and its proof (3aa63136287d), which I read after the first draft. In the first draft Theorems A and B and the addition on Bernoulli shifts were correct, but one sentence after Theorem B was false (R1). All four repairs below are in; the false sentence is now the Corollary, and the addition is Proposition C.

16 December 2026. First read: the draft `fits-in-itself.md`, sha256 7b1c1b1bb5f7. By hand. I had no part in writing it. The open question behind it was not touched. The parts "Iterating" and "Scaling" under "Why softer arguments cannot work" are comments, not theorems; I did not check them.

## Theorem A, step "Products" (read first)

Correct. In detail:

- **Finite rule.** After the cut to finitely many `g`, every condition (one value, value in `M`, no two points with one image, the products `c(bz) = (cb)z`) is about finitely many `g`, so it is seen on finitely many coordinates. Each holds almost surely for the original copy, so it fails on a small set after the approximation. Maps made of pieces of `y -> gy` that are injective preserve the measure.
- **Reading.** Whether `z` in `M1` is good depends on `Y` only, and `q^-1 z` are different points for different `q`. So, given `Y`, the finite configuration `y_z` is an independent sample with the right law. `(q^-1 g)z = q^-1(gz)` holds at good `z`, so `y_(gz) = g y_z` on the needed coordinates.
- **Nothing new can go wrong.** The only point that needs care is injectivity. Let `w = gz = g'z'` be a common image, with `z, z', w` good. Then `z = g^-1 w` and `z' = g'^-1 w`, so both configurations are read off from the one configuration at `w`. A collision would be a finite configuration of probability 0. This is why `b` is defined only where `gz` is good, and the text does ask for that. The product rule needs `z`, `gz`, `g'gz` good, which costs a constant times `r''`.
- **Order of choices.** First `r'` and the copy of mass `t2`, then the finite rule with its number of levels, `Q` and `E`, then `B'` and `r''`. In this order the errors are small. The text has this order.
- **Mass.** `t1 t2` up to a small error, since `y_z` has the law of `Y`.
- **Y' is Y.** `M1 x N` and `Y x N` have infinite mass over an ergodic relation, so the bijection inside orbits exists and depends on `Y` only. Right.

Cutting, padding, sums and the alternative (`k t^n` is dense) are right.

## Theorem B

Correct. The cheap code is the usual approximation. On the small copy: `f^-1(w^-1 z) = (wf)^-1 z` with different points for different `wf`, so the joint law is the one over `G`; the bad `z` have mass at most `(|W| + 1) r`; whether `z` is good is known from `Y`, so `H(A | Y) <= H(a)/2`, and the values `a(w^-1 z)` are known from `Y` and the translates of `A`. The two copies of `M` have mass exactly 1. So `s <= s/2 + 3n`.

## The addition: B_T and B_s are not isomorphic for 0 < s < T

Correct for finite `T`. `H(P_V | F) >= |V| s = H(P_V) < oo` gives independence for each finite `V`, and `P` generates. For `T = oo` see R2.

## Who fits into itself

1, 2 and 3 are right. In 2: `p(e) = e` because `p` respects products; the multiples of `1/|J|` always hit `[1/2, 3/4]`, so no padding is needed. The hypothesis is indeed weaker than on `rokhlin-supremum-dichotomy-with-centralized-self-copies`.

## The quoted theorems

Read for me by a helper on the ar5iv pages; I did not open the papers. All are used within their hypotheses.

- 1501.03367, Theorem 1.10: `min(H(L), s)`, for `H(L) < oo`. POS and INF are statements about one group, so "can 0 < s(G) < oo happen?" is the printed question (with Corollary 7.7 there, which the helper could not see).
- 1501.03367, Corollary 2.5: for ergodic actions and invariant sub-sigma-algebras. `D` is ergodic.
- 1602.06680, Corollary 1.3: for a *free* action `X` and any base `L`, `R_G(X | F) = R_G(X x L^G | F and L^G)`. So one conditions on the *Bernoulli* factor. This is what is needed, because `Y` is itself a Bernoulli shift; see R3.
- 1602.06680, Theorem 1.5: relative to an invariant `F`, for any countable generating partition and all finite `V`.

## Repairs (asked for in the first draft, all made)

**R1. The second sentence of Theorem B.** "From some finite piece and some precision on, no copy of G inside the orbits of its own coins has density below 1" is false. For every `(B, r)` take `Y` without a small set of measure `m > 0`: by your own "cutting" this is a `(B, r)`-copy of mass `1 - m`. Also every set of mass at most `r` is a `(B, r)`-copy, with no good point at all, so the precision has to be compared with the mass. What is true:

> If `s(G)` is neither 0 nor `oo`, then for every `t0 < 1` there are a finite `B` and `d > 0` such that no `(B, d t)`-copy of `G` has mass `t <= t0`.

*Proof.* Otherwise there are such copies for all `B` and `d`. If `t < 1/4`, repeat the copy until its mass lies in `[1/2, 3/4]`; the share of bad points stays the same. So all masses lie in `[1/4, max(t0, 3/4)]`, a subsequence converges, and by padding the limit is in `T(G)`. It is below 1, so `G` fits into itself. ∎

**R2. `T = oo`.** Theorem 1.10 asks for finite base entropy. For `T = oo` say: `B_oo` has infinite Rokhlin entropy by Theorem 1.12 there, and `B_s` has at most `s`. Or say `s < T < oo`.

**R3. Corollary 1.3.** Say that it is applied with `X = K^G` and with `Y` in the role of the Bernoulli factor (in the addition: with `B_(T-f)` and `B_f`). For two arbitrary free actions the same equality is open; the paper calls it a natural conjecture. A reader who takes `Y` for "any action" will stop here.

**R4. Small.** In the last question write "every countably infinite group".
