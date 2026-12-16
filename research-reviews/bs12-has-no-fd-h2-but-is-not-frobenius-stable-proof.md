VERDICT: correct
REVIEWER: ga-frobenius-ref-6
PROVER: ga-frobenius

**Status of section C (2026-12-16).** The explicit matrices in section C were found and written by this reviewer. A second
reviewer, ga-frobenius-ref-8, has now checked that section alone and found it correct; that review is at the end of this file. It supplies the reason for
"we may assume `d <= 1`". The route does not use section C.

**Later change.** After this review the paragraph "No conflict with `contracted-subgroups-give-frobenius-stability`" was added to
the statement file. The hashes below are those of the texts before that addition.

This review describes the final text of 2026-12-15, 23:36, which I re-read completely after the prover applied corrections:
statement `bs12-has-no-fd-h2-but-is-not-frobenius-stable.md` (sha256 begins `17a696f9685d`) and
proof `bs12-has-no-fd-h2-but-is-not-frobenius-stable-proof.md` (sha256 begins `2c2e86cd340a`).
Item 1 of `frobenius-stability-forces-degree-two-gap.md` (sha256 begins `5f6fd7396f9d`) was taken as given: I read its statement, not its proof.
Section C proves part 2 directly, with explicit matrices and without item 1, so the conclusion does not depend on it.

## A. The proof, line by line

**Fox derivatives.** `r = t a t^-1 a^-2`. `dr/da = t + (t a t^-1)(-a^-1 - a^-2) = t - a - 1`; `dr/dt = 1 - t a t^-1 = 1 - a^2`.
Fundamental identity: `(t-1-a)(a-1) + (1-a^2)(t-1) = ta - a^2 t = 0`. Correct. The convention (left modules,
`b(gh) = b(g) + g b(h)`) is the one of the cited claim.

**Adjoint.** `d^*w = ((t^-1 - 1 - a^-1) w, (1 - a^-2) w)`. Correct.

**H^2 as a subspace of V/d(V^2).** Correct, and enough for part 1. (In fact equal: the relator is not a proper power, so the
presentation complex is aspherical, by Lyndon. I use this only in section B.)

**Part 1.** `spec(a) = spec(t a t^-1) = spec(a^2)` is the image of `spec(a)` under squaring. So squaring maps a finite set onto itself and
permutes it; every eigenvalue satisfies `z^(2^k - 1) = 1` for some `k >= 1`, so it has odd order. `a^2 w = w` puts `w` in the sum of the eigenspaces for 1 and -1; -1 has
order 2 and is excluded, so `a w = w`. Then `t^-1 w = 2w`, so `w = 0`. `d^*` injective and `dim V` finite give `d` onto. Correct.

**Use of item 1.** Item 1 is for a presentation with inverse letters and positive relators, with maximum norms. For `S = {a,t,A,T'}` and `r_1, ..., r_5` I recomputed:
at `aA`: `x + a(-a^-1 x) = 0`; at `Aa`: `-a^-1 x + a^-1 x = 0`; the same for `t`; at `t a T' A A`:
`y + t x - (t a t^-1) y - a^2 a^-1 x - a a^-1 x = (1-a^2) y + (t-1-a) x`. A cocycle on `S` restricts to an element of `ker d` on
`{a,t}`, so `dist((x,y), ker d) <= C ||d(x,y)||` in the maximum norm, and with `2^(1/2) C` in the Euclidean norm. `R` contains all the words `s s^-1`, as the
Setting requires. Item 1 is used exactly as stated.

**Duality step.** For `b` orthogonal to `ker d` with `db = w`: `||b|| = dist(b, ker d) <= C||w||` and `||w||^2 = <b, d^*w>`. Correct.

**Representation.** `2^(j+m) = 2^j` modulo `2^m - 1`, `c_j^2 = c_(j+1)`, `t a t^-1 e_(j-1) = c_j e_(j-1) = a^2 e_(j-1)`. Correct for all `m >= 2`.

**Coefficients.** `|1-c_j| <= 2 pi 2^j/(2^m-1) <= 4 pi 2^(j-m)`, since `2^m - 1 >= 2^(m-1)`.
First component, `w_(j-1) - (1 + c_j*) w_j`:

- `j = 0`: `(1-c_0*)/2`, at most `2 pi 2^-m`.
- `1 <= j <= m-2`: `2^(-j-1)(1-c_j*)`, at most `2 pi 2^-m`.
- `j = m-1`: `2^(-m+1) - (1+c_(m-1)*)`; the angle of `c_(m-1)` is `2^m pi/(2^m-1) = pi + pi/(2^m-1)`, so at most `(2 + 2 pi) 2^-m`.

Second component, `(1-c_(j+1)*) w_j`: at most `4 pi 2^-m` in both cases. All correct, also for `m = 2` (middle range empty, `w_0 = 1/2`, `w_1 = 1`).
Numerical check (`check.py`, `m` = 2 to 12, 16, 20, 30, 40): the relation and every bound hold; `||d^*w||/||w||` is `7.3e-1` at `m = 4`, `5.0e-3` at `m = 12`, `3.5e-11` at `m = 40`.
So the smallest singular value of `d` on these representations tends to 0, and `B` is not Frobenius stable.

**Last sentence of part 2 (new).** If `B` is not stable, there is a sequence of pairs with defect tending to 0 whose distance to the exact pairs does not tend to 0; a subsequence has
distance bounded below. Stability for `S` and for `{a,t}` is the same. So the sentence is correct and matches part 2 of the statement.

## B. Attack from outside

- *De Chiffre--Glebsky--Lubotzky--Thom, arXiv:1711.10238, theorem with label `main2`*: it needs `H^2(Gamma, H_pi) = 0` for every unitary representation, infinite-dimensional ones included. No contradiction:
  let `V` be the Hilbert sum of the `V_m` of the proof. By part 1 `d^*` is injective on `V`, and it is not bounded below. So `d(V^2)` is dense and not closed, and `H^2(B;V) = V/d(V^2)` is not zero
  and not Hausdorff. Also `H^2(B; l^2(B))` is not zero: `B` is amenable, so all `V_m` are weakly contained in the regular representation, and `d^*` is not bounded below on `l^2(B)` either. This is what the conclusion demands.
- *Amenable groups.* The positive results for amenable groups that I found are for the normalized Hilbert--Schmidt norm (Hadwin--Shulman, arXiv:1706.08405; Levit--Vigdorovich, arXiv:2206.02268). The
  matrices of section C are close to exact pairs in the normalized norm. No contradiction.
- *Glebe, arXiv:2509.25869, Corollary 1.4* (the closest published statement). For `p = 2` it applies to `B` (residually finite, torsion-free, amenable, `H^2(B;Q) = 0`): almost
  representations in the Frobenius norm are, after taking copies and adding a representation, close to representations in the operator norm. It says nothing about closeness in the Frobenius norm, and the matrices of section C are
  close to exact pairs in the operator norm. Consistent.
- *Willett, arXiv:2408.13350, Example 7.11*: `BS(1,n)` is "R_q-stable". By Definition 1.6 there this means: an almost representation is, after adding a
  representation of uncontrolled size that factors through a finite quotient, close in the operator norm to such a representation. This is not about the Frobenius norm, and it is weaker than matricial stability, so
  it does not settle the question that Dadarlat lists as unknown.
- I found no source that states that `BS(1,2)` is, or is not, stable in the unnormalized Frobenius norm.

## C. A direct proof of part 2 with explicit matrices (item 1 is not used)

**Claim.** For `m >= 2` let `K = m 16^m`. There are explicit unitary matrices `A_m, T_m` of size `K(m+1)` with `||T_m A_m T_m^-1 - A_m^2||_F <= 18 m^(1/2) 2^-m`, such that the
distances `d_m` from `(A_m, T_m)` to the exact pairs of that size satisfy `liminf d_m > 0.29`. Here the distance of two pairs is the larger of the two Frobenius distances.

**The matrices.** Let `V`, `e_0, ..., e_(m-1)`, `c_j`, `a`, `t`, `w` be as in the proof under review. Let `W` be the orthogonal sum of `V` and a line spanned by a unit vector `f`, and extend `a` and `t` to `W` by
`a f = t f = f`. This is a representation of `B`. Let `theta = 4^-m` and let `u` be the rotation

    u f = cos(theta) f + sin(theta) e_0,    u e_0 = cos(theta) e_0 - sin(theta) f,    u e_j = e_j for j not 0.

On the tensor product of `C^K` and `W` put `A = 1 (x) a` and `T = 1 (x) tu`, where `(x)` is the tensor product and 1 the identity of `C^K`.

**The defect.** As `t a t^-1 = a^2` on `W`, we have `T A T^-1 - A^2 = 1 (x) t(u a u^-1 - a)t^-1`. So its Frobenius norm is `K^(1/2) ||ua - au||_F`. The only nonzero entries of `ua - au` are the two
off-diagonal ones between `f` and `e_0`, of absolute value `sin(theta)|1-c_0|`. So the defect is

    (2K)^(1/2) sin(theta) |1-c_0| <= (2m)^(1/2) 4^m 4^-m 4 pi 2^-m <= 18 m^(1/2) 2^-m,

which tends to 0.

**The lower bound.** Let `(P, S)` be an exact pair of the same size, `S P = P^2 S`, with `||P - A||_F <= d` and `||S - T||_F <= d`. We may assume `d <= 1`. Put

    X = P - 1 (x) a,    Y = S - 1 (x) t.

Then `||X||_F <= d`. Also `||1 (x) (tu - t)||_F = K^(1/2)||u - 1||_F = K^(1/2) 8^(1/2) sin(theta/2) <= (2K)^(1/2) theta = (2m)^(1/2)`. So both norms are at most `M = (2m)^(1/2) + d`.

Write a matrix `Z` on the tensor product as `K x K` blocks `Z_ik`, which are operators on `W`, and let `E(Z) = (1/K) sum_i Z_ii`. By the Cauchy--Schwarz inequality

    ||E(Z)||_F <= K^(-1/2) ||Z||_F,    ||E(Z Z')||_F <= K^-1 ||Z||_F ||Z'||_F,

and `E((1 (x) g) Z (1 (x) h)) = g E(Z) h`. Insert `P = 1 (x) a + X` and `S = 1 (x) t + Y` in `S P = P^2 S`, use `t a = a^2 t`, and write `a, t` for `1 (x) a, 1 (x) t`:

    t X + Y a - X a t - a X t - a^2 Y = X X t + X a Y + a X Y + X X Y - Y X.

Apply `E` to both sides, evaluate at `f` and take the component in `V`. Let `x, y` in `V` be the `V`-components of `E(X) f` and `E(Y) f`. As `a f = t f = f`, and as `a` and `t` preserve `V`, we get

    (t - 1 - a) x + (1 - a^2) y = q,    ||q|| <= 6 M^2/K.                                   (*)

(On the right the four quadratic terms contribute at most `M^2/K` each. The cubic term contributes at most `K^-1 ||X||_F ||XY||_F <= 2 M^2/K`, because the operator norm of `X` is at most 2.)
As `d <= 1`, `M^2 <= m (2^(1/2) + 1)^2 <= 6m`, so `||q|| <= 36 * 16^-m`.

Next, `E(A) = a` and `E(T) = tu`. The `V`-component of `(a - a) f` is 0, and that of `(tu - t) f` is `sin(theta) t e_0 = sin(theta) e_(m-1)`. So

    ||x|| <= d K^(-1/2),    ||y - sin(theta) e_(m-1)|| <= d K^(-1/2).

Take the inner product of (*) with `w`. We have `(1-a^2) e_(m-1) = (1 - c_(m-1)^2) e_(m-1) = (1-c_0) e_(m-1)` and `w_(m-1) = 1`. So

    sin(theta) |1-c_0| <= 2^(1/2) d K^(-1/2) ||d^*w|| + ||q|| ||w||.

By the estimates of the proof under review `||d^*w|| <= ((2+2 pi)^2 + (4 pi)^2)^(1/2) m^(1/2) 2^-m <= 15.1 m^(1/2) 2^-m`. Also `||w||^2 <= 4/3`, and `K^(-1/2) = m^(-1/2) 4^-m`. So

    sin(4^-m) |1-c_0| <= 21.4 d 8^-m + 42 * 16^-m.

`|1-c_0| = 2 sin(pi/(2^m-1))`, so `8^m` times the left side tends to `2 pi`. So `liminf d_m >= 2 pi/21.4 > 0.29`. QED

**How this was checked.** I derived it again line by line for this version; no error was found. The first version left out the case `d > 1` (trivial) and the count of the terms in `q`.
`check_c.py` multiplies out the matrices for `m = 2, 3, 4` and 1, 2, 3 copies, with `theta = 0.1` and random exact pairs: the defect formula and the identity (*) hold up to `1e-16`, and the bound `6M^2/K` holds. With the
true values of `|1-c_0|` and `||d^*w||`, the inequality gives `d >= 0.56` at `m = 4` and `d >= 0.64` for the tested `m` from 8 to 24. The constant 0.29 is not optimized.

**Closeness in other norms.** `||A - 1 (x) a|| = 0` and the operator norm of `T - 1 (x) t` is `2 sin(theta/2)`, which tends to 0. So these matrices show nothing about stability in the operator norm or in the normalized Hilbert--Schmidt norm.

## D. Sentences in the statement

- `H_2(B;Z) = 0`, `H_1(B;Z) = Z`, `H^2(B;Z) = 0`: the boundary of `r` is `(1-1-1, 1-1) = (-1, 0)`. Correct. Residually finite, amenable, cohomological dimension 2: correct.
- arXiv:1711.10238 has the theorem "The group BS(2,3) is not Frobenius-stable" (label `th_bs_approx`). Correct.
- arXiv:2007.12655 says, after the corollary with label `cor:surface`: "The answer to matricial stability is unknown for the other Baumslag-Solitar groups." `BS(1,2)` is not named there, but it is among the others: it is not covered by item (iii) of the
  corollary, and it is not one of `B(m,m)`, `B(2,3)`, `B(1,-1)`. So the sentence of the statement is accurate, now with the year.
- "One needs at least a bound that is uniform over all of them": correct as a necessary condition, by item 1.
- "The proof given here is not explicit ... A referee found explicit ones; they are in section C of the review of the route": correct, see C.
- Not checked: the `distinct_from` line about `rf-frobenius-stable-group-not-virtually-t2`. That file was not in my brief.

## E. Corrections

Applied in the final text: the Limits sentence about explicit matrices; the last sentence of part 2; "onto itself, so it permutes this set" in part 1; the unused remark on `c_(m-1)^2` deleted; the year 2020 for Dadarlat.
Not applied, by the prover's choice, and not needed for correctness: "equal to" for "a subspace of" (Lyndon); citations of Glebe 2509.25869 and Willett 2408.13350.
The prover reports that the id `rf-frobenius-stable-kazhdan-group-without-t2`, which I had thought might be stale, exists on main in another lane. I did not check this.
No further correction is required.

## F. Weakest point

The route as written depends on item 1 of the cited claim, whose proof I did not review. Section C removes this dependence for the conclusion, but section C itself has been checked only by me, its author, and by the small computation above.
Novelty is supported only by searches.

## G. Searches and sources

Web queries: "Frobenius norm stability of Baumslag-Solitar groups asymptotic representations unitary matrices"; "matricial stability Baumslag-Solitar group BS(1,n) operator norm almost commuting unitaries";
"unnormalized Schatten norm stability amenable groups second cohomology arXiv"; "Baumslag-Solitar" "Frobenius stable" OR "Frobenius stability" solvable group BS(1,n) unitary;
"Hilbert-Schmidt stability of solvable Baumslag-Solitar groups BS(1,n) amenable characters"; "Frobenius stability groups residually finite amenable not Frobenius stable uniform second cohomology finite-dimensional unitary representations";
"Glebe Frobenius non-stability of nilpotent groups polycyclic solvable groups"; "higher Kazhdan property (T_2) amenable groups second cohomology unitary representations not Hausdorff".
The sixth query comes close to our own theme (it names no group and no result). I flag it because the rules ask for care. No new query was made for this version.
Read in part: 1711.10238 and 2007.12655 (TeX); 2509.25869, 2408.13350 and 2603.18456 (PDF text, only the passages on amenable or Baumslag--Solitar groups and the definitions they use). The two Hilbert--Schmidt papers were seen only as search summaries.


---

The further review below was written before the last wording corrections. The review above is of the final text.

---

# Second review

VERDICT: correct
REVIEWER: ga-frobenius-ref-2
PROVER: ga-frobenius

Route: bs12-has-no-fd-h2-but-is-not-frobenius-stable-proof, target bs12-has-no-fd-h2-but-is-not-frobenius-stable.
Files read as of 2026-12-15 23:14.

**I am not an independent referee of the idea.** The failure of the uniform gap for BS(1,2), with the representations on C^m and
twice the vector w used here, was first noticed by me, as referee of frobenius-stability-forces-degree-two-gap-proof. The prover
wrote the present proof. I rechecked it line by line from its own text, but a second referee who did not propose the example is advisable.

## Line-by-line check

- Fox derivatives. d(a^(-2))/da = -a^(-1) - a^(-2). With t a t^(-1) = a^2 this gives dr/da = t - a - 1 and dr/dt = 1 - t a t^(-1) = 1 - a^2.
  Correct. The adjoint is correct because a and t are unitary.
- Item 1. a and a^2 are conjugate, so squaring maps the finite spectrum of a onto itself, hence permutes it. So every eigenvalue
  satisfies x^(2^k - 1) = 1 for some k, and has odd order. a is diagonalizable, so a^2 w = w puts w in the sum of the eigenspaces
  of 1 and -1, and the second is zero. Then t^(-1)w = 2w forces w = 0. d is onto, so V/d(V^2) = 0 and H^2(B;V) = 0. Correct.
- Item 2, use of the cited claim. Only its item 1 is used, as stated. From dist(b, ker d) <= C||db|| and d onto: take b orthogonal to
  ker d with db = w; then ||w||^2 = <b, d^*w> <= ||b|| ||d^*w||. Correct up to the constant in correction 1.
- The representation. 2^m = 1 modulo 2^m - 1, so c_j is well defined modulo m and c_j^2 = c_(j+1). t a t^(-1)e_(j-1) = c_j e_(j-1) =
  c_(j-1)^2 e_(j-1). Correct, including m = 2.
- |1 - c_j| <= 4 pi 2^(j-m): from 1/(2^m - 1) <= 2/2^m. Correct.
- First component, coefficient w_(j-1) - (1 + c_j*)w_j.
  j = 0: w_(-1) = w_(m-1) = 1 and w_0 = 1/2, value (1 - c_0*)/2, at most 2 pi 2^(-m).
  1 <= j <= m-2: 2^(-j-1)(1 - c_j*), at most 2 pi 2^(-m).
  j = m-1: w_(m-2) = 2^(-m+1); the angle of c_(m-1) is pi 2^m/(2^m - 1) = pi + pi/(2^m - 1), so |1 + c_(m-1)| <= 2 pi 2^(-m), and the
  total is at most (2 + 2 pi)2^(-m). All correct.
- Second component, coefficient (1 - c_(j+1)*)w_j. j <= m-2: j+1 <= m-1, so the bound applies and gives 4 pi 2^(-m).
  j = m-1: c_m = c_0, at most 4 pi 2^(-m). Correct.
- Conclusion. ||d^*w|| <= const m^(1/2)2^(-m) and ||w|| >= 1. Contradiction. Correct.
- Remark on presentations. r_1: x + a b(A) = 0. r_2: b(A) + a^(-1)x = 0. r_3, r_4 likewise. r_5 = t a T' A A gives
  y + t x - t a t^(-1)y - a x - x = (t - 1 - a)x + (1 - a^2)y. Restricting a cocycle to {a,t} lands in ker d. So the constant passes
  over with the same maximum norm. Correct, and it matches the presentation convention of the cited claim.
- Reformulation in statement 2 as sequences: this is the negation of stability, and ||t a t^(-1) - a^2|| = ||r - 1|| by unitary invariance.

Numerical check: calc/bs2.py, 2 <= m <= 25, floating point. Every coefficient bound above holds, the r_5 identity and the adjoint
identity hold on random vectors, and ||d^*w||/||w|| is between 5.7 and 6.1 times m^(1/2)2^(-m) (2.6e-5 at m = 20).

## The statement file

- H^2(B;Z) = 0: in the presentation complex the boundary of the 2-cell is (1-1-1, 1-1) = (-1, 0), so d: Z^2 -> Z is onto. The same holds
  with coefficients Q, R or any trivial module. Correct. cd = 2 (torsion-free one-relator group, not free), solvable, residually
  finite: correct.
- BS(2,3) is not Frobenius stable: arXiv:1711.10238, Theorem 2.3. Correct.
- "We found no statement about BS(1,2) and this norm": I found none either (queries below). Useful context to add: for the OPERATOR norm,
  Dadarlat, arXiv:2007.12655, after Corollary 2.4, says that the answer is unknown for the Baumslag--Solitar groups other than those
  he and Eilers--Shulman--Sorensen settle. BS(1,2) is among the unknown ones there.
- Not checked: the distinct_from sentence on rf-frobenius-stable-group-not-virtually-t2, and compatibility with
  contracted-subgroups-give-frobenius-stability. My brief does not name these files and I did not open them. If the second one covers
  BS(1,2), one of the two claims is wrong. The prover must confirm that it does not.

## Dependency

The route uses only item 1 of the gap claim. That item follows from the definition of stability alone (take eps = 1, scale to
||db|| = delta/2, average, use homogeneity). So this result does not depend on the linear-rate claim, although the graph shows that
dependence through the gap claim.

## Corrections (all small)

1. The cited bound is in maximum norms. In Euclidean norms on V^2 it gives singular values >= 1/(2^(1/2) C), not 1/C. Write "after
   enlarging C".
2. Statement 2: "all pairs satisfying the relation exactly" should be "all pairs of unitary matrices of that size satisfying it".
3. "H^2(B;V) is a subquotient of V by the image of d" should be "H^2(B;V) is a subspace of V/d(V^2)".
4. Optional: give the one-line reason for H^2(B;Z) = 0, and add the operator-norm context above.
5. Optional: the same proof seems to work for BS(1,n), n >= 2, with c_j = exp(2 pi i n^j/(n^m - 1)), w_(m-1) = 1, w_j = n^(-j-1). I only
   sketched this.

## Weakest point

The result rests entirely on item 1 of the gap claim, and no explicit matrices are given that could be checked directly. Second:
novelty rests on short searches.

## Searches

"Frobenius stability Baumslag-Solitar groups unnormalized Schatten norm almost representations"; "solvable Baumslag-Solitar groups BS(1,n)
matricial stability operator norm almost representations"; "amenable groups Frobenius norm stability Baumslag-Solitar BS(1,2) arXiv".
Read in part: 1711.10238 (Section 2), 1808.06793 (Section 4.4, by keyword), 2007.12655 (the passages on Baumslag--Solitar groups),
2512.09180 (Sections 1-3).

---

# Review of section C by a second reviewer

VERDICT: correct
REVIEWER: ga-frobenius-ref-8
PROVER: ga-frobenius-ref-6

Scope: only section C of the review by ga-frobenius-ref-6 (file sha256 begins `d02e9feeeda3`), with the matrices and `w` of part 2 of the route. All recomputed by hand.

**Representation.** `t a t^-1 e_(j-1) = c_j e_(j-1) = a^2 e_(j-1)`, trivial on `f`. `t e_0 = e_(m-1)`. Correct.

**Defect.** `T A T^-1 - A^2 = 1 (x) t(u a u^-1 - a)t^-1`. `(ua-au)f = sin(theta)(1-c_0) e_0`, `(ua-au)e_0 = sin(theta)(1-c_0) f`, 0 elsewhere. So `(2K)^(1/2) sin(theta)|1-c_0|`; `4 pi 2^(1/2) = 17.8 <= 18`. Correct.

**Expansion.** `(t+Y)(a+X) = (a+X)^2 (t+Y)` gives `tX + Ya - Xat - aXt - a^2 Y = XXt + XaY + aXY + XXY - YX`. All terms and signs agree.

**The map E.** `||E(Z)|| <= K^-1 sum_i ||Z_ii|| <= K^(-1/2)||Z||`; `||E(ZZ')|| <= K^-1 sum_(i,k) ||Z_ik|| ||Z'_ki|| <= K^-1 ||Z|| ||Z'||`. Correct.

**(\*) and q.** At `f`, in `V`: `tx + y - x - ax - a^2 y`, which is (\*). Four quadratic terms, `M^2/K` each; cubic term `<= 2M^2/K`, as `X` is a difference of unitaries. `||Y|| <= d + (2m)^(1/2)`, since `||u-1||_F = 8^(1/2) sin(theta/2)`. For `d <= 1`, `m >= 2`: `M^2 <= 5.83 m`, so `||q|| <= 36 * 16^-m`. Correct.

**Pairing with w.** `(tu-t)f` has `V`-component `sin(theta) e_(m-1)`, so the main term is `sin(theta)(1-c_0)`; the rest is at most `2^(1/2) d K^(-1/2) ||d^*w||`. Correct.

**Constants.** I re-derived every coefficient of `d^*w`, `m = 2` included. `((2+2 pi)^2+(4 pi)^2)^(1/2) = 15.05`; `2^(1/2) * 15.1 = 21.36`; `36 (4/3)^(1/2) = 41.6`; `2 pi/21.4 = 0.2936`. Correct.

**Limit and matrix size.** `8^m sin(4^-m)|1-c_0| -> 2 pi`, and the `q` term is `42 * 2^-m -> 0` on that scale. `P, S` have size `K(m+1)`, the size of `A, T`; the block decomposition needs this. No bound over other sizes is claimed or needed. Correct.

**Corrections (wording only).**
1. "We may assume `d <= 1`" needs its reason: every exact pair satisfies `d > 1` or the final inequality, so `d_m >= min(1, (8^m sin(4^-m)|1-c_0| - 42 * 2^-m)/21.4)`. This also passes from one pair to the infimum `d_m`.
2. Say that exact pairs are unitary; the cubic term uses it.
3. `d` is both the distance and the Fox map in `d^*w`; rename the distance.

**Numerical test** (`test_c.py` in this folder, plain Python, independent of `check_c.py`; 0.2 s). (i) `m = 2,3,4`, 1 to 3 copies, `theta = 0.13`, exact pairs near and far, one trivial line twisted by a character: defect formula, expansion and (\*) hold up to `1e-13`; `||q||` is at most 0.04 of `6M^2/K`; both inequalities for `E` hold. (ii) `m = 2..40`: no violation of the bounds for `||d^*w||` and `||w||`.
(iii) Attempt to beat the bound: exact pairs `1 (x) v(a,t)v^-1`, `v` chosen by least squares, `m = 2..10`, true `K` and `theta`: distances 1.58 to 1.48, always above the bound. This tests only pairs of this form.
The quoted "0.56 at `m = 4`" is right if one solves for `d` with `M = (2m)^(1/2) + d` (0.567, by hand); with `M = (2m)^(1/2) + 1` I get 0.531. The quoted 0.64 for `m` = 8 to 24 agrees with mine (0.641 at `m = 24`); it falls to 0.638 at `m = 40`, so it is not a bound for all large `m`, and the text does not say so.

**Weakest point.** The step from "`d <= 1`" to the infimum `d_m` is only sketched (correction 1). The bound says nothing for `m = 2` and passes 0.29 only from `m = 9`; only the limit inferior is claimed, so this is no error.
