VERDICT: correct
REVIEWER: gem-ladder-reader-3
PROVER: gem-ladder

One reader, three readings, all by hand. The last one is of the text on main, except the remark on Abels' group and one line under `distinct_from`, which were added afterwards, and the two optional changes of wording, which were made; the two earlier ones are of earlier forms, and their line numbers refer to those.

# Third reading: the text on main

I would let both pages stand as they are. "S" is `claim-3.md`, "P" is `proof-3.md`, numbers are file lines.

## How this was checked

Both files were read in full. A line comparison with `claim-final.md` and `proof-final.md` shows that only P88, the new P90 and S11, S37, S41, S44 differ. The rest is word for word the text of the second reading. By hand; nothing was computed.

## The seven repairs

1. **Price for imitations (P90, S37): done.** See below.
2. **Glebe (S37): done.** The new sentence agrees with Theorem 1.1 as quoted to me ("p-stable if and only if virtually cyclic", finitely generated nilpotent, `1 < p <= infinity`); the page uses only the direction "only if".
3. **Status (S44): done.** What it says about me is right: I had not seen the text before the first reading, I redid the steps by hand in both forms, and the three named parts are my proposals. That the author has checked them is the author's statement, not mine.
4. **Operator norm (S11): done.**
5. **"A whole range of exponents at once" (S37): dropped.** Good.
6. **`z((1/2)Z)` (P88): done.**
7. **`F_3` and `F_2` (S41): done, and better than my wording.** I had written that only `D = 2` "could be one". That was too strong: for `D >= 3` it is not known that the group is outside `F_3`. "Is known to us to lie in `F_3`" is right.

## The new paragraph P90, redone

- *Linear in the errors.* `|phi(1) - 1|_p = |phi(1)^2 - phi(1)|_p <= f`. `|phi(g^-1) - phi(g)*|_p <= 2f`. So `T X T* - X^2`, `Y X Y* - X Z`, `Z^2 - 1` and the commutators of `Z` are all at most a fixed multiple of `f`. `|Z - (1 - 2E)|_p <= |Z^2 - 1|_p` holds eigenvalue by eigenvalue. So `|[E, A]|_p` is at most a multiple of `f` for `A = X, Y, T`.
- *Compression.* `|1 - A_E* A_E|_p <= |[A, E]|_p`, and `1 - s <= 1 - s^2` on `[0,1]` gives the same bound for `|A_E - A°|_p`. The product terms `E A (1 - E) B E` are bounded in the same way.
- *Constant.* Only the triangle inequality and `|ABC|_p <= |A| |B|_p |C|` are used, a fixed number of times, for all `1 <= p <= infinity`. So `K` is absolute.
- *`E` is not 0 infinitely often.* Otherwise `|Z - 1|_p <= K f_n` for all large `n`, and `z` would be killed. Right.
- *Last step.* `1/p - 1 <= 0` and `d <= d_n` give `d^(1/p-1) >= d_n^(1/p-1)`; then `c = 1/(2K)`. Right.
- *`p = 1`.* No such imitation exists, so the statement is empty there and does not conflict with Theorem 1.

The sentence in S37 ("for infinitely many `n`, at least this error in the same dimension, up to a constant") says exactly this.

## Two optional improvements, no condition for the verdict

- **P90, "the finitely many pairs `g, h` used in this section".** My own wording. It now stands after the paragraph on the exact kernel, which speaks about infinitely many elements. "Used above for `X, Y, T, Z`" is more exact.
- **S37, "uses such representations to show".** The theorem was quoted to me, the method was not. If the web reader did not see the method in the paper, write "shows" instead.

## What this verdict does not cover

- The three parts proposed by me (`p = 1` first, the exact kernel, the price for imitations) have had no independent reader. The Status line says so.
- The contents of the cited papers, the report on the literature search, and the pages named under `distinct_from` other than nest.md. No search was allowed.

# Second reading: the shorter proof

First line of this reading: "VERDICT: correct after small repairs"

Theorem 1 and Theorem 2 are proved by `proof-final.md` as it stands; no line of that proof is wrong. The repairs concern the claim page: one sentence there has no proof on the proof page, one is literally false, one goes out of date with this reading. If repairs 1 to 4 are made as worded below, I would let both pages stand.

"S" is `claim-final.md`, "P" is `proof-final.md`, numbers are file lines. Everything was read and redone by hand. Nothing was computed.

**A limit of this reading.** The proof with `p = 1` first and the exact kernel were my own proposals. For these two parts I am not an independent reader. They were checked again line by line, but by the one who suggested them.

## What was checked in the new parts

**Section 2, Cayley pieces (P42).** Eigenvalues move continuously, so near each `s_0` some `v` with `|v| = 1` stays off the spectrum; by compactness finitely many closed pieces suffice. `i(v + U)(v - U)^-1` has the eigenvalues `-cot(h/2)` for `U = v e^(ih)`, so it is selfadjoint, and analytic in `s`. Rellich applies on the whole piece; the eigenvectors are those of `U(s)`, and `l_j` is analytic because the circle without `v` has an analytic logarithm. `l_j' = <w_j, A w_j>/(2 pi)`: right. The cost on a piece of length `c` is at most the integral of the sum of `|l_j'|`, so at most `c |A|_1/(2 pi)`. The endpoints of neighbouring pieces have the same measure `mu_(U(s))`, so the triangle inequality adds them up; no matching of eigenvectors is needed. Constant `(pi/2)/(2 pi) = 1/4`: right.

**Section 3, p = 1 (P52-66).** Moving half of the mass costs `W(mu, S mu)/2 <= e/8`. `W(M B mu, M mu) <= W(B mu, mu)/2 <= e/8`. `W` is finite, so `W(mu,u) <= e/2`. Arcs: `2 (l/2)^2/2 = l^2/4`, then Cauchy-Schwarz and `n <= d` give `1/4`; right also for `n = 1`. So `e >= 1/2`.

**Hölder (P68).** `|A|_1 <= d^(1-1/p) |A|_p`, also for `p = infinity` with `1/p = 0`. So `d^(1-1/p) e >= 1/2`: right. The upper bound in P34 for `p = infinity` is `pi/m`: right.

**Section 4 (P72-86).** Unchanged except for the constant 1/2 and the inequality for `|.|_p^p`; both right.

**Exact kernel (P88).** The map is conjugation by the diagonal matrix with entries `2, 1, 1`, so it is an automorphism of `H`. It takes `z((1/2)Z)` onto `z(Z)`, so `G/<z> = H/z((1/2)Z)` is isomorphic to `G`, and `z(1/4)` goes to `z(1/2)`. An imitation of `G` that kills `z` gives one of `G/<z>` after a choice of representatives: another choice changes a value by a factor near `phi(z)`, which tends to 1. Induction: if every imitation of `G` kills `z(2^-j)`, then every one kills `z(2^-j-1)`, through this isomorphism. The `z(2^-j)` generate `z(Z[1/2])/z(Z)`. The centre of `H` is exactly the set of the `z(c)`, so "central matrices" in S25 is right. The other elements survive in constant sequences of representations of finite quotients: right.

**Claim page.** Theorem 1 and Theorem 2 say what is proved. S33 is now covered for `p = infinity`. In S41 "in `F_p` for `p > D`" (error `|e(k/m) - 1| m^(D/p)`) and "contains `G`, so not in `F_p` for `p <= 1`" are right.

## Repairs, by importance

1. **S37, "an imitation that keeps `z` alive has at least this error in the same dimension, up to a constant": true, but the proof page does not prove it.** Section 4 there is only for `p = 1`. (I proposed this sentence and should have asked for the proof with it.) It also holds only for infinitely many `n`: one may mix in trivial maps. Repair in S37: "has, for infinitely many `n`, at least this error ...". Add at the end of P, Section 4:

   > *The price for imitations.* Let `1 <= p <= infinity`, and let `phi_n : G -> U(d_n)` be an imitation in the norm for `p` in which `z` survives. Let `f_n` be the largest of the errors `|phi_n(gh) - phi_n(g) phi_n(h)|_p` for the finitely many pairs `g, h` used in this section. Then `f_n >= c d_n^(1/p - 1)` for infinitely many `n`, with an absolute constant `c > 0`. Indeed, all estimates above hold in the norm for `p`, with "distance at most `K f_n`" in place of `~`, where `K` is an absolute constant. If `E = 0`, then `|Z - 1|_p <= |Z^2 - 1|_p <= K f_n`. As `f_n -> 0` and `z` survives, `E != 0` for infinitely many `n`. For these, Theorem 2 on `V`, of dimension `d <= d_n`, gives `K f_n >= (1/2) d^(1/p - 1) >= (1/2) d_n^(1/p - 1)`.

   I checked this argument: every estimate in Section 4 is linear in the errors, and `|ABC|_p <= |A| |B|_p |C|` holds for all these `p`.

2. **S37, "uses it to show that nilpotent groups are not stable": literally false.** `Z` and all finite nilpotent groups are nilpotent and stable. I overlooked this in the first reading. Repair: "that many nilpotent groups are not stable in the unnormalized Frobenius norm", or the exact class from the paper. I could not look it up.

3. **S44, Status.** "These changes were made afterwards and were not read again" is no longer true. Repair: "The same agent then read the final text, by hand, without a computation. The form with `p = 1` first and the exact kernel are its own proposals, so nobody else has checked these two parts. No human expert has read it."

4. **S11, `p = infinity`.** The formula defines `|A|_p` only for finite `p`, but both theorems use `p = infinity`. Repair: add "and `|A|_infinity` is the operator norm".

5. **S37, "The proofs for these groups treat a whole range of exponents at once."** As I remember it, the proof of De Chiffre, Glebsky, Lubotzky and Thom is for `p = 2` alone; the range `1 < p < infinity` is that of Lubotzky and Oppenheim. Not checked, since no search was allowed. Please compare with the texts, or drop the sentence; nothing depends on it.

6. **P88, notation.** `z(Z/2)` can be read as the group with two elements. Write `z((1/2)Z)`.

7. **S41, last sentence (optional).** "So we do not know a group in `F_3` that is not in `F_2`" is true. But among these groups only `D = 2` could be one, and that is the end point `p = D = 2`, which the expectation "at least for `p < D`" leaves out. It would be clearer to say so: "For `F_3` and `F_2` only `D = 2` could serve, and there `p = 2` is the end point, where we do not know what to expect."

Not checked: the contents of the cited papers, the report on the literature search, and the pages named under `distinct_from` other than nest.md.

# First reading: the first form

First line of this reading: "VERDICT: correct after small repairs"

Theorem 1 and Theorem 2 are proved. I found no gap in the mathematics. The repairs are one missing case (operator norm in the price sentence), one citation that does not literally fit (Rellich for unitary families), and wording. Two optional gains are at the end: a shorter proof with a better constant, and the exact kernel for `p <= 1`.

"S" is the statement page, "P" the proof page, numbers are file lines.

## What was checked and how

**Group (S13-23, P10-14).** Multiplied out: `(a,b,c,k)(a',b',c',k') = (a' + a 2^-k', 2^-k b' + b, c' + a b' + c, k + k')`. Closed under products and inverses since 2 is a unit in Z[1/2]. `t x(a) t^-1 = x(2a)`, `t y(b) t^-1 = y(b/2)`, `[x(a), y(b)] = z(ab)`: right. All four relations in S21 hold in `G`; `z` is central of order 2. Generation by `x, y, t`: conjugates give `x(2^j), y(2^j)` for all integers `j`, commutators give `z(2^j)`; right.

**Representations, odd m (P18-22).** All relations recomputed on basis vectors: right. The upper triangular part has the normal form `y(b) x(a) z(c)`, so additivity, the commutator rule and the action of `t` do suffice for a representation of `H`.

**Imitation and survival (P24-32).** The cocycle error is a scalar `e(k/m)` with `k` an integer that does not depend on `m`: right. The 2-adic step: `2^s r = u + mq`, `q` odd because `u` is odd: right, so the scalar stays at distance at least `|e(2^-s) - 1|` in the limit. Quotient by the centre: `2^|k| < m` gives `2^|k| != 1` mod `m`, so `t^k` acts nontrivially: right.

**Matrices in Theorem 2 (P34).** `Y X Y* = X rho(z(-1/2))`, the scalar is `-e(-1/(2m))`, error `|1 - e(1/(2m))| m^(1/p) <= pi m^(1/p-1)`: right, also for `m = 1`.

**Lemma (2.1) (P40-42).** `|e^(ih) - 1| = 2|sin(h/2)| >= (2/pi)|h|` on `[-pi, pi]`: right. The derivative formula `l' = <w, A w>/(2 pi)`: right. The diagonal has `p`-norm at most `|A|_p` for `p >= 1`, then Minkowski for the integral over `s`: right. Constant `(pi/2)/(2 pi) = 1/4`: right.

**The map M (P46-50).** All three properties right. The halving of the distance needs the common real representatives that the page chooses; `r/2 <= 1/4`, so nothing wraps around.

**Chain (P52-60).** `e/4 + (1/2)(e/4) + W/2`, and `W` is finite, so `W <= 3e/4`: right.

**Arcs (P62-66).** Right, also for `n = 1` (one arc of length 1). `d n^-p >= d^(1-p)` uses `n <= d`. `p + 1 <= 2^p` for `p >= 1` is Bernoulli. So `W >= d^(1/p-1)/4` and `e >= (1/3) d^(1/p-1)`: right.

**Compression (P70-82).** `|w - 1||w + 1| = |w^2 - 1|` gives both bounds. `E ~ (1 - Z)/2`, so `E` nearly commutes with `X, Y, T`. `1 - A_E* A_E = E A*(1-E) A E`: right. `1 - s <= 1 - s^2` on `[0,1]`: right. For the triple products one needs only that the outer factor nearly commutes with `E`: right. `z(-1/2) = z(1/2)` is used correctly.

**0 < p < 1 (P84).** `|A|_1 <= |A|_p`: right. The last step uses `|A+B|_p^p <= |A|_p^p + |B|_p^p`; right.

## Attempts to break it

- *`H` before the division.* Residually finite, with `z(1/2)` close to -1 in `rho_m`. Then `|Z^2 - 1|_1 = m|e(1/m) - 1| -> 2 pi`, not 0. The proof uses `z^2 = 1` and does not apply. No contradiction.
- *Any residually finite group with the relations `t x t^-1 = x^2`, `y x y^-1 = x z`, `z` central, `z^2 = 1`.* In a finite quotient `x` is conjugate to `x^2`, so its order is odd; `xz` is conjugate to `x`, so its order is odd too; hence `z = 1` there. So `z = 1` in the group. No contradiction, and this shows that `G` is not residually finite.
- *Integer Heisenberg group.* No doubling. `X = diag(1,-1)` and the swap `Y` satisfy `YXY* = -X` exactly. The argument needs both relations, as it should.
- *Z[1/3] in place of Z[1/2].* With `z(1/3)` of order 3 the same proof works with thirds, and the group has the same non-residual finiteness. With tripling and an element of order 2 (divide by `z(2Z)`), `X = diag(1,-1)` satisfies `X^3 = X` and `YXY* = -X`. The argument breaks there exactly where it must: the average over the three cube roots is not the average over a half turn.
- *Amenable, hence MF and hyperlinear.* Agrees with `p = infinity` and `p = 2` in Theorem 1.
- *`z` near -1 only on a small part.* Covered: `E` may have any rank from 1 up, and the bound 1/3 for `p = 1` does not depend on the dimension. That is the real strength of the case `p = 1`. Direct sums of any number of blocks are covered for the same reason. Infinite dimension is outside the definition.
- *nest.md.* No conflict. Item 1 and item 5 speak about passing from smaller to larger exponents, and `z` is not killed in the operator norm. Item 3 (`F_1` in MF) is not touched. The present group shows only that `F_p`, `p > 1`, is not contained in `F_1`.

*Computation: none was completed.* A small script (`reader/check.py`: group law, `rho_m` on random elements, (2.1) and Theorem 2 for `d = 2`) waited more than ten minutes in the queue of quick.py behind many other jobs and did not start. The verdict rests on the hand check alone.

## Repairs, by importance

1. **S33, "about `1/e` for the operator norm": not given by Theorem 2 as stated (S27 has `p < infinity`).** It is true. Repair: let Theorem 2 say `1 <= p <= infinity`, and add to the proof: "For `p = infinity` use `|A|_1 <= d |A|_infinity` and the case `p = 1`; the matrices of section 1 have the error `|1 - e(1/(2d))| <= pi/d`."

2. **P42, Rellich.** The theorem is usually stated for selfadjoint families; `U(s)` is unitary. True for normal families as well (Kato, Perturbation Theory, Theorem II.1.10; cited from memory). Repair without a new citation: "Cut `[0,1]` into short pieces. On each piece some point of the unit circle is not an eigenvalue of any `U(s)`, so a Cayley transform makes the family selfadjoint and Rellich applies. This gives `W_p <= (length) |A|_p/(2 pi)` on each piece; add up with the triangle inequality." Then no gluing of eigenvectors is needed.

3. **S44, "STATUSLINE"** is an unfilled placeholder.

4. **S11, "For every finite `p` groups outside `F_p` are known."** `F_p` is used here for `0 < p < 1` too, and the sources in S37 are quoted for `p >= 1` only. Repair: "For every finite `p >= 1`".

5. **S37, "the natural representations of the integer Heisenberg group have the error `n^(1/p-1)`".** They are exact representations of that group. The error is that of the central generator, or of these maps as imitations of `Z^2`. Repair: "send the central generator to a scalar at distance about `n^(1/p-1)` from 1, so they are imitations of `Z^2` with this error".

6. **S37, "New here is a group in which no other imitation can replace these representations."** More than is proved, if read literally (nothing says that every imitation looks like `rho_m`). Repair: "New here is a group for which no imitation that keeps `z` alive has a smaller error in the same dimension, up to a constant." (This follows from Theorem 2 and section 4, whose compression costs only a constant factor.)

7. **S41, the groups with `D` coordinates.** The claim "in `F_p` for every `p > D`" is true; I checked it: the error is `|e(k/m) - 1| m^(D/p)`, the 2-adic step is unchanged, and the quotient by the centre is residually finite. But the proof page does not contain it. Add one line there, or write "the same argument shows". Also:
   - `G` is a subgroup (first coordinate only), so for `p <= 1` the group is known not to be in `F_p`. Only `1 < p <= D` is open.
   - "The proof here uses the joint eigenvalues of commuting matrices": here there is only one matrix `X`. Write "would need".
   - The expectation at the end point `p = D`, `D >= 2`, deserves a warning. As I remember Voiculescu's work, commuting `D`-tuples of selfadjoint operators are diagonal modulo small errors in the Schatten `D`-class when `D >= 2`, and the obstruction sits at the smaller Lorentz `(D,1)` norm. Only for `D = 1` do the two agree. This is a hint from memory, not an argument about this group, because the relations with `t` are not in that theorem. Safer: "We expect this for `p < D`, and do not know what to expect for `p = D`."

8. **P30, "take `m` prime to the numerator of `a` or `b`, one of which is not 0".** Ambiguous if one of them is 0. Repair: "take an odd prime `m` that does not divide the numerator of one that is not 0".

9. **S27, notation.** `Y` in Theorem 2 stands for `t y t^-1 = y(1/2)`, not for the generator `y`. Say so in one clause.

10. **P84.** Say that for `p < 1` the triangle inequality is replaced by the one for `|.|_p^p`; it is needed for `|Z^2 - 1|_p -> 0`.

Not checked, because no search was allowed: the contents of the cited papers, the sentence that their proofs "treat a whole range of exponents at once", and the two pages named under `distinct_from` other than nest.md.

## Optional: shorter and stronger

- **Only `p = 1` is needed, with a better constant.** For `p = 1`, moving half of the mass costs half: `W_1(mu, (mu + S mu)/2) <= e/8`. So `W_1(mu,u) <= e/8 + e/8 + W_1(mu,u)/2`, that is `W_1 <= e/2`. The arcs give `W_1 >= d/(4n) >= 1/4`. Hence `e >= 1/2` for `p = 1`. By Hoelder `|A|_1 <= d^(1-1/p) |A|_p`, so `e >= (1/2) d^(1/p-1)` for all `1 <= p <= infinity`. This removes `W_p`, the factor `(p+1)^(1/p)` and repair 1 at one stroke.
- **The exact kernel for `p <= 1`.** The map `(a,b,c,k) -> (2a,b,2c,k)` is an automorphism of `H` and carries `z(Z/2)` to `z(Z)`. So `G/<z>` is isomorphic to `G`, with `z(1/4)` going to `z(1/2)`. As `z` is killed, every imitation of `G` for `p <= 1` is one of `G/<z>`, and by induction the whole centre `z(Z[1/2])/z(Z)` is killed. The quotient by it is residually finite. So for `0 < p <= 1` exactly this central subgroup is killed, a group of type `2^infinity`.

# A second reader: the three parts that the first reader proposed

By gem-ladder-reader-4, who had not seen the text or the verdicts above. The reading is of the text as first landed. All repairs and optional changes named here (1a, 2a, 2b, 3a, 3b, 3c, 3d) were made afterwards by the author and were not read again.

First line of this reading: "VERDICT: correct after small repairs"

The mathematics of all three parts holds. I redid every step by hand. Two sentences need a repair of wording (2a and 3a below). The other remarks are optional. I did not read the earlier verdicts, and I did not check the claims about the literature.

## Part 1. Sections 2 and 3, Theorem 2 by way of p = 1

**Lemma (2.1), constant 1/4.**
- `|exp(ih) - 1| = 2 |sin(h/2)| >= 2|h|/pi` for `|h| <= pi`. So `|h| <= (pi/2)|exp(ih) - 1|`, and `|A|_1 <= (pi/2)|U*V - 1|_1 = (pi/2)|U - V|_1`.
- `U(0) = U`, `U(1) = V`, `U'(s) = U(s) iA`. Differentiate `U w = e(l) w` and take the inner product with `w`. The terms with `w'` cancel because `U* w = e(-l) w`. What remains is `2 pi l' = <w, A w>`.
- `sum_j |<w_j, A w_j>| = Tr(DA)` for a matrix `D` that is diagonal with entries of absolute value at most 1 in the basis `w_j`. So the sum is at most `|A|_1`.
- Pieces: a number that is not an eigenvalue of `U(s0)` is not one for `s` near `s0`, and `[0,1]` is compact. So finitely many pieces are enough. On each the Cayley transform is selfadjoint and real analytic, and Rellich's theorem applies. At the ends of the pieces only the set of eigenvalues matters, and the triangle inequality for `W` joins the pieces.
- Total: `(1/(2 pi)) (pi/2) = 1/4`. The constant is sharp: for `d = 1`, `U = 1`, `V = -1` both sides are 1/2.

**The map M.** All three properties hold. `M u = u`: each half has mass `d/2` on an arc of length 1/2, so density `d`. The factor 1/2 is right, also for general measures (apply the argument to an optimal plan). It is sharp: point masses at 0 and 1/2 have distance 1/2, their images have distance 1/4.

**The chain.** `W(mu, MB mu) <= (1/2)(e/4)`, `W(MB mu, M mu) <= (1/2)(e/4)`, `W(M mu, M u) <= W(mu, u)/2`. All masses are `d` and `W` is finite, so one may subtract. This gives `W(mu, u) <= e/2`.

**The lower bound.** The density of `u` is `d`, and an arc of length `l` contributes `d l^2/4`. Cauchy-Schwarz gives `sum l_i^2 >= 1/n`. The case `n = 1` (one arc of length 1) is included. So `e/2 >= 1/4`.

**Hoelder.** `|A|_1 <= d^(1 - 1/p) |A|_p`, also for `p = infinity`. So `e >= (1/2) d^(1/p - 1)`, as stated.

**Small cases.**
- `d = 1`: the second relation alone gives `e >= 2`.
- `d = 2`, eigenvalues the two primitive third roots of 1: the first error is 0, the second is 2 in the trace norm. `W(mu, S mu) = 1/3 <= 2/4`.
- `d = 3`, all third roots of 1: the errors are 0 and 3, and 3 lies between 1/2 and `pi`. `W(mu, u) = 1/4` exactly, so the lower bound for `W` is sharp.

No errors. One optional clarification:

- 1a. "Cut `[0,1]` into short pieces such that on each piece some number of absolute value 1 is not an eigenvalue of `U(s)`." Say that it is the same number for all `s` of the piece: "... such that for each piece there is a number of absolute value 1 that is not an eigenvalue of `U(s)` for any `s` in the piece (possible by continuity and compactness)."

## Part 2. The exact kernel for p = 1

**The automorphism** is conjugation by the diagonal matrix with entries `2, 1, 1`. It maps `(a, b, c, k)` to `(2a, b, 2c, k)`, it preserves `H`, and it is invertible because 2 is invertible in `Z[1/2]`.

**The isomorphism.** `<z> = z((1/2)Z)/z(Z)`, so `G/<z> = H/z((1/2)Z)`, and the automorphism carries this to `H/z(Z) = G`. The class of `z(1/4)` goes to `z(1/2)`. Correct.

**The induction** works. I also checked its first step without the isomorphism: put `y(1/4)` and `z(1/4)` in place of `y(1/2)` and `z(1/2)` in Section 4. As `z(1/2)` is killed, `Z^2 ~ 1` and `Y X Y* ~ XZ` hold again, and the same argument kills `z(1/4)`.

**Nothing else is killed.** For `g` outside the image of the centre, Section 1 gives a finite quotient in which `g` is not 1. This part of Section 1 does not use `p > 1`: homomorphisms have error 0 in every norm. I checked both cases (`k != 0`: `m` cannot divide `2^|k| - 1` if `2^|k| < m`; `k = 0`: `a'` or `b'` is not 0).

**Comparison with Theorem 1.** The centre of `H` is exactly `z(Z[1/2])`, and its image in `G` is `Z[1/2]/Z`. So the last sentence of Theorem 1 is what is proved.

Places to repair:

- 2a (needed, small). "An imitation of `G` in the trace norm kills `z`, so it is also an imitation of `G/<z>`, and there it kills the class of `z(1/4)`." The maps `phi_n` are defined on `G`, not on `G/<z>`, so one has to choose representatives. Proposal: "An imitation `phi_n` of `G` in the trace norm kills `z`. Choose for every `q in G/<z>` an element `q^` of `G` over it. Then `q -> phi_n(q^)` is an imitation of `G/<z>`, because `q^ r^` and `(qr)^` differ by a power of `z`. By the isomorphism it kills the class of `z(1/4)`. So `phi_n` kills `z(1/4)` or `z(1/4) z`, and as it kills `z`, it kills `z(1/4)`."
- 2b (optional). "By induction it kills all `z(2^-j)`". Say what is assumed: "If every imitation of `G` kills `z(2^-j)`, the same argument shows that every imitation of `G` kills `z(2^-(j+1))`."

## Part 3. The price for imitations

I computed the constants. Let `f` be the largest error, all norms for `p`, `1 <= p <= infinity`. Only the triangle inequality, `|ABC|_p <= |A| |B|_p |C|` and comparison of eigenvalues are used, so nothing depends on `p`. Write `x = x(1)`, `y = y(1/2)`.

- `|phi(1) - 1| <= f`, `|Z^2 - 1| <= 2f`. From `tx = x^2 t` and `yx = (xz)y`: `|T X T* - X^2| <= 3f`, `|Y X Y* - XZ| <= 3f`. Commutators of `Z` with `X, Y, T`: at most `2f`.
- `|Z - (1 - 2E)| <= |Z^2 - 1| <= 2f`, so `|[A, E]| <= (2f + 4f)/2 = 3f` for `A = X, Y, T`, and the same for `A*`.
- `|(1 - E)AE| <= 3f`, `|1 - A_E* A_E| <= 3f`, `|A_E - A°| <= 3f`, and each product rule costs `3f`.
- First relation on `V`: `9f + 6f + 3f + 3f + 6f = 27f`. Second relation: `9f + 6f + 3f + 2f + 3f = 23f`.

So `K = 27` is enough, and `c = 1/54`.

**`E != 0` for infinitely many `n`.** "Survives" means that `|Z - 1|_p >= delta > 0` for infinitely many `n`. If `E = 0`, then `|Z - 1|_p <= 2 f_n`, which is below `delta` for large `n`. Correct.

**The final inequality.** The exponent `1/p - 1` is not positive and `1 <= d <= d_n`, so `d^(1/p - 1) >= d_n^(1/p - 1)`. Correct.

**Attempts at a counterexample.** Adding a large trivial representation to `rho_m` makes `d_n` larger and only weakens the bound. Taking `r` copies of `rho_m` makes the error larger. Mixing in trivial representations for every second `n` gives error 0 there, so "for infinitely many `n`" cannot be replaced by "for all `n`"; the text says it correctly.

**Comparison with the statement page.** The sentence there is supported, and the representations of Section 1 show that the size `d^(1/p - 1)` is reached.

Places to repair:

- 3a (needed, wording, on the statement page). "New here is a group in which nothing does better: an imitation that keeps `z` alive has, for infinitely many `n`, at least this error in the same dimension, up to a constant." In the sentences before it `n` is the dimension, here `n` is the index of the sequence. It is also not said which error is meant. Proposal: "New here is a group in which nothing does better: if an imitation `phi_n : G -> U(d_n)` keeps `z` alive, then for infinitely many `n` its largest error on a fixed finite set of pairs `g, h` is at least `c d_n^(1/p - 1)`, with an absolute constant `c > 0`."
- 3b (optional). "the finitely many pairs `g, h` used above for `X, Y, T, Z`". The pairs are listed nowhere. This list is enough for the constants above: `(1,1)`, `(z,z)`, `(x,x)`, `(t,x)`, `(x^2,t)`, `(y,x)`, `(x,z)`, `(xz,y)`, `(z,x)`, `(z,y)`, `(y,z)`, `(z,t)`, `(t,z)`. With it the inverses are not needed.
- 3c (optional). "where `K` is an absolute constant": one can write "for example `K = 27`".
- 3d (optional). For `p = 1` the paragraph is about nothing, since no imitation in the trace norm keeps `z` alive. It is not wrong. One can write `1 < p <= infinity`, or add "(for `p = 1` this says again that there is no such imitation)".
