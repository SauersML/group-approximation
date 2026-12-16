VERDICT: correct
REVIEWER: fresh-reader-3
PROVER: ga-lists-dyn

Pages read: `free-groups-lack-invariant-optimal-colourings.md`, its `-proof.md`, and Section 1 and Section 2 (b) of `optimal-cayley-colourings-encode-all-sfts-proof.md`. All checks by hand, no calculations. I did not open the verdicts of other readers.

The theorem and its proof are right as written. I found no gap. The repairs below are wording only; the first one (R1) has to be done before the page is published.

## Repairs (wording only)

- R1. Claim page, last line: the placeholder `STATUSLINE` is still in the text.
- R2. Claim page, "The idea": "each colour class of each optimal colouring is a drawing of such a configuration". Not quite: the class can also have the minus sign, and then `x` is in `X^-`, that is `x(gb) = x(g) - 1`. Say "of such a configuration, or of one with `x(gb) = x(g) - 1`". The contradiction 1/2 against 1/3 is the same.
- R3. Claim page, "A contrast": "although nothing is undecidable" says too much; the paragraph justifies only that the chromatic number is computable. Say "although the chromatic number is computable".
  - Optional, and stronger: for free groups the existence of an invariant random optimal colouring is decidable too. Recode the `k`-colourings by blocks as a nearest-neighbour subshift on the free generators. It has an invariant measure if and only if there are a probability vector `π` on the letters and, for each free generator `s`, a probability on `P_s` with both marginals `π` (necessity is clear; for sufficiency take the Markov chain indexed by the tree). This is a finite system of linear inequalities with rational coefficients.
  - The paragraph could also say why the search for `χ` ends: `χ <= |T| + 1`, and each `k` gives one sentence. And that `F` has finite rank and `1` is not in `T`.
- R4. Title of the claim page: "Every non-abelian free group" should be "of finite rank". The body says it correctly.
- R5. Optional. "perfect groups without finite quotients": "without nontrivial finite quotients".

## 1. Section 1 of the proof

Construction.
- Each coset `f<a>` has exactly one reduced word not ending in `a^{±1}`; it is `1` or ends in `b^{±1}`. In the second case `f = f'b^{±1}` with `f'` reduced and shorter, and the root of `f'<a>` arises from `f'` by removing a tail of `a`'s, so it is not longer than `f'`. So `y(f')` is defined before `y(f)`, whatever the parity of the tail. Well defined.
- Rule for `z`: `f a^m` and `f a^{m+2}` have the same parity. Holds.
- Rule for `a`: neighbours have the values `α, α'` in one order or the other, and exactly one of them is 0. Holds at both parities.
- Rule for `b`: if `g` does not end in `b^{-1}`, then `gb` is reduced and is a root with `f' = g`. If `g = g'b^{-1}`, then `g` is a root with `f' = g'` and `gb = g'`. These two cases are all cases. Holds.
- Passage from `F` to `G`: `g`, `ga`, `gb`, `gz` lie in the same left coset of `F`, and the rules for `c_i` are empty. Holds.

Probability.
- With `(g_0 x)(g) = x(g_0^{-1}g)` the law of `x(g)` does not depend on `g`. `P_a` is symmetric, so for `X` and for `X^-` exactly one of `x(1), x(a)` is 0 and `π(0) = 1/2`.
- In `X^-` the rule for `b` reads `x(g) = x(gb) + 1`, so `x(b) = x(1) - 1`. In both cases `π` is invariant under a generator of `Z/3`, so `π(0) = 1/3`. Contradiction in both cases.

## 2. Section 2 of the proof

- `d = 2τ(a) != 0`; only finitely many primes divide `d`, so `q` and `p` exist; `gcd(d, qk) = 1`. So `σ = d^{-1}τ` modulo `N` is a homomorphism and `σ(z) = d^{-1}d = 1`.
- (Gen): `8p^{3q-1} < p^{3q}` because `p > 8`; then the smallest index with `c_i != 0` gives `p | c_i` with `|c_i| <= 8`, impossible.
- Lemma 1. I went through the quoted proof with `Z/q` for `Z/6`. The comparison of two nonzero `v, v'` uses at most 6 terms. "Not both" holds. The step with a third element `v''` works for each further nonzero element. The two final cases give `(-p,f) + M_α` and `(q',f) - M_α`. Nothing depends on 6.
- Lemma 2. `|ŵ| <= 4`; every other pair gives an equation with at most 8 terms. `ŵ` contains at most 4 symbols, and there are `q >= 7` symbols for each letter, so `u'` and then `u` can be chosen with two different symbols outside `ŵ`. This gives `w = 0`; then the element of `Δ_s` is formally the difference of the symbols `(β,u')` and `(α,u)`, hence `(α,β)` is in `P_s`, and its first coordinate gives `e = 0`. Part (ii) follows by negation, part (iii) by the two equal coefficients. No symmetry of `S` is used, and any set of pairs is allowed, also `A x A`. This matters here, since `S` is not symmetric and `P_{c_i} = A x A`.
- Uniqueness of `(t, sign, α)`: all differences inside one set lie in the `Δ` of the rule `{(α,α)}`; Lemma 2 for this rule gives equal sign, `t` and letter. Fine.

## 3. Section 3 of the proof

`T`.
- Finite and symmetric by definition. `1` is not in `T` because `T` admits a colouring `c` with `c(ge) != c(g)` for all `e in T`; this argument is not circular, since (3.1) nowhere assumes `1` not in `T`.
- Generation: at most `3q` points of `δ` above `1 in Z/q`, at most `9q` points of `Δ_s` above each point, both less than `k`. `z^q` is in `T`, because `(0, q mod k)` is not 0 and `δ` has no point above 0. So `z`, then each `s`, is generated.

(3.1).
- The case `T_+^{-1}` follows from `T_+` by exchanging the two end points.
- For `e = z^{-i} s z^{i'}` one has `ge = (g z^{-i}) s z^{i'}`. The letters are constant along right multiplication by `z`, so `x(g) = x(g')` and `x(ge) = x(g's)`, with the rule at `g'`. That `z` does not commute with `s` plays no role. `σ` has abelian values, so the difference is `i' - i + σ(s)`.
- Coincidences between different descriptions of an element are harmless in this direction: every element of `T_+` has at least one admissible description, and the argument works with any one of them. This covers also `s = a` (which commutes with `z`) and a `c_i` that happens to be a power of `z`.

(3.2). The `k` points are different since `a` has infinite order; `q(i-i')` is nonzero modulo `k` and has absolute value less than `N`; so they form a clique. `χ = k`.

(3.3).
- The two cliques that share `k-1` points give the period `N = qk` along `z`, for all `g`. So `K_g` is well defined; above each `u in Z/q` it has exactly one point, by the clique through `g z^u`.
- Differences inside `K_g` lie in `δ`, so Lemma 1 applies. `K_{gz} = K_g - 1`, and by uniqueness the letter and the sign are the same.
- For `i in K_g`, `i' in K_{gs}`, `0 <= i,i' < N`: `g z^i` times `z^{-i} s z^{i'}` is `gs z^{i'}`. If `i' - i + σ(s)` were outside `Δ_s`, this element would be in `T_+` by definition, and it is not 1, so the colours would differ. Coincidences are harmless here too, because only membership in `T_+` is used. So all differences from `K_g` to `K_{gs} + σ(s)` lie in `Δ_s`, and Lemma 2 gives the same sign, `t_g = t_{gs} + σ(s)`, and the rule in the right order for each sign.
- Consistency check: `t_{gz} = t_g - 1` and `t_{ga} = t_g - σ(a)` with `2σ(a) = 1` agree.
- `S` generates `G`, so the sign is constant. Equivariance: `K_g` of `g_0 c` is `K_{g_0^{-1}g}` of `c`. Continuity: the letter depends on `N` colours.

(3.4). The image measure gives positive mass to `X` or to `X^-`; both are closed and invariant; normalise and use (1.2). Correct.

## 4. The examples and the claim page

- Free groups of finite rank: clear.
- Surface groups of genus at least 2: `a_1, b_1` are free by the Freiheitssatz; the relator is a product of commutators, so `τ(a_1) = 1`, all others 0, is allowed.
- Non-abelian right-angled Artin groups: the retraction to two non-commuting generators has the free group of rank 2 as image; `τ` exists.
- Hyperbolic groups: finitely generated with infinite abelianization gives `τ != 0`; `τ(a) != 0` forces infinite order; in a non-elementary group there is a `b` with fixed points disjoint from those of `a`; ping-pong gives `a^n, b^n`; `τ(a^n) = nτ(a) != 0`.
- "There are many such configurations": true, since each coset with `α = 0` allows `α' = 1` or `2`.
- Rabin: for fixed `k` and `T` the existence of a proper `k`-colouring is one sentence of monadic second-order logic over the Cayley tree of `F` with labelled edges, which is interpretable in the binary tree. Correct, uniform in `T` and `k`.
- `Z^3`: amenability gives an invariant measure on each compact nonempty space of optimal colourings; non-computability is Part 2 of the other page, whose reduction (Berger) I read and find correct.
- "or to a suitable finite cyclic group": correct; the proof uses only `σ : G -> Z/N` with `σ(z) = 1`.

## 5. Sanity tests

- Degree-many colours: known results give invariant random colourings with about as many colours as the degree. Here the degree is at least about `2N = 2qk`, far more than `χ = k`. No conflict.
- Trees: the Cayley graph for the free generators has `χ = 2` and an invariant 2-colouring. The theorem speaks only of special large `T`. No conflict.
- Periodic points: the space of `k`-colourings is a subshift of finite type on `F` without a finite orbit (a finite orbit would carry an invariant measure). It is known that free groups of rank at least 2 have nonempty subshifts of finite type without strongly periodic points (credited to Piantadosi, in Carroll and Penland, arXiv:1502.03195). The theorem agrees with this.
- Finite quotients: a `k`-colouring of the Cayley graph of a finite quotient of `F` (with the image of `T`) would pull back to a finite orbit of `k`-colourings, so by the theorem no finite quotient has one. In a finite quotient of order `n` the configuration `x` would need `n/2` and `n/3` zeros. Consistent.
- Linear test: for the rules `P_a, P_b` the marginal equations have no solution, which is the exact criterion for free groups (see R3).

## 6. What I did not check

- Literature sentences: a web search summary confirms that Section 5 of arXiv:0911.0092 contains the question of Lyons and Schramm (1997, unpublished). I did not open the paper. I did not confirm the number 6.66 in Kechris and Marks. My one search did not find the record of A. Ferudun, so the DOI, the date and the group `(C_5 * (C_2 x C_2)) x C_2` are not confirmed by me.
- The paragraph "Search" and the claim to be new.
- Of the other page: Section 3 and Part 3 of Section 4 were read only in passing; they are not used here.
