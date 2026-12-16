VERDICT: correct
REVIEWER: referee-compressed-doubles
PROVER: appr-classes

I read the statement and the proof completely, and nothing else in this folder. I redid every step by hand. I found no
error and no gap in the theorem, parts 1 and 2, the kernel claim or the example. There are five small corrections at the
end; none changes a result. Line numbers refer to `compressed-doubles-are-schatten-invisible-proof.md`.

## What was checked

**Setup, lines 15-28.** `rho_n(g)rho_n(h)z - rho_n(gh)z` is bounded in every `S_r`, `1 <= r <= infinity`, by the sum of two operator
norm defects times `||z||_r`, so (1) is uniform in `r`. `phi_n(1)(phi_n(1) - 1) -> 0` and `phi_n(1)` is unitary, so `phi_n(1) -> 1`, even in
`S_q`. So `rho` and `pi` are exact homomorphisms on the ultraproducts, with `rho(1) = 1`.

**Cocycle, lines 30-39.** The expansion is exact. The error in (2) is at most the sum of two `S_q` defects, so it is `o(1)`
before division by `tau_n`; since `tau_n >= c` it is still `o(1)` after. `tau_n` may tend to infinity; this does no harm.
`b_n(lambda) = 0` holds exactly, because `lambda_1` and `lambda_2` are the same element of `D`. The maximum over the finite set `S`
passes to the ultralimit, so `max ||b(s)|| = 1`.

**Property (T), lines 43-53.** `kappa` depends only on `Gamma` and the generating set, and applies to `pi`, which is an exact
representation. The presence of `1` in the set keeps the spectrum away from `-1`. `T` on `H` is exactly `pi(nu)^m`, although `T_n` is
not a power of anything. (3) holds. `P <= P'` is the right direction: the smaller group `t Gamma t^(-1)` has more invariant vectors.

**`P = P'`, lines 55-58.** For each `m` the operator `T` is in the closed algebra `A`, and `T -> P` in norm as `m -> infinity`, so `P` is in
`A`. Projections lift from such a quotient by functional calculus (put `P_n = 0` off a set of `omega`). `rho_n(t)` is an exact unitary on
`S_2^n`, so `P_n` and `P'_n` have exactly the same rank, finite because `S_2^n` has dimension `d_n^2`. The fact on two projections is
right: with equal rank `r` both `||(1 - P')P||^2` and `||(1 - P)P'||^2` equal `1 - s^2`, `s` the least singular value of the same `r x r` matrix,
and `||P - P'||` is the larger of the two norms.

**Interpolation, lines 60-73.** The decomposition of `(1 - T)T'` is an identity (multiplied out). The bound `2` at `S_1` and
`S_infinity` is exact for each `n`, since `rho_n(gamma)` and `rho_n(t)^(-1)` are isometries there. `1/q = theta/2` for `q >= 2` and
`1/q = 1 - theta/2` for `q <= 2` give the stated `theta`, with `0 < theta <= 1` exactly when `1 < q < infinity`. (4) and (5) follow.

**Order of limits, lines 75-77.** For fixed `m` the measure `nu^(*m)` has finite support, so the limit in `n` along `omega` is taken first
with finitely many defects. `z` is fixed, and `m -> infinity` comes last. The count `2*2 + 2 = 6` is right.

**Cocycle identities, lines 79-97.** `t gamma = gamma' t`, both displays, and `b(1) = 0` are correct. The zero set is closed under inverses
because `b(g^(-1)) = -rho(g^(-1))b(g)`. The passage from `S` to all of `K` uses finitely many defects for each word.

**Part 2, lines 99-110.** `[U - 1, V - 1] = UV - VU`; Hoelder holds for positive exponents; the quasi-triangle constant enters a fixed
finite number of times. `phi_n([x,y])phi_n(yx)` is close to `phi_n(xy)`, and right multiplication by a unitary preserves `||.||_s`. The induction
starts at `K^(0) = K` with exponent `2`, and `max(max(2^(2-j), q)/2, q) = max(2^(1-j), q)`. For `q = 1` this gives `[K,K]`, as stated.

**Kernel, lines 112-117.** `K` meets every vertex stabilizer trivially and preserves the two vertex types, so it acts freely and
without inversions. The quotient has two vertices and `|G : Lambda|` edges, so the rank is `|G : Lambda| - 1`.

**Example, lines 119-127.** By hand, and with exact rational arithmetic for `n = 4, 5` and `p = 2, 3, 5`: `det t = 1`,
`t(A,v)t^(-1) = (A, p^n v)`, `t^(-1)e_(1n)(1)t = e_(1n)(p^(-n))`, and the commutator relation. The powers `p^(-kn)` generate `Z[1/p]` additively. The
cosets of `e_(12)(p^(-k))` are distinct, so the index is infinite. `n >= 4` is needed: for `n = 3`, `Gamma` maps onto `SL_2(Z)` and fails (T).

**Citations.** I opened the authors' public draft of Bekka-de la Harpe-Valette (February 2007, hosted on nLab) and read both
statements. Corollary 1.4.16: `SL_n(K) x| K^n` has (T) for `n >= 3`, `K` a local field. Theorem 1.7.1: (T) passes both ways between a
locally compact group and a closed subgroup of finite covolume, in particular a lattice. Both say what is used. Example 1.7.4(i)
there states the result for `SL_n(Z) x| Z^n`, `n >= 3`, directly. I did not see the printed 2008 edition.

## Attempts to find a counterexample

- **Finite, amenable, or `t Gamma t^(-1) = Gamma`.** An amenable `Gamma` with (T) is finite, and then `t` normalizes it. In all these cases
  `G = <Lambda, Gamma> = Lambda` and `K = 1`. Nothing is claimed.
- **Finite index.** In a finite quotient of `G`, `t` normalizes the image of `Gamma`. So `Lambda` has the same image as `G` in every finite
  quotient, and `|G : Lambda|` is `1` or infinite. Index `2` or another finite index never occurs.
- **Residually finite or LEF doubles** would contradict the theorem. They cannot occur: in a finite group, conjugation by `t_1` and by
  `t_2` agree on the image of `Gamma` and map it onto itself, so their inverses agree too, and `(t^(-1) gamma t)_1 = (t^(-1) gamma t)_2`. This uses no
  property (T) and agrees with the theorem.
- **Commutative models.** On `l^2(G/N)`, `N` of finite index, take `g_1 -> lambda(g)` and `g_2 -> V lambda(g) V^*`, `V` a multiplication operator. The
  theorem then becomes an `l^q` Poincare inequality on an expander, which is true for `1 < q < infinity`.
- **`q = 1` and `q = infinity`.** `theta = 0` at both, so the proof of part 1 stops there, as the statement says. The gap on `l^1` of a
  sequence of expanders does fail for fixed `m`. At `q = 1` part 2 claims only `[K,K]`, not `K`.
- **The remark that the example's doubles are MF** is not proved in the proof file. I checked it separately. In the model above let `V`
  take values in `SU(2)`. Points `g_i^(-1)x` from different cosets `g_i Lambda` move arbitrarily far apart in the `Lambda`-word metric
  on `G/N_n` as `n` grows. So `V` can take free generators as values there and still vary slowly along `Lambda`. This gives an operator norm
  asymptotic homomorphism that separates `D`. It needs `G` residually finite and `Lambda` finitely generated, true in the example.

## Weakest point

The step `P = P'` carries the proof. It needs the exact equality of ranks, so it depends on finite dimension and on `P'_n` being
an exact unitary conjugate of `P_n`. Both hold. Outside the theorem, the weakest sentence is the remark on `q = infinity`: it rests on
another entry, and the proof lists `requires: []`.

## Small corrections (none affects the verdict)

1. Statement: "`S_q`-approximated" is never defined. Add: there is an `S_q`-asymptotic homomorphism with
   `liminf ||phi_n(x) - 1||_q > 0` for every `x != 1`. The local version with finite sets is equivalent, as `D` is countable.
2. Statement, last paragraph: "these doubles are MF" should read "the doubles of the example are MF". A general `D` in the
   theorem contains `G`, which is not assumed MF. Mark the sentence as a remark that rests on the cited entry.
3. Statement: "if `|G : Lambda| >= 3`" can be "if `Lambda != G`", since the index is then infinite (see above).
4. Proof, line 116: for infinite index, write "collapse one edge; `|G : Lambda| - 1` edges remain" in place of the subtraction.
5. Notation: `n` is both the sequence index and the matrix size in the example, and `T, T', X_n` depend on `m` without showing it.

## Limits of this review

It is a check by hand. Only the matrix identities of the example were also run by computer. Nothing was formalized. I did not
check novelty or the entries named under `distinct_from`.
