VERDICT: correct
REVIEWER: ga-actions-ref-4
PROVER: ga-actions

The verdict is on statements (a) and (b). Both are proved completely. The title and one sentence of "What it means" say slightly more than (a) and (b) give; see
"Corrections", items 1 and 2.

## Sources opened

* **Burton and Juschenko, arXiv:2612.02968 v1, Theorem B.** The quotation is correct: countable `P`; infinite finitely generated `Gamma` with (T); `a, b, c, j` in the centre of
  `Gamma`; `abc = j`; `j` of order two; `Y, D` in `P` normalize `Gamma` (meaning `t Gamma t^-1 = Gamma`); the five conjugation relations (1.1) as quoted. The conclusion is "`P` is nonsofic".
* **Paunescu, arXiv:1002.0605 v5, Definition 1.4.** An action of a countable group on a standard space is sofic if `L^infty(X) x| G` embeds in a matrix ultraproduct with
  `L^infty(X)` in the diagonal part and `G` in the permutation part. There is no freeness or ergodicity hypothesis, and Section 3 treats non-free actions with this same definition. The
  proof uses the definition correctly. The word "trace-preserving" is not in Definition 1.4; the proofs of 3.3 and 3.5 show it is meant (they require `Tr(u_g) = 0` for `g != 1`).
* **Elek and Szabo, arXiv:math/0408400 (v1 text).** It supports the citation. The amplification is the proof of (2) => (1) in Theorem 1, properties (A'), (B'), (C'): a bound `delta < 1`
  on the fixed proportion becomes `delta^k` on the `k`-th power, and the defect is controlled by choosing `k` first and the accuracy second. The target is their Definition 1.2 of sofic. No other source is needed.

## Part (a), step by step

1. `<x, t | t x^2 t^-1 = x>` is `Z[1/2] x| Z`, and `u, d` satisfy the relation. For `(v,k)` with `k != 0`, the commutator with `(1,0)` is `2^k - 1` or `2^-k - 1`, which is not `0`. So a nontrivial
   normal subgroup meets `Z[1/2]`, hence `<x>`. If `u` has infinite order the map is injective on `<x>`, hence injective. Correct.
2. Mal'cev: solvable subgroups of `GL_n(Z)` are polycyclic, so `Z[1/2]` does not embed. Correct. I also checked the conclusion without Mal'cev: the eigenvalues of `u` are permuted by squaring, so they
   are roots of unity and `w = u^k` is unipotent for some `k`; `d w^2 d^-1 = w` makes `log w` divisible by every `2^i` inside the lattice `(1/(n-1)!) M_n(Z)`, so `log w = 0`.
3. `a^m` is in `N`, which is torsion, so `a` has finite order `e`. `a^2` has order `e / gcd(e,2)` and is conjugate to `a`, so `e` is odd. Correct.
4. `b` and `c` are conjugate to `a`, and `a, b, c` commute, so `(abc)^e = 1` with `e` odd. This contradicts order two. Correct.

Counterexamples tried: torsion in `P/N` (only the order of `u` is used, and it may be anything finite); nonabelian `N` (only that `N` is torsion is used); `j` inside `N` or outside it; `n = 1`; `P/N` finite. None works.
The relations `Y c Y^-1 = a` and `D b D^-1 = b` are not needed, as the statement says.

## Part (b), step by step

1. `u_g chi_n u_g^-1 = chi_(g n)` for the dual action `(g x)(n) = x(g^-1 n)`. So `sigma` is a homomorphism. The trace of `chi_n u_g` is `0` unless `(n,g)` is trivial, also for non-free
   actions, because this is the crossed product and not the algebra of the orbit relation.
2. `chi_n` with values in `mu_m` is a finite sum of roots of unity times projections of `L^infty(X)`. Orthogonal projections with sum `1` lift to such projections in the diagonal algebras. So the lift with
   entries in `mu_m` exists. The orders of `N`-components in `T T` are finite because `N` is torsion, so `m` exists.
3. `M -> pi_M` on `mu_m x Y_k` is a homomorphism on monomial matrices with entries in `mu_m`. Two distinct columns are at distance at least `min(2^(1/2), |1 - exp(2 pi i/m)|)` (for `m = 1`, `2^(1/2)`). So the
   Hilbert--Schmidt estimate gives the Hamming estimate, with a constant that depends only on `m`, and `m` depends only on `T`.
4. Fixed points: `pi_k(s)` fixes `(z,y)` exactly when the diagonal entry of `sigma_k(s)` at `y` is `1`. For `g != 1` the proportion tends to `0`. For `g = 1` it tends to the measure of `ker chi_n`, which is
   `1/ord(n) <= 1/2`. Correct.
5. Amplification: fix `T` and `epsilon`, then the power `r`, then `k`. Correct.

I tested step 3 and the count in step 4 on 2000 random pairs of monomial matrices (`m <= 9`, size `<= 7`): the homomorphism property, the fixed point count and the inequality held each time.

Counterexamples tried: trivial action (the crossed product is `L^infty(X)` tensor `L(G)`, and both sides say that `G` is sofic); `N` trivial or finite (`X` has atoms, nothing changes); non-ergodic and non-free actions (neither property is
used); nonsofic `G` (then no action of `G` is sofic, so (b) is empty). None works.

**Part (b) does not depend on the reading of "embeds".** If the embedding is only an injective `*`-homomorphism, then for `g != 1` the permutation `Theta(u_g)` is not `1`, and for `n != 0` the projection
`Theta(1_(ker n))` is not `1`. So each nontrivial element still has a limiting fixed proportion below `1`, and the Elek--Szabo amplification needs only that.

## Weakest point

The passage from "`chi_n` takes values in `mu_m`" to diagonal representatives with entries in `mu_m`, together with the claim that the proportion of entries equal to `1` tends to the measure of the kernel. The proof
states both without a reason. Both are true: lift the spectral projections of `chi_n`, and use that `Theta` preserves the trace of the projection `1_(ker n)`. This is a missing sentence and not a gap.

## Corrections (none affects (a) or (b))

1. **Title.** "it gives no nonsofic module action of `SL_3(Z)`" is wider than (a), which needs the module to be locally finite. Write "no nonsofic action of `SL_3(Z)` on the dual of a locally finite module". For an
   arbitrary countable abelian `N` the argument of (a) stops at "`a^m` is in `N`", since `a^m` can have infinite order. One further case is easy: if the image of `Gamma` in `SL_3(Z)` has finite index, the criterion fails for every
   abelian `N`. (Then `a, b, c` lie in `N` and are fixed by that image; a power `D^k`, `k >= 1`, maps into it, so `2^k a = a` and `a` has odd order.) I did not settle the case of an image of infinite index.
2. **"What it means".** "the criterion cannot show that such a group is nonsofic" should read "the criterion, applied to such a group or to one of its subgroups, cannot show ...". Part (a) does not speak about applying the
   criterion to a different group whose nonsoficity would imply that of `N x| SL_3(Z)`. Also add "countable" to `N` there, as in (b).
3. **Definition 1.4.** Say that "trace-preserving" is Paunescu's convention, or add the remark above that injectivity is enough.
4. **Part (b), representatives.** Say that `sigma_k(1)` is chosen to be the identity matrix, and that elements outside `T` and `T T` are sent to the identity permutation. The definition of sofic asks for a map on the whole group.
5. **Part (b), one missing sentence.** Say that `M -> pi_M` is a homomorphism on monomial matrices with entries in `mu_m`.
6. **Citation.** Point to Theorem 1, proof of (2) => (1). The full title is "Hyperlinearity, essentially free actions and L^2-invariants. The sofic property".
