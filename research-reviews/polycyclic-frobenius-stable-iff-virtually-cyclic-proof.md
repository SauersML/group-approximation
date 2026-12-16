VERDICT: correct
REVIEWER: ga-frobenius-ref-7
PROVER: ga-frobenius

**Later change.** After this review the section "Open question, not continued" was added to the statement file. It was not reviewed. The hash of the statement file below is that of the text before the addition.

This review describes the final text, read again completely on 2026-12-16. It replaces my review of the first version
(polycyclic-frobenius-stable-iff-virtually-cyclic.md in this folder).

sha256 of the files reviewed
- da4c9080d26a7884a04a9a08790ecfa4515e9266ddcc4c18e4902e36e94005b0  polycyclic-frobenius-stable-iff-virtually-cyclic.md
- a41dd9c62713d4aa732533f484eab9dc6efe8434332c11acac36fa8fa20fabd9  polycyclic-frobenius-stable-iff-virtually-cyclic-proof.md
sha256 of the quoted statements (taken as given; I did not check their proofs)
- 5f6fd7396f9da787c97851090f4862cd64ec887f781bb6bb0baba81f8d7ff093  frobenius-stability-forces-degree-two-gap.md
- 73832c9a19707c4d530d60864532a1e780d4393f4655daf373994fa5558a40b3  frobenius-stability-is-a-commensurability-invariant.md

The theorem and the proof are correct, given the two quoted statements. No correction is required.

## 1. Line by line

**Quoted statements.** Item 1 is used for `G` (finitely presented, stable by commensurability), with maximum norms on `V^S`
and `V^R`, and with `C` independent of `V` and `dim V`. This is what item 1 says. Presentation convention: put
`b(s^(-1)) = 0` and `b(t^(-1)) = -t^(-1) v`. Then the derivative at `t t^(-1)` is `v - v = 0`, and on every other relator it equals the
usual Fox derivative. The text now says exactly this. The distance is attained, since `V^S` is finite-dimensional.
Commensurability is used only for finitely presented groups. Fine.

**If.** Trivial group and `Z` are stable; finite index overgroups by commensurability. Fine.

**Step 0.** `Gamma_1` exists (an infinite polycyclic group has a poly-`Z` subgroup of finite index). `N_1` finite would make `Gamma_1`
finite-by-`Z`, so virtually `Z`. `N_1` is finitely generated, so it has finitely many subgroups of index `[N_1:M]`; `N` is
characteristic in `N_1`, so normal in `Gamma_1`, of finite index, inside `M`. The image of `N` in `Z = M/ker` has finite index, so `N^ab`
is infinite. `N` meets `<t>` trivially, `[Gamma_1 : G] = [N_1 : N]`. Also `[G : <N,t^q>] = q`. Fine.

**Step 1.** `K` acts trivially on `Hom(K,C)`, so the action factors through `A`; at most `dim Hom(K,C)` joint eigencharacters.
I recomputed `beta(g k g^(-1)) = beta(g) + c(g) beta(k) - c(k) beta(g) = c(g) beta(k)`, as `c = 1` on `K`. If `beta = 0` on `K`, it descends to
`A`, and commutativity gives the stated identity. The exceptional set depends on `N` only. It can contain the
trivial character (Heisenberg-type `N`); the text now correctly says that the ball without its center avoids the set. Lower bound: `|e^(2 pi i u) - 1| >= 4|u|` for `|u| <= 1/2`, and
`max_s |<x,s>| >= k'|x|` since `S` generates `A`; so `k = 4k'` works when `r_0 max|s| <= 1/2`. Upper bound fine.

**Direction of `t`.** If `B` is the matrix of `g -> t^(-1) g t` on `A`, then `theta = B^T`. Checked in every place:
Step 2, `<x, t^(-1) g t> = <theta x, g> = <x,g>`; Step 3, `c_(x_(j+1))(t g t^(-1)) = c_(x_j)(t^(-1) t g t^(-1) t) = c_(x_j)(g)`, which is what
`t g t^(-1) e_(j+1) = c_(x_j)(g) e_(j+1)` needs; and `c_(x_(j-1))(g) = c_(x_j)(g')` with `g' = t g t^(-1)`. All consistent.

**Step 2.** Kronecker applies to the monic integral characteristic polynomial. `t -> t^q` changes `theta` to `theta^q` and `G` to
`<N,t^q>`, still stable; `N`, `r_0` and Step 1 do not change. A unipotent integral matrix has a nonzero integral fixed vector.
`dim Hom(G,C) >= 2`. For `chi_s`: `b(tg) = b(t)`, `b(g't) = chi_s(g') b(t)`, so `b(t) = 0`; `Z^1` is the line of
coboundaries. Ranks: `|S|-1` for `chi_s`, at most `|S|-2` in the limit. So the singular value number (limit rank + 1) of `d` is
nonzero for `chi_s` and tends to 0. As `dim V = 1`, passing between Euclidean and maximum norms costs only constants
depending on `|S|`, `|R|`, as the text now says. The condition `|s x| <= r_0` is now stated, and it is what Step 1 needs. This contradicts item 1. (It is also consequence (ii) of the quoted statement.)

**Step 3, orbit.** For small `eps`, `eps|y_0| < r`, so `j_- <= -1` and `j_+ >= 1`. `eps|y_(j_+)| <= Lambda r` and the same at `j_-`, from the
neighbour. For `0 <= j <= j_+`: `eps|theta^(j_+) e_u| <= Lambda r + eps M`, so the displayed bound holds. Sum of squares:
at most `2 eps^2 M^2 L + 2 M^2 (Lambda r + eps M)^2/(1 - rho^2)` on each side. This is bounded independently of `eps` because
`eps^2 L -> 0`. The new sentence giving `L = O(log(1/eps))` is right: `|e_u| = |theta^(-j) theta^j e_u| <= M rho^j |theta^j e_u|`, the same
for `e_s` with `theta^(-j)`, and the other summand of `y_j` is at most `M`. The text says "`eps^2 L` is bounded", which is enough. On the negative side the roles of `e_s`, `e_u` are exchanged; fine.

**Rational point.** Finitely many conditions, each open and true at `eps y_0` with room (`r > r/2`, `Lambda r = r_0/4 < r_0`, `y_j != 0`,
`C_1 < 2 C_1`). Central components of `x` (eigenvalues on the unit circle) are harmless because only finitely many `j` are used.

**Representation.** `x` has a denominator `q`, and `theta` permutes `(1/q)Z^n / Z^n`, so the orbit is periodic in both directions. A
multiple of the period bigger than `L+1` separates the `L+1` indices. `dim V = m`. Well defined and unitary.

**Cochain.** `t s t^(-1) w_s^(-1)`: derivative `v + 0 - t s t^(-1) v = (1 - w_s) v`. Norm squared
`L^(-1) sum_I |1 - c_(x_j)(w_s)|^2 <= (2 pi |w_s|)^2 L^(-1) sum_I |x_j|^2`. So `C_2 = 2 pi max |w_s|`, independent of `eps`. The relators are complete, since
`g -> t g t^(-1)` is an automorphism of `N`.

**Contradiction.** `|eta_j| <= C delta/(k r/2)` at the two ends uses `r/2 <= |x_j| <= r_0`. The component of `t b'(g)` at `e_j` is `beta_(j-1)(g)`.
`v'_j = eta_(j-1) - eta_j`, sum over `j_-+1..j_+` is `eta_(j_-) - eta_(j_+)`, bounded by `4 C delta/(k r)`. `sum v_j = L^(1/2)`. Cauchy-Schwarz
over `L` indices. The final inequality is right and contradictory. Signs and constants all check.

## 2. Attack from outside

- **`Z^2`**: Step 2 with `theta = 1`. Agrees with Voiculescu's matrices.
- **Heisenberg**: Step 2; nontrivial characters have `dim Z^1 = 1`, the trivial one 2. Agrees with Glebe.
- **Klein bottle group** (`a b a^(-1) = b^(-1)`): Eilers-Shulman-Sorensen prove it is stable in the *operator* norm. No conflict, but
  I tested item 1 on the group itself, without commensurability. Let `V_s` be induced from the character `a^2 -> 1, b -> e^(is)` of
  `<a^2, b>`. For `s != 0`, `dim Z^1 = 2`; for `s = 0`, `V_0 = 1 + sign` and `dim Z^1 = 1 + 2 = 3`. The dimension drops, so the uniform gap fails.
- **Hantzsche-Wendt group** (finite abelianization, `H^2(.;Q) = 0`): the same test with characters of `Z^3` induced up gives
  `dim Z^1 = 4` against `3 + 4 - 1 = 6`. Fails again. By this Shapiro argument "only if" could avoid commensurability altogether.
- **Infinite dihedral group**: virtually cyclic, so stable; it is `Z/2 * Z/2`. Fine.
- **Sol lattices**: independent proof, see section 3. It agrees with the theorem.
- **Salem-type matrices** (hyperbolic eigenvalues and non-roots of unity on the circle): Step 3 covers them; see "Rational point".
- **Glebe, arXiv:2509.25869** (invariants of 2k-cohomology vanish for `p <= k`; for residually finite torsion-free amenable groups with
  `H^2(.;Q) = 0`, Frobenius almost representations become close to representations in the *operator* norm after adding
  representations). Conclusion in the operator norm only, so no conflict.
- **Fournier-Facio--Willett, arXiv:2603.18456** (3-manifold groups): very flexible stability, *normalized* norms. No conflict.
- Becker-Lubotzky-Thom (virtually polycyclic groups are permutation stable): different metric.

I found no published result that contradicts the theorem, and no earlier statement of the full theorem.

## 3. The changed text

**Corrections from the first round.** 1, 2 and 4-7 are applied. Of 3, `p = infinity` is now included. The remark on groups that are only
*virtually* nilpotent was not added, but the sentence that made it necessary is gone, and what is written is accurate.

**"What was known", sentence by sentence.**
- arXiv:2209.05425: Theorem 1.1 there is "p-stable iff virtually cyclic" for finitely generated nilpotent groups, `1 < p <= infinity`. Accurate.
- arXiv:2312.01533: Theorem 1.1 there. (Sol lattice) x `Z`: the product of the two projections to `Z` is not torsion, by Kuenneth. Accurate.
- `Z^2 x| Z`, determinant 1: this is my own argument, so I am not an independent referee for this sentence. Details: `n` odd, `w = e^(2 pi i/n)`,
  `u` the shift, `v = diag(w^j)`, `v u = w u v`. For `A = (a b; c d)` in `SL_2(Z)` put `u' = u^a v^c`, `v' = u^b v^d`. Then `v' u' = w^(ad-bc) u' v' = w u' v'`, and
  `u'^n = w^(ac n(n-1)/2) = 1`, `v'^n = w^(bd n(n-1)/2) = 1` as `n` is odd. So `(u',v') = T (u,v) T*` for a unitary `T`, and `t -> T` satisfies the relators with `t`
  exactly. The only defect is `||[u,v] - 1||_p <= 2 pi n^(1/p - 1)`, and `(u,v)` is far from commuting pairs in operator norm (Voiculescu, Exel-Loring).
  The theorem does not depend on this sentence.
- arXiv:2204.10354: virtually polycyclic groups with non-torsion `H^2(.;Z)` are not stable in the operator norm. Accurate.
- `Z^3 x| Z` with the companion matrix of `x^3 - x - 1`: determinant 1; 1 is not an eigenvalue of `theta` or of its second exterior power (eigenvalues
  `1/lambda`), so `H^2(.;Q) = 0`. No root is a root of unity, so the group is not virtually nilpotent, and `H^2(.;Q) = 0` also for the finite index
  subgroups `Z^3 x| qZ`. So the cited results do not cover it. Accurate.

**"Limits".** The claim is now restricted to the full theorem. This agrees with my searches.

**Optional.** (a) "pointed out by a referee" stands under "What was known", though I did not see this version in print; one could say so, and
add the two-line proof above. (b) One could add that groups that are only virtually nilpotent, such as the Klein bottle group, follow for `p = 2` from
Glebe's theorem and commensurability.

## 4. sol.py

Run once through quick.py. Output (m, dim Z^1, |I|, |db|, dist, ratio): (18,18,4,0.887,0.856,0.965), (26,26,8,0.627,0.920,1.466),
(34,34,12,0.512,0.945,1.844), (50,-,20,0.397,0.966,2.435), (66,-,28,0.335,0.975,2.909).

It tests the right thing for Step 3: I rederived its three rows of `d`, the coboundary formula and the normal equations, and they are correct,
with the same direction of `t` as the proof. It computes the distance to coboundaries; this is the distance to `Z^1`
because `H^1(G;V) = 0` when all characters of the orbit are nontrivial, and it is confirmed by `dim Z^1 = m` for `m <= 40`.
The numbers fit the proof well: `|db| |I|^(1/2) = 1.77` in all five rows (the bounded sum of squares), `dist -> 1`, and
`ratio/|I|^(1/2)` goes 0.48, 0.52, 0.53, 0.54, 0.55, so the ratio grows like `L^(1/2)`.
Limits: one matrix, Euclidean instead of maximum norms, five sizes, no assertion on the ratio, nothing about Step 2. It is
support, not proof. There is a harmless dead double loop.

## 5. Weakest point

The mathematics rests on item 1 of `frobenius-stability-forces-degree-two-gap` with `C` independent of `dim V`: in Step 3 the dimension `m` is unbounded,
so a constant depending on the dimension would destroy the proof. I took it as given. The outside tests above (`Z^2`, Heisenberg, Sol)
agree with its consequences but do not test the uniformity in the dimension separately.

## 6. Queries and sources

Web searches: Glebe "Frobenius non-stability of nilpotent groups" polycyclic groups unnormalized Schatten norm stability; Frobenius stability
polycyclic groups almost representations unnormalized Frobenius norm not stable; matricial stability crystallographic groups Eilers Shulman
Sorensen; Frobenius stable groups solvable amenable groups second cohomology finite-dimensional unitary representations 2025; Dadarlat
obstructions to matricial stability polycyclic 3-manifold groups Sol lattice; Glebe Frobenius stability 2025 semidirect product Z^2 second Betti
number obstruction; Bachner Dogon Lubotzky unnormalized Schatten p-norm stability; stability of 3-manifold groups Frobenius norm Schatten norm
solvable Baumslag-Solitar groups; "Frobenius stable" amenable group virtually free characterization; Fournier-Facio Willett 2603.18456;
matricial stability virtually polycyclic groups rational cohomology Frobenius norm classification.

Read in source, relevant parts: arXiv 2209.05425v3, 2312.01533, 2204.10354, 2509.25869, 1808.06793 (crystallographic section and BS(1,-1)); searched for
"polycyclic": 2007.12655, 2303.08943, 2512.09180, 2604.14903. Abstract page only: 2603.18456. MathSciNet and theses were not searched.
