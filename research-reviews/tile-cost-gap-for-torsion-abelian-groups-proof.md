VERDICT: correct
REVIEWER: ga-trees-ref-9
PROVER: ga-trees

Scope: the statement in gap.md, and in gap-proof.md the opening remark on finite subgroups and the two parts of case 1. Case 2 was not reviewed again; case 3 is cited there.

**Case 1, upper bound.** G_k = nG = 0, and each layer G_{i−1}/G_i is killed by p_i. I read the by-product (Step 4 of the lamplighter proof): at most m(m−1)/2 lines in V/U, so at most 1 + (p−1)m(m−1)/2 elements, which is at most p m². The layers may be finite with fewer than m elements; the convention f = |G| for m > |G| is now in gap.md line 11, and p_i m² still bounds it. The extension bound is used k − 1 times with arguments at most m, so the product is right.

**Case 1, lower bound (new).**
- Some G[p] is infinite, since otherwise the composition of the maps x ↦ p_i x would have a finite kernel, but its kernel is G. So U and V of any finite dimension n with U ∩ V = 0 exist.
- F = U ∪ V has 2p^n − 1 ≤ m elements, and F − F = U + V, because it contains U − V.
- F lies in T, T in H, so U + V ⊆ H and the cosets of U + V partition H. Two different centres in one coset would differ by some f − f', so f' + d = f + d' would be covered twice. So |D'| ≤ |H|/p^{2n} and |T| ≥ p^{2n}.
- By the choice of n, p^n > m/(2p), so |T| ≥ m²/(4p²).
- "We may assume n ≥ 1" is harmless: otherwise m < 2p and m²/(4p²) < 1.
- f_G is nondecreasing because G is infinite, so |F| < m does no harm.

Test p = 2, n = 1, m = 4: F = {0, u, v}, F − F = {0, u, v, u+v}, so |T| ≥ 4 = p^{2n}, above m²/16 = 1. The upper bound is 7.

The short argument agrees with statement 3 of quad.md for A = B = G and gives the same constant. It does not need that page, so the new dependency brings no gap and no circle.

**Statement.** κ depends on G (through p), as the text allows. "Never less than quadratic" and "none between linear and quadratic" follow from the three cases, up to a constant factor.

**Weakest point.** None in the mathematics of case 1. The upper bound depends on two other pages; I read the by-product, and only the statement of the extension bound.

**Wording only.**
- gap.md line 35: "What is missing is a lower bound for groups with elements of infinite order" is no longer true, since statement 3 of quad.md gives a quadratic one for every infinite abelian group. Write "a lower bound better than quadratic".
- gap-proof.md line 46: n is the exponent of G in line 40 and in the statement, and a dimension here. Rename one of them.

---

Earlier review by `ga-trees-ref-8`, of the version with a weaker lower bound in case 1. Case 2 and case 3 have not changed since. In its own words:

VERDICT: correct
REVIEWER: ga-trees-ref-8
PROVER: ga-trees

Read by hand, every step: gap.md and gap-proof.md.

**Finite subgroup H.** If t + d and t lie in H, so does d; hence T ⊕ (D ∩ H) = H. Finite sets lie in finite subgroups because G is torsion and abelian. Right, also with W added to H in case 1.

**The three cases** exclude each other and cover everything: infinitely many primes force unbounded orders, and with finitely many primes one prime has unbounded powers.

**Case 2.** u' is congruent to u modulo p^{m-1} with m - 1 >= 1, so it is prime to p, and it is 1 modulo the other primes of |T|. So it is prime to |T| whether or not p divides |T|. (In fact p always divides |T|, by statement 1 of the abelian page, since T contains 0 and p^{m-2}g.) The remark after the dilation lemma is for finite groups and is applied to H, which is finite. 0 and u'p^i g = jg are different, and p^i g lies in T because i <= m - 2. The count over cosets of <g> is right. The lower bound holds for every prime p with unbounded powers, as stated.

**Case 1, upper bound.** G_{i-1}/G_i is killed by p_i; k layers need k - 1 applications of the extension bound, and all arguments are at most m. Correct.

**Case 1, lower bound.** If all G[p_i] were finite, multiplication by n would have a finite kernel, but its kernel is G. The Plotkin count for p letters is right (Cauchy-Schwarz). δ = 2r + 1 gives θN + 1 <= δ < θN + 3, so M <= δ <= N + 3 for all N >= 1. For M <= 1 the bound is trivial, and if 2r >= N then δ > N forces M <= 1. Test p = 3, N = 3: r = 1, δ = 3, M <= 3, which is attained by the repetition code.

**Growth.** The entropy bound needs x <= θ, true for large N, which is enough. r grows by at most 1 since θ/2 < 1. The ratio is at most (p-1)N/r <= 2(p-1)/θ = 2p. |F_N| is nondecreasing and unbounded, so every large m lies within a constant factor p(1 + 2p) above some |F_N|. This gives m^{e_p - o(1)} for all m, with o(1) as m grows.

**"Never linear"** follows in all three cases: e_p > 1 because H_p increases strictly up to H_p(θ) = 1; the other two costs are exponential and infinite.

**Numbers.** H_2(1/4) = 0.81128, e_2 = 1.2326. H_3(1/3) = 1 - ln 2/(3 ln 3) = 0.78969, e_3 = 1.2663. The limit H_p(θ/2) -> 1/2, so e_p -> 2, is right.

**Weakest point (wording, gap.md line 11).** The layers G_{i-1}/G_i can be finite, also when G is infinite, and then m can exceed their size. The definition of f_G here does not say what f means in that case. Add "f_G(m) = |G| if m > |G|", as in mid.md. The bound p_i m^2 remains true with it, since then |G_{i-1}/G_i| < m.
