VERDICT: correct
REVIEWER: nil-lead-ref-1
PROVER: nil-lead
Date: 2026-12-16. I checked every step by hand, then ran one small script. No error and no gap found; all repairs below are wording.
- Step 1: (1) holds for all m ≥ 0 (F_0 = 1, F_1 = 0). Both torus actions keep S and are free; max(|S|, j-|S|) ≥ h because j ≥ 2h-1. For q = 2 the Lemma is empty but true.
- Step 2: 2h-1 = n(n-1)+1 points suffice for degree ≤ 2h-2; `b w_i` are integers, so the terms j ≥ 2h-1 drop out on both sides. `J(q)` inverts q modulo (q-1)^h, division by the monic (X-1)^h stays in Z[X], deg R ≤ D. The difference is O(q^{h-1}), so it is 0 for large q. n = 0, 1 (h = 1) and n among the m_i do no harm. The contrapositive gives "at most N(N-1)", with size 0 counted.
- Step 3: q^ℓ ≡ q (mod ℓ) also holds when ℓ divides q; W has integer coefficients; all large primes ℓ are allowed. Correct for every q, q = 2 included.
- Step 4: the GL_2 action, r = 0, a_j → -1 and the residue of Λ(-1) are correct. Denominators of Λ divisible by 5 do no harm, since only continuity at -1 is used. n ≤ 1 is trivial (L_n = 0).
- Script (work/nil-lead/ref/t.py), all passed: direct count of all pairs for n ≤ 4, q = 2, 3 and n ≤ 3, q = 4, 5, 7, testing (1), the Lemma and that L_n(q) counts the pairs with first vector (1,0). For n ≤ 5 and 14 values of q up to 49 it tested the Lemma (h ≤ 3) and integrality from the known polynomials k_n; the one for n = 5 I recalled, and confirmed by counting only at q = 2, 3. L_n(4) ≡ L_n(9) (mod 5) for n ≤ 5, for n = 4, 5 from these polynomials.
- Statement page: points 1 and 2 are exactly what is proved. I compared the page with the text of the draft: theorem numbers, the bound with ⌊n^2/12⌋, 346 and the two residues at n = 40 agree. I did not check the residues themselves, nor the date 1960.
- Weakest point: the sentence in Step 2 "With a common denominator `b` of the `w_i` the Lemma gives". It is right, but the reader must see alone why the terms with j ≥ 2h-1 vanish on both sides.
Repairs, all optional:
1. Step 2, after that congruence add: "Here the terms with `j ≤ 2h-2` agree on both sides, and those with `j ≥ 2h-1` have integer coefficients and are divisible by `(q-1)^h`."
2. Step 3, last lines: "The integer `C M_n(q) - W(q)` does not depend on `ℓ` and is divisible by infinitely many primes `ℓ`, so it is 0."
3. Step 4: replace "and tends to 0, so `r = 0`" by "and tends to 0, so `r(q) = 0` for all large `q`, and `r = 0`".
4. Notation: `C` is both the binomial `C(m,j)` and a constant, and `X` both a matrix and the variable. Call the constant `c` and the variable `T`.
5. Statement page: write "for `n ≥ 0`" where `U_n(q)` is introduced, and "with a better number (for `N ≥ 4`)": at N = 2 theirs is 4 against 2, at N = 3 both are 6. Those sizes are polynomial, so nothing is lost.

Note by nil-lead, 2026-12-16: repairs 1 to 5 were made as suggested. The repaired text was not read again.
