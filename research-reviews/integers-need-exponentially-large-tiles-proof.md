VERDICT: correct
REVIEWER: ga-trees-ref-8
PROVER: ga-trees

Read by hand, every step: ints.md and ints-proof.md as of 16 Dec 03:15, against src/covmey.txt.

**Source.** Theorems A, B1, B2 say what is quoted; "at most two prime factors" means different primes there. The set B in the proof of Theorem A is the product over the prime power factors of lcm(S_A) outside S_A, with t(s) as quoted. The remarks after it give A ⊕ B ⊕ lcm(S_A)Z = Z under (T1) and (T2). Lemma 2.2 needs A finite and r prime to |A|; the remark after it removes the condition 0 ∈ A ∩ C.

**Step 1.** t(s) = N/p^{a_p} depends only on p, so B modulo N is the full product of the digit sets, each multiplied by the unit N/p^{a_p}. By the Chinese remainder theorem this is wB' with one unit w. |B| = N/n divides N, r' is a unit modulo N, and Lemma 2.2 is applied to B (finite) with translation set T ⊕ NZ, which is allowed. Test: T = {0,1,6,7,12,13} has S_T = {2, 9}, N = 18, B' = {0, 2, 10}, and T + B' is every residue modulo 18 once. Test of the change of unit: T = {0,1,4,5}, N = 8, B' = {0,2}, r = 3 gives {0,6}, again a complement.

**Step 2.** n < 2^{m-1} makes every prime factor of n a factor of M, exactly once, so v_p(M^i(M-1)) = i for all p | N at the same time. This is the heart of the proof. One r works for all p by the Chinese remainder theorem. If i >= a_p, then x is 0 modulo p^{a_p} and the digit sum 0 is used; the congruence for r at that p is then not needed. If i < a_p, the digit at α = i + 1 is free exactly because p^{i+1} is not in S_T. The two representations have different t, since M >= 2. The case n = 1 cannot occur, since T has at least m >= 2 elements.

**Step 3.** Different i give different exponents, so |S_T| >= m - 1, and (T1) gives n >= 2^{m-1}. For m <= 5 a smaller tile has fewer than 16 elements, so at most two different primes. m = 1 is trivial, m = 2 gives {1,2}. For m = 3 the set {1,6,36} is indeed not a tile: after shift and division by 5 it is {0,1,7}, which is 0,1,1 modulo 3.

**Weakest point.** Everything rests on (T2), and the statement says so. For m = 6 the only size left open by this argument is 30.

**Wording, not mathematics.**
- ints.md line 27, "In the integers each new element can double the price": proved only up to m = 5, beyond that given the conjecture. Add this.
- ints-proof.md line 22: T may contain negative integers, while S_T is defined for nonnegative ones. Add "after a shift"; the claim in Step 1 does not change under shifts.

The preprint arXiv 2609.22280 is described correctly (all tiles, September 2026, Lean file); I did not check its proof, and nothing here uses it.
