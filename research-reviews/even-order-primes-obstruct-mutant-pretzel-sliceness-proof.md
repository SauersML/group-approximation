VERDICT: correct
REVIEWER: op-knots-ref-4
PROVER: op-knots

**Summary.** I re-derived every step and found no error, given the outside slicing theorem. The required formula
is reviewed separately (correct). The claim file does not overstate the theorem; one sentence is loose (point 1 at the end).

## Step by step

- **Setup.** The norm element factors through `H_1(S^3) = 0`, so `φ` kills `M`. Reversing the cyclic order is a rotation.
- **Step 1.** Tracing the knot gives columns running down, up, down, up, so strands in a column are parallel. I
  recomputed the bottom colours for both kinds of column; the formulas are right in characteristic 2. `σ_2 = σ_4 = 0`, `σ_1, σ_3`
  units, so `d_1 = d_3 = 0`. The count `|Hom_R(M,W)| = |W|` for each residue field gives `M/2M = V`.
  Brute force over all colourings by `V` on my own diagram (`ref4/t6.py`), `p = 3` (4 knots) and `p = 5` (2 knots), both signs `s`, one
  with `m < 0`: exactly the `|V|` colourings `(0,0,w,w)`.
- **Step 2.** `M_2` is cyclic over a semilocal ring, so `M_2 = R/J`, `f_i >= 1`. `{y : Ī y = 0}` is the annihilator
  because `λ(1, ·)` vanishing on a submodule puts that submodule in the radical. Comparing exponents gives `e_i + e_ī = f_i`.
  `(Z/p)^*` is cyclic, so the order of 2 is even exactly when `-1` is a power of 2; then `P_ī = P_i`, `2e_i = f_i`,
  `e_i >= 1`. 2 is unramified, so `prod P_i = 2R`. The odd part of `N` is killed by any map to `Z/2`. Correct.
  Consistency: the order ideal is `(2/(1+ζ))^2 R = 4R`, so `M = R/4R` and `N = 2M`.
- **Step 3.** `w = 1` generates `V`, so `ρ` is onto. The matrix with signs `χ_0(t^i)` is `y`, also for `p = 3`. `Φ` is
  induced from the index-`p` subgroup; Shapiro's lemma needs no irreducibility. `H_0 = 0` since `χ` is nontrivial, and
  `det(x-1) = ±(t-1)`; the reduced polynomial takes one more factor. So the exponent `-2` is exact.
- **Step 4.** `n >= (p+1)/2` gives `2n >= p+1`, so `b >= 1`. Correct.
- **Step 5.** Mirror image and reversal are right. The relations hold under `Φ` for every integer `n`. The entries of `Φ(Z_n)`
  are Laurent polynomials in `T = t^b` over `Q(t)` with `a, k` fixed. For large `b` the lowest term in `t` of `A(t^b)`
  comes from the lowest power of `T`, so `c_b` is constant and `j_b` is affine in `b`. `A - c t^j T^r B` has infinitely many zeros,
  so it is 0. `b' >= 2` is right, and the substitution gives `-f*` and `-g*` exactly.
  Direct check for `n < 0`: 10 cases from the presentation, 5 from my own diagram, all agree with the formula. A second proof valid
  for all `b` is in my other review.
- **Step 6.** Lakatos applies with `l = 2`, middle coefficient `±1/2` twice. `l(z)` has leading coefficient 2, odd constant
  term, the rest even: Eisenstein at 2 for the reversed polynomial. `f(1)`, `f*(1)` are odd and the values at `-1` are `±1` or
  `±3`. A rational factor has non-real unit roots in conjugate pairs, so it is self-reciprocal. Correct.
- **Step 7.** I recomputed every coefficient. `g`: `A, -A-4q, A+8q` (`+1` if `b = 2`), and `A, -A-1-4q, A` for `b = 1`.
  `g*`: `A-4q, -A+8q, A-12q` (`-1` if `c = 2`), and `A-4q, -A+1+8q, A-4q` for `c = 1`. The equations
  `5a = 15-2p` and `3a = 5p-15` are right, with only `(p,a) = (5,1)` for the first and nothing for the second.
- **Step 8.** `f` is irreducible and does not divide `g`, so the root is simple in `fg`. `h(0) = 1` makes `h` nonzero, and
  `h^2` changes multiplicity by an even number. In a norm the multiplicity at a unit root is twice that in `F`. Correct.
- **Corollary.** A product of primes `±1 (mod 8)` is `±1 (mod 8)`. If the order of 2 were odd it would divide `(p-1)/2`, making 2 a square.
  For `p = 5, n = 3` the bound forces `|m| = 5`, so the exclusion is enough.

## The outside theorem

Read: 1502.05077 Theorems 2.3, 2.4; 0807.0765 Section 5; 1709.08560 Sections 6.2-6.6.
- The statement used is Miller's Theorem 2.4 with `d = 2`. The proof rightly avoids Theorem 2.3, which needs odd order.
- The norm is over a larger 2-power cyclotomic field. The proof uses only the consequence over `C`. Correct.
- Miller-Powell define a metabolizer as a submodule, allow any prime power order, and with Lemma 6.5 give
  a norm for the 0-surgery. The exterior differs by powers of `t-1`, which do not matter because `z != 1`.

## The claim file, sentence by sentence

- Theorem, title and corollary match what is proved. `(3,5)` needs excluding only for `s = 1`.
- "What is new": the quotation of footnote 7 is exact. `17, 41, 43, 97, 109, 113` is right (recomputed). `P(18,17,-19,-17)` satisfies the
  hypotheses. The novelty statement is limited to titles and abstracts; one web search of mine found no earlier proof
  and no contradiction. I do not certify novelty.
- "What this theorem does not decide": the list is the exact complement of the hypotheses. The flype remark is right.
- **`P(6,5,-7,-5)` and `P(8,7,-9,-7)`: I confirm both are not topologically slice** (`t5.py`, `t7.py`, exact integer polynomials).
  For `p = 5` every invariant metabolizer is `2M`, and `χ = (0,0,0,1,1)` gives `4t^4-8t^3-15t^2-8t+4` times even powers of
  `t-1`, with one simple pair of unit roots. For `p = 7` the metabolizers are `2M`, `P^2/4`, `P̄^2/4`; each is killed by the
  characters through `V/P` or through `V/P̄`. Both give `16(t^8+...+1) + t^4` up to sign, squares and powers of `t±1`, which has simple unit roots.
- **Ribbon tests.** At `p = 3`, `P(4,-5,3,-3)`, `P(2,-3,3,-3)`, `P(4,-3,3,-3)` give `(t-1)^4`, norms as they must be.
  At `p = 5`, all three character orbits of `P(6,-7,5,-5)` and `P(4,-3,5,-5)` give products of even powers of `t-1` and `t+1` (`t9.py`).
  The 3-braid at `p = 7` (word in `reviews-old/second-check.md`, `t10.py`): `M/2M` has 64 elements, and four character orbits give
  non-norms over `C`. So Step 2 does fail without its hypothesis.

## Wording

1. Claim file, "What is new", first bullet: "When 2 has even order, one polynomial is enough". Say "one non-norm polynomial".
   For `(n,p) = (3,5)`, `s = 1`, the order is even and the polynomial used here is a norm, `(2t^2+3t+2)^2` up to squares.
2. Proof file, "External input": Livingston's Theorem 5.4 treats characters of prime order, 2 included, not all 2-power orders, and does
   not say that the metabolizer is invariant. Invariance, which Step 2 needs, is in Miller's Theorem 2.4 and in
   Miller-Powell, Section 6.2. Cite those for it.
3. Proof file, last paragraph: the 3-braid is not identified. Give the word.
4. Claim file, last sentence: "indicate" can now be "show", with the reason above.

**Weakest point.** The outside theorem for characters of order 2. I checked its statement in three papers, not its proof.
The original Kirk-Livingston paper and the journal version of Miller's paper were not read.
