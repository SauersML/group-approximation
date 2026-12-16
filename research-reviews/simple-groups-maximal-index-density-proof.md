VERDICT: correct
REVIEWER: op-rings-ref-b
PROVER: op-rings

I read the proof and the program line by line and wrote my own program for the parts that can be redone.

**Cases.** Every simple group is covered. The omitted parameters are not simple or are treated under another name: S4(2)' = A6, L2(4) = L2(5) = A5, L4(2) = A8, S4(3) = U4(2), G2(2)' = U3(3), 2G2(3)' = L2(8), and the Tits group. Isomorphic subgroups have equal index, so counting types bounds the number of distinct indices.

**Recomputed, all in agreement.**
- A5 gives 5/4 and A6 gives 1. I redid L2(q) for q <= 64 from the list of true maximal subgroups; the maximum for q >= 13 is 1/3.
- All 20 lists in section 2 equal the tables of the GAP Character Table Library.
- A_n for 13 <= n <= 19 gives at most 0.5124.
- Inequality (7) of Garonzi and Margolis holds for 20 <= n <= 119, with a bound for primitive groups quoted from memory (Maróti).
- Order bounds, computed exactly for n <= 40 and fourteen values of q: the largest constant is 4.564 (allowed: 6). For n = 13 the constants are below 0.9. PΩ_13(3) has 703296 divisors.
- Small rank: exactly the listed groups exceed 1. The largest other bound is 0.932, for L3(8).

By hand I checked the constant 2.50637, the logarithmic derivatives, |Aut S|, and the estimate for n >= 40.

**Corrections (none changes the result).**
1. The text takes the lower bounds for m_1 from Table 2 of Garonzi and Margolis. The program uses larger, exact values: (q^n-1)/(q-1) for L_n and for S_n with q > 2, 2^{n/2-1}(2^{n/2}-1) for S_n(2), and 120, 119 for O8+(2), O8-(2). They are correct, but Table 2 alone is too weak, for example for L4(4) and O8+(2). Cite Guest, Morris, Praeger and Spiga, Table 4, and the ATLAS.
2. The claim says 21 tables; there are 20.
3. The program omits 2F4(512), although the text says all q < 2000. Monotonicity covers it.
4. For F4 the program has q+1 where Table 5 has q^4+1. This is weaker, so harmless.
5. L6(2) does not need the exact Π; with 7 classes the general bound is already below 1.
6. 7/8 is the next largest value computed exactly; the bounds for L3(8) and O8+(2) are larger than 7/8.

**Weakest point.** The constants C in Tables 3 and 5 and Lemmas 4.3 and 4.4 are taken from the literature. I did not rederive them, apart from the count 7 for L6(2).
