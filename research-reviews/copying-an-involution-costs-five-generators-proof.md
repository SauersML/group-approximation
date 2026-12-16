VERDICT: correct
REVIEWER: gem-numbers-reader
PROVER: gem-numbers

The reviewer is an AI agent that the prover started fresh. Before this it had read two longer versions, which also treated amenability. Everything below the line is the text of the reviewer; file names of drafts are replaced by "claim" and "proof". The repairs 1 to 9 and the first half of 10 were then made by the prover, and the smaller constant was taken over. The last sentence of Section 4, which 10 asks to delete, was replaced by the present Section 4 (four equal blocks). The reviewer has not read that section in this form. It had found the same argument correct in one of the longer versions; its words on that are at the end. The repaired text was not read again.

---

Item 1: correct. Item 2: correct after one added clause (point 1). Item 3: correct.

ERRORS AND UNCLEAR PLACES

1. Section 2, "write g as a product of elements of S, as short as possible". This assumes that g is in G. For N = 1 and |X| = 3 or 4 that is not shown anywhere. Repair: "If g is not in G there is nothing to prove. Otherwise write ...".
2. End of Section 2, "except that Y and F have equally many and are not empty". Equal size is not used. B_2 = F follows from F contained in B_2 = p_2(F), which has |F| letters, and after that only A_2 not empty is needed. Repair: "only that Y and F are not empty".
3. Introduction, "All products below fix the first letter of every word, except where elements of Q stand alone." Unclear, and not true of partial products. Repair: "The elements [A|B; r] and D(g) fix the first letter of every word."
4. Introduction, "for N = 1 use two letters outside Y u F, or ...". For |X| = 3 there is only one such letter. Repair: "for N = 1 we use the notation only for a given p in Q". Section 2 needs no more.
5. Section 3, "let it start at the other end of the same side". Other than what? Repair: "let it start at the end of that side where D(s_j) does not end".
6. Section 3 uses w for the sides, the introduction uses w for words. Rename one.
7. Claim, title: "each further level of the tree costs only a factor 4". Only an upper bound is proved, up to a constant: at most C0 4^l. Repair: "... and l levels cost at most C0 4^l".
8. Claim, title: "In the contracting groups ...", and "the group G of contracting-group-that-is-not-amenable, for any N". That claim is stated for N >= 82. Its argument for "contracting" uses no size, only that Y and F are not empty, so the statement is true; add half a sentence saying so, or drop "contracting" from the title.
9. Claim, item 2. Say what is not known: for c of another order this page gives only the lower bound 5, and the old page the upper bounds 9 for D(c) and 8 for D(m(c)). The id "copying-a-generator-costs-five-generators" suggests 5 for every generator.
10. Section 4: say that in the numbers 5, 29, 125, ... each inner q, q' is written as two elements of I and each outer one is counted as one factor; and that l = 3 to 6 for N = 18 are only counted, not tested as permutations. The last sentence (|F| = N/2) belongs to the dropped page; I would delete it.

Optional: as h >= 1, your estimate gives 2 n_l + 1 <= 4^l (1 + 2h/3), so C0 = h(1 + 2h/3) is enough. And h, so C0, depends only on |X|.

CHECKED BY HAND

- Section 1: both lines of (1) behind Y1, Y2, F, R and the other letters; the factors commute; sizes (5N/2 letters are used); p can be made even; 5 factors.
- Section 2, all cases. The rewriting with p_j, and p_k^-1 = q_k. Fewer than 5 factors forces k <= 2, whatever stands at the ends. k = 0 and k = 1 with or without q_0, q_k. k = 2 with q_0 missing, q_2 missing (by the inverse) or both. In D(c) the three possible second factors behind y; in D(m(c)) the step B_2 = F and both places for a. Special c: the argument never uses how c or the q_j act on Y and F, so c that commutes with m(Q) is covered. N = 1 and odd N are covered: no halves and no parity occur.
- Section 3: all four sides exchange their ends. Horizontal: b transpositions, corrected in F for b odd (F has N >= 2 letters and stays a set). Vertical: N transpositions, even. The order rule always gives a step along a side; t_j is a conjugate of w_j in Q, so it is in I; 2e <= 4n - 2 + 4h; the recursion; at most 2n + 1 factors in S; the step from S' to S with the factor h; l = 0.
- The numbers 5, 29, 125, 509, 2045, 8189 fit the proof. No element of order 2 carries (Y|F) to V1 or V2, so |q|, |q'| >= 2; with two each, n_(l+1) = 4 n_l + 6, n_l = 4^l - 2, and 2 n_l + 1 = 2*4^l - 3.

DOES THE CLAIM SAY WHAT IS PROVED? The theorem: yes, exactly. The title: see 7 and 8. The paragraph "Why" is a fair summary. The sentence that the groups are not amenable for N >= 3 rests only on three-marked-letters-are-not-amenable.

NOT CHECKED: least.py, its runs and the remark that 5 was predicted beforehand; three-marked-letters-are-not-amenable; who contributed what; whether the result is new. Simplicity of Alt(X) for |X| >= 5 taken as known.

---

From the review of the longer version, on four equal blocks (|F| = N/2, |X| >= 2N):

- (1): both lines behind Y1, Y2, F, R; all size conditions; the factors commute.
- Square: all four sides exchange their ends; R lies in the first set or is fixed as a set, so the transposition in R is harmless. The order rule always gives a step along a side. p_(j+1) = w_j p_j carries (Y|F) to B_(j+1). t_j is a conjugate of w_j in Q, so it is in I. Size 2e <= 4n - 2 + 4h, the recursion and C0 are right.
- Your numbers 5, 25, 105, 425, 1705, 6825 now agree with the proof: starting at V1 with p_1 = z1 and one fixed transposition in R, one gets |q| = 1 and |q'| = 2 at each level, so n_(l+1) = 4 n_l + 4, and 2 n_l + 1 = 5(4^l - 1)/3.
