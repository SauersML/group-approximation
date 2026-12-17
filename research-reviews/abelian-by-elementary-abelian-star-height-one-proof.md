VERDICT: correct
REVIEWER: ref-counting
PROVER: new-star, op-lists-graphs, weak-fir

# Review: abelian by (Z/p)^r has generalized star height at most one, short proof

17 December 2026. Read: `abelian-by-elementary-abelian-star-height-one-proof.md`, sha256 ff5e9ebfb46a830b661195e313a31f9d55573b405db38192d99068d809f57515. I read every line of the version before it (dd767d1e57bc), by hand, and then every line that differs. I had not seen the longer proof or its two reviews. The claim page I read afterwards, to compare the statement; it says in a few words what the two readers found.

**Result.** The proof is complete and right, given Schützenberger's theorem (S). Nothing had to be repaired. My remarks were about readers; all of them are worked in.

## Step by step

- **Statement.** A group that divides the wreath product of a finite abelian group by (Z/p)^r is a quotient of a subgroup S; the letters lift to S, and D is replaced by its preimage. S meets the base group in an abelian normal subgroup with quotient inside H. So the theorem gives the claim.
- **Section 1.** The product telescopes, with s(q_0) = s(0) = 1. Each bracket has class q_(i-1) + sigma(x_i) - q_i = 0, so it lies in N. N is abelian, so only the numbers N_(q,x) modulo the exponent matter, and q_k needs them modulo p only. Right.
- **Section 2.** A letter x read in state q is counted by all p^r - 1 maps, one read in another state by p^(r-1) - 1 of them. This gives the equation. Modulo p^(r-1)(p-1)m it determines N_(q,x) modulo m. Right.
- **Lemma 1.** Value c != 0: the beginnings uz, ..., uz^p are shorter, not empty, and take every value. Value 0: every beginning that ends inside a copy of z has the same value as one in an earlier copy. For K only non-empty beginnings count; z itself is one, of value 0, so nothing changes from n to n+1. Right, also for empty u, v or z.
- **Section 3.** The cut at the first and last place of value q is unique. F_0 consists of the empty word, which fits. The letters read in state q are the first letters of the pieces and of z. Right.
- **Lemma 2.** (E^m)^* E^j and R^*(R_1 R^*)^t((R_1 R^*)^m)^* are the right languages, and each outer star stands over a star-free language. Right, also if R or R_1 is empty.
- **Lemma 3.** The step to a common n_0 is right: a map on finitely many sets that becomes constant along a sequence does so within as many steps as there are sets. Infinitely many cuts: y_k is a fixed word followed by copies of z, so (S) for C applies with the same n_0 for all v_1. The cuts in a copy of z depend only on [wz^k]. If P + n = P, the parts after the last cut agree for all large k, so the smallest period would be 1. Right.
- **Lemma 4, case 1.** Right.
- **Lemma 4, c = 0.** The shift by n is a shift of the cuts by a fixed number d. It takes pieces to equal words, so d is a period of the labels. beta is primitive, so l divides d. Right.
- **Lemma 4, c != 0 (new).** P_K + jn is the set of places with s(t) = jc, because s(t+n) = s(t) + c. These p sets fill all places once, and P_K has the period pn, so pn letters contain n cuts. From a cut in P, pnl letters are nl pieces from K, that is n pieces from R_beta. The average length is pl <= pm, but every piece from R_beta contains a word longer than pm. Right. Neither that beta is primitive nor where the long label stands is needed here.
- **The bound pm.** It is used in this one place only, and it fits: l <= m gives pl <= pm < length of a long word.
- **Bad words (new).** sigma(y) != 0, since y is a shorter beginning of y^e; so p divides e. If y has two letters or more, y^i x with i <= p-1 is shorter than y^e, and one of these has value 0. So y is a letter, and then e = p. Right.
- **x^(pi) b is primitive (new).** If |y| <= pi, then y is a power of x, so b is a power of x in K, hence x^p. Otherwise b = c y^(e-1) begins with c x^(pi), and one of c, cx, ..., cx^(p-1) is a non-empty shorter beginning of b with value 0. Right, for every i >= 1 and every b != x^p in K.
- **Lemma 5 (without an exceptional packet).** No packet begins with another one, and this passes from labels to words, because a word of K^* determines its labels. The rest a^j with j < m contains no packet, so the cut is unique. The packet a^m counts 0 modulo m. For b long, b occurs once in a^i b, so the string is primitive, and its length is i+1 <= m. For b short, the second remark covers all b, also other bad ones. Right.
- **Example.** Both rows of cuts and the average length 2 are right.

## What changed after my first reading

The proof is the same. The changes are explanations and names, and one step is written in another order. I read all of them.

- **(S)** now says: star-free if and only if regular and stable under one more copy of z. So star-free sets are regular by (S), and no closure property is quoted.
- **Lemma 1.** K and F_q are regular, now said by hand: the value of w, whether w is empty, and whether it has a shorter (for K: shorter non-empty) beginning of the value in question decide which v can follow. The reason why the beginnings have the same values is given. Right.
- **Lemma 3.** The formula (1), <w> = {v_1 : y v_1 in C} C^* for the part y after the last cut, stands before both uses. It is right: the first piece of yv cannot end inside y or at its end, because no non-empty beginning of y is in C. It gives finitely many sets <w>, so C^* is regular, and it gives the contradiction if there are only finitely many cuts. I proposed this formula myself, so for it I am not an independent reader; the argument was in the earlier version too, spread over two places.
- New explanations in Section 0 (places, and the rule that c is a product if b and bc are), "can be counted" for "countable", new names for symbols with two meanings, and "only labels that occur". Right.
- The case p = 2 is now credited to Pin, Straubing and Thérien in this text too.

## Not checked

Whether the theorem is new. The numbers of the lemmas and theorems quoted from Pin, Straubing and Thérien and from Peng. Schützenberger's theorem is used from memory in the form (S), which is the usual one. Nothing was computed. The longer proof was not compared with this one.
