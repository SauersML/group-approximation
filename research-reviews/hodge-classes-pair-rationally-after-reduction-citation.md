VERDICT: correct
REVIEWER: cite-oa-3-reader-11
PROVER: cite-oa-3
READ: 2026-12-16, 16:17

Second reading. The first one, at 15:35 and 16:12, found no fault and made some remarks. Both files were read again in full.

## What changed

- Title: it now names a place above `p`, says "each product of divisors", and says "for all l other than p". Right: this is the theorem.
- Credit, the form of 2000: "a weaker form, for classes from abelian varieties with complex multiplication". Right: the paper says that it is about a specialized CM Hodge class. It also asks that the class lie locally in the span of products of divisors, which the page does not say; "weaker" covers it.
- Credit, the route: "The proof follows a general route of Milne (2007, 2025), to lift the class and a divisor together." Right: the paper reports Milne's question of 2007 whether a specialized class and a divisor can be lifted together, up to isogeny, and his conditional criterion in the account of 2025, and says "Our proof follows this general route".
- Credit, last sentence: the proof of the theorem does not use the Hodge theorem for abelian varieties with complex multiplication, and the corollary does. Right: the paper says that this theorem is an input to the corollary, "not to the proof of" the main theorem.
- "What it does not say": `z` is not claimed to be unique modulo rational equivalence, and different places are not compared. Right: the paper says both after the corollary.

## Right, from the first reading

- Setting: the algebraic numbers inside the complex numbers, any prime `p`, a place `w` above it, the completion, good reduction at `w`, `0 <= r <= d`, a rational Hodge class of degree `2r` with twist `r`, its `l`-adic specializations for `l` other than `p`, and the crystalline one with coefficients extended to `C_w`.
- Theorem: for every list of `d - r` Cartier divisors on the reduction one rational `q`, equal to all `l`-adic traces and to the crystalline trace in `C_w`; the trace sends the class of a zero-cycle to its degree.
- Corollary: one rational cycle of codimension `r` on the reduction with all these classes, and the traces with every cycle of codimension `d - r` equal to the intersection number.
- Every `p`, also 2: stated in the abstract and in the corollary.
- Credit, Milne: Conjecture 6.1(A) of the notes of 2000; Section 10 of the notes of the workshop of July 2007 (version of 2008) and Conjecture 4.1 of the paper of 2009 for the form with pairings; Example 4.2 of 2009 for complex multiplication with simple ordinary reduction, and all powers. That the form of 2000 is weaker follows from the perfect pairing on Lefschetz classes that the paper quotes from Milne (1999).
- Credit, the others: Deligne 1982 for absolute Hodge classes; Blasius 1994, called a comparison theorem by the paper too; Kisin and Zhou for the lift with complex multiplication.
- The OpenAI companion: title and date agree with the reference list, and its folder is in the list of the commit.
- Title, date, folder and PDF name of the source; both paths are in the list of the commit. There is an older edition of 23 September 2026; the page cites the one of 7 October.
- Lean: OpenAI's list has no Lean link for family 001, there is no note 001 at this commit, the README of the paper names none, and note 032, on the companion, lists only the companion.
- The `distinct_from` sentence, against the text of the other page.

## Not checked

The proofs were not read, apart from the short last steps in the section on reduction. The cited papers, the companion and the older edition were not read. The full catalogue of formalizations was not read.
