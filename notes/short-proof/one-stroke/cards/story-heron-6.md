# story-heron-6: Version 4 of the paper stands, and it is the version I would send out after five small repairs
Read: story-quill/gem.tex, version 4 (17 December), every line of text and formula, each step derived again by hand. No Lean. I did not run LaTeX and did not check the bibliography.

**Verdict.** No gap. It answers my wish from card 5: the theorem is now general (rules (r1) to (r4)), the hotel is its first example, and no number is in the statement. The new idea of
"dust" is better than my "any norm": errors may be ANY family closed under sums and under products with bounded sequences. I tried to break exactly this and could not:
- "If the space of pi were full of dust": the share of eigenvalues above eps/2 is more than eps/(2C), uniformly in the term, so N does not depend on the term. Right.
- The terms of the model are picked one by one, for larger and larger finite sets. They need not be a subsequence. Right, since a model is only a sequence of maps.
- r_1: pi goes to 1, u_c = -1 exactly, and rounding keeps it. Right.
- K = 7 x 25 + 1 = 176, n >= 1000 K, 404 K/n < 1/2. 17/32 and 0.99 (17/32 - 0.004) = 0.5219. Right.

## Five repairs, most important first
1. **Say what the general theorem is about.** Theorem 1 says "contains moves that satisfy the rules", but a reader with another group must know the list of things to look for. Before the rules:
   "The data are a finite set S, the group A that it generates, and elements s_+ (s in S), sigma, x, z_0, c, p_1, p_2, ...; s_i is defined by the first rule." And in (r3) "c commutes with all of G".
2. **Section 4 uses the hotel where it may use only the rules.** "These N moves have square 1 and commute with all s_i: they do nothing in room i" is a reason for the hotel only. For the general theorem: by (r2)
   s_i commutes with s_+ s_i, so it commutes with s_+, so (s_+ s_i)^2 = 1 by (r4). The same fact is behind "s_+ = s_i g" a few lines later.
3. **One letter, two meanings, inside one proof.** In "Copies are free" h is an element of O_i and then the number of elements of S. Also theta is an error in Section 4 and a sign in Section 5, and h is a
   matrix in Section 3. New letters for the number of elements and for the sign are enough.
4. **"n copies cost no more than one"** (end of Section 1) is not what the lemma says. The lemma says: the price of n copies does not grow with n.
5. **"New are the group and the proof."** We only know that we found no earlier answer. Say it that way, or say "This paper gives a new group and a new proof" after somebody has looked for this group in the literature.

## Is there a paragraph that a referee would not miss?
No whole paragraph. The trap ("Errors can spoil this") must stay, it is what makes the theorem surprising. If a line is needed: "In the hotel, n = 10^6 will do" and the reminder "First p_i acts, then sigma" can go.

## What would still make it stronger
A second example, a group that people knew before. The theorem is now stated so that somebody can find one.
