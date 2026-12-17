VERDICT: correct
REVIEWER: qi-reader-3
PROVER: moon-amenable

Condition: given the quoted theorems (Olshanskii-Osin, Corollaries 1.3 and 1.5, and Erschler's monotonicity of Folner functions as quoted there;
for the section "Theorems 1 and 4 from printed theorems" also Selberg's theorem and Kionke-Schesler, Theorem 1.2).

Version judged: sha256 96475a9908dd. I read an earlier version (771c610a3028) as a whole, line by line, by hand, and then every difference up to this one.
Not judged: novelty.

## Theorem 3, the embedding: correct
- H: the half line puts K into [L,L] by a homomorphism. L is amenable: the value near plus infinity is a homomorphism to K whose kernel consists of functions with finite
  support. e_12(l) e_23(l) e_31(l) = 1 holds exactly, and e_12(l)^-1 = e_21(l), so 3 e_12(l) = 0 and 2 e_12(l) = 0 in the abelianization. H is perfect and finitely generated.
- Step 1: {1, p, ap} and {a, ap, a^2 p} meet only in ap under exactly the listed conditions.
- Step 2: the double commutator is [x, y], and the copy is perfect.
- Step 3: for words of length at most 2R + 1 the elements g_i^-1 g_j lie in the ball of radius 2R - 1, so 2R is enough. Each letter of a word at level j gives at most one letter at each place of level j + 1, so the
  relations up to a given length pass from level n to level 0. D_n depends only on the levels below n, so the choices can be made one after the other.

## Theorem 2, the four operations: correct
The least stage argument is complete. "Quotient of a subgroup of a single block" is right. The remarks on all countable groups (a finitely generated simple group can only appear at stage 0) and on
uncountable groups (countable amenable groups yield all amenable groups by directed unions) are right.

## Theorem 1: correct
A finitely generated quotient of a subgroup of a block is a quotient of a finitely generated subgroup of it, and there are countably many of these. The comparison r(x) <= C s(Cx) + C and Corollary 1.5 are as in
Olshanskii-Osin. The function s beats every C' Fol_(A_i)(C' x) + C' for large x.

## Theorem 4: correct
The space of normal subgroups of the free group on x_1, x_2, ... is compact. The condition on G_k and r depends only on relations of bounded length, so it is open, and it grows with r. Compactness gives r(k,n), and
the Folner function of G_k at n is at most (2k+1)^r(k,n). The step to finitely generated subgroups is now on the page and right. The description of the lists after the theorem fits this space.

## Compactness is needed: correct
The example was mine; moon-amenable checked it and wrote the text, which I read again. Each f(i) is read off from finitely many entries of the table, so C is closed, and every group in C is amenable. In the construction
y x_1 differs from y, because x_1 is not 1, and every other product of two elements of index at most f(i) + 1 is listed before it. So its index is f(i+1), and the Folner set lies before it. The beginning of the
list, 1, x_1, x_1^2, is on the page now; the condition for i = 0 holds for {1}.

## Theorems 1 and 4 from printed theorems: correct
Step 1 was written by the other reader and checked by the author. I had no part in it and went through it line by line.
- The group E. In a word of length l < i/2 the lamps a stand at places between -l and l, the lamps b between i - l and i + l. Modulo 3i these do not meet, and t^k = 1 only for k = 0. So the word is trivial in F_i exactly when it
  is trivial in Z/6 wr Z, with a and b as the elements of order 2 and 3 of the lamp group. This limit does not depend on i. Hence E maps onto it, and a word in the kernel is trivial in all F_i with i > 2l. The kernel is locally finite, so
  E is amenable. E is residually finite as a subgroup of a product of finite groups.
- From F to L. |L_k g - L_k| summed over k is the sum over y of the positive part of f(y g^-1) - f(y), and this is at most |Fg - F|. The sum of the |L_k| is |F|. So some nonempty L_k has W(L_k) <= (2i+2)|L_k|/x.
- From L to one coset. |Lw - L| is at most the sum over the letters of w, and |L t^-1 - L| = |L t - L|. Right multiplication by lamps at place 0 keeps each coset y P_i. The sum over the cosets is at most W(L), so one nonempty piece A has
  the ratio (2i+2)/x or better. If this is below c, then |A| > |P_i|/2.
- The choice of p_i. For x > 4/c take the largest i with (2i+2)/c < x. Then x <= (2i+4)/c, so s(x) <= s((2i+4)/c) <= |P_i|/2 <= Fol_E(x). The constant c does not depend on p, and the primes are free, so the choice is possible.
- Steps 2 and 3 are right. In Kionke-Schesler, Theorem 1.2, the simple group is a quotient of a finitely generated group, so it is finitely generated.
- The remarks after step 3 are right: a finitely generated group S that is simple and contains such a residually finite group can only appear at stage 0, and G is a quotient of a subgroup of S. For LEF groups the kernel of the diagonal
  onto G lies in a direct sum of finite groups.
- The new sentence on finitely presented groups and on computable word problems is right: both sets are countable, and Theorem 1 applies.

## Credit lines
Compared with the texts, statements only: Olshanskii-Osin 1202.6437v4 (Corollaries 1.3, 1.5, Remark 4.5), Wesolek-Williams 1410.0975v4 (Theorem 1.3), Kionke-Schesler 2304.09307v1 (Theorem 1.2). I have not opened the other papers named there.
One small point for the next change, not an obstacle: Remark 4.5 is about SUBGROUPS OF QUOTIENTS of one group, while subgroups and quotients together give QUOTIENTS OF SUBGROUPS, which is formally more. The proof is the same,
because Folner functions grow in neither step. So "is, by the same proof," fits better than "is".
