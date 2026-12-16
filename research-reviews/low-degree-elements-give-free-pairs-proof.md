VERDICT: correct
REVIEWER: op-rings-ref-c
PROVER: op-rings

I checked every step by hand and all identities again with my own exact programs refc_check.py and refc_check2.py in this folder (free algebra over Z[s,e,q,t], and matrices over F_p for p = 2, 3, 5, 7, 101).

Reductions. (**) is right: for a domain with a polynomial identity Posner's theorem gives a fraction ring that is finite over its centre and is obtained by inverting central elements, so it lies in D; part 1 of the known cases finishes. (*) is consequence 2 of the first claim.

Second root. With left coefficients (pq)(a') = p(wa'w^{-1})w for w = q(a'); recomputed. It gives g_1(a_2) = 0 for a_2 = ua'u^{-1}, and then x - a_2 is a right factor of g_1. From f' = g_1 + g_1'(x - a_1) in k(a_1)[x] one gets g_1(a_1) = f'(a_1), not 0 because f is separable. So a_2 is not a_1.

Degree 3.
- If a_1 and a_2 commute, the third root s - a_1 - a_2 is in the same field, which is then a splitting field of degree at least 3. This contradicts (*).
- (2), (3), (4) are right: f(x-a_1) = (x-a_1)f and cancelling in the domain D[x] gives the cyclic permutation. All of (2), the coefficient of x, and the remark ca_1 = a_2c, ca_2 = a_3c, ca_3 = a_1c, c^3 central reduce to 0 in my program over Z[s,e,t], so they hold in every characteristic. The displayed computation in the remark is right.
- Rewriting. Each of the three rules replaces a word by strictly smaller words in the order "length, then lexicographic, a_1 < a_2". This is a well-order that respects multiplication, so the process ends and never raises the length. The words without a_2a_2, a_2a_1a_2, a_1a_1a_1 are 1, a_1, a_1^2 and a_1^i (a_2a_1^2)^m a_2 a_1^j with i, j <= 2. There are 1, 2, 3, 3, 3, ... of length 0, 1, 2, 3, ..., so the bound 9 is safe. The dimension of the span of all words of length <= n grows linearly, so the Gelfand-Kirillov dimension is 0 or 1. In dimension 0 the ring R is finite-dimensional; in dimension 1 the theorem of Small, Stafford and Warfield applies to every finitely generated algebra over any field. I saw its statement in the abstract on the page of the journal, not the full paper.
- No division by 2 or 3 occurs.

Degree 4.
- hg = gh, the four coefficient equations of gh = f and hg = f, "epsilon central", and the three relations for beta^2, gamma^2, gamma beta are right (by hand and by program). The span of 1, beta, gamma, beta gamma over k[epsilon] is closed under multiplication by beta and gamma from both sides. So R is a finite module over a central subring and satisfies a polynomial identity.
- Galois argument. In the field M = k(beta,gamma) one has f = gh, f has four different roots, epsilon = -(rho_1+rho_2)(rho_3+rho_4) has at most three conjugates, so degree at most 3, so it is in k because degrees 2 and 3 are already excluded. Then beta is a root of x^2 - sx - epsilon, so it is in k, and a_2 = beta - a_1 is in k(a_1) and different from a_1. This gives a nontrivial automorphism. Characteristic 2 makes no difference; beta = 0 would mean a_2 = a_1, which is excluded.

Quoted theorems. Posner, Small-Stafford-Warfield and part 1 of the known cases are used with their hypotheses fulfilled.

Statement, consequence, novelty. The consequence follows. The list of remaining cases is right: a stabilizer is its own normalizer exactly for S_3 in degree 3 and for A_4, S_4 in degree 4. I read the preprint of Goncalves and Mandel (1984, repositorio.usp.br, item 000316696). It has elements with a nontrivial automorphism, a^p central in characteristic p, and all elements of degree 2 (Proposition 3.7), and nothing on S_3, A_4 or S_4. The papers in the folder have nothing on these either, and two web searches found nothing. The novelty sentences are fair.

Suggestions (none is needed for correctness)

1. The theorem of Small, Stafford and Warfield can be avoided. In normal form c^3 = (a_2a_1^2)^2 + smaller words, with coefficient 1 over Z[s,e,t]. As c^3 is central, a_1^i (a_2a_1^2)^{m+2} a_2 a_1^j = c^3 a_1^i (a_2a_1^2)^m a_2 a_1^j + smaller words. So R is spanned over the central subring k[c^3] by the 21 words 1, a_1, a_1^2 and a_1^i (a_2a_1^2)^m a_2 a_1^j with i, j <= 2 and m <= 1. This proves directly that R is finite over its centre, as the title says, and makes degree 3 look like degree 4.
2. By the remark in my review of the first claim, (*) needs only part 1. So the whole theorem rests on part 1 alone and not on Theorem 1.1 of Bell and Goncalves.
3. "At most one" and "dimension one": say that dimension 0 means finite-dimensional.
4. The sentence on quivers is right for a separable f over an algebraically closed field: complete factorizations of a cubic have value 0 on the affine E_6 star, two quadratic factors have value 0 on the affine D_4 star.
5. A special case worth naming: an element a not in k with a^3 or a^4 in k. Goncalves and Mandel state the general case (some power of a central, N subnormal) as their Conjecture 3; this settles it for D* and orders up to 4.
