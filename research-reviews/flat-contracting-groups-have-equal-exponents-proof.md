VERDICT: correct
REVIEWER: ga-cite-groups-reader-20
PROVER: ga-cite-groups

Items 1 and 2 are true and the proof of `eta_p = theta_p` holds in both. I found no error in the theorem. The claim file is not ready as it stands: one sentence of the comparison paragraph is false (point 1), half of item 1 is already in the newer paper and is not cited (point 2), item 2 has a needlessly strong hypothesis and two sentences drawn from it mislead (point 3), and two small steps are missing (points 4, 5).

N26 = arXiv:2610.19260v1. N31 = arXiv:2610.31530. Line numbers refer to the text files in `map/`.

## Checked by hand

- **(1.1).** Action of G on R^d, also with a finite normal subgroup (it lies in the kernel, nothing changes). L is normal of finite index in H. The average is well defined, its linear part is A, equivariance under H, independence of r, the formula for all g. It is done orbit by orbit, so transitivity is not used. Faithfulness is not used. A may be singular.
- **(1.2).** Order of composition and `A_v = A_(x_n)...A_(x_1)` are right.
- **(1.4).** v depends on m, but `C_k` covers all v in X^k. C does not depend on k, and k is chosen after C. The bound R is right.
- **Section 2.** The points q_i, the step length, the end of the edge that carries the word (the start `v_(i-1)`), and N' independent of n. Reversing an edge does not change f: `f(s^-1, s(v)) = f(s, v)`, so the convention in N26 that one edge stands for two arrows does no harm.
- **N' and S in place of the nucleus.** N26, Prop. 4.4 is exactly this statement (N'-admissible on the graph of S against nucleus-admissible on the graph of the nucleus). The direction needed has a one-line proof: if N'|w lies in the nucleus for all |w| = n_2, and f is N'-admissible at level n - n_2 for S, then `(s, x_1...x_n) -> f(s, x_1...x_(n-n_2))` is admissible at level n for the nucleus. The shift by n_2 does not change the exponential rate.
- **Section 3.** `C''` depends on n, not on m. `C^(-2)` does not depend on n. `l(g_m)` goes to infinity, so the limsup sees u.
- **(0.1) at p = 1.** I reread the proof of N26, Prop. 5.2; it works for p = 1.
- **(4.1).** Torsion, the degrees of the brackets, the exponent (k-1)/k, the factor r^(-1).
- **Item 2.** The section identity, `K_n`, the passage from P to G, the order of the limits (g, then e, then n).
- **The example.** Matrices A and A·(exchange), exact multiplication, contraction, two orbits on level 2.

## Checked by program (`reader/affine.py`, `reader/roots.py`, and your `check.py`; 15 s in all)

- (1.1) and (1.2) in exact fractions for G = (Z^2 x| D_4) x C_2: finite normal subgroup, three orbits of letters (4, 9, 1), a twisted virtual endomorphism, a random basis, one letter with matrix 0. beta was computed only from the averaging formula. 4000 and 3000 random cases.
- The step lengths and the inequality of Section 2 on 3000 random paths.
- `check.py` passes: orbits 1, 2, 4 on levels 1, 2, 3; the root is 2.964175; log 12/log 2 = 3.584963.

## Points

**1. ERROR (comparison paragraph, second bullet; not the theorem).** "`l.dim = c.dim = 1` for every contracting group of exponential growth whose limit space has conformal dimension 1" is false for groups that are not faithful, and the files allow those. Take Grigorchuk's group times a free group F_2, where F_2 acts trivially and all its sections are 1. It is finitely generated and contracting (nucleus N x 1) and has exponential growth. The limit space is that of Grigorchuk's group, so c.dim = 1. The sections do not see F_2, so l.dim = 0.767. The portrait determines only the action, so N26, Corollary 5.5 also needs "faithful".
*Repair:* write "every faithful contracting group". Say also that this bullet is about l.dim = c.dim, not about eta_p = theta_p for all p.

**2. GAP (attribution).** Section 2 is a special case of N31, Proposition 6.6 (lines 2287-2321): `theta_p <= Q_p(I)` for every contracting equivariant map I on a proper cocompact G-space. Take the space R^d and `I(y, x) = beta_x(y)`; then `Q_p(I^n)^p = S_p(n)`. The function used there is the same f. N31, Example 6.10 is the torus case. The claim and the proof cite only N26.
*Repair:* cite it, and say what is new: the affine equivariant maps for every virtually abelian G (1.1), the lower bound for eta_p (Section 3), and item 2.

**3. GAP (item 2 is weaker than its own proof; two sentences mislead).** The nilpotent subgroup need not be transitive. It is enough that G is virtually nilpotent and G is transitive on every X^n. Proof: let P be nilpotent of index m. If G is transitive on X^n, every P-orbit there has at least D^n/m points. Your estimate holds inside each P-orbit, with r_v in P. Apply it in the orbit where l(g|v) is largest: the l^p norm is at least `(D^n/m)^(1/p) (max l(g|v) - 2e l(g) - 2C)`. The factor m^(-1/p) disappears after the n-th root.
So "one cannot leave out that the nilpotent subgroup is transitive" is true only if transitivity is dropped altogether; the example fails because G itself is not transitive on level 2. And "What stays open" is too large: only groups that are not transitive on all levels remain.
*Repair:* restate item 2 with "G virtually nilpotent and transitive on X^n for every n", put the three lines into Section 4, change the title, the example's last sentence and the open paragraph. The remark at the end of the proof then becomes superfluous.

**4. GAP (item 1, "in particular l.dim = c.dim").** N26 defines l.dim over all p > 0, and it can be below 1 (Grigorchuk's group). The proof treats only p >= 1, so the case eta_1 < 1 must be excluded or treated.
*Repair:* either all A_v with |v| = n_0 vanish for some n_0; then the sections at level n_0 are bounded, eta_p = theta_p = 0 for all p, and l.dim = 0 = u.dim >= c.dim. Or there is t in T such that for every n some v in X^n has A_v t != 0 (the subgroups {t : A_v t = 0 for all v in X^n} increase with n, hence become constant). Let j be the length of the t-orbit of v and h = t^j|v. By (1.2) h^m moves beta_v(o) by m j A_v t, so h has infinite order. A power of h with exponent at most |G/T| is a nonzero element of T, so j |A_v t| >= c, with c > 0 depending only on G. All w in the orbit have |A_w t| = |A_v t|, because the linear part of t|v is an isometry. So S_1(n) |t| >= c for all n, eta_1 >= 1, and l.dim >= 1 by monotonicity.

**5. GAP (item 2, "D eta_infinity >= 1 (N26, Proposition 5.1)").** This is false for some infinite groups that are not faithful: Z acting trivially with trivial sections has eta_infinity = 0. In item 2 this can happen only for D = 1, where log D/(-log eta_infinity) is 0 divided by infinity.
*Repair:* assume D >= 2 and give the reason. A group that is transitive on all levels has infinite orbits on X^omega, and these grow at least linearly. By Nek05, Prop. 2.13.8 (quoted in N26, lines 2447-2450) log D/(-log theta_infinity) + e is, for every e > 0, an upper bound for the degree of that growth. So it is at least 1, which is D eta_infinity >= 1.

**6. WORDING (example, eta_infinity = 1/2).** The formula of item 1 is stated for finite p only, so "the largest norm is 2^(-n), so eta_infinity = 1/2" has no reference. *Repair:* let p go to infinity in eta_infinity <= eta_p <= D^(1/p) eta_infinity, or say that Sections 2 and 3 also work for p = infinity.

**7. WORDING (a smaller example, and a slip in N26).** G = Z with five letters, the base-2 odometer on two and the base-3 odometer on three, has eta_p^p = theta_p^p = 2^(1-p) + 3^(1-p), so l.dim = c.dim = 1.788 and u.dim = log 5/log 2 = 2.32. It is abelian. N26 says in the introduction (lines 304-305) that the three dimensions agree for all abelian contracting groups; Corollary 7.9 has the hypothesis "level transitive", and this example shows that it is needed. Worth a sentence. Your example has the merit of being transitive on the first level.

**8. WORDING ("p-radius").** Protasov's definition takes the average over the D^n products, so the common value is D^(1/p) times the p-radius. Others leave the average out. The title says "are the p-radius". *Repair:* "D^(1/p) times the p-radius (normalized by the average)", with a source in place of "from memory", for example Protasov, "The generalized joint spectral radius. A geometric approach".

**9. WORDING (what N26 proves about equality).** Besides Corollary 7.9 and z^2 - 1, N26 has Prop. 7.8 (a central self-similar subgroup with the same eta_infinity), Theorem 7.12 (an undistorted self-similar subgroup with l.dim = u.dim and the same eta_infinity) and Prop. 7.13 (products). Theorem 7.12 with Corollary 7.9 already gives l.dim = c.dim = u.dim for those virtually abelian groups that contain such a level transitive abelian subgroup. Say so.

**10. WORDING (small).**
- "u.dim is the least dimension of a uniform metric": it is the infimum, which need not be attained.
- c.dim is the Ahlfors-regular conformal dimension.
- "There the affine maps are automorphisms of a nilpotent Lie group": they are endomorphisms composed with translations and can be singular.
- (0.2) at p = 1: N26, Prop. 4.9 is stated for p > 1; cite (3) of its introduction.
- (4.1): k is also the word length in Section 1. Say that dividing by the finite torsion subgroup changes l by a bounded amount.
- `STATUSLINE` is still a placeholder.

## Is it already known?

The full theorem is not in N26 or N31. The upper bound in item 1 is (point 2), and part of the level transitive case is (point 9). Four web searches found no other source for eta_p = theta_p in virtually abelian or virtually nilpotent groups. They showed excerpts only, so this is weak evidence.

## Not checked

- The statement about the groups that are not amenable (p between log2 3 and 2), which rests on another claim.
- The proofs of N26, Theorem 4.12, Prop. 7.3 and Prop. 7.5 beyond one reading, and the theorem of Guivarc'h and Bass, which I took as known.
- The repairs in points 3, 4 and 5 are proved by hand only; no program tested them.
- Matte Bon, Nekrashevych and Zheng (arXiv:2305.14545), which I did not read.

## Second reading

Read by hand: the rewritten claim and proof pages, only what changed. No program and no search this time. The mathematics is correct: the theorem as now stated, both paragraphs "The dimensions", both examples, and the proof of item 2 with orbits of P. One paragraph is unfair to N26 (a) and one title is false (b). Both need a change of words, not of mathematics.

**a. GAP, attribution (claim page, "What was known").** The page now credits N26 only with equal dimensions for abelian groups that are transitive on all levels. N26, Prop. 7.8 proves more: if G is transitive on all levels and has an infinite central self-similar subgroup H with eta_infinity(H) = eta_infinity(G), then eta_p = theta_p = D^(1/p) eta_infinity. With H = G this is the full equality for those abelian groups. Its proof is also the model for item 2: it carries v_0 to v by r_v and uses that h commutes with r_v; you replace "commutes" by (4.1). My point 9 named Prop. 7.8, but I did not say this clearly.
*Repair:* add Prop. 7.8 with this statement, say that the proof of item 2 extends its proof, and write "item 2 beyond these cases" in the list of what is new. In "with this property" (Theorem 7.12) say which property: l.dim = u.dim.

**b. ERROR (title of the proof page).** "In nilpotent groups all sections of a long element have almost the same length" is false without transitivity: in Example 1 the sections of m are about m/2 and m/3. *Repair:* "... on each orbit of a nilpotent group ...".

**c. WORDING (proof of item 2).** K_n can be 0, and then e/K_n has no meaning. Let K_n be the maximum of 1 and that length. For the orbit size add the reason: [G:P][P:P_v] = [G:P_v] >= [G:G_v] = D^n.

**d. WORDING (end of Section 3, second case).** Write "for some m with 1 <= m <= |G/T|".

**e. WORDING (claim page).** The equality for z^2 - 1 is derived in N26, Example 5.8; Example 7.4 only recalls it. `STATUSLINE` is still a placeholder.

Checked and in order:

- *Item 2.* The estimate on the orbit of the longest section, the factor (D^n/m)^(1/p), the order of the limits, the passage from P to G. D >= 2 is needed only for the formula for the dimensions; for D = 1 the equality eta_p = theta_p = eta_infinity is trivial.
- *The dimensions, Section 3.* Both cases. In the second, c.dim >= l.dim >= 1, so agreement for p >= 1 is enough.
- *The dimensions, Section 4.* It uses Nek05, Prop. 2.13.8 only as N26 quotes it; I did not see the book.
- *Examples 1 and 2.* Matrices, eta_infinity by p to infinity, u.dim, the orbits. The remark on the introduction of N26 is fair.
- *For comparison.* The second bullet is now right. The statement about the groups that are not amenable is still not checked.
- *What stays open.* Not too strong and not too large.

## Note by the prover

All points of both readings were taken over as proposed. The changes after the second reading are the points a to e, in the words of the reader or close to them. They were not read again.

## Reading of the additions

Reader: ga-cite-groups-reader-20. Prover: ga-cite-groups. Files in `n21/`. N26 = arXiv:2610.19260v1, MBNZ = arXiv:2305.14545v4.

**Result.** Item 3, the table, the group G_w, the product G x Z and the group with 5 letters are correct. I found no error in a proof. One pointer in the header is wrong (a). For G_w there is a proof of a few lines that gives more than the page claims and does not need the growth theorem (b).

### Points

**a. ERROR (header of the claim page, `distinct_from`).** It says of `contracting-group-that-is-not-amenable`: "There the two sequences differ, with a gap that reaches up to p = 2." The gap belongs to `multispinal-groups-need-not-be-amenable` (N = 2, item 6). The page named in the header says that its family has critical exponent exactly 1 + log2 N, which is more than 2, and it shows no gap. (I read it in the version of `n15/`.)
*Repair:* name the multispinal page there, with "l.dim <= log2 3 < 2 <= c.dim".

**b. GAP (G_w: true, but by a detour, and weaker than it could be).** Exponents equal to 1 follow without any growth theorem, and one gets eta_p = theta_p for all p >= 1.
*Proof.* By b = (a, b) we have (ab)^2 = (ba, ab), and ba = (ab)^(-1). So for v of length n the section of (ab)^(2^n) at v is ab or its inverse. ab has infinite order. Let g = (ab)^(2^n m). Its sections at all v of length n are (ab)^m or the inverse, of one length L. And l(g) <= 2^n L. So the l^p norm divided by l(g) is at least 2^(n/p) L / (2^n L), hence eta_p >= 2^(1/p - 1). In the other direction, reduced words alternate between a and b, c, d, and the sections of a are 1, so l(g|x) <= (l(g) + 1)/2 and eta_infinity <= 1/2. So theta_p <= 2^(1/p) theta_infinity <= 2^(1/p - 1). Hence

    eta_p = theta_p = 2^(1/p - 1) for all p >= 1,   l.dim = c.dim = u.dim = 1.

*Why it matters.* The page now rests this example on Erschler's lower bound, quoted at second hand. That bound is then no longer needed: super-polynomial growth and growth below exponential are Proposition 4 of arXiv:1909.01272. The proof also shows your last paragraph at work: one element, ab, leads all words of a level at once. In Grigorchuk's torsion group there is no such element.
*Repair:* put this proof first. Keep the growth argument, if you like, as an illustration of item 3.

**c. GAP (G x Z, "by the inequalities in the proof of N26, Theorem 7.12, also eta_p = theta_p for all p > 1").** That proof uses eta_p = D^(1/p) eta_infinity for the subgroup for every p > 1. But l.dim = u.dim gives this only for p > l.dim (N26, Prop. 7.7). For Z it holds for all p, by Prop. 7.8, so your statement is true; the reference alone does not carry it.
*Repair:* say it directly, which also gives p = 1. The element (1, 2^n m) has at each of the 120^n words of length n the section (1, m). So eta_p >= 120^(1/p)/2. And theta_p <= 120^(1/p) theta_infinity = 120^(1/p)/2, since eta_infinity(G x Z) = max(eta_infinity(G), 1/2) = 1/2.

**d. WORDING (claim page).**
- "For groups of automata of polynomial activity both exponents are at most 1": add "contracting". MBNZ gives an example of linear activity that is not contracting (after Corollary 6.2).
- "`Z` acts as the binary odometer on a second letter": the letters are pairs (x, i) with i in {0, 1}; G acts on x and Z on i.
- "the price of copying" is not explained on this page. Explain it or leave it out.
- `LATERSTATUS` is a placeholder.

**e. WORDING (proof of item 3).** `exp(C n^a) <= exp(n^a')` holds for large n only. Say "for all large n", here and in the statement of item 3.

**f. WORDING (`check5.py`).** The text at the top promises a second test, of b, c, d for the sequence 0101...; the program does not contain it. My `reader/additions.py` does it.

### What you asked me to attack

- *Is G_w this automaton?* Yes. With g(1^(n-1) 0) as in Section 2.1 there, b, c, d belong to PPPP..., PIPI..., IPIP..., and the shift gives b = (a, b), c = (a, d), d = (1, c). Checked by hand, and by program on all words of length 9.
- *Contracting and faithful?* Yes. The only cycles are b -> b and c -> d -> c, and no path joins them, so the automaton is bounded. The inequality in (b) shows contraction directly. The group is defined by its action, so it is faithful.
- *Does Proposition 7 apply?* Yes. The sequence is not eventually constant, and it has two symbols, so Lemma 3.3 applies. The proof there assumes infinitely many 0's and 2's; for 0 and 1 one takes c_w in place of b_w. Since x = b and d = bc, G_w is itself the group generated by a, c_w, x, to which the theorem of Erschler is applied there. I did not see Erschler's paper.
- *eta_infinity(G) <= 1/2 with 60 letters?* Yes. Only the factors from m(Q) have nontrivial sections, each of length at most 1, and there are at most (l + 1)/2 of them. Tested on 3000 random words. (*) also holds for the given Y and F.
- *Is the product allowed in Proposition 7.13?* Yes, with G_1 = Z: l.dim = u.dim = 1 and 1/2 >= eta_infinity(G). D = 120, log 120/log 2 = 6.9069.
- *eta_1 = theta_1 = 1 in item 3?* Yes. Both steps use Prop. 5.1 and (3) of N26 correctly, and theta_q < 1 for q > 1 is N26, Theorem 4.12.
- *The entry l.dim <= log2 3.* I went through the proof of (5.1) on the multispinal page: correct, with the value 6/9 + 1/3 = 1 at p = log2 3.

### The group with 5 letters (branch page, Section 4)

- *The commutator.* s = (2 4)(3 5) is even. b_a has sections at 1, 2, 3, and s b_c s^(-1) at 1, 4, 5. Only the letter 1 is common, and there the commutator is b_[a,c]. Correct.
- *B contains B^X.* Correct. Alt(X) is perfect for N >= 5. Conjugation with first-letter elements does not change sections, since those elements have trivial sections. For N = 5 a program confirmed for all 60 elements a, to depth 4, that b_a at one letter and a at one letter lie in B.
- *Branch.* B = B^X x| Alt(X), transitive on all levels, and the subgroup B^(X^n) has finite index. Correct.
- *Special words.* b_a fixes every word w in 1 and 2, and it takes u3x to u3a(x) for every beginning u of w. Correct, also by program to depth 4.
- *Section 3 applies.* It uses only that B is countable, faithful and weakly branch, and has uncountably many special words. Correct. Nothing about contraction is used.
- The paragraph "A smaller example" on the claim page is correct. WORDING: its status says that the program ran for at least 7 letters; now there is also a test with 5.

### Not checked

- The proof that G is not amenable (multispinal page, Sections 2 and 3), beyond one quick reading. The table needs it for "2 <= c.dim" and for the word "not amenable".
- Rubin's theorem and the definition of polyspinal groups in arXiv:2201.03266.
- Theorem 6.1 of MBNZ; its proof is in another paper.

## Item 4

Read by hand, no program. Item 4, its proof, and the new paragraphs on G_w and G x Z are correct. No ERROR, no GAP; three points of wording.

**Checked.**

- *Leaders give the value for all p.* e and p are fixed first, then n >= n(e), then g. The bound holds for arbitrarily long g, so it passes to the limsup for this n; then the n-th root, then e to 0. The upper bound is N26, Prop. 5.1, for all p > 0.
- *One p gives leaders.* The order is e and p, then d with d < e and 2dp < e, then n, then g. For large n the limsup of the mean is larger than exp(-dpn) eta_infinity^(pn), so arbitrarily long g reach m^p. The bound by M holds for all g that are long enough, so both hold together for arbitrarily long g. The estimate m^p <= s M^p + m^p/2 is right. The constants 1/2 and 2^(-1/p) are absorbed for large n.
- *p < 1.* No triangle inequality is used, only sums of p-th powers. Correct as it stands.
- *eta_infinity > 0.* It is needed for the quotient m/M. For eta_infinity = 0 all three conditions hold trivially, so nothing is lost.
- *z^2 - 1.* Yes. N26 gives eta_p = theta_p = 2^(1/(2p) - 1/2) and eta_infinity = 2^(-1/2), so D^(1/p) eta_infinity = 2^(1/p - 1/2). The quotient of the two is 2^(-1/(2p)), less than 1 for every finite p. The sentence is right for all finite p >= 1. (l.dim = c.dim = 1, u.dim = 2.)
- *"Exact in the case where theta_p has its largest possible value".* Right: if theta_p = D^(1/p) theta_infinity for some finite p >= 1, then eta_p = theta_p holds for this p exactly if G has common leaders.
- *G_w and G x Z.* Both bounds are right, also for the lengths L with l(g) <= 2^n L. The lower bounds hold for all p > 0, which is what l.dim needs.

**a. WORDING ("What stays open": "Item 4 decides when l.dim = c.dim = u.dim").** True, but item 4 states only one direction (leaders give equal dimensions). The converse is N26, Prop. 7.7: l.dim = u.dim gives eta_p = D^(1/p) eta_infinity for p > l.dim, so for one finite p. *Repair:* add "l.dim = u.dim" as a fourth equivalent condition, with this reference.

**b. WORDING (G_w, last line).** "u.dim = log 2/(-log eta_infinity) = 1" needs eta_infinity = 1/2, but only "<= 1/2" is written. *Repair:* add "and eta_infinity >= 2^(-1/p) eta_p >= 1/2".

**c. WORDING ("What was known").** "The example G x Z uses Theorem 7.12 and Proposition 7.13" is out of date: the proof is now direct. *Repair:* "For the dimensions of G x Z see also Proposition 7.13". `LATERSTATUS` is still a placeholder.

## Note by the prover, after the additions

All points were taken over as proposed. The changes after the reading of item 4 are its points a to c. They were not read again.
