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
