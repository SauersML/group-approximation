VERDICT: correct
REVIEWER: ga-frobenius-ref-3
PROVER: ga-frobenius

Third reading. Files (sha256, first 16 digits): statement acccdeb19076ff0b, proof d99d067d505e3102. The proof is byte for byte the text I re-read completely in the second reading; the statement was re-read completely now.
F1 to F4 are taken as given (no source opened, no web search), so the verdict is conditional on them.

**Changes since the second reading**

- The gap I reported is closed. The sentence on the Steinberg representation is no longer in item 3. It is now a remark that says the identification is not needed and not proved. The remark is true: `V^(P_e) = 0` for each edge `e` of `C_0` makes every Iwahori--Hecke operator `T_a` act as `-1` on `V^I`, which is the sign character. Items 1 to 5 are
  now exactly what the proof proves.
- "What is known to be needed": correct, and more careful than before.

**Changes since the first reading, each checked**

- F1: two opposite minimal parabolics, `Q`-rank at least two. This is the case used: `E_3(O)` contains the integral points of both unipotent radicals, and the `Q`-rank of `SL_3(D)` is 2.
- F2: trivial coefficients included, which hypothesis 6 needs. Splitting `V` into invariants and complement gives all unitary `V` from the two quoted theorems.
- F3: used as stated (with the Dieudonne determinant).
- F4: the three added facts are correct and are exactly those used in Step 4 (nearest chamber, `l(wa) = l(w)+1` with the other `q` chambers at distance `wa`, transitivity of `P_e`). F4 is no longer used beyond what it states.
- Pointer after Hypothesis 1: finite presentation is in Step 2, hypothesis 6 in Step 3, and neither uses stability of `Gamma`. No circularity.
- The simple reflection is now `a` in F4 and Step 4, replaced consistently; `s` is a face only. "Almost simple" is in place in F2 and Step 2.
- `distinct_from` for the real-lattice claim: correct now.

**The whole proof**

Step 1. Hypotheses 1 to 5 hold. The identities (1), (2), the conjugation formulas of Hypothesis 4 and Whitehead's identity were also tested exactly by `check.py` in this folder (first reading; these formulas are unchanged). `m >= 2(m'+n)` suffices.

Step 2. Density, strict fundamental domain, `O[1/p] cap O_p = O`, commensurability of the `Gamma_s`, finite presentation, residual finiteness, finite index in `SL_3(O[1/p])`, (T): right.

Step 3. No orientation twist; rows 1 and 2 vanish; nothing else in total degree 2 and no differential into `E_2^(2,0)`. `H_2(Gamma;Q) = 0`. Item 5: `m` may depend on `g` and `x`, which is harmless. Right.

Step 4. `M^I` is the line of `f_0`; the sum `sum_w q^(-l(w))` converges (`3n` elements of length `n`, checked for `n <= 11`); `M^(P_e) = M^(P_v) = 0`; irreducibility, passage to the dense subgroup, infinite dimension, and `H^2(Gamma;V)` one-dimensional: right.

Step 5. Transfer, divisibility of `D_p`, density of `Lambda`, `V^Lambda = 0`: right. This denies `(T_2)` in the stated convention.

Stability and nonzero `H^2(Gamma;V)` are consistent: finite-dimensional coefficients and their direct sums give `H^2 = 0` by the argument for item 5, so almost representations do not see the class.

**Not checked (literature, for the sources referee).** The paragraph "What is new and what is not" (Casselman; Bader--Sauer, Theorem 5.1; Marchionna, arXiv:2611.10101), the wording of Question E, and the novelty sentence.

**Corrections.** None needed. Cosmetic: `a` is a reflection in Step 4 and a ring element in `e_ij(a)`; there is no clash inside Step 4. One overlong source line in "What is new and what is not".

**Weakest point.** F2: vanishing of `H^2` with all unitary coefficients for every lattice in `SL_6(R)`, non-cocompact ones included, which rests on a preprint. Hypothesis 1, hypothesis 6 and the vanishing of rows 1 and 2 all depend on it.


---

The two further reviews below were written before the last wording corrections. The review above is of the final text.

---

# Second review: sources, statements, consistency

VERDICT: correct
REVIEWER: ga-frobenius-ref-4
PROVER: ga-frobenius

**Scope.** This review covers sources, statements, and consistency with published theorems. It is not the
line-by-line algebra review. I did read this proof and the proof of `contracted-subgroups-give-frobenius-stability`
once through and saw no error, but the verdict should be counted for sources, statements and consistency only.

## Sources opened, and what they say

- **Fournier-Facio, arXiv:2512.09180v2 (8 June 2026)**, PDF and TeX. Question E is quoted word for word, with the right
  letter. `(T_2)` there means: vanishing in degrees 1, 2 when `V^Gamma = 0`. Same as here. The paper does name `SL_3(Z)`
  as a candidate, "not known to be Frobenius stable". v2 is the latest version on arXiv today.
- **Bader--Sauer, arXiv:2308.06517v3.** Definition 1.1 is the `(T_n)`, `[T_n]` of the file. Theorem A: every lattice in
  `SL_n(R)`, uniform or not, has `(T_(n-2))`. For `n = 6` this is `(T_4)`. Theorem C (restriction is an isomorphism below the rank, here 5)
  and their formula for `H_c^*(SL_6(R), C)` (generators in degrees 5, 6, 9) give `H^1 = H^2 = 0` for trivial coefficients. So F2 holds for
  every unitary `V`.
- **Bader--Lubotzky--Sauer--Weinberger, arXiv:2303.08943v2** (J. Anal. Math. 151 (2023), 1--23, confirmed at Crossref). Theorem 1.3 is the
  stability theorem. The proof says: "If no factor of G is of Hermitian type then H^2(G,C)=0 and by [5] also
  H^2(Gamma,C)=0, thus Gamma has [T_2]". F2 quotes this correctly. The Frobenius norm there is unnormalized.
- **Raghunathan, Pacific J. Math. 152 (1992), 365--373.** Theorem 1.2: `G` absolutely almost simple, simply connected, of `k`-rank
  at least 2, `S` finite containing the archimedean places. Then the group generated by the `U(phi)(a)`, over all roots
  `phi`, has finite index in `G(a)`. For `k = Q`, `G = SL_3(D)` (`Q`-rank 2) and the lattice `O^3`, the groups `U(phi)(Z)` are the
  `e_ij(O)`. So F1 holds. With `S = {infinity, p}` it also gives directly that `Gamma` has finite index in `SL_3(O[1/p])`.
- **Venkataramana, Pacific J. Math. 166 (1994), 193--212.** The theorem is for `K`-rank 1, `S`-rank at least 2, characteristic not 2; for
  `K`-rank at least 2 a remark refers to earlier work.
- **Nakayama--Matsushima, Proc. Imp. Acad. Tokyo 19 (1943), 622--628.** Satz 1: an element of a division algebra over a `p`-adic
  field lies in the commutator group of the multiplicative group if and only if its reduced norm is 1. This is what F3
  needs, together with Dieudonne's determinant.
- **F4.** No source is given in the file. I checked it by hand. Vertices are classes of `O_p`-lattices in `D_p^3` modulo powers of the
  uniformizer; the neighbours of a vertex are the proper nonzero subspaces of `k_D^3`, with `k_D` the residue field of `D_p`, of order
  `p^2`. So an edge lies in `p^2 + 1` chambers and `q = p^2` is right for all three types. Elements of reduced norm 1 preserve
  types. The orbits of `I` are the Bruhat cells.

## Is the group covered by the cited theorems?

`H` and all `Gamma_s` are non-uniform lattices in the simple group `SL_6(R)` (rank 5, not Hermitian). Irreducibility is automatic. So
Theorem A and Theorem 1.3 apply. The cited theorems are never applied to `Gamma` itself, which is right: they are for real Lie groups.

## Does Bader--Sauer give (T_2) for a finite-index subgroup of Gamma? No.

- Theorem B is for connected Lie groups. `Gamma` is a lattice in `G = SL_6(R) x SL_3(D_p)`.
- For products over local fields, Theorem 3.16 covers cocompact lattices only (`Gamma` is not cocompact) and gives `(T_(r_0(G)-1))`.
  By Theorem 5.3 `r_0(G)` is the minimum over the factors, and by Theorem 5.1 (Casselman) `r_0(SL_3(D_p))` is its rank, 2. So even that
  theorem would give `(T_1)` only.
- Theorem 5.1 also says that the only nontrivial cohomological representation of `SL_3(D_p)` is the Steinberg
  representation `St`, with `H_c^2(St) = C` and nothing else. The `V` of Step 4 is `St`. So item 3 and the value 1 for the dimension of
  `H^2(Gamma; V)` agree with what Conjecture `conj:semisimple` of their survey arXiv:2511.20192 predicts.
- The survey says that for semisimple and S-semisimple groups "there is no hope for the vanishing below the rank".
  So items 3 and 4 are consistent with the published theory, and in kind expected by it.
- Item 5 is consistent too: a non-uniform irreducible lattice of this type has only finite-dimensional unitary
  representations with finite image, and `H^2` of its finite-index subgroups with trivial coefficients should vanish.
- `Gamma` is not operator-norm stable, by Proposition 4.5 of Bader--Lubotzky--Sauer--Weinberger. No conflict: the same
  happens for `SL_6(Z)`. No published obstruction to Frobenius stability applies (Glebe's needs a nonzero first Betti number).

## Corrections (all small, none affects the truth of the claim)

1. F1: the cited theorems are about *minimal* opposite parabolic subgroups (all root groups). Write "minimal", or cite only
   Raghunathan's Theorem 1.2, which is all that is needed. "Venkataramana, in general" should be "for `Q`-rank one".
2. F2: add the exact numbers: Bader--Sauer Theorem A and Theorem C.
3. F3: add the reference data above (Satz 1).
4. F4: add a source, for example Bruhat--Tits, *Schemas en groupes et immeubles des groupes classiques sur un corps local* (1984), or
   Tits's tables in the Corvallis volume. I name these from memory and did not open them.
5. Step 4: say that `V` is the Steinberg representation and cite Casselman and Borel--Wallach XI.3.9 (Theorem 5.1 in Bader--Sauer). The
   failure of `(T_2)` for such lattices should not be presented as new. New are the stability (item 2) and so the combination.
6. Claim file, `distinct_from` for `blsw-real-lattice-frobenius-stability`: the difference is not only the rank. That theorem is for lattices
   in real groups and would not cover an S-arithmetic group even if all ranks were at least 3.
7. Related work to mention: B. Marchionna, arXiv:2611.10101 (6 November 2026). Its Theorem B (case `k = 1`, 2-spherical type,
   thickness condition) shows that twin building lattices with three Coxeter generators and infinite Weyl group have (T) and not `(T_2)`; the paper says
   that those of Euclidean type are linear and residually finite.
   It claims Frobenius stability only for its groups with `[T_2]`, so it does not contain this result.

## Is it in print?

I found no residually finite Frobenius stable group without `(T_2)`, and no stability theorem for S-arithmetic groups with a rank-two factor.
Searched: web search, the arXiv site search (abstracts: "Frobenius stable", "Frobenius stability", "defect diminishing", Schatten stable groups),
and the Semantic Scholar lists of papers citing 2303.08943, 2512.09180, 1711.10238, 2308.06517, 2511.20192, 1911.11752. Not available: Exa (no credit)
and the arXiv API (rate limit). Citation lists can be incomplete.

Queries: "Frobenius stable groups unnormalized Schatten norm stability arXiv 2026"; "Garcia Morales Glebsky defect diminishing stability groups";
the titles of the Raghunathan, Venkataramana and Nakayama--Matsushima papers; "Frobenius stability S-arithmetic groups property (T_2) residually
finite Fournier-Facio question"; "group stability finite index subgroups commensurability Frobenius norm"; "rate of stability asymptotic
homomorphisms unitary groups Schatten p-norm linear rate Ulam stability amplification"; "Bader Sauer Higher Kazhdan property journal to appear";
"Thom Finitary approximations questions Frobenius stability 2-Kazhdan"; "Frobenius stability of groups 2026 preprint Kazhdan residually finite
SL_3(Z)"; "Kun Thom infranormal Kazhdan subgroups"; "commensurated subgroup property (T) almost representations S-arithmetic"; "Bruhat-Tits building
SL_n over division algebra parameters"; "inverse theorems approximate representations Schatten De Chiffre Ozawa Thom Gowers Hatami dilation";
"flexible stability versus strict stability unnormalized norm dilation"; "Steinberg representation S-arithmetic cohomology Casselman Borel-Wallach
Bader-Sauer". Two of these combine the topic words of the claim (stability, S-arithmetic, residually finite); none states a result of ours.

## Weakest point

Item 2 rests on two things. One is the new theorem `contracted-subgroups-give-frobenius-stability`. The other is Bader--Sauer's
Theorem A for *non-uniform* lattices in `SL_6(R)`, the hard case of that paper. It is an arXiv preprint (v3, February 2026); I found no journal
reference. The file says so in its limits.

---

# Third review: adversarial

VERDICT: correct
REVIEWER: ga-frobenius-ref-5
PROVER: ga-frobenius

This check was adversarial: I assumed that the result is false and looked for the reason. I read the statement first, attacked it,
and only then read this proof and the proof of contracted-subgroups-give-frobenius-stability, which it uses. I read both line by line.
The verdict covers that second proof as well.

NOT CHECKED BY ME: priority; the wording of Question E; the texts of Raghunathan 1992, Nakayama--Matsushima and Abramenko--Brown.
READ BY ME (TeX source): arXiv:2303.08943 (Theorem 1.3 and its proof) and arXiv:2308.06517 (main theorems and Section 5).

## (i) Attempts to build an asymptotic representation that is far from representations

1. From the Steinberg representation St with H^2 not 0. Finite-dimensional pieces of St are the St^K, K compact open. They are invariant
   under a group commensurable with H, but not under t. A finite-rank projection P in St that almost commutes with Gamma in the Frobenius
   norm would be close to an invariant Hilbert--Schmidt operator, by (T). There is none, as St is irreducible and infinite-dimensional.
   FAILS.
2. From quotients of H at p, sigma: H -> SL_3(O/p^k) -> U(d). One wants a slowly varying sum over the levels k, as for an amenable group.
   The levels have integer multiplicities, so a mismatch has rank at least 1. By (T) for H_t, two representations of H_t whose
   difference is small in the unnormalized norm are isomorphic. So sigma and sigma o Ad(t) must agree exactly on H_t, and this
   excludes every nontrivial p-part (see (ii)). FAILS, and here the unnormalized norm is essential.
3. Projective representations and central extensions (real double cover, metaplectic covers of SL_3(D_p)). H_2(Gamma; Z) is finite, so
   the possible multipliers lie in a fixed finite group of roots of unity. A nontrivial one has defect at least |1 - exp(2 pi i/M)| in
   operator norm, which does not tend to 0. FAILS. This is exactly the torsion argument in Step 6.
4. Parabolic and Heisenberg-type subgroups. These really are unstable: clock and shift matrices with the Weil representation give an
   asymptotic representation of Z^2 x| SL_2(Z), with defect of order n^(-1/2), that is far from representations. So relative (T) alone is no
   protection. In Gamma this cannot be extended: the restriction to H is close to a true representation of H, so the
   commutator of the clock and the shift would be the value of a true representation of H, and the Heisenberg centre lies in H
   with contracted root groups. Induction from the parabolic subgroup is infinite-dimensional. FAILS.
5. BS(1,2)-type subgroups (t and one root group) are unstable too. The same reason: the root group lies in the (T) group H.

## (ii) Independent arguments for the key step

*First argument (traces).* Let sigma be a finite-dimensional unitary representation of H with sigma o Ad(t) isomorphic to sigma on H_t. Let x be a root
element with t x t^(-1) = x^p. Then Tr sigma(x^j) = Tr sigma(x^(pj)) for all integers j. So the eigenvalue measure of sigma(x), a finite
sum of point masses, has the same Fourier coefficients as its image under z -> z^p. It is invariant, so its support consists of periodic
points, of order prime to p. This uses only traces and not the intertwiner.

*Second argument (arithmetic).* SL_3(D) has one real place and it is non-compact there, so finite-dimensional unitary representations of H have
finite image (Margulis). With the congruence subgroup property they factor through a product of groups SL_3(O_l). Choose m_i with p^(m_i)
tending to the idempotent of Z^ that is 0 at p and 1 elsewhere. Then Tr sigma(x) = lim Tr sigma(x^(p^(m_i))) is the trace of the part of x prime to p, for
all x in a root group. So the p-part of the root group acts trivially.

*Third argument, a second proof of item 2 that avoids Steps 4 to 6 and hypothesis 6.* Let V_w be the ultraproduct of the M_(k_n) with the
Frobenius norm and the action Ad phi_n. By the spectral sequence H^2(Gamma; V_w) is the second cohomology of K(V_w). Let X = (X_n) be fixed by Gamma_s.
Gamma_s is stable and has (T), so we may take X_n in the commutant of a true representation sigma_n of Gamma_s. Let y = g x g^(-1). On
C = Gamma_s cap g H g^(-1), sigma_n is conjugate, by unitaries tending to 1, to a true representation tau_n of g H g^(-1) close to phi_n. So a small
perturbation of X_n commutes exactly with tau_n(C), so with tau_n(y^(p^m)), and so with tau_n(y), whose order is prime to p.
So X is fixed by every y, and by Gamma. K(V_w) is the complex of a triangle, and H^2(Gamma; V_w) = 0. The class of De Chiffre--Glebsky--Lubotzky--Thom
vanishes for every asymptotic representation, and Gamma is Frobenius stable. The result agrees with item 2.

## (iii) Second cohomology by another method

G = SL_6(R) x G_p. H_c^*(SL_6(R); C) is an exterior algebra on classes of degrees 5 and 9, tensored with C[e]/(e^2), e of degree 6 (compact
dual SU(6)/SO(6)). So it is 0 in degrees 1 to 4. By Casselman H_c^j(G_p; St) is C for j = 2 = rank and 0 otherwise, and H_c^j(G_p; C) = 0 for j > 0. By
the product formula H_c^2(G; St) = C and H_c^2(G; C) = 0. The remaining part of L^2(G/Gamma) (x) St has no SL_6(R)-invariant vectors, so it gives
nothing below degree 5. This predicts dim H^2(Gamma; St) = 1, H^2(Gamma; C) = 0 and, on a finite-index kernel, H^2 = 0 for V with
finite image. All three agree with Steps 3 and 4. (Gamma is not cocompact, so I use this as a prediction. The building computation in the proof is
the rigorous one.) For V a continuous representation of G_p, the complex K(V) computes H_c^*(G_p; V), which again gives Casselman's value.

## (iv) The general theorem on other groups

- SL_n(Z[1/p]), n >= 4. H = SL_n(Z) has real rank at least 3 and is not of Hermitian type, so it is stable by BLSW. H_2 is finite. The theorem gives
  stability. Independently: the rows b = 1, 2 vanish and H_c^2(G_p; .) = 0 as the p-adic rank is at least 3. So the group has
  [T_2] and is stable by De Chiffre--Glebsky--Lubotzky--Thom. AGREES.
- Sp_2g(Z[1/p]), g >= 3. H = Sp_2g(Z) is stable, but H^2(Gamma; Q) = Q, so hypothesis 6 fails and the theorem says nothing. Its preimage Gamma~ in
  the universal cover of Sp_2g(R) does satisfy the hypotheses (root elements lift uniquely, with k = 1 or 2). So Gamma~ is stable. By Deligne
  it is not residually finite, so it is not Frobenius approximated, in line with Corollary 1.4 of BLSW. Then Gamma is stable as a quotient
  (BLSW, Corollary 2.14). So hypothesis 6 is sufficient, not necessary. I found no printed statement on Sp_2g(Z[1/p]) itself. NO CONFLICT.
- H finite. Hypotheses 3 and 4 force H to be normal, and then Gamma = H. Trivial, as it should be.
- SL_3(Z[1/p]). Not covered, as the claim says.

## Places where I looked hardest for an error in the two proofs

- Step 2 (contracted): that the intertwiner is exact and close to phi_n(g); invertibility; Mirsky. Right.
- Step 3: n_0 does not depend on H'. Right; it depends only on the finitely many t for x in X. This is needed in Step 5.
- Step 4: u_n(g_i) normalizes Q_n. This needs (2) for H_(g_i) and for H_(g_i^(-1)). Hypothesis 4 gives both.
- Step 5: the list of conditions on y covers every letter, for both signs of the exponent. Right.
- Step 6: Hopf's formula, torsion, constants a_(s,i) independent of n, 4|a| <= |exp(2 pi i a) - 1|. Right.
- Hypothesis 4 for E_3(O[1/p]): the conjugation formulas in the noncommutative ring, also tested by machine on 200 random cases. Right.
- O[1/p] cap O_p = O; density of Gamma; every closed chamber is a strict fundamental domain; no orientation characters. Right.
- No circularity: finite presentation, (T) and H_2 = 0 are proved without stability.
- Step 4 (route): f_0 is in M and in l^2 (sphere sizes of the affine Weyl group 1, 3, 6, 9, 12, ..., checked by machine); the edge condition
  has exactly one near and q far chambers; irreducibility; restriction to a dense subgroup. Right.
- Step 5 (route): a group of finite index is dense, as D_p is divisible. Right.

## Corrections (none affects the proof)

1. Claim, "What is needed is described in ...": frobenius-stability-forces-degree-two-gap says that its conditions are only necessary. Write
   "What is known to be needed".
2. contracted-subgroups claim, Limits: "one would need the stability of SL_3(Z)" should be "this theorem would need".
3. contracted-subgroups claim: say that hypothesis 6 is not necessary, with Sp_2g(Z[1/p]), g >= 3, as the example.

## Weakest point

(F2), the only deep input: stability and vanishing of H^1 and H^2 for all lattices in SL_6(R), cocompact or not. It rests on the preprint of
Bader--Sauer. I confirmed that the statements used are there (Theorem A with d = 5, Theorem C, and the non-Hermitian case in the proof of
Theorem 1.3 of BLSW). I did not check their proofs.

## Web queries

"Frobenius stability S-arithmetic lattices second cohomology unitary representations higher property (T) p-adic rank";
"Frobenius stable groups symplectic group Z[1/p] central extension not Frobenius approximated Deligne lattice stability arXiv".
Nothing found contradicts the claim.
