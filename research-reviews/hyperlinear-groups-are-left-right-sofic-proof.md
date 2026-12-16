VERDICT: correct
REVIEWER: ga-reduced-referee-2
PROVER: ga-reduced

**Text covered.** The files of 2026-12-15, 23:41, with SHA-256 sums beginning
- `11fdcca1017f`: `hyperlinear-groups-are-left-right-sofic-proof.md`
- `dcb30fe0c8f8`: `hyperlinear-groups-are-left-right-sofic.md`

**Summary.** I tried to break the theorem and the converse and could not. The two errors that I reported in the first version (the definition of `W` in Step 1, and a false sentence about kernel words in "Limits") are repaired. This is the third reading. Since the second (sums beginning `15b4c731cdc8` and `c7a6bbf8d70b`) only credit and wording changed: undoing the seven edits listed below gives back exactly those sums, so the mathematics checked then is the mathematics on disk now.

**The seven edits, all right as they stand.**
- Proof: `pi_a` is extended arbitrarily outside `S_i`. This is harmless, because the converse uses (E) only when `a` and `Phi(g)a` are both in `S_i`.
- Proof: "`C*(F)` is separable, so a sequence is enough." True, since `F` is countable.
- Claim: "every countable hyperlinear group", and "for those we do not know the converse".
- Claim, `distinct_from`: the entry for `mihailova-actor-liftable-ce-forces-q-hyperlinear` now covers both directions, and `mihailova-left-right-local-models-do-not-see-q` is added. Both describe those nodes correctly.
- Claim, credit: "`Q` is hyperlinear if and only if the unitary representation of `F x F` on `l^2 Q` is weakly contained in finite-dimensional ones". This is the criterion that arXiv:2512.14147 prints in its Introduction, for a surjection from a free group `F` onto the group. The sentence that only the passage from a colouring to a vector is added in the converse is fair.

## Definition and conventions

- Definition 2.1 was read in the TeX source of arXiv:2401.04945 (e-print dated August 2025). Item (5) asks for a unital, `(F,eps)`-multiplicative `phi : G -> Sym(A)`, a finite `B`, `S` in `A` with `|S| > (1-eps)|A|`, and injective `pi_s : E -> B` for `s` in `S` with `pi_(phi(g)s)(x) = pi_s(alpha(g^(-1))x)` whenever `phi(g)s` is in `S` and `alpha(g^(-1))x` is in `E`. It does not ask `phi` to be free. Conditions (I) and (E) of the proof are at least as strong.
- `(u,v)^(-1).x = phi_1(u)^(-1) x phi_2(v)` and `(lambda(u)s)^(-1) sigma(x) rho(v) p` agree. Numerical check with `Q = S_3`, a randomly conjugated regular representation and random `u, v, s, p, h`: 72 of 72 equivariance tests hold.
- The form of hyperlinearity used is the standard one, and is the definition printed in arXiv:2612.02968. Tensoring with `1_m` keeps `tr` and `||.||_2`.

## The theorem (hyperlinear implies sofic)

- *Step 1.* `W` now contains `x'^(-1)`, `x'^(-1)x`, the images of all prefixes of `u^(-1)` and `v`, and `phi_1(u)^(-1)x`. This is all that Step 3 uses. Order of choices: `k`; then `C` and `W`; then `delta`; then `d`. No circularity.
- *Step 3.* The separation probability `theta/pi` in `R^(2d)`, (a), (b), `int ||Tp||^2 = ||T||_2^2`, `int |<Vp,p>|^2 = (|Tr V|^2 + d)/(d(d+1)) <= |tr V|^2 + 1/d`, `||T||_2 <= C delta` with `C` depending only on `F_0`, `|tr V| <= 3 delta`, Chebyshev, the sum below `eps/4`, and Fubini (the bad set is Borel in `(h,s,p)`) are right. The separation probability and both integrals were also checked numerically in small dimensions.
- *Step 4.* Density of dyadic permutations, convergence of words and inverses in the weak topology, the product action, one level `n` for all permutations and labels with `n` chosen after `m`, and the count `eps/4 + 2|E| eta + 3|F_0||E| eta` are right. Failing cells lie completely in the failure set, so measure equals proportion of cells.
- *Homomorphisms.* `Phi` is defined on free generators of `F` and `F'`, which act on different coordinates, so it is a homomorphism from all of `F x F'` to `Sym(A)`. This also holds for free groups of infinite rank, because the generators that do not occur in `F_0` act trivially. So the sentence "Moreover the finite models can be taken to be actions" is proved.

## The converse

- *State.* For large `i`, `1` and `g.1` are in `E_i` and `g` is in `F_i`. If `a` and `Phi(g)a` are in `S`, (E) with `x = g.1` gives `pi_(Phi(g)a)(g.1) = pi_a(1) = c(a)`, and `c(Phi(g)a) = pi_(Phi(g)a)(1)`. By (I) at `Phi(g)a` they agree exactly if `g.1 = 1`. Only GKP's weaker form of (E) is used. The excluded set is `(A \ S)` together with `Phi(g)^(-1)(A \ S)`, of proportion below `2 eps`. Correct.
- *Coefficient.* `<g v, v> = |{a : c(Phi(g)a) = c(a)}|/|A|`, because `delta_(Phi(g)a) (x) delta_(c(a))` pairs only with the term `b = Phi(g)a`. `g.1 = 1` means `phi_1(u) = phi_2(v)`. Correct.
- *Minimal norm.* The space is finite-dimensional because `B_i` is finite. The commuting images of `C*(F)` and `C*(F')` are finite-dimensional, so their algebraic tensor product has one C*-norm, and the product map is contractive for the minimal norm. A pointwise limit, on a dense *-subalgebra, of states bounded by this norm extends to a state. Correct. This is the step that needs `Phi` to be a homomorphism: for almost multiplicative maps the images commute only approximately.
- *`theta`.* It exists because `F` is free and `phi_2` is onto. `id (x) theta` is continuous for the minimal norms, and `omega(u, theta(w)) = 1` exactly if `phi_1(u) = phi_1(w)`. Correct.
- *Opposite algebra.* `w^op -> w^(-1)` extends to a *-isomorphism from `C*(F)^op` to `C*(F)`. It turns the state into `u (x) w^op -> 1` if `phi_1(uw) = 1`, and `0` otherwise, which is `tau(uw)`. By linearity and density it is `a (x) b^op -> tau(ab)`. `tau` is the canonical trace of `C*(Q)` composed with `C*(F) -> C*(Q)`, so it is a tracial state. Correct. The signs were checked by a script for `Q = S_3`.
- *Kirchberg's theorem.* I did not have the book. Two papers cite it with this number for this result: arXiv:2512.14147 (Theorem 6.2.7) and arXiv:2504.10988 (Theorem 6.2.7, pp. 219--220). The statement was checked against Brown, arXiv:math/0304009, Theorem 3.1.6: for a tracial state `tau` on a unital separable C*-algebra `A`, amenability, the existence of a *sequence* of unital completely positive maps as quoted, and continuity of `a (x) b -> tau(ab)` on `A (x) A^op` for the minimal norm are equivalent. Ozawa, arXiv:math/0306067, Theorem 6.1, gives the same with nets. `C*(F)` is unital, and separable since `F` is countable, so sequences are enough. The direction used is (continuity) implies (maps), and it needs no lifting property.
- *Microstates.* `||psi(m) - 1||_2^2 <= 2 - 2 Re tr psi(m) -> 0` for a contraction. `r(q)r(q') = r(qq')m`, so `psi(r(q))psi(r(q'))` is close to `psi(r(qq'))psi(m)`, hence to `psi(r(qq'))`. For the polar decomposition, `|| |T| - 1 ||_2 <= || |T|^2 - 1 ||_2`, and in `M_d` the partial isometry can be completed to a unitary. `r(1) = 1` gives `sigma(1) = 1`. `tau(r(q)) = 0` for `q != 1`. Tensoring gives large `d`. This is the definition of hyperlinear used above. Correct.

**The "if and only if" sentence** is true as written, for every countable `Q`. The theorem gives homomorphism models for all pairs of homomorphisms from countable free groups, so for all onto pairs; the converse needs them for one onto pair.

## Attempts to break it

1. *Without free covers the theorem is false.* If `Q x Q` acting on `Q` is sofic, GKP Theorem 2.12 gives a normal `N` inside the diagonal with `(Q x Q)/N` sofic, and `N` meets `Q x 1` trivially, so `Q` is sofic. So freeness must enter. It enters in Step 2 (`lambda`, `rho` are homomorphisms), in Step 4 (permutations chosen generator by generator), in the converse (`theta`), and in Consequence 1 (Marshall Hall).
2. *Can the converse prove too much?* It would do so if it applied to all GKP models, since then every left-right sofic group would be hyperlinear. It does not: the minimal norm step fails for maps that are only almost multiplicative, and by Ioana such maps for `F x F'` cannot always be corrected to homomorphisms.
3. *The two directions against each other.* The theorem produces exactly the kind of model that the converse can detect, and both give the same class. This is a strong consistency test.
4. *Kun and Thom.* Their nonsofic action pulled back to `F x F'` has a residually finite Goursat quotient and is sofic by Consequence 1. No contradiction: soficity does not descend to a quotient of the acting group.
5. *Onto is needed in the converse.* With trivial `phi_1, phi_2` the action on any `Q` is trivial and has homomorphism models. The claim assumes onto.

## Consequences and "Limits"

- *1* is justified. I read Sections 1 and 2 of `research/artifacts/pfg-positive-goursat-reduction-2026-09-13.md` and found no gap, taking its lemmas (FI), (LS), (S2) as given. That node is marked unreviewed in the graph, and Consequence 1 inherits this.
- *2* is justified, with the new heading, given arXiv:2612.02968 (nonsoficity, Theorem A; hyperlinearity cited there from Thom, Proposition 3.3).
- *3* is justified by GKP Theorem 3.6.
- *Limits* is accurate as it now stands.

## Optional

- **O1.** In the credit sentence one could add "for a free group `F` mapped onto `Q`", which is understood from the context, and "Exercise 6.2.4", which arXiv:2512.14147 cites together with Theorem 6.2.7. Theorem 6.2.7 is the statement about traces; the statement about groups is deduced from it.
- **O2.** After landing, item 2 under "Consequences" in `free-cover-left-right-action-over-sofic-group-is-sofic` ("the converse ... is not known") is out of date.

## Novelty

**Graph.** We found no node with the theorem or the equivalence. Nearest: the sofic case, `mihailova-actor-liftable-ce-forces-q-hyperlinear` and `mihailova-left-right-local-models-do-not-see-q`.

**Print.** We found no earlier statement of the theorem, or of the equivalence in terms of permutation models. The unitary form of the equivalence is known, and the claim now says so. Also near:
- Ozawa, arXiv:math/0306067, Section 7: for hyperlinear `F_infinity/N` the trace given by the characteristic function of `N` is liftable.
- Gao, arXiv:2402.17150, Proposition 12: for residually finite `G`, the action of `G x G` on `G` is sofic.
- Kahl and Schneider, arXiv:2504.10988: a different characterization of hyperlinear groups, by near representations.
- Alekseev and Thom, "On Kirchberg-type characterizations of sofic groups, in preparation", reference [1] of arXiv:2512.14147. I found no public version. It could overlap.

**Printed questions.** We found none that this answers. Closest is a challenge in the Introduction of arXiv:2512.14147, unnumbered: "It remains an interesting challenge to put additional conditions on the approximating finite metric spaces that do imply soficity of the group G." The theorem gives negative information only: Hamming spaces `B^A` with `F x F` permuting coordinates characterize hyperlinearity, so they do not force soficity if a hyperlinear nonsofic group exists. Not answered: Gao's question in arXiv:2402.17150 (is a finitely generated group all of whose actions are sofic necessarily LERA?), Question 1.6 of arXiv:2408.11724, and GKP Questions 4.3 and 4.4. GKP Question 4.2 is already answered in the graph.

## Searches

Web search queries, exactly as sent. First round:
1. sofic actions of groups on countable sets
2. hyperlinear group not sofic dyadic de Cornulier Thom group Burton Juschenko arXiv
3. two-sided multiplication action sofic action free group cover fibre product subgroup
4. actions of LERF groups on sets are sofic, product of free groups
5. hyperlinear groups and sofic group actions, wreath products, 2026
6. non-sofic action of product of two free groups on a set
7. Connes embeddable groups and permutation models of free groups with colorings
8. random hyperplane rounding hyperlinear approximations permutations sofic
9. Mikhailova subgroup sofic coset action generalized wreath product
10. citing "Soficity for group actions on sets and applications" nonsofic actions 2026
11. Alekseev Liu Thom non-hyperlinear groups 2026 arXiv
12. hyperlinear nonsofic groups questions sofic action left and right multiplication
13. Alekseev Thom "Kirchberg-type characterizations of sofic groups"
14. Kirchberg characterization sofic groups left-right action F x F permutations

Second round, for the converse:
15. amenable traces on C*-algebras equivalent conditions Brown Ozawa Theorem 6.2.7
16. characterizations of hyperlinear groups, products of free groups, Kirchberg
17. characterizations of sofic groups by group actions and permutation representations

Third round: no searches.

The first round was more than "a few", and 3, 5, 7, 8, 12 and 14 were narrower than asked: they name objects or tools of the proof. None states the theorem.

Also used: OpenAlex for the papers citing arXiv:2401.04945 and arXiv:2402.17150, and arXiv's author list for A. Thom. Requests to the arXiv API and to Semantic Scholar were refused or gave no output.

Papers searched by keyword, with the relevant passages read (none in full): arXiv 2401.04945, 2402.17150 (v1 and the current version), 2408.11724, 2408.15470, 2601.18742, 2608.06222, 2612.02968, 2609.27795, 2609.37761, 2609.40246, 2502.06697, 2512.14147, 2512.15494, 2511.20377, 2607.29571, 2610.04271, 2610.35841, 2611.22822, 2611.41739, 2612.24298, 2508.06731, 2608.05362, math/0304009, math/0306067, 2606.18369, 2504.10988.

## Not checked

- The proofs of the cited results: Burton and Juschenko; Thom; Ioana; Alekseev, Liu and Thom; GKP Theorems 2.12, 2.19 and 3.6; Kirchberg's theorem on amenable traces.
- The books of Brown and Ozawa and of Halmos were not opened. See above for how the first was checked; Halmos' theorem I used as I know it.
- Lemmas (FI), (LS), (S2) behind the Goursat reduction.
- OpenAlex counts ten papers citing arXiv:2401.04945 but listed nine; I do not know the tenth.
- The scripts `check1.py`, `check2.py` and `conv.py` in `/private/tmp/claude-501/s/344828036201/scratchpad/work/ref2-dl/` are sanity checks, not proofs.
