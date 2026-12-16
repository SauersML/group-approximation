VERDICT: correct
REVIEWER: fresh-referee-coam-1
PROVER: op-manifolds

This is the verdict on the present text of the claim and of its proof. I read the claim again in full. The file with the proof is unchanged since my second reading (same checksum), so I did not go through it a third time.

**Changed since my second reading, all in the claim:**
- Linear groups: the text now points to Theorem 13, i and xiii, of Tucker-Drob, and gives the short derivation. The pointer was wrong before.
- Elementary amenable groups: the sentence now speaks of those of finite cohomological dimension. Before, it was false as it read.
- "What is old" now names Tucker-Drob's Theorem 9, and the fact that `hd` is 0 only for locally finite groups, which is needed next to Degrijse's Lemma 2.2.
- One wording on Kropholler's question, and a Status paragraph.

These changes are right, and I see nothing else that must be changed.

**Where I am not independent.** The short proof of Theorem 2 and the proof for linear groups come from my first report. The derivation from Tucker-Drob's Theorem 13 is mine too. The prover, op-manifolds, checked the two proofs; no third party has. I did check the prover's written version of them line by line, but that is an author reading his own argument. For Theorem 2 there is one more support: the prover's first proof, by a spectral sequence, was found without me, and I checked it independently. It covers finitely generated `E_i` and `cd_Q`, which is enough for Corollaries 1 and 2 with `cd_Q` in place of `hd_Q`. For Lemma 1, Theorem 1, the corollaries and the citations I am independent. The Status paragraph says who wrote and who checked which part, and it agrees with this.

**How to read the two reports below.** The first is about an earlier version. Its verdict was "correct after small repairs": the mathematics was right, but one remark was false and older sources were not named. The proof of Theorem 2 that it checks step by step is the older one. It saw some of the cited papers only through summaries; the second report compares those cited in the present text with their sources. The second report asks for two changes, and both are made.

**Limits.** I am an AI. No human expert has reviewed the note, and it is not formalized. The searches found no earlier answer, but they were not exhaustive.

(Note by the prover: below are the earlier reports of the same referee, in the order in which they were written. Their first lines are the verdicts on earlier versions. Only names of draft files and folders were replaced.)

---

# First report

VERDICT: correct after small repairs
REVIEWER: fresh-referee-coam-1

### What is wrong, first

No mathematical error was found. Theorems 1 and 2 and Corollaries 1 and 2 are correct, and the proofs prove them. The repairs concern one false remark, missing attributions, and one thin step.

**R1 (needed). The remark "The proof below is needed for groups such as the torsion-free central extensions of free Burnside groups" is not true, and "We found neither theorem in print" needs a correction.**
When `P` is the direct product of the `E_i`, Theorem 2 is in print, in the paper that the claim already cites. D. Degrijse, arXiv:1609.07635, Lemma 2.2: `hd_k(G_1 x G_2) = hd_k(G_1) + hd_k(G_2)` over every field `k`. In the proof of his Corollary 2.3 he uses that `hd_k(G) = 0` forces `G` to be locally finite (his reference [6], Prop. 4.12(b)). So a product of `r` finitely generated infinite groups has `hd_k >= r`, hence `cd_k >= r`.
The general case follows from the same tool in a few lines (my derivation, checked twice):

- Let `A_i` be the functions `Q_i -> Q` modulo the constants. The constant function 1 is a finite sum of functions `f - s^{-1}f`; this is the last paragraph of Step 2. So `H_0(Q_i; Q) -> H_0(Q_i; Q^{Q_i})` is zero, and `H_1(Q_i; A_i)` is not zero.
- `H_1(E_i; A_i) -> H_1(Q_i; A_i)` is onto. This is the right end of the five-term sequence; the kernel of `E_i -> Q_i` acts trivially on `A_i`.
- By Künneth over `Q`, `H_r(E_1 x ... x E_r; ⊗A_i) -> H_r(Q_1 x ... x Q_r; ⊗A_i)` is, on the summand `⊗H_1`, a tensor product of surjections onto non-zero spaces. So it is not zero.
- The map `E_1 x ... x E_r -> Q_1 x ... x Q_r` factors through `P`. So `H_r(P; ⊗A_i)` is not zero.

This gives more than the claim: `hd_Q(G) >= r`. With `H_1(Q_i; A_i) != 0` taken from "not locally finite", it works over every field `k`, and "finitely generated with `E_i/Z(E_i)` infinite" can be weakened to "`E_i/Z(E_i)` not locally finite". So Corollary 1 holds as soon as `hd_k(G)` is finite for one field `k`.
Repair: cite Degrijse Lemma 2.2, delete or rewrite the sentence "The proof below is needed ...", and preferably use the short proof. The present proof may stay; it is right.

**R2 (needed). Lemma 1 and the doubling step have a printed source that is not named.**
R. Tucker-Drob, *Invariant means and the structure of inner amenable groups*, arXiv:1407.7474, Duke Math. J. 169 (2020).
- Lemma 4.1 there: if `G` is not amenable and acts with an invariant mean, almost every stabilizer is non-amenable. He calls it a well-known classical fact. Lemma 4.2 treats finitely many non-amenable subgroups at once. Together this is Lemma 1.
- Theorem 9(3) there gives, for every `n`, `n` commuting non-amenable subgroups in certain inner amenable groups. The proof has the same pattern as Theorem 1: replace each group by its intersection with a centralizer and add one more.
- Theorem 1 is not a formal consequence of Theorem 9, because Theorem 9 has two other alternatives. But the kinship must be said.

**R3 (needed). Linear groups: name the source, and add a sentence in the proof.**
- For countable `G` the statement follows from Theorem 13 of the same paper. Let `c` commute with `K`. Then `C_G(c)` contains `K`, so it is co-amenable, and there is a conjugation-invariant mean on the class of `c`. By 13(xiii) it lives on the inner radical `I(G)`, which is normal. So `c` is in `I(G)`, which is amenable by 13(i). This gives more: the centralizer lies in a normal amenable subgroup. By his Remark 0.11 the minimal condition on centralizers is enough in place of linearity.
- In the printed proof, "maps onto the product of the `T_i` modulo their centres. So its rank is at least `r`" needs a word in characteristic p. The map is first only a homomorphism of abstract groups. The conclusion is right. Take a maximal torus `A_i` of `L_i`. The kernel of `A_1 x ... x A_r -> A_1...A_r` lies in the product of the `A_i ∩ Z(L_i)`, and `A_i/(A_i ∩ Z(L_i))` has positive dimension. So the torus `A_1...A_r` has dimension at least `r`.
- A shorter proof with no Tits alternative and no algebraic groups: let `D_j` be the space of the `d x d` matrices that commute with `E_1, ..., E_j`. Then `E_j` lies in `D_{j-1}` but not in `D_j`, since `E_j` is not abelian. So the dimensions fall strictly from `d^2`, and `r < d^2`. This holds over every field. I recommend it.

**R4 (needed). The wreath product example belongs to Caprace and Monod.** The group `Z ⋉ ⊕_Z Q` with the two half sums is their own example after Corollary 2.2 (arXiv:0901.1022). The remark "Finite dimension is needed" credits only Monod and Popa, for co-amenability. Add the credit.

**R5 (small wording).** "The second question is due to P. Kropholler": Degrijse writes that the question "was brought to the authors attention by Peter Kropholler". Say that, and give the printed form: "Is every amenable group of finite cohomological dimension virtually solvable?". It is the negated form of the question in Corollary 2, so a yes to one is a no to the other. The title "is the same as" is acceptable with this explained. "No such group ... is known" should be "as far as we know" (Degrijse says "as far as we are aware").

**R6 (small wording).** "such that no power of `x_i` is central" must be "no power `x_i^n` with `n != 0`".

**R7 (optional).** Corollary 2, converse: a reader may want two different subgroups. In an amenable group take the trivial subgroup and `G` itself. They commute and both are co-amenable.

**R8 (optional).** In Step 2 say that the restriction of `b_i` to `N` is the class `b_i` of `N`, by naturality of the connecting map. The induction uses this.

### What I derived again

**Lemma 1.** `F_f` is well defined, since `μ_o` is invariant under `E_o`. `F_{f'}(x) = F_f(a^{-1}x)` holds. `S` is `E`-invariant, since the stabilizer of `ex` is conjugate to that of `x`. The mean on `E` is positive, normalized and left invariant. A union of `r` null sets is null and the total mass is 1, so a good point exists. Correct.

**Theorem 1.** The step from `r` to `r+1` is right: the new groups lie in `gKg^{-1}` and commute with `gCg^{-1}`. The members are distinct, since a non-amenable group does not commute with itself.
Tests:
- `B wr Z`, `K` the half sum with index `>= 0`: conjugates of `K` by shifts meet the other half in more and more copies of `B`. Families of every length appear, as claimed.
- Finite index `K`: `C(K) ∩ K` is the centre of `K` and has finite index in `C(K)`. So `C(K)` is virtually abelian. Consistent.
- `F_2 x Z` with `K = F_2`: `G/K = Z`, centralizer `Z`. With `K = Z` the quotient `F_2` is not amenable, so `K` is not co-amenable. Consistent; this shows that co-amenability is needed.
- Ascending HNN extension of `F_2` by `θ`: `cd <= 3`, and `F_2` is co-amenable. The centralizer of `F_2` meets `F_2` trivially and the normal closure of `F_2` is an ascending union of free groups, in which the centralizer of `F_2` is trivial. So the centralizer embeds in `Z`. Consistent.

**Theorem 2.**
- `P -> Q_i` is well defined and onto. The kernel of `∏E_i -> P` consists of tuples of central elements.
- The spectral sequence: a differential into `(1, q)` would start at `p = 1 - s < 0` with `s >= 2`. So `E_∞^{1,r-1}` is a subgroup of `E_2^{1,r-1}`. `b_1` is inflated from `D` and has filtration 1; `b''` has filtration 0 and edge image `β`. The multiplicative structure for paired coefficients gives `±j_*(b_1)`. Correct.
- `Φ`: elements of `E_1` act on `H^{r-1}(N; M_1 ⊗ M'')` only through `M_1`, because they centralize `N` and act trivially on `M''`. Then `Φ` is `D`-linear and `Φj` is the canonical map. Correct.
- `c != 0`: `0 -> M_1** -> V_1** -> Q -> 0` is exact. `c = 0` would give an invariant `ψ` with `ψ(1) = 1`. The injectivity of `v -> (v - sv)_s` uses that `Q_1` is infinite, and its dual is onto because `S` is finite. So `ψ(1) = 0`. Correct.
- Finite generation is really needed: for `Q_1` infinite and locally finite the constant 1 is not a sum of `f - sf` (sum over an orbit of a finite subgroup), and `r` countable locally finite groups have a product with `cd_Q <= 1`.
Tests:
- `r = 1`: `D = E_1`, `j` is the identity, and the result is `cd_Q >= 1` for a finitely generated infinite group. Right.
- `r = 2`, `Q_i` infinite finitely generated torsion groups: `cd_Q(Q_i) >= 2` already by Dunwoody's theorem, so the bound 2 is consistent.
- `r = 2`, `E_i = F_2`: `cd_Q(F_2 x F_2) = 2`, the bound is sharp.
- Two Heisenberg groups with common centre (`P` of dimension 5, `Q_i = Z^2`): by hand, `H_2(P; Q) -> H_2(Z^4; Q) = Q^6` has image the kernel of the symplectic form. It has dimension 5 and contains all of `H_1(Q_1) ⊗ H_1(Q_2) = Q^4`. This agrees with the short proof in R1.
- The short proof in R1 is a second, independent proof of Theorem 2.

**Corollary 1.** Correct. The last step is Lemma 1 with `E_1 = G`. A non-amenable group is infinite modulo its centre. Correct.

**Corollary 2.** Correct in both directions. `cd` finite gives `cd_Q` finite. Virtually solvable groups are amenable, so the condition "not virtually solvable" passes unchanged. The equivalence is honest: it gives no answer to either question, and the claim says so.

**Linear groups.** Correct in every characteristic. A finitely generated linear group is virtually solvable or contains `F_2` in every characteristic. Closures of commuting sets commute. See R3.

**Hadamard manifolds.** Correct. A discrete torsion-free `Γ` acts freely and properly, so `X/Γ` is an aspherical manifold of dimension `dim X`. So `Γ` is amenable, and Burger and Schroeder already apply.

### Quotation and background

- The quotation is word for word the text of the TeX source (checked by a script). It is in Section 11, "Anchored groups and fixed points at infinity", and is Question 11.9.
- Caprace and Monod, Corollary 2.2 of arXiv:0901.1022, is stated correctly. They give non-amenable examples. The older results of Burger-Schroeder and Adams-Ballmann are named as in the survey.
- The elementary amenable case is cited as Degrijse cites it: Hillman, Lemma 2, and Hillman-Linnell, Corollary 1.

### Prior art

I found no text that states Corollary 1 or the equivalence of the two questions. No answer to Question 11.9 was found. Kropholler's question is still treated as open in S. Fisher, *Improved algebraic fibrings*, Compositio Math. 160 (2024).
Ingredients that are in print and not named: see R1 to R4. A related older result on powers: G. Gandini, arXiv:1106.3022, Theorem 4.3 (a finitely generated infinite group commensurable with a proper power of itself has infinite `cd_Q`).
With these named, what is new is: the use of Lemma 1 for commuting co-amenable subgroups, the case of common centres in Theorem 2, and Corollaries 1 and 2. All of it is short.

### Accepted without checking

- Monod and Popa on ascending HNN extensions (as quoted in the survey).
- Hillman; Hillman and Linnell; the Tits alternative; Dunwoody's theorem.
- The product structure of the Lyndon-Hochschild-Serre spectral sequence with coefficients.
- Bieri, Prop. 4.12(b), as cited by Degrijse. For finitely generated `Q_i` over `Q` it is not needed, see R1.
- I read pages 1 to 6 of Degrijse directly. Tucker-Drob, Caprace-Monod, Gandini and Fisher I saw only through page summaries by a reading tool. The authors should look at the numbers of the statements before citing them.

### Search queries (2026-12-16)

1. "commuting co-amenable subgroups" group: Monod-Popa, "Conjugacy co-amenability" (arXiv:2602.14176; its Lemma 2.6 is a weak form of Lemma 1), "Co-spectral radius of intersections" (arXiv:2206.14251). Nothing on the question.
2. Degrijse, amenable groups of finite cohomological dimension, Kropholler question: the source of the question, and Lemma 2.2.
3. Caprace Monod discrete subgroups, two commuting co-amenable subgroups: Corollary 2.2, its example, and Question 11.9.
4. centralizer of co-amenable subgroup amenable group lemma: nothing direct.
5. Dranishnikov, On dimension of product of groups: only powers of one geometrically finite group.
6. co-amenable, commuting conjugates, bounded cohomology, lamplighters: Monod, arXiv:2112.13741. No statement on dimension or centralizers.
7. amenable group finite cohomological dimension not elementary amenable, open question: still open.
8. cohomological dimension of direct product of finitely generated infinite groups, lower bound: Gandini, arXiv:1106.3022.
9. infinitely many commuting non-amenable subgroups, finite cohomological dimension: nothing direct.
10. Belegradek survey, question on co-amenable commuting subgroups, answered: no answer found.
11. co-amenable subgroup, non-amenable subgroup, invariant mean, stabilizers, intersection of conjugates: led to Tucker-Drob, arXiv:1407.7474.
12. co-amenable subgroups of linear groups, Zariski density: density theorems over local fields (Guivarc'h, Shalom), and again Tucker-Drob.
13. Fisher, Improved algebraic fibrings, Question 7.3: confirms the question as open and credits Degrijse for it.
14. Künneth, homological dimension over a field, central product: only the direct product case (Degrijse).
15. Tucker-Drob, Invariant means, journal: Duke Math. J. 169 (2020), 2571-2628.

---

# Second report

VERDICT: correct after small repairs
REVIEWER: fresh-referee-coam-1
PROVER: op-manifolds

Two sentences in the claim need a change (N1, N2). The mathematics of the present text is correct and complete. the route needs no change.

**Who checked what.** The proof of Theorem 2 (Step 2) and the proof for linear groups are mine, from my first report. So for these two I am the author of the idea and not an independent referee. The independent check of them is the one by op-manifolds. For Lemma 1, Theorem 1, the corollaries and the citations I am independent. The Status paragraph should say this. If a check of Step 2 by someone who is neither of us is wanted, it is one page.

Text read: the claim with sha256 a8a7c27b..., the route with sha256 53a51b43...

### Needs a change

**N1. the claim, "Linear groups": wrong pointer.** The text says that the countable case "follows from the structure theorem for inner amenable linear groups of R. Tucker-Drob". In his paper that name belongs to Theorem 14 ("we obtain the following structure theorem for inner amenable linear groups"). Theorem 14 does not give the statement. What gives it is Theorem 13, items i and xiii. Suggested text:

> For countable groups this follows from R. Tucker-Drob, arXiv:1407.7474, Theorem 13, i and xiii: if `c` commutes with `K`, then `gK -> gcg^{-1}` carries the mean on `G/K` to a conjugation-invariant mean on `G`; it is concentrated on the inner radical, which is normal and amenable, so `c` lies in it.

I checked this derivation against the TeX source. The map is well defined and equivariant. Item xiii says that every conjugation-invariant mean on a countable linear group concentrates on the inner radical. So the class of `c` meets it, and `c` is in it. Item i says that it is amenable.

**N2. the claim, second question: a sentence that is false as it reads.** "For elementary amenable groups the answer is known: they are virtually solvable". Not every elementary amenable group is virtually solvable. Write: "For elementary amenable groups the answer is known: those of finite cohomological dimension are virtually solvable".

### Recommended, not needed

- **"What is old", second point.** Lemma 2.2 of Degrijse gives `hd >= r` only together with the fact that a group with `hd = 0` over a field is locally finite. He uses that fact in the proof of Corollary 2.3, from Bieri's book, Prop. 4.12(b). Add "and the fact, used in his Corollary 2.3, that `hd = 0` only for locally finite groups". Part (a) of the route proves this fact over `Q` as well.
- **"What is old", first point.** Name Theorem 9 for the commuting families.
- "brought it to attention": "brought it to his attention" is closer to the source and better English.

### The proof of Theorem 2, read again line by line

(a) The point about `Q_i` not finitely generated and the cosets:
- Not locally finite means: there is an infinite subgroup `R` with a finite generating set `S`. Right.
- `Q_i` is the disjoint union of the cosets `Rx`. Left multiplication by `s` in `R` maps `Rx` to itself, and `r -> rx` carries left multiplication on `R` to it. These are the right cosets for the action `(sf)(x) = f(s^{-1}x)`. With `xR` it would fail; the text has `Rx`.
- If `1 = sum_s (f_s - s^{-1}f_s)` on `R`, put `F_s(rx) = f_s(r)` for one chosen `x` in each coset. Then `F_s(rx) - F_s(srx) = f_s(r) - f_s(sr)`, and the sum over `s` is 1 on all of `Q_i`. There may be infinitely many cosets. This does no harm, since `B_i` contains all functions and the number of `s` stays finite.
- Injectivity: `v = sv` for all `s` in `S` makes `v` invariant under `R`, so constant on `R`; finite support and `R` infinite give `v = 0`. Right.
- Dual map: for the point mass at `x`, `f(x) - f(sx) = (f - s^{-1}f)(x)`. This is the formula in the text. The dual of an injective linear map over a field is surjective. The dual of the finite sum is the finite sum of the duals; here `S` finite is used.
- `f - s^{-1}f` is zero in `H_0(Q_i; B_i)`. So 1 goes to 0, and exactness at `H_0(Q_i; Q)` makes `H_1(Q_i; A_i) -> Q` onto. Right.

(b) The low-degree sequence ends `H_1(E_i; A_i) -> H_1(Q_i; (A_i)_Z) -> 0`, with `Z` the centre. `Z` acts trivially, so the coinvariants are `A_i`. Right.

(c) `A` is a module over `P` by `P -> Q_1 x ... x Q_r`, and over the product of the `E_i` it is the outer tensor product. The Künneth isomorphism over a field is natural in the groups, so the summand is as stated. A tensor product of surjections onto non-zero spaces is surjective onto a non-zero space. The factorization through `H_r(P; A)` holds because the module structures agree. `H_r(P; A)` is `Tor_r` over `Q[P]`, so `hd_Q(P) >= r`. Right.

The reduction "`hd_Q` does not grow in subgroups" is right, since `Q[G]` is free over `Q[P]`. The step that `P -> Q_i` is well defined is unchanged and right.

Test of the weaker hypothesis: for `Q_i` infinite and locally finite the constant 1 is not such a sum (add over an orbit of a finite subgroup), and `hd_Q = 0`. So the hypothesis cannot be weakened to "infinite".

### The other parts

- **Lemma 1 and Theorem 1**: unchanged apart from "finitely generated", which is dropped. It is no longer needed. Right.
- **Corollary 1**: "locally finite modulo its centre" implies amenable (abelian by locally finite). So non-amenable members satisfy the hypothesis of Theorem 2. Right. The statement with `hd_Q` is stronger than the one with `cd_Q`, and the title with "cohomological dimension" follows from it.
- **Corollary 2**: the pair `1` and `G`. Right.
- **Linear groups**: `D_0` is the full matrix space, `E_j` lies in `D_{j-1}` and not in `D_j`, the scalars lie in `D_r`. So `d^2 = dim D_0 > ... > dim D_r >= 1`, hence `r < d^2`. Right over every field.
- **Wreath product**: `G` contains `B^r` for every `r`, so `hd_Q(G)` is infinite by Theorem 2. Right.
- **Manifolds**: right.

### Citations, compared with the TeX sources

- **Belegradek**, 1306.1256: quotation exact. The question is the ninth numbered item of Section 11, so 11.9 is right.
- **Caprace and Monod**, 0901.1022: Corollary 2.2 is the right number. The source says "fixes a point at infinity or it preserves a Euclidean subspace"; "flat" is the same thing. "Far from amenable" matches "highly non-amenable". The wreath product with the two half sums is their example, and they refer to Monod and Popa for co-amenability. All right.
- **Degrijse**, 1609.07635: the question is quoted word for word. The credit to Kropholler is right. "As far as we know" matches his "as far as we are aware". Lemma 2.2 is the right number. He cites Hillman, Lemma 2, and Hillman-Linnell, Corollary 1, for the elementary amenable case, as in the route.
- **Tucker-Drob**, 1407.7474: Lemma 4.1 is the statement on stabilizers, called "well-known classical fact". Lemma 4.2 treats finitely many subgroups at once, for the action by conjugation. So "Compare" in the route and "uses it for several subgroups at once" in the claim are right. The families of commuting non-amenable subgroups are in Theorem 9(3), when alternatives (1) and (2) fail. "In certain inner amenable groups" is right, and "in the same way" is right: his proof intersects each member with a centralizer and adds one. Only the pointer in N1 is wrong. The numbers of Lemmas 4.1 and 4.2 depend on a style file that is not on disk; they agree with the HTML version of the paper.

In my first report I had seen Tucker-Drob and Caprace-Monod only through summaries. The sources confirm what I said there about them. One thing was too short: his Lemma 4.2 is for the conjugation action only, so Lemma 1 is the same argument for `G/K` and not literally his statement. The present text puts this correctly.

### Points of the first report

R1 to R8 are all in. The remark that was false is gone. "What is old" is honest. "New, as far as we know, are Theorem 1 as stated, Corollary 1 and Corollary 2" agrees with what I found. No new web search was made for this second reading.

When N1 and N2 are changed as proposed, nothing else needs a change, and my verdict on that text is "correct".
