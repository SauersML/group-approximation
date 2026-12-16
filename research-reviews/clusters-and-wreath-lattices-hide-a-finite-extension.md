VERDICT: correct
REVIEWER: ref-blindspot
PROVER: ga-recognize

One fresh reader (an agent, not peer review), 16 December 2026. The text below is the reader's own. All repairs named in it were adopted before landing; the second part is the check of the changed passages.

**Note by the prover, added later on 16 December 2026.** The reader was not told of earlier pages in this repository, because the prover had missed them: `soficity-not-visible-in-unlabelled-cayley-graphs` has the pair, the common graph, the answer to Timár's question and the two lattices, and `notes/new-branches/two-floor-plans.md` says that Conjecture 7.4 fails. Where the reader says that no earlier statement was found, this refers to the literature. The page was shortened in its claims after the reading; the numbering of parts below is that of the version that was read. No new mathematics was added.

## First reading

# A. One Cayley graph for a sofic and a nonsofic group

## What I checked

**Section 1: correct.** For different `x, y`, `x^-1 y` is in `T` iff `p(x)^-1 p(y)` is in `S ∪ {1}`. Any bijections of the fibres with `F` give the isomorphism. `T` is symmetric, omits 1 and generates. The extension need not be central or split.

**Section 2: correct.** Radius `2r+1` is what is needed: `2r` for injectivity, one more for joined images. The image of a ball is the ball in the quotient. For `r >= 1` balls in the cluster graph are (ball) x `F`.

**Section 3: correct.** I recomputed `f_e(x) f_e'(p(e)^-1 x) = f_(ee')(x)` with the printed action and product. The values lie in `F`, and `j` is injective. `L ∩ K` has order `|F|`, `H = LK`, and both covolumes are `vol(K)/|F|`. `H` is unimodular, and second countable because `G` is countable and `K` is metrizable.

**Timár's Question 2: really answered.** The quotation is exact. His "approximable" is convergence in the sense of the page, his "Cayley graph" is the diagram with labels and directions forgotten, and his "sofic" is the usual notion. If one worries about double edges in his convention, take one generator from each pair `t, t^-1` in `T`; the underlying graph is then exactly `Cay(E,T)`.

**Conjecture 7.4: really contradicted as printed.** It asks only for a locally compact second countable group, a uniform lattice, a normal subgroup and a nonsofic quotient. It has no condition on the centralizer; that is only in Proposition 3.1, where it fails here because `C_H(1) = H`. "Co-sofic" means approximable by IRSs supported on lattices, and `μ_n` is his `μ_(D_n)`. The convergence is right: `h` can be taken in `K`, `L_0 ∩ K^-1 C K` is finite, the `D_n` decrease to 1, so `hD_nh^-1 ∩ C` is in `{1}` for all `h` in `K` at once. His remark on one residually finite uniform lattice is reported correctly.

**Thom's Remark: quoted correctly** (`g >= 5`, every `m >= 3`; 15 December 2026, v1).

**Section 6: correct.** `2Z` has nontrivial image in `Z/m` for `m >= 3`; it is finite and lies in every subgroup of finite index. Malcev and Selberg are used properly.

## Repairs

**A1 (recommended: less depends on the Remark).** Parts 4-6 follow for all but finitely many `m` from Corollary C alone. Add after "Trust":

> Corollary C alone already gives parts 4 to 6 for all but finitely many `m`. Suppose that `E_g/mZ` is sofic for infinitely many `m`. The intersection of these `mZ` is 0, so `E_g` embeds in the product of the sofic groups `E_g/mZ`, and it is sofic. This contradicts Corollary C.

**A2 (sources for part 1 and for the smaller genus).** The cluster lemma is known for central extensions by a group of order 2: S. Thomas, "On groups with isomorphic Cayley graphs" (manuscript on his Rutgers page), Lemma 3.2. The generating set "full preimage plus kernel" is also in C. Bodart, arXiv:2507.13203, Lemma 4.5. Add to "What we searched", or to a new "Comparison":

> Part 1 for central extensions by a group of order 2 is Lemma 3.2 in S. Thomas, *On groups with isomorphic Cayley graphs*. That residual finiteness and linearity are not visible in a bare Cayley graph was known before: some Burger-Mozes groups and a product of two free groups have the product of two regular trees as Cayley graph (see Timár, page 2). New here, as far as we know, are parts 4 to 6.

**A3 (after "So none of these three properties can be seen in finite pictures without labels").** Add: "For residual finiteness and linearity there are simpler pairs, see the table in the note." (The pair is in D5.)

**Literature.** I also searched for parts 4-6 and found no earlier statement. Thom's paper does not draw the conclusion.

# What I did not check

- The papers of Thom, Deligne, and Leemann and de la Salle were taken as given, as asked.
- Not opened: Erschler 2004, the MathOverflow question, Dogon's announced paper, Gruenberg 1957. The definition in arXiv:2303.04843 and the theorem of Shalom and Tao were seen only in search results.
- "Not found before" for A (parts 4 to 6), B and C (part 3) rests on a handful of web searches, not on MathSciNet or zbMATH.

## Second reading, changed passages

- **1. Compact open normal subgroup (B, Section 5 and part 4): correct.** One step in the injectivity needs a reason (R1), one parenthesis must cover `W ∪ WW` (R2). The claim `Aut(X)/C = Sp(2g,Z)` is right; add the reason (R3).
- **2. Solvable groups (new claim, Section 7): correct.** Radius `2k` is the right choice. Three small additions (R4-R6).
- **3. The note: correct.** Three small wording repairs (R7-R9).
- **4. Claim A, "Trust" and "Known before": correct after R10.** The description of Thomas's Lemma 3.2 is too general. That mistake was in my own suggested text (A2 of the first verdict).

Only the new or changed passages were read this time.

---

## 1. Section 5 and part 4

**Choice of `s`: correct.** The `U_s` are compact, decrease to 1, and `C` is open, so some `U_s` lies in `C`. The Lemma holds for each `s`; `k` is unique up to `U_s` on the right.

**(b'): correct.** `ψ^-1 ψ'` is a rooted automorphism of `B(o,R')` and `R' >= R(s+D)`, so it is some `k` on `B(o,s+D)`, and `k` is trivial on `B(o,s)`.

**(c) modulo `U_s`: correct.** The old proof gives an extension `ψ''` equal to `ψγ` on `B(o,s+D)`. Any other extension is `ψ''u = ψγu` there, since `u` maps `B(o,s+D)` to itself. The statement holds for every `γ` with `d(o,γo) <= D`, not only for `γ` in `W`. This is used below.

**Classes: correct.** `C` lies in `CWC`, so `d(o,co) <= D`, and all points of `[z]` are over good vertices. Independence of `ψ`, `[z'] = [z]`, and the size `[C:U_s]` are right. Two classes with a common element are equal.

**Well-defined modulo `C`: correct.** `ψ` is evaluated on `cuγB(o,s)`, and `cuγ` is in `CWC` or `CWWC`; this is where the larger `D` is needed. For products: a representative of `[z].γ` in `Z°` has an extension `ψγcu` on `B(o,s+D)`, and `ψγcuγ' = ψγγ'(γ'^-1 cuγ')` on `B(o,s)`, with `γcuγ'` in `CWWC`. So `D` is large enough here too. Radius `3D` in `Z°` suffices: `D` for each of two steps and `D` for the class.

**Free: correct.** `c^-1 γ` is in `U_s`, which lies in `C`.

**Injective: correct, but the first step needs a reason.** By definition of the classes, `ψ_2 γ = ψ_1 γ c` holds first only on `B(o,s)`. It extends to `B(o,s+D)` as follows.

> **R1.** Replace "If `[z_1].γ = [z_2].γ`, then `ψ_2 γ = ψ_1 γ c` on `B(o,s+D)` for some `c` in `C`;" by: "If `[z_1].γ = [z_2].γ`, then `ψ_2 γ = ψ_1 γ c` on `B(o,s)` for some `c` in `C`. Both sides define the same element of `Z`. By the statement after (b'), applied to `ψ_2` and `γ` and to `ψ_1` and `γ c`, each extension of this element agrees on `B(o,s+D)` with `ψ_2 γ u` and with `ψ_1 γ c u'`, where `u, u'` are in `U_s`. So after a change of `c` we have `ψ_2 γ = ψ_1 γ c` on `B(o,s+D)`;"

**Counting: correct.** `|Z| = [K:U_s](|Y_n| - b_n)`. At most `[K:U_s](1+Δ)^(3D) b_n` elements are not in `Z°`. If `[z].γ` is not in `P`, then `(ψ(γo), ψγ)` is not in `Z°`, so `y` is at distance at most `4D` from a vertex that is not good. Also `|P| >= |Z°|/[C:U_s]`.

> **R2.** In the parenthesis "(If `γ` and `γ_1` in `W` have the same image ...)" write "in `W ∪ WW`". The product `γγ'` can have the same image as an element of `W`, and the permutations must be chosen once for each element of `Γ/C`.

**Last paragraph: correct.** `G` is discrete and `C` compact and normal, so `G ∩ C` is a finite normal subgroup of `G`.

**`Aut(X)/C` for the cluster graph over a rigid graph: correct.** The reason is not on the page.

> **R3.** After "the quotient `Aut(X)/C` is `Sp(2g,Z)`" add: "(In a rigid infinite graph no two vertices have the same closed neighbourhood, since exchanging them would be a symmetry that fixes the other points. So the clusters are exactly the classes of vertices of `X` with equal closed neighbourhood, each automorphism permutes them, `C` is the product of the symmetric groups of the clusters, and `Aut(X)/C` is the automorphism group of the rigid graph.)"

`Sp(2g,Z)` is not virtually abelian, so the rigid graph exists. The warning paragraph and the new plain words are right.

---

## 2. The solvable groups

**Part 3, new wording: correct.** The deleted edges do not depend on `σ`.

**Section 7: correct.**

- `Q` is connected with at most `k` points, so it lies in `B(y,k-1)`. For `v` in `Q` and `r <= k`, paths of length `r` from `v` or from `ψ(v)` stay inside the balls of radius `2k-1`, where `ψ` is an isomorphism of induced graphs. So your radius `2k` closes the point that my sketch left open.
- Pieces without a right vertex consist of wrong vertices. Their proportion tends to 0 for fixed `k`.
- The count `2ε(1+Δ)^r |Y_n|` is right.

> **R4.** After "we may assume that the degrees are at most `Δ`" add: "(the edges removed for this are `o(|Y_n|)` in number, because the degrees are bounded and almost all vertices have the right degree; we count them as deleted)".

> **R5.** Replace "The point mass at `X` is hyperfinite because `X` is amenable" by "The point mass at `X` is hyperfinite in Schramm's sense because `X` is amenable (Ornstein and Weiss; for transitive graphs Benjamini, Lyons, Peres and Schramm, *Group-invariant percolation on graphs*, 1999)". And at the end: "Letting `ε` tend to 0 and `k` to infinity slowly with `n`".

(The two references in R5 are from memory.)

**"Known before": correct.** The numbers in Bodart and Thomas agree with what I read there.

> **R6.** Bodart credits these groups to two sources. After "(MathOverflow, question 394830" add "; see also F. Fournier-Facio and A. Genevois, Proc. AMS 151 (2023), 5097-5109, to which Bodart credits that they form a continuum of non-isomorphic groups with a common Cayley graph".

---

## 3. The note

**Table: correct.** The definition of "no single stage decides" makes the entries true. The rows "residually finite", "linear", "virtually torsion-free", "sofic", "hyperlinear" and "amenable" are right as worded.

> **R7.** In the row "virtually nilpotent" write: "one side only: a ball of radius `R` with at most `R^d` points proves it as soon as `R > exp(exp(C d^C))`, with an absolute constant `C` (Shalom and Tao, arXiv:0910.4148); the opposite is not decided by any fixed radius". The present sentence uses `R` before it is introduced and does not say what `C` is.

**L2-Betti paragraph: correct.**

- `r` exists because `G` is finitely presented.
- The trace over `G` of an operator on the edges is the sum over orbits with weight 1/(order of the stabilizer). This equals the sum at one vertex with weight one half for edges of the graph and weight 1 for cone edges, because `G` is simply transitive on the vertices of `X`.
- Edges that are turned around only bring in a sign character of the stabilizer; the dimensions stay the same.
- The norms of `M` are bounded, so convergence of the moments gives weak convergence, and the limit measure is the one of `M` on `C(X)`. Then Elek's Theorem 2 applies.
- Both test values are right.

> **R8.** Write "Theorem 2 and Proposition 5.1" in place of "Theorem 2 and the proof of Lemma 6.1". Proposition 5.1 contains the bound and the integrality that Theorem 2 needs.

**Question 1: correct.** If a compact normal subgroup has a discrete quotient, it is open, so part 4 applies to every Cayley graph of the group.

> **R9.** Write "as soon as there is a finitely generated nonsofic group that has no finite normal subgroup other than 1".

**Question 2: correct.**

---

## 4. Claim A

**"Trust": correct.** The set of `m` with `E_g/mZ` sofic must be finite, since otherwise the intersection of these `mZ` is 0.

**"Known before": one sentence too general.** Thomas states Lemma 3.2 only for `Z wr Z` and a rigid graph of it. His Remark 4.1 says the same for a group of order 5 and one other base group.

> **R10.** Replace "Part 1 for central extensions by a group of order 2 is Lemma 3.2 in S. Thomas, *On groups with isomorphic Cayley graphs* (manuscript)" by: "Part 1 for central extensions of `Z wr Z` by a group of order 2 is contained in Lemma 3.2 of S. Thomas, *On groups with isomorphic Cayley graphs* (manuscript), and his argument is general".

The sentence on Timár, page 2, is right: the Burger-Mozes groups there are simple, and a product of two free groups has the same graph and is residually finite.
