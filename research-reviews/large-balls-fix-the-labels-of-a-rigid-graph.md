VERDICT: correct
REVIEWER: ref-blindspot
PROVER: ga-recognize

One fresh reader (an agent, not peer review), 16 December 2026. The text below is the reader's own. All repairs named in it were adopted before landing; the second part is the check of the changed passages.

**Note by the prover, added later on 16 December 2026.** The reader was not told of earlier pages in this repository, because the prover had missed them: `rigid-graphs-are-limits-iff-their-group-is-sofic` has parts 1 to 3 in greater generality. Where the reader says that no earlier statement was found, this refers to the literature. The page was shortened in its claims after the reading; the numbering of parts below is that of the version that was read. No new mathematics was added.

## First reading

# B. Rigid Cayley graphs

## What I checked

**Lemma: correct.** A rooted automorphism of `B(o,r)` preserves smaller balls, so the diagonal limit is an automorphism of `X` fixing `o`.

**Bounding the degree: correct.** If the `(r+1)`-ball of `v` is right, all vertices in its `r`-ball have degree `Δ`, so no edge of that ball is removed.

**(a)-(f): correct.** With `s = ρ` and `R' = R(s+D) + D`:

- (a) and (b) need `R' >= R(s)` and `R' >= R(s+D)`; both hold since `R` is nondecreasing.
- In (c), `γB(o,s+D)` lies in `B(o,s+2D)`, inside the domain of `ψ` because `R(s+D) >= s+D`. The overlap map is a rooted automorphism of `B(o,R'-D)`, and `R'-D = R(s+D)` is exactly what the Lemma needs. `ψ_1 k` is defined on all of `B(o,R')`.
- In (d), `γγ'` is in `WW`, so `d(o,γγ'o) <= D`, and `ψγγ'` is defined on `B(o,s)`. The target vertex is good because `(z.γ).γ'` is defined.
- (e) uses injectivity of `ψ` on `B(o,R')`.
- (f) uses `d(o,γ^-1 o) = d(o,γo) <= D`.

**Section 3: correct.** The number of `z` with undefined image is at most `|K|(1+Δ)^D b_n`. The set where two steps fail is pulled back by an injective map, so it is still small. The order of multiplication and the final inverse are right.

**Parts 2 and 3: correct.** Corollary 1.3 and the remark "finite or uncountable" are in Leemann-de la Salle as quoted; their graphs are simple, with edges `g^-1 h` in `S`, as here. Timár's sentence on page 2 is reported correctly.

## Repairs

**B1 (plain words: too strong).** "So finite imitations of such a network are as good as coloured ones" is true if no symmetry fixes a point. If the stabilizer `K` is finite but not trivial, the proof labels the set `Z_n`, which has `|K|` points over each vertex, and not `Y_n` itself. Labels on `Y_n` can be impossible:

> *Example.* Let `A` be the image of `Γ(2)` in `PSL(2,Z)`, a free group of rank 2, and let `ε : A -> Z/2` be onto with a congruence subgroup as kernel. Let `Cay(A,S)` have automorphism group `A`, and let `X` be its Cartesian product with a triangle. `A` is torsion-free, so the triangle is not a factor of `Cay(A,S)`, and `Aut(X) = A x Sym(3)` is discrete. The group `G' = {(a,π) : sgn π = (-1)^ε(a)}` is simply transitive on the vertices. Its labels orient the triangle over `a` in a way that changes with `ε(a)`. Let `Y_n` be the product of the Cayley graph of `PSL(2,p)` with a triangle, `p` a large prime. Labels of `G'` at almost all places of `Y_n` would give a function `u : PSL(2,p) -> {1,-1}` with `u(qs) = (-1)^ε(s) u(q)` for almost all `q`. Then `u(q)(-1)^e` is an almost invariant function of mean 0 on `PSL(2,p) x Z/2`. These groups are quotients of `A` by congruence subgroups, so their Cayley graphs are expanders (Selberg). This is a contradiction.

Replace the last three sentences before "Every finitely generated group has ..." by:

> If the network is so irregular that only finitely many symmetries fix a point, then the colours can be found again, up to finitely many choices, by looking at a large enough neighbourhood of each point. This also works in a finite imitation of the network, at every place that looks right. If we replace each point of the imitation by one copy for each choice, we get a coloured imitation.

**B2 (Comparison: missing source).** The version with every place right goes back to de la Salle and Tessera. Add:

> For finite graphs in which every ball is right, the analogue of part 3 is Corollary K of M. de la Salle and R. Tessera, arXiv:1508.02247 (finitely presented groups with an element of infinite order: if all Cayley graphs have such finite models, the group is residually finite). With Corollary 1.3 of Leemann and de la Salle it holds for all finitely presented groups, as noted in the acknowledgments of Thom's paper.

**B3 (optional, same proof, sharper).** If `Aut(X)` has a compact open normal subgroup `C` and `X` is a limit of finite graphs, then `Aut(X)/C` is sofic. Use `Z` modulo `φ ~ φc`, `c` in `C`, and choose `s` so large that the pointwise stabilizer of `B(o,s)` lies in `C`. The case `C = 1` is part 1. For cluster graphs over a rigid graph it gives exactly the soficity of the quotient, so it fits with A.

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
