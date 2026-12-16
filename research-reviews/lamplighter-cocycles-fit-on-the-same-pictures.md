VERDICT: correct
REVIEWER: ref-blindspot
PROVER: ga-recognize

One fresh reader (an agent, not peer review), 16 December 2026. The text below is the reader's own. All repairs named in it were adopted before landing; the second part is the check of the changed passages.

## First reading

# C. Continuum many solvable groups

## What I checked

**Sections 1 and 2: correct.** `β` is bilinear and shift invariant, `[a_i,a_j] = z^σ(|i-j|)`, and the normal form gives the isomorphism with `P`. `T_σ` has 7 elements and is the full preimage without 1.

**Section 3: correct.** `|Y_n| = 2n 2^n`; `2^n` pairs times 4 edges is `2|Y_n|/n`. The kernel argument is right. The cut graph is the subgraph of `X` induced on `A_n x {0,1}`. For `r <= p <= n-1-r` the ball stays inside, so the labels are right except at `2r` of `n` positions. The same edges are cut for all `σ`.

**Section 4: correct.** For a fixed countable `P` the triple of images determines `σ`, so each class contains countably many `σ`. The cardinality argument is right.

**Section 5: correct, both directions.** In particular `b_i^2 = [a_i,a_(i+n)] = z^σ(n) = 1` by periodicity; the images of the `b_i` in `V` are independent, so `z` is not in `N`; and `z` survives modulo `<t^q>`.

**Section 6: correct.** The quotation of Dioubina's Remark 1 is right.

## Repairs

**C1 (obligatory: earlier sources).** The groups `E_σ` are the groups `G_I` of A. Genevois, with `I = {i : σ(i) = 1}`. They are studied in C. Bodart, "On finite extensions of lamplighter groups", arXiv:2507.13203v2 (2025):

| here | there |
|---|---|
| part 1 | Proposition 1.1 |
| part 2 | text after Theorem 2, and Proposition 3.2, with the generators `a, az, t, tz`; credited to Genevois |
| part 4 | stronger: `G_I ≅ G_J` only for `I = J` (Section 5.3, Proposition 5.5; credited to Genevois and to Fournier-Facio and Genevois) |
| part 5 | Proposition 5.1, for all base groups `H` |
| part 6 | Theorem 1.4 |

Also S. Thomas, "On groups with isomorphic Cayley graphs": Lemma 3.2 and Theorem 3.3 (credited to Erschler 2004, Section 3) give continuum many central extensions of `Z wr Z` by a group of order 2 with one common Cayley graph. These are solvable too. So the sentence that searches "gave no earlier statement" has to go. I could not open Erschler's article or Genevois' MathOverflow question 394830; I rely on Bodart and Thomas for them.

Replace the whole paragraph "Comparison" by:

> **Known before.** The groups `E_σ` were introduced by A. Genevois (MathOverflow, question 394830; see also F. Fournier-Facio and A. Genevois, Proc. AMS 151 (2023), 5097-5109). Parts 1, 2, 4, 5 and 6 are in C. Bodart, *On finite extensions of lamplighter groups*, arXiv:2507.13203v2: Proposition 1.1, the text after Theorem 2 with Proposition 3.2, Proposition 5.5 (there even: different `σ` give non-isomorphic groups), Proposition 5.1 and Theorem 1.4. That continuum many solvable groups, central extensions of `Z wr Z` by a group of order 2, have one common Cayley graph is also in S. Thomas, *On groups with isomorphic Cayley graphs*, Lemma 3.2 and Theorem 3.3, where the family of groups is credited to A. Erschler (J. Algebra 272 (2004), Section 3). The construction goes back to P. Hall (1954). That `A wr Z` and `B wr Z` with `|A| = |B|` have a common Cayley graph is Remark 1 in A. Dioubina, arXiv:math/9911099. We give short proofs to be self-contained. We know of no earlier source for part 3, the common finite pictures that carry the labels of all these groups.

The title should put part 3 first, for example: "One sequence of finite graphs carries, after a vanishing proportion of edges is cut, the labels of continuum many solvable groups with a common Cayley graph (the groups are due to Genevois)".

**C2 ("neither residual finiteness ... even for solvable groups").** For residual finiteness this already follows from Dioubina's Remark 1 in one line; see D5.

**C3 (optional: part 3 is a case of a general fact).** The paragraph "Why the labels fit here" can be made a statement with proof:

> Let `X` be an amenable Cayley graph and let `Y_n` be **any** finite graphs of bounded degree that converge to `X`. For every group `G` with the Cayley graph `X` one can delete `o(|Y_n|)` edges of `Y_n` and label the others such that almost all balls are labelled balls of `G`. *Proof.* By Schramm's theorem one can cut `Y_n` into pieces with at most `k` points by deleting `ε|Y_n|` edges. Let `k` grow and `ε` tend to 0 so slowly that also `k` times the proportion of vertices with a wrong ball of radius `k` tends to 0. Then almost all points lie in pieces that are copies of subsets of `X`. Take the labels from there. A point whose ball of radius `r` meets no deleted edge has the right labelled ball, and the others are at most `2ε(1+Δ)^r|Y_n|`.

## First reading of the note with the table

# D. The note

## Rows that are true as worded

Growth function; ends; finitely presented; hyperbolic and virtually free; torsion-free; first Betti number; free; virtually solvable; residually finite; linear and virtually torsion-free; decidable word problem. Schramm Theorem 1.1, Elek Lemma 6.1, Elek-Szabó Proposition 6.1(a), Dioubina Remark 1 and Leemann-de la Salle Theorem 1.1 say what is claimed. "`Aut(X) = G` implies that `G` is the only group with the graph `X`" is right. "Only finitely many choices are lost" is right for the group: the candidates have index `|K|` in the finitely generated group `Aut(X)`.

## Repairs

**D1 (false as worded).** "If they form a finite group, only finitely many choices are lost, and the labels can be found again." On the pictures themselves this can fail; see the example in B1. Replace by:

> If they form a finite group, only finitely many groups have this graph, and the labels can be found again after each point of the picture is replaced by finitely many copies, one for each symmetry that fixes a point.

**D2 (row "sofic").** By the page's own definition the entry is "only for covers": if the pictures are graphs of finite quotients of `G` that converge to `X`, then `G` is residually finite, hence sofic. Replace "**no** (rests on Thom's preprint)" by "**only for covers** (rests on Thom's preprint)".

**D3 (row "hyperlinear", and Question 2: out of date).** Thom's paper (section "Work in preparation", page 11) announces a theorem of A. Dogon (reference [21] there, in preparation): Deligne's extension `E_8` of `Sp(16,Z)` is not hyperlinear. The argument of A1 then gives a blind spot, since hyperlinear groups are closed under products and subgroups. Split the row:

> | hyperlinear | **only for covers**, if a theorem announced by A. Dogon holds | | `E_8` is then not hyperlinear. It embeds in the product of the groups `E_8/mZ` over any infinite set of `m`, so `E_8/mZ` is not hyperlinear for all but finitely many `m`. It has a common Cayley graph with `Sp(16,Z) x Z/m` |
> | surjunctive | not known | | a blind spot would follow if one of Deligne's finite extensions failed to be surjunctive |

Question 2 becomes: "Is surjunctivity visible in bare pictures? For hyperlinearity the answer is no if Dogon's announced theorem holds."

**D4 (first L2-Betti number: conclusion true, argument incomplete).** Missing are: the degrees of `Y_n` must be bounded (Elek's lemma needs it); a generator of order 2 gives two edges in the presentation complex but one edge in `X`; `b(Y)` fills **all** short cycles, not only the relators; and cones over cycles can have nontrivial stabilizers in `G`. None of this changes the number. The detour through a sofic group is not needed either. Replace from "If `Y_n` converges to `X`, then `C(Y_n)` converges too" to "if a sofic group has the same graph" by:

> Let the degrees of the `Y_n` be bounded and let `Y_n` converge to `X`. Let `C(X)` be made from `X` in the same way. It is simply connected, and `G` acts on it with finite stabilizers and finitely many orbits of cells. (An edge that belongs to a generator of order 2 is turned around by an element of order 2, and a cone point can be fixed by a finite group.) Since the stabilizers are finite, the first L2-Betti number of this action is that of `G` (see Lück's book on L2-invariants, Section 6.5). Let `Δ` be the combinatorial Laplacian on the edges of these complexes. The normalized traces of the powers of `Δ` on `C(Y_n)` converge to the traces, over `G`, of the powers of `Δ` on `C(X)`: both are averages over what is seen near one vertex, where an edge of the graph counts one half at each end and a cone edge counts fully at its end in the graph. The matrices are integral, so by Elek, arXiv:0907.5302, Theorem 2 and Proposition 5.1, the masses at 0 converge as well. So `b(Y_n)/|Y_n|` tends to the first L2-Betti number of `G`, whether `G` is sofic or not.

(The reference to Lück's book is from memory; please check the section number.) If the present text is kept instead, add after "Proposition 6.1(a)": "(completed by zeros to a square matrix; for a generator `s` of order 2 the relator `s^2` identifies the two edges between `g` and `gs`; every cycle of length at most `r` in `X` has a filling by relators of bounded size, and the same filling exists in `Y_n` at almost all places, so filling all short cycles instead of the relators changes the dimension by `o(|Y_n|)`)". Test cases: line, 0; 4-regular tree, 1, for both `F_2` and the free product of four groups of order 2.

**D5 (row "residually finite": simpler and older pairs).** Add to the reason:

> Simplest: `A wr Z` and `B wr Z` with `|A| = |B|`, `A` abelian, `B` not abelian. The first is residually finite. The second is not: in a finite quotient in which `t` has order `n`, a lamp `b` at 0 commutes with a lamp `c` at `n`, which has the same image as `c` at 0, so `[b,c]` dies (Gruenberg 1957). For `|A| = |B| = 6` both groups are solvable.

With `A = (Z/2)^3` and `B` dihedral of order 8 the same pair serves the row "linear over a field": `A wr Z` embeds in `GL(4, F_2(x))`, and `B wr Z` is not residually finite, so it is not linear. In the row "decidable word problem" credit Genevois and Bodart (C1).

**D6 (column "at a finite stage").** State what the phrase means, and correct two cells.

- Under the table: "'No single stage decides' means: for every `r` there are two infinite groups with different answers whose Cayley graphs have the same balls of radius `r`." With this meaning the entries are true. For ends, virtually nilpotent, hyperbolic and virtually free compare the free group `F` with `F/[N,N]`, `N` of finite index and without short elements; for finitely presented compare the lamplighter group with its truncated presentations.
- *Virtually nilpotent*, replace the cell by: "one side only: if `G` is virtually nilpotent, one large ball proves it, since a single radius `R > exp(exp(C d^C))` with at most `R^d` points in the ball suffices (Shalom and Tao, arXiv:0910.4148); the opposite is not decided by any fixed radius".
- *Amenable*, replace the cell by: "for each `δ` and `k`: if `Y_n` can be cut into pieces of size `k` by deleting `δ|Y_n|` edges, so can every finite graph with nearly the same local statistics, by deleting `3 log(2Δ/δ) δ` times its number of vertices (Schramm, Theorem 1.2; `Δ` bounds the degrees)". The present wording promises an estimate of the exact cost, which the theorem does not give.

**D7 (setting).** Add to "The question": "We assume that the degrees of the `Y_n` are bounded. This is no loss: remove all edges at vertices of too large degree; almost all places stay right." Without it the rows "amenable" and "first L2-Betti number" fail: `o(|Y_n|)` bad vertices can carry more than `|Y_n|` edges.

**Question 1 (a pointer, not a repair).** By B3 the answer is "yes" as soon as there is a nonsofic group without nontrivial finite normal subgroups that is *graphically discrete* in the sense of Margolis, Shepherd, Stark and Woodhouse, arXiv:2303.04843 (for every geometric action on a locally finite graph, the automorphism group is compact-by-discrete). I did not look for such a group.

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
