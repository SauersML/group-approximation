VERDICT: correct
REVIEWER: ref-arith
PROVER: ga-recognize

One fresh reader (an AI agent, not peer review), 16 December 2026. The text below is the reader's own. All repairs named in it were adopted before landing.

## First reading

# A. Bare pictures and correctable models

This part: correct, with the small repairs A1 to A5.

**What I checked, line by line.**

- *Facts (L), (F), (D).* (L) is the Lemma of [L, Section 1]. (F) follows from [L, Section 2 (a), (c) to (f), and Section 3], with W_i growing slowly; one clause is missing (A1). (D) is right: Z_n has degrees at most deg X, so only o(|Y_n|) vertices are near a deleted vertex on either side.
- *1 implies 2: correct.* E = E^-1 = KEK holds. The map from K-orbits in Δ\Γ to vertices of Δ\X, ΔγK -> Δγo, is a bijection. The orbits of Δγ, Δγ' are joined iff γ' is in ΔγKEK = ΔγE, iff some point of Δγ'o is a neighbour of γo. This stays right if elements of Δ fix vertices (the K-orbit is then shorter than |K|) and if they fold edges (then the two orbits coincide, and both definitions only join different orbits). Orbits with one point give the one-vertex graph Γ\X, also fine.
  For y, y' in A_n: f(y), f(y') joined iff p(z.γ) = y' for some z over y and γ in E, iff y, y' are neighbours. So f is an isomorphism of induced subgraphs, in both directions. The number of vertices of Z_n outside f(A_n) is at most the number of elements of F'_n outside the fibres over A_n, which is o(|F_n|) by A1.
- *2 implies 1: correct.*
  Step 1: recomputed; K acts exactly and freely on V°_n.
  Step 2: the degree bound 2|K||E| is right (the e are permutations). θ_v is well defined, injective, preserves and reflects edges, and is onto the ball. (1) is right.
  Step 3: |Q_n| <= |K||Z_n| and |V°_n| = |K||Y_n| give (2). π_(gγ') = π_g γ' is right. The Claim is right: π_g maps B(o,r) onto the ball, equal numbers of vertices give a bijection, equal numbers of edges give an isomorphism.
  Step 4: j(v) exists and is unique by (L), since the elements over β(vK) are gk, k in K, and π_(gk) = π_g k. The passage to larger balls B(o,s') is right by uniqueness on B(o,s). j is injective. j(v.γ) = j(v)γ holds because j(v)γ lies over βθ_v(γo) = β((v.γ)K) and has the right restriction to B(o,s). |V'_n| <= |Q_n| + o(|V_n|), so the ratio tends to 1.
- *2 and 3: correct* (A3).
- *The test: constants correct.* k <= 2/ε + 1 <= 3/ε uses ε <= 1; kε/12 <= 1/4; (1-ε)^(2/ε) <= e^-2 = 0.1353 < 1/7 = 0.1429.
- *The table.* Ioana, Theorem D: groups with a subgroup of finite index F_m x Z^d or F_m x F_n are not weakly very flexibly P-stable, so not weakly flexibly P-stable: right. Lazarovich, Levit, Minsky, Theorem 1.1, is flexible stability as used. Leemann and de la Salle, Theorem 1.1, is as cited. Chapman and Lubotzky, Theorems 1.1 and 1.3, are as described (their distance allows N >= n, so it is the flexible form).

**Repairs.**

- A1. In (F) add: "and every fibre of p has at most |K| elements". It is true by [L, Section 2 (a)] (exactly |K| over good vertices, none over others). Without it, "the union of the fibres over A_n contains all but o(|F_n|) elements" does not follow from (F) as printed.
- A2. In the test say that Y has degrees at most D, and that the k vertices are chosen independently and uniformly.
- A3. In "3 implies 2", for the finitely many n < n_1 there is no i. Put Z_n empty and δ_n = 1 there.
- A4. Table, first line: "every almost-action is an action" should be "every almost-action is near an action" (it agrees with one on the free generators).
- A5. [L, Section 2] first removes edges at vertices of degree larger than deg X. Say in (F) that this changes nothing at almost all y, so that the second item is about Y_n itself.

# What I did not check

- The proofs of the cited theorems: Thom's Theorem A and his Remark on E_g/mZ, Theorem 3.16 (2) of arXiv:2303.04843 (with Furman and Bader, Furman, Sauer), Ioana's Theorem D, Lazarovich, Levit, Minsky, Leemann and de la Salle, the congruence subgroup theorem. I only compared the statements with their use.
- The sentences about Kun (arXiv:1606.04471), Dinur and Meshulam (arXiv:1909.08507) and Benjamini and Ellis (arXiv:1409.7587): no text of these was in the folders. As far as I know Kun's theorem is about labelled sofic approximations, so "finite pictures" there should be "finite pictures with labels".
- Novelty and the search statements; I made no web search.
- No computer calculation was made ("not run"). The example in C is a written argument by me and has had no second reader.

## Second reading

# Changed passages

All of A1 to A5 and C1 to C11 are in, and right. I found nothing new that is wrong.

- *A.md, Ar.md.* The third item of (F) is what the count of fibres needs. The remark on removed edges is right. The case n < n_1 is right. The test now has the bound D and independent looks. The new paragraph "The hypothesis ... is needed" is right, and rightly says that it uses Thom's preprint.
- *Title of C.* True, and it says what Theorems 1 and 2 prove.
- *Theorem 1.* The identification of G_1 is now clear. *Theorem 2.* "and none has more" is proved by (ii), since f(y) = f(y') means b(y) = b(y').
- *Paragraph after Theorem 2.* Right: "need not be near quotients of X itself" is proved by D, and d = 6 is covered there.
- *Corollary 1.* Right. 1/(6k) <= ε/12 as k >= 2/ε, and 6/7 >= 3/4.
- *Corollary 2.* Right, no longer too strong.
- *Corollary 3, Trust, Kun.* Right. The source is version 3, as cited.
- *Cr.md, Section 2.* The extension to all γ in K and E is right: W has representatives of K̄ and Ē, so each such γ is wc'.
- *Cr.md, (i).* Right and no longer circular: ψk' = ψkuc on B(o,s), ψ is injective on the larger ball, so (kuc)^-1 k' is in C, and k' is in kC because u is in C and C is normal.

Repairs (both optional):

1. Corollary 1: "look at k random vertices" should be "k independent, uniformly random vertices", as in A.
2. Theorem 1, "For H = G this means": add "with G_1 in G identified with itself".
