VERDICT: correct
REVIEWER: puzzle-ref-1
PROVER: op-fluids

Files reviewed (sha256), final versions:

- `op-infinite-puzzle-boards-told-apart-by-ends.md` d142d22550f51b5bd28e5a6a4e1095403c72d9c7fdefb0a245ee17e4008754b4
- `op-infinite-puzzle-boards-told-apart-by-ends-proof.md` 09f4b25053ab8803b6bbf28092fe5f901f9fe39e98e5e55a4ead5a3e66e26c88

The verdict is about parts 1 to 3 of the Statement and their proof. I checked every step myself. It rests on op-infinite-sliding-puzzles-reach-what-ends-allow, which I reviewed separately (`reach.md`). In the first round I read the versions 5c6e8c0c… (claim) and 988551b8… (proof), and then compared them line by line with the versions above. Every changed sentence is correct, and the new title and the new text "In plain words" are true.

## What I checked, with my own reasons

**The space K.** For e in Ĉ (component of Γ∖S) and in Ĉ' (component of Γ∖S'), the component of Γ∖(S∪S') that belongs to e lies in C ∩ C'. So the sets are a basis. The complement of Ĉ is the finite set S and finitely many other Ĉ_i, so Ĉ is open and closed. Hausdorff, countable basis and compactness are standard for connected graphs with finite degrees. The end condition is the same as continuity of π ∪ id at every end: if only finitely many x in C leave C, the preimage of Ĉ contains Ĉ without finitely many vertices. If infinitely many leave, a subsequence converges to an end in the closed set Ĉ, and its images stay in the closed complement. "Or back" is the same argument for π^{-1}.

**Tails.** The set {r_1, r_2, …} is a whole component of Γ∖{r_0}, because its vertices have no other neighbours. So T ∪ {e} is open, e is isolated in E, and every ray of e is in the end inside T, and there it must run outwards. So two tails differ by a finite set.

**Step 1, choice of tails.** R is a discrete subset of a compact metric space, so it is countable. All but finitely many points of a tail lie in any neighbourhood of e_i, and T_i ∩ T_j is finite because the accumulation points differ. So disjoint tails with distance < 1/i exist. A part {r_{k+1}, …} of a tail is a tail.

**Step 1, V_0 accumulates at every end that is not bare.** If C ⊆ ⋃T_i is connected, two different tails can be joined only by an edge between their first vertices, and each first vertex has at most one neighbour outside its tail. So C meets at most two tails, and Ĉ has only bare ends. I looked for a counterexample with infinitely many bare ends that accumulate at an end e, with nothing but corridors in between: it cannot exist, because the vertices where the corridors branch off have degree at least 3 and are in V_0. I also tried combs whose teeth are rare (gaps between teeth tending to infinity) and trees with longer and longer corridors between the branchings: the long finite corridors are in V_0, and nothing in the argument uses their length.

**Step 1, case E = R.** E is compact and discrete, so finite. K∖⋃(T_i ∪ {e_i}) is compact and consists of isolated points, so V_0 is finite. E is not empty, so there is a T_1 to shorten.

**Step 1, case E ≠ R.** E∖R is compact and not empty. An infinite subset of V_0 accumulates only at E∖R, because T_i ∪ {e_i} is a neighbourhood of e_i that misses V_0. So d(x, a(x)) → 0. A partner always exists, since every point of E'∖R' is a limit of infinitely many points of V'_0 and only finitely many are used. Every x_k and every y_k gets a partner, so b is a bijection.

**Continuity.** Every sequence of different vertices that converges to e has a subsequence of one of the three kinds. Odd steps: a(x) → e, hence h(a(x)) → h(e), and the distance to b(x) is < 1/k with k → ∞. Even steps: d(x, h^{-1}(a'(b(x)))) < 1/k, hence a'(b(x)) → h(e), and d(b(x), a'(b(x))) → 0 because the b(x) are different elements of V'_0. On sequences in E the map is h. A continuous bijection from a compact space to a Hausdorff space is a homeomorphism.

**The conjugation preserves both conditions.** (b∪h)(π∪id)(b∪h)^{-1} is the extension of bπb^{-1} by the identity. In every bare end b maps one tail to one tail in order, and every corridor of that end agrees with this tail far out up to a shift of the numbering. So translations stay translations with the same m.

**Step 2, from the abstract group to a bijection.** I proved the quoted facts again. Let N ≠ 1 be normal in G, where Alt_f(V) ⊆ G. Take n ∈ N and v with n(v) ≠ v, and a 3-cycle t that moves v and does not commute with n. Then [n, t] ∈ N is not trivial and moves at most 6 points. So N ∩ Alt_f(V) ≠ 1 is normal in the simple group Alt_f(V), and N contains Alt_f(V). So Alt_f(V) is the smallest nontrivial normal subgroup, and Φ must preserve it. V and V' are both countably infinite, so a theorem about automorphisms of Alt_f of one infinite set is enough for isomorphisms between two. For g ∈ G and t ∈ Alt_f(V), Φ(g) and bgb^{-1} conjugate btb^{-1} to the same element. The centralizer of Alt_f in the full symmetric group is trivial. So Φ is conjugation by b on all of G.

**Step 2, almost fixed sets.** This is the heart, and I tried hardest to break it.

- *Clopen gives almost fixed.* Infinitely many x ∈ U ∩ V with g(x) ∉ U would accumulate at an end in the closed set U, and g(x) has the same limit, but U is open. Correct for all g that satisfy the end condition.
- *Not clopen gives not almost fixed.* If the closures of A and V∖A are disjoint, they are complementary closed sets, because V is dense. So otherwise they meet, and only in an end e.
- *e not bare.* The pairs (a_k, b_k) converge to e. The exchange is continuous at e, and it is trivial near all other ends. A tail of a bare end e_i meets only finitely many pairs, since e ≠ e_i. So both conditions hold with all m = 0, and g is in G by the main claim (Γ is ordinary).
- *e bare.* T ∪ {e} is a neighbourhood of e, so infinitely many r_i are in A and infinitely many are not. A second end exists because Γ is ordinary. Every ray that belongs to e is in the end the corridor. The shift of the double ray is the result of a play, so it is in G without the main theorem. A sequence that changes infinitely often between A and V∖A has infinitely many places with r_i ∈ A, r_{i−1} ∉ A. So gA∖A is infinite.

**Stone duality.** U ↦ U ∩ E is a homomorphism from the clopen sets of K to those of E. Its kernel consists of the compact subsets of V, that is, the finite sets. It is onto: cover E by finitely many Ĉ whose ends lie all inside or all outside the given set. So almost fixed sets modulo finite sets form the algebra of clopen subsets of E. Because Φ is conjugation by b, b maps almost fixed sets to almost fixed sets. The algebra isomorphism comes from exactly one homeomorphism h, and h({e}) belongs to b(A) if {e} belongs to A.

**Bare ends.** Both bullets work for *every* A that belongs to {e}, so independence of the choice of A is not even needed. Not bare: A ∪ {e} is compact, so all points of A converge to e, and the infinite exchange is in G. Bare: gA = A and g(r_i) = r_{i+m} give φ_g(A) = −m = 0. So g moves only finitely many points. An end that is not isolated is not bare on either side. So h(R) = R'.

**Step 3.** E ⊆ {0,1}^N closed gives a tree with degrees at most 3 whose ends are the points of E (closedness is what is needed here). An isolated e shares only finitely many initial parts with other points, so its later initial parts have exactly two neighbours. One more vertex on every initial part of an isolated e ∉ R makes the degrees at least 3 along the ray, and the end is not bare. An e' ∈ R keeps a corridor. One end: E = {e}, R = ∅ gives the comb; E = R = {e} is excluded. Two ends with R = E: the tree is a line exactly if the common initial part is empty, and one more vertex repairs this. All other cases are ordinary. The new wording (one new vertex for each word) keeps all degrees at most 4.

**Part 3.** The ray gives the trivial group, the line gives Z, the boards of type (c) give the symmetric groups of degree |F| − 1 ≥ 2, and every degree occurs. Alt_f(V) is infinite and not abelian.

**Examples.** All correct (two ends with 0, 1, 2 bare ends give three pairs that are not homeomorphic; Cantor sets have no isolated points, so no bare ends).

## Required corrections

None for the claim and the proof.

**Settled since the first round:** the exceptional boards in the title and in the plain words; "smallest nontrivial normal subgroup"; one new vertex for each word in Step 3 (the old text could be read as infinitely many new neighbours of one vertex); finitely generated free groups; the citations in Step 2; the optional remarks on π^{−1}, on tails and on the choice of A.

## Optional remarks

- "We know it only through later papers" (Pełczyński): name one, for example M. Matveev, *Cardinal p and a theorem of Pelczynski*, arXiv:math/0006197.
- Dixon and Mortimer: the exact place for the automorphisms seems to be Theorem 8.2A with Exercise 8.2.1 (see below). One can cite C. G. Cox, P. H. Kropholler and A. Martino, arXiv:2508.07816, Theorem 8.1 and Lemma 8.2, in addition. There both facts that are used here are stated together.
- By Cornulier, the ends of a coset space, that is, of a transitive action, go back to C. H. Houghton, *Ends of locally compact groups and their coset spaces*, J. Austral. Math. Soc. 17 (1974) 274–284.

## Sources and earlier work

**What looks new, what is known.**

- *Looks new (we found no earlier statement):* that the group of a full infinite sliding puzzle depends exactly on the space of ends with its bare ends marked, and the list of all pairs (E, R). The mark for corridors, and how the group sees it (an infinite rearrangement inside one end exists or does not exist), are the part with own content.
- *Known or standard, and well told here:*
  - Step 1 without corridors (R = ∅) is Pełczyński's theorem: two metrizable compactifications of a countable discrete set with homeomorphic remainders are homeomorphic (A. Pełczyński, *A remark on spaces 2^X for zero-dimensional X*, Bull. Acad. Polon. Sci. 13 (1965) 85–89; another proof by J. Terasawa, *Metrizable compactifications of ω are unique*, Topology Appl. 76 (1997) 189–191). I know both only through the paper of Matveev, which states it as "Theorem 1 (Pelczynski, 1965)". So the credit in the claim is right as far as I can see. For Step 1 one needs a little more, a homeomorphism that extends the given h, and the proof here gives this.
  - That an isomorphism between groups containing Alt_f is conjugation by a bijection: Dixon and Mortimer; C. G. Cox, arXiv 1602.02688, Proposition 1; for Houghton's groups J. Burillo, S. Cleary, C. Röver, arXiv 1403.0026, Lemma 1.1 and Proposition 2.1.
  - "Almost fixed sets modulo finite sets" is the usual way to define the space of ends of a set with a group action: Y. Cornulier, *Near actions*, arXiv 1901.05065, Sections 1.F and 4.C.
  - Related: T. Tsankov, *Compactifications of N and Polishable subgroups of S_∞*, Fund. Math. 189 (2006) 269–284. I saw the abstract only, so I cannot say whether the subgroups that act trivially on the remainder appear in the paper.

**Is something close to this claim in Cornulier's *Near actions*?** I found nothing. I searched the full text (about 170 pages) by machine for "acts trivially on", "acting trivially on", "act as the identity on", "fixes each end", "metrizable", "reconstruct", "Rubin", "alternating group", "isomorphic if and only if", "Houghton", "locally finite graph", "puzzle", "sliding" and "tiles", and read the passages found. The book starts from a given group G with an action on X and studies the ends of X. It notes that G acts trivially on them (Section 4.C). It does not, in these passages, start from a space of ends, take *all* permutations that act trivially on it, and ask when two such groups are isomorphic. I did not read the book page by page, so this is no proof that it is not there.

**Is Dixon and Mortimer quoted correctly?** Second-hand yes. Section 8.1 is "The Normal Structure of Sym(Ω)" and Section 8.2 "The Automorphisms of Sym(Ω)". Cox, Kropholler and Martino (arXiv 2508.07816) quote "Theorem 8.2A and Exercise 8.2.1" of the book as follows: for infinite Ω and Alt(Ω) ≤ H ≤ Sym(Ω), the natural map from the normaliser of H in Sym(Ω) to Aut(H) is an isomorphism. Their Lemma 8.2 is the statement on normal subgroups, with a proof. I could not see the book itself. All quoted facts are true.

**What I searched** (web search and arXiv, 2026-12-16; mostly abstracts and excerpts): permutations of the vertices of a locally finite graph that fix all ends; near permutations, near actions, commensurated subsets; permutations of a countable set that extend by the identity to a compactification; reconstruction of the space of ends from a group; uniqueness of compactifications of N; Houghton's groups with tiles, tokens, holes, pockets and ends; braided, surface and graph Houghton groups (arXiv 2010.07225, 2403.04941, 2508.21264: mapping class groups, no puzzles in the excerpts); generalized Houghton and Houghton-like groups (arXiv 1608.00933, 2202.00822: other kinds of generalizations); quasi-automorphisms of the binary tree (arXiv 1412.7715: almost all edges are kept, so much smaller groups). MathSciNet was not available. We found no earlier statement of the claim. The section "What is new and what is only well told" of the claim reports these sources correctly and claims no more than I saw.
