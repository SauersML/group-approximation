VERDICT: correct
REVIEWER: qi-reader-3
PROVER: deep-geometry

Scope: `research/artifacts/shapes/no-measurably-universal-group-proof.md` line by line, and the claim page `no-group-measurably-contains-every-fg-group`. The reviewer is an AI agent that had no part in the work.

**In short.** Correct in the present form. In the first reading I found one small gap: (O) was applied to graphs with dead ends, and its source proves the isometric embedding only for graphs without them (section 1). The author has repaired it as proposed (section 2). I have read the new text and compared the rest with what I read before. The author's own arguments (Lemmas 1 to 4, sections 4 to 6) were right from the start.

## 1. The gap in the first version (closed)

In the first version (O) said that all `Theta_i` embed isometrically in the Cayley graph. Osajda's Theorem 2.7 gives the labelling for all finite connected graphs of bounded degree (I compared the hypotheses; `lambda = 1/6` is allowed). The embedding is his Lemma 3.1, and for this he refers to Ollivier and Gruber.

- Ollivier, *On a small cancellation theorem of Gromov*, Theorem 1 (corrected version, arXiv math/0310022), assumes that the graph is *non-filamenteous*: every edge belongs to some immersed cycle. His Remark 3 says that this is needed just for the isometric embedding, and that filaments may not embed isometrically if the longest piece has length at least `girth/8`.
- Gruber's Theorem 5.10 is stated without this condition, but in the arXiv version it is introduced as a fact proven by Ollivier.

The graphs `T u M` have `2^k - 2 * 2^(k-2) = 2^(k-1)` leaves that are not matched. The edges at these leaves lie on no immersed cycle. So the cited proof does not cover them for `lambda = 1/6`. I do not know an example where the embedding fails; the point is that the source does not give it and warns of it.

## 2. The repair

Proposed: add to (O) the hypothesis "every vertex has degree at least 2", and in section 4, before (O) is used, insert:

> Put `c_i = ceil(k_i/4)`. To each unmatched leaf of `Theta_i` glue a new cycle of length `c_i` at one vertex, and call the result `Theta_i^+`. It is connected, all degrees are 2 or 3, its girth is `c_i`, and its diameter is at most `2k_i + c_i <= 9 c_i`. `Theta_i` is isometrically embedded in it, because the new cycles hang at cut vertices. We apply (O) to the graphs `Theta_i^+`, with the integers `floor(c_i/6)` strictly increasing and larger than 1.

*The text now on main.* (O) has the new hypothesis and cites Ollivier's corrected version. The `k_i` are chosen such that the integers `floor(ceil(k_i/4)/6)` are larger than 1 and strictly increasing; this is the condition of (O) for the graphs `Theta_i^+`, whose girth is `ceil(k_i/4)`. The paragraph "No dead ends" says what is written above. All of this is right.

Checked: an unmatched leaf gets degree 3. A simple cycle of `Theta_i^+` is a simple cycle of `Theta_i` or a new one, so the girth is `c_i` by Lemma 1. In a finite connected graph with all degrees at least 2 every edge lies on an immersed cycle: if the edge is a bridge, both sides contain a cycle, and one runs around one, over the edge, around the other, and back. Lemmas 2, 3, 4 are used for `Theta_i` itself, as a subgraph of the Cayley graph, so they stay as they are.

## 3. What was checked line by line

**Lemma 1.** Right. In each step at least `2^(k-1)` leaves are free and at most `3 * 2^(k/4) <= 2^(k-2)` vertices are too near (`k >= 8`). The matching determines the choices, because `u` is always the first free leaf.

**Lemma 2.** Right. The steps the lead asked about:
- (c) `(V, T n E_0)` has at most `r + 1` components, so a smallest connecting set `M''` has at most `r` edges, and by minimality `W` is a forest. `W` has the same components as `(V, E_0)`.
- (d) Left translation of each component changes no distance inside it, and all edges of `E_0` are inside. `f'` is determined by `W` and one element of `B_L` for each edge of `W`; all these edges are in `E_0`. Vertices outside `V_0` are isolated and get the value 1.
- (e) The bound `m` for `f` on `V_0` passes to `f'` on `C n V_0`, since `f'` is a translate of `f` on `C`. So a leaf has at most `mb` possible partners, and these are known from the data of (b), (c), (d).
- The sum: `n^(2r)` from (a), `n^(2r)` from (c), together `(1/16) n log n`, against `(1/8) n log n - 3n/8`. Right.

**Lemma 3.** Right. It needs only that balls of radius `L` have bounded size.

**Lemma 4.** Right.
- The order in (1), tested on `Omega = G`, `Y = {1}`, `K < G`: there `a(k,1) = k^(-1)`, and (1) reads `(k'k)^(-1) = k^(-1) k'^(-1)`. Correct, and it fits the edges `k, sk` and the left invariant distance.
- How often a point is hit: if `f_y(k') = g`, then `k'(g^(-1)y)` is in `Y`; and `k(g^(-1)y) = k.y`, so `N(g^(-1)y) = N(k.y) <= m`. This even counts all `k'` in `K`. The proof uses only that `N` is finite almost everywhere, not that it is integrable on `Y`, which can fail.
- The count of errors: `eps n + 3 eps * 3n/2 = 5.5 eps n < 6 eps n = delta n`. Right.

**Section 4.** The list of tasks is countable, `K` is chosen before `L`, `m` and `x` are known, and every case is on the list. Part 2, moving the base point: the Cayley graph of `K` has an automorphism that takes the root of the copy of `T` to the identity; the restriction of `f` to the moved copy is still regular with the same constants and sends the root to `x = f(1)`. Right. No symmetry of `X_j` is used. The step to simple groups with two generators is right for both parts.

**Section 5.** All examples are right. For orbits inside orbits I checked the cocycle rule, freeness, and that each orbit of `K` meets each `Y x {h}` at most once. The tower is right.

**Section 6.** Right. (F) and (M) are quoted as in Thomas's Theorems 1.5 and 1.6.

*Test on known facts.* For amenable `K` all finite subgraphs must have good maps to `Z` with uniform constants (Ornstein and Weiss, Lemma 4). So an amenable Cayley graph contains no expanders. This is known to be true.

## 4. Does the statement match Thomas's conjecture?

Yes. Definition 1.1: a finitely generated `G` is me-universal if for every finitely generated `K` there is a finitely generated `H` with `K` embedded in `H` and `H` measure equivalent to `G`. Conjecture 1.2: "There does not exist an me-universal group." The first consequence on the claim page says exactly this, and the theorem is stronger: countably many `G`, not necessarily finitely generated, and measured subgroups. The numbers 1.3, 1.8 and 1.11 are quoted correctly.

## 5. Is the line to Tucker-Drob drawn fairly?

Yes, in the present wording. In the first version the credit was fair, but the distance was described as larger than it is. I read all of arXiv:2607.00963.

- *The count with errors does follow from his lemmas in a few lines.* Join `g` and `gh` in `G` for `h` in `B_L`. This graph has bounded degree and `G` acts transitively, so his Lemma 3.2 applies: at most `A^s` isomorphism classes of connected graphs with `s` vertices have a good map without errors. A graph with a `(delta, L, m)`-good map is a disjoint union of such graphs plus at most `delta s` edges: at most `(2A)^s s^(2 delta s)` classes. His Proposition 3.5 has at least `(a^(3/2) s^(1/2))^s` classes. So `delta < 1/4` is enough.
- *Part 2 without symmetry* is also a short change of his argument: count graphs with a root, and move the root in `K`.
- *What is not in his paper* is Lemma 4: a measured subgroup gives maps of finite pieces that are good up to a small proportion of errors. This is the real new step of part 1. He does not mention Conjecture 1.2, although it stands on the first page of the preprint that he cites.
- His Theorem 1.1 is stated for coarse embeddings; its proof excludes regular maps. The page now says this.

The page now says that Lemma 4 is the new step and that the count with errors takes a few lines.

As the step is short, he or others may have it too. Before anybody speaks of priority, look for a newer version of his paper and ask Thomas or Tucker-Drob.

## 6. Smaller points

1. The notion has a name in print, *measure subgroup*: T. Delabie, J. Koivisto, F. Le Maitre, R. Tessera, *Quantitative measure equivalence between amenable groups*, arXiv 2002.00719, Definition 2.4 (version 5). It is the same definition. The page now uses the name and cites it.
2. Optional: the same paper, section 5, relates regular maps from amenable groups to measure subgroups with bounded cocycle. Worth one sentence.
3. When the route lands, the claim page and the head of the proof should no longer say that the repair has not been read.

## 7. What I did not check

- The proofs of the outside theorems: Osajda's labelling, Ollivier's embedding theorem, the embedding in simple groups with two generators (from memory), Friedman, Martin.
- Gruber's paper only in the arXiv version, not the printed one.
- Ioana and Tucker-Drob (arXiv 2512.04531) only by a text search: Thomas's preprint is cited there for the question of smoothness, not for Conjecture 1.2.
- Novelty: one web search for part 1, no earlier answer seen. This is weak evidence.
- Nothing was calculated by machine, and there is no formal proof.
