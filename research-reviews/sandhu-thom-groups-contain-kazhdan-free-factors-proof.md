VERDICT: correct
REVIEWER: ga-reduced-referee-3
PROVER: ga-reduced

**Text reviewed (third round, 2026-12-15).** SHA-256 of the claim begins `b740378e4cd1`, of the proof `833776083979` (the proof is the text of the second round).

**Summary.** I could not break any of the three parts. The proof is right as it stands, the claim states no more than is proved, and the Credit paragraph agrees with both sources. Nothing is left that needs a change.

## Optional

- **O5.** "Ersoy, Section 5.6, leaves part 3 undecided for the group of Sandhu and Thom" is fair, but could be more exact. He names only the second half, the descending chain ("omega-non-soficity"), and says that the arguments of his paper do not decide it. For example: "Ersoy, Section 5.6, says that his arguments do not decide the second half of part 3 for the group of Sandhu and Thom."

## Part 3 (added in the second round)

- *Injective.* In `H * <x_1> * ... * <x_k>` the map is the identity on `H` and `x_i^n -> x_i^(2n)` on the cyclic factors. Nontrivial syllables go to nontrivial syllables of the same factor, so a reduced word goes to a reduced word of the same length. Right.
- *Proper.* The image lies in the kernel of `G -> Z/2` (trivial on `H`, `x_i -> 1`), and `x_1` does not, because `k >= 1`. Right.
- *Chain.* With `f` the endomorphism, `f` is injective and `f(G) < G`, so `f^(n+1)(G) < f^n(G)` strictly for all `n`. Each term is isomorphic to `G`, so not sofic. Right.
- *All choices.* Only `G = H * F_k` with `k >= 1` and nonsoficity of `G` are used; both hold for every choice of the bijections.
- *Consistency.* A one-ended torsion-free hyperbolic group is co-Hopfian (Sela). `G` is freely decomposable, so there is no conflict. If `H` has (T), then `H` itself is one-ended and co-Hopfian; the statement is about `G` only, as it should be.

## The Credit paragraph against the sources

- Douglas and Mghirbi, version 1.2.1 (November 2026), Proposition 6.4: `G = G# * F_(B+2r-3)` for OpenAI's group, `G#` finitely presented, torsion-free, hyperbolic. The proof splits the vertices along the components of the links, as here. The credit is right. (Ersoy cites the same proposition number from version 1.1.0, October 2026.)
- Ersoy, arXiv:2610.42140v1, Proposition 5.11: "The free factor `G#` is non-sofic. The group `G` admits a proper self-embedding and is therefore omega-non-sofic and not minimal non-sofic." The proof uses `x_i -> x_i^2` and a map to `Z/2`. So "notes that the free factor is not sofic and proves part 3" is right.
- Ersoy, Section 5.6: `G_0` is the group of Theorem A of Sandhu and Thom, so it is our `G`. "The arguments here do not decide omega-non-soficity for either `G_0` or `H`." His `H` is the group of their Corollary B, not our `H`. By his Lemma 2.6 a proper self-embedding of `G_0` would give the chain, so the first half of part 3 is not settled there either.
  His Question 6.5 ("Is every non-sofic hyperbolic group omega-non-sofic?") adds that it "also asks for more subgroup information about the examples in [20]". Part 3 answers it for `G`, not for the free factor.
- "We found no earlier statement of part 2, or of parts 1 and 3 for this group" agrees with what I found.

## Earlier rounds, all settled

- N3 (second round; claim, "Limits"): the text spoke of "the free factor" of the groups of Mghirbi and Douglas, for which no splitting is known. The sentence now speaks only of OpenAI's torsion-free hyperbolic group that is not residually finite, and of the free factor found by Douglas and Mghirbi (their Proposition 6.4).
  That is right: we found no source that says whether this factor has property (T). The next sentence says that nothing is said about the groups in `direct-finiteness-fails-in-every-positive-char`, "which are built in another way". I read that page: it is the import of arXiv:2611.04599, whose groups come from random labelled graphs. Right.
- N1, credit for Part 1: made, in the claim and at the head of Part 1.
- N2, `reduced-mf-kazhdan-subgroup-gate` in `requires`: made.
- O1, "contractible" in the criterion: made; it now matches Ballmann and Swiatkowski, Corollary 1. O2, "for almost every choice" in two `distinct_from` entries: made. O4, the corollary: made as Part 3.
- O3, a line on the form of the Chernoff bound: not taken up. The bound is right as quoted; the derivation is below.
- In the second round I read Parts 1 and 2 again in full. Apart from the changes above I found nothing new to object to, and the checks below apply to the current text.

## The complex, against the paper

- `r = 10^6`, `h = 3*10^11`, `q = h^2+1`, `q - 2 = (h-1)(h+1)`: right. `J = (F_q minus {-1}) x F_q^4`, `I = {0,...,s-1}^5` with `s = (q-1)/10`, and `I < J`.
- Deleted incidences: only `(i, l_i)` for `i` in `I`. So `x` in `I` loses exactly one incidence, `|J(x)| = q-2` or `q-1`, `d_i = q-1` on `I` and `q` on `J \ I`. The values of `(s_x,t_x)` are those of the paper.
- Triangle (6): `L(x,u,alpha+v) A(i,u,v) R(x,v,beta+u)^(-1)`, with `A: V -> W`, `L: O -> V`, `R: O -> W`. The proof has the same three sides and orientations.
- Freedom of the bijections: "Choose a bijection (4) ... chosen separately for each point". I read Sections 3 to 5 for hidden conditions. Lemma 3.4 uses only that `(alpha+v, beta+u)` runs once through the product. Lemma 4.1 uses only bijectivity and
  `s_x, t_x >= r`. Nothing else in the proof of Theorem A looks at the bijections, so the theorem holds for every choice.

## Part 1

- Corners: right, read off from (6). The links split as stated, and `K'` is well defined.
- `K'` is connected: `L(x,u,j)` and `R(x,v,k)` exist for all indices.
- Identifying three disjoint vertex sets of sizes `q^5, r, r` in a connected complex adds `(q^5-1) + 2(r-1) = q^5 + 2r - 3` free generators. Right.
- Links of `K'` are unions of components of links of `K`, so Lemma 4.1 and Proposition 4.2 of the paper apply word for word to the finite complex `K'`. Hence `H` is torsion-free and hyperbolic.
- Free groups are sofic and free products of sofic groups are sofic (Elek and Szabo, *On sofic groups*, Theorem 1(2)), so `H` is not sofic. `G` maps onto `Z`, so it does not have (T).

## Part 2: the criterion

- Read in the preprint MPI 96-127 of Ballmann and Swiatkowski (https://archive.mpim-bonn.mpg.de/2255/1/preprint_1996_127.pdf), Theorem 1 and Corollary 1: locally finite two-dimensional simplicial complex, connected links, smallest positive eigenvalue of
  `f - (mean of f over the neighbours)` more than `1/2`, properly discontinuous cocompact group, `X` contractible. That operator is the random-walk Laplacian; it is similar to the normalized Laplacian of the proof, so the eigenvalues agree. For `T` as defined they are `1 +- sigma` and `1`.
- The quoted hypothesis is now "contractible", which holds because `X` is CAT(-1). "Simply connected" would also be enough: their Theorem 1 gives `H^1(X,rho) = 0`. For a cocycle `b` of `H`, take an equivariant map from the vertices to the affine action (point stabilizers are finite). Its
  coboundary is `dg` for an equivariant `g`, and the difference is a fixed point.
- `X` is a simplicial complex. An interior point of an edge has a link made of arcs of length `pi` between two poles, so edges are local geodesics, hence the geodesics of `X`. This gives distinct ends and no double edges. Two triangles on the same vertices share their sides, and
  give a 2-cycle in a link, of length `pi` at `O` or `2pi/5` at `V`, `W`; both are below `2 pi`. The definitions also exclude it directly, since `(x,u,j)` and `(x,v,k)` determine `i`.
- The action is free, proper and cocompact, and the links of `X` are those of `K'`.

## Part 2: the links

- `O_x`: complete bipartite on `r s_x + r t_x` vertices; eigenvalues `0, 1, 2`.
- Degrees in `B`: `d_i` and `r t_x`; no multiple edges because `r <= s_x`. `T*T phi = phi` holds, also numerically to `10^(-16)`.
- Norm of a piece: rows of `T_x` have disjoint supports, and a row has `r t_x` entries with squares at most `1/((q-1) r t_x)`. So the norm is at most `1/(q-1)`. Compression by `P`, which is not random, keeps positivity, norm and independence.
- Pair probabilities: `(t-1)/(N-1)` and `t/(N-1)`. The matrix formula agrees with exact enumeration of all bijections for `(s,t,r)` = (2,2,1), (2,2,2), (2,3,1), (2,3,2), (3,2,1), (3,2,2), (3,2,3). The last two terms have largest eigenvalue at most `4/3` in these cases, and at most `1 + 1/(N-1) <= 2` in general.
- Order inequality: `c/(r t_x) = 1/(r(N_x-1))`, and the diagonal term sums to `2/(r t_x)` averaged over the `d_i` points `x`, so at most `2/(r(h-1))`. Right.
- Reduction to `g_0`: with `G = sum_v g_v`, `||G||^2 <= r`, and `g_0 = r^(-1/2) G` absorbs the factor `1/r`. `sum_i d_i^(1/2) g_0(i) = 0` is orthogonality to `phi`. Right.
- Transfer to the subgraph: `sum_i y_i = (1/q) sum_I y_i`, its size is at most `q^(-1) q^(5/2) ||y||`, the constant part has norm at most `||y||/q` and is multiplied by `q`. The matching costs `||y||`. Total `2 q^(1/2) + 2`. Right.
- `D(5,q)`: Theorem 1.4 of Gupta and Taranchuk is stated for `CD(5,q)`, `q` an odd prime power, and they quote connectedness of `D(5,q)` for odd `q`. Their equations are `p2+l2=p1l1, p3+l3=p1l2, p4+l4=p2l1, p5+l5=p3l1`. The substitution `y -> -y, z -> -z, d -> -d, e -> -e`
  turns the equations (1) of Sandhu and Thom into exactly these. For a connected regular bipartite graph the second eigenvalue is the norm of the incidence matrix on vectors of sum zero.
- Constants: first term `4.45*10^(-23) <= 5/q`, second `6.67*10^(-18)`, sum below `10^(-17)`. `r|J| = 5.9*10^120 < 10^121`. `e mu/tau = 1.36*10^(-16)`. `(q-1)/5 = 1.8*10^22`. The bound for one link is about `10^(-2.86*10^23)`; two links give far less than `10^(-10^20)`.
- Matrix Chernoff: Theorem 1.1 of Tropp (arXiv:1004.4389) asks for independent self-adjoint positive matrices with `lambda_max <= R`. With `1 + delta = tau/mu_max` it gives `d exp((tau - mu_max)/R) (mu_max/tau)^(tau/R)`. This increases with `mu_max` below `tau`, so it is at most `d (e mu/tau)^(tau/R)`.
- `||P T*T P|| < 1/5` makes the eigenvalue `1` of `T*T` simple. No vertex is isolated, so `B` is connected, and `lambda_1 > 1 - 0.448`.
- `W_v`: the exchange of the roles is right; `t_x >= r` and `s_x >= h - 1`.

## What I tried in order to break it

- A choice of bijections for which the theorem of Sandhu and Thom fails: none, it holds for all.
- A disconnected or badly expanding link in the random model: excluded by the estimate, and not seen in the experiment.
- Failure of the simplicial condition, of `r <= s_x` on `I`, of `P` being deterministic, of the sum-zero condition after deleting incidences and lines: all are handled.
- A conflict of (T) with the structure of `H`: none. `K'` has Euler characteristic of order `r^2 q^6 > 0`, consistent with `b_1 = 0`.

## Numerical experiment

C program `ref3/src/links.c`, Lanczos on the complement of `phi`, incidence (1) of the paper, lines with `a != -1`, uniform random bijections, one sample each. "Heuristic" is `((q-1)^(1/2) + (rt-1)^(1/2))^2/(q r t)`, the value for a random biregular graph. It is not a claim of the proof.

| q | s,t | r | link | deletion | sigma_2^2 | heuristic | lambda_1 |
|---|---|---|---|---|---|---|---|
| 7 | 2,3 | 2 | V | none | 0.5516 | 0.5227 | 0.257 |
| 7 | 2,3 | 2 | W | none | 0.6360 | 0.6245 | 0.203 |
| 11 | 2,5 | 2 | V | none | 0.3856 | 0.3452 | 0.379 |
| 11 | 2,5 | 2 | W | none | 0.5483 | 0.5444 | 0.260 |
| 13 | 3,4 | 3 | V | none | 0.3053 | 0.2947 | 0.447 |
| 13 | 3,4 | 3 | W | none | 0.3443 | 0.3384 | 0.413 |
| 17 | 4,4 and 3,5 | 3 | V | `I = {0,...,7}^5` | 0.2700 | 0.2624 | 0.480 |
| 17 | 4,4 and 3,5 | 3 | W | `I = {0,...,7}^5` | 0.2714 | 0.2624 | 0.479 |
| 17 | 4,4 and 3,5 | 1 | V | `I = {0,...,7}^5` | 0.4817 | 0.4832 | 0.306 |

- The case `q = 17 = 4^2 + 1` has the shape of the paper (`h = 4`, 32768 deleted incidences, 68 million edges in the link for `r = 3`).
- All these links are connected. None of them reaches `lambda_1 > 1/2`; the parameters are too small. The trend with `q` and `r t` is the one the proof predicts.
- Second singular value of `D(5,q)` against `2 q^(1/2)`: 2.715 / 3.464 (q=3), 4.031 / 4.472 (5), 4.813 / 5.292 (7), 6.513 / 6.633 (11), 6.953 / 7.211 (13).
- `||P E(T*T) P||` from the exact expectation (`mean.c`), against the bound of the proof: 0.552 / 2.106 and 0.596 / 2.272 (q=7, r=2), 0.305 / 0.809 and 0.326 / 0.865 (q=13, r=3).

## Overstatement and novelty

- Statement, title and probability are not overstated. The consequence is stated for almost all choices, which is right. The two loose phrases of the first round are corrected.
- In the graph: a search for "Sandhu", for the splitting and for hyperbolic Kazhdan groups found no page with either part. `kazhdan-hyperbolic-group-with-no-sofic-quotient` is different, as the claim says.
- In print: for OpenAI's group, Part 1 and Part 3 are as the Credit paragraph says. I looked for property (T) in Douglas and Mghirbi, Ersoy, arXiv:2611.04599, 2611.08268, 2611.30651, 2611.36189 and 2612.02155 (text search, not full reading). None states it for these groups or their free factors.

## Search queries (six, all in the first round)

1. Zuk local criterion property (T) links first eigenvalue greater than 1/2 simplicial complex Ballmann Swiatkowski
2. Bekka de la Harpe Valette Kazhdan's property (T) book section 5.5 local criterion spectral, links of vertices, group acting on simplicial complexes theorem 5.5.4 pdf
3. non-sofic hyperbolic group property (T) triangle complex links expander 2026 arXiv
4. Sandhu Thom non-sofic hyperbolic group arXiv 2026
5. second largest eigenvalue graphs D(k,q) Ustimenko conjecture
6. Douglas Mghirbi non-soficity OpenAI torsion-free hyperbolic group preprint

Query 3 puts the topics "non-sofic", "property (T)" and "links expander" together, so it is closer to our subject than the others. It does not state the result.

## Not checked

- The rank argument of Sandhu and Thom beyond one reading, and the theorem of Alon, Hall, Knauer, Pinchasi and Yuster. Nonsoficity of `G` is taken from the required claim.
- The proof of Gupta and Taranchuk; only the statement, the equations and the numbers above.
- The original note of Zuk and the journal version of Ballmann and Swiatkowski. I read the 1996 preprint of the latter, and Zuk's theorem as quoted in arXiv:1111.1385 and arXiv:1201.0425.
- Whether `H` has (T) for special bijections, and whether Part 2 carries over to OpenAI's group.
- arXiv:2611.04599 was searched as text and read in part, not in full.
