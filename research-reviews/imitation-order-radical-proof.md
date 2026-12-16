VERDICT: correct
REVIEWER: ga-inclusions-ref-8
PROVER: ga-inclusions

This is a second reading. It describes the final versions with the checksums below. The first reading was of `87cab8da...` (claim) and `4393915b...` (proof). The changed parts were read as new, and both files were read again as a whole.

## Files read (shasum, SHA-1)

- T1-claim.md `b13437ecb25bb44e369838749715efdddda39d6c`
- T1-proof.md `66b152e5f02890600bb2e4a7fff31af44c6c77b8`

## What was checked, and how

Everything by hand. The conventions (product formula, action, bi-invariance, block substitution, the cocycle of part 4) were also run on small examples with labels in Sym(3).

**Set-up.** With `u = (s; h)`, `v = (t; k)` acting on the left, `uv` has permutation `st` and label `h_(t(i)) k_i` at `i`. The metric is bi-invariant. The set of admissible `c` is closed under going down and under limits, so the supremum is attained when it is positive.

**Theorem 1.**
1. (Changed.) The defect of `Psi(phi(.))` is a share `eps` (points where `phi(g)phi(h)` and `phi(gh)` differ) plus the defect `eps` of `psi` on labels, so `2 eps`. All labels that occur, and the products `h_(t(i)) k_i`, are in `E`. The value `psi(1)` plays no role, so no normalization is needed. Order of choices: `phi`, then `E`, then `psi`. Correct. The lower bound `(a - eps)(b - eps)` is correct for small `eps`. If one of the two constants is `0` there is nothing to prove.
2. An injective map that respects the products from `F` cannot send `g != 1` in `F` to `1`, since then `g` and `g g` would have the same image. So the case that `1` is not in `F` does no harm.
3. Correct. It uses the amplification for permutations only for `K = 1`.
4. (New statement and proof, for co-amenable `M`.) `s(gq)` and `g s(q)` lie in the same left coset `gq`, so `m(g, q)` is in `M`, and `m(gh, q) = m(g, hq) m(h, q)` holds. Co-amenability is used in the form of finite almost invariant sets in `G/M`, which is equivalent to an invariant mean. The map `q -> gq` is injective on the points that stay in `B`, so it extends to a permutation of `B`. With the product formula, the label of `phi(g) phi(h)` at `q` is `m(g, hq) m(h, q)`, so `phi(g) phi(h)` and `phi(gh)` agree if `hq` and `ghq` are in `B`; one of the two conditions fails at a share at most `2 eps` of the points. If `gq = q`, the label is a conjugate of `g`, so it is not `1`; normality of `M` is not needed. Subgroups of finite index and normal subgroups with amenable quotient are special cases. Correct.
5. Correct, for `<=` only. For `<=_1` the product is not the least upper bound: for the group `D` of `copies-of-a-hyperbolic-group-are-logarithmically-apart`, `D x D` is not `<=_1 D`. The claim says "for the relation `<=`", which is right.

**Lemma.** The order of choices is right: first the finite set `E`, then `b = b(E)`, then the tensor power `r = r(b)`, then the defect. The fixed share of a tensor power is the `r`-th power of the fixed share, so distances `>= b/3` go to `1`. No uniform lower bound over `L` is needed. `P` is a group because the metric is bi-invariant and bounded. A normal subgroup with sofic quotient contains `Rad(G)`, so `Rad(G)` is in the kernel of `Phi`.

**Theorem 2.** On `I_k` all permutations of elements of `F u FF` fix `i`, so `t(i) = i` in the product formula and `f_i(g) f_i(h) = f_i(gh)` holds exactly, with values in `Rad(H)`. The share of points of `I_k` with `h_i(g) != 1` is at least `c - 1/k - o(1)`. Correct. If `H` is sofic the theorem says `Rad(G) = 1`, as it should.
- Part 1: the union bound over `F' \ {1}` with `eps < 1/|F'|` is correct, and `x, x^(-1) y` are in `F'`.
- Part 2: quasi-identities pass to ultrapowers, subgroups and products. Correct.
- Part 3: `Rad(G) = G`, since `G` is simple and not sofic. The step from a multiplicative map on a finite set to a homomorphism is correct; the finite piece now contains the inverses of the generators.

**Edge cases.** `G` trivial (`c = 1`); `H` trivial; `H` finite (then `H wr Sym(n)` is finite and everything reduces to soficity); `F = {1}`; `Rad(G) = G`; `Rad(G) = 1`: all are consistent.

## Changes since the first reading

Both required changes were made: "of exponent dividing `n`" in Theorem 2, part 2, and a new paragraph "What is known" that credits Ji, Ogle and Ramsey for the relation `<=_1` and Holt and Rees for the metric. The optional changes were made as well (no normalization in part 1, co-amenable subgroups in part 4, "finitely generated" in the picture, `X^(-1)` in Theorem 2, part 3). The new credit paragraph agrees with the sources as far as they were read. Nothing further is required.

## Prior art

**The relation `<=_1` is in print.** R. Ji, C. Ogle, B. Ramsey, *Relative amenability and relative soficity*, arXiv:1807.07600 (version 3, 2018). Definition 2.3 defines when a countable group `G` is *relatively sofic* with respect to a family of countable groups, not necessarily subgroups: maps `phi : G -> Map(A)` and labels `eta : G x A -> H` that are almost a cocycle, such that each `f != 1` in `F` moves almost all points or has almost everywhere a label `!= 1`. For one group `H` this is the same as `G <=_1 H`:
- If `(G, H)` is relatively sofic, change `phi(f)` on a small share of points to a permutation; `(phi, eta)` is then a model with share `1`.
- Conversely let `G <=_1 H`. If `H` is finite, `G` is sofic and their Corollary 2.9 applies. If `H` is infinite, replace `eta(g, a)` by `psi(phi(g) a) eta(g, a) psi(a)^(-1)` with random values `psi(a)` in a large finite subset of `H`. At fixed points this conjugates the label; at moved points it is `1` with small probability. So all `f != 1` in `F` have labels `!= 1` almost everywhere, as their condition (e) asks.

Their results contain: transitivity (Theorem 2.6), sofic labels give sofic groups (Theorem 2.7), the case `H = 1` (Lemma 2.8), sofic groups are below everything (Corollary 2.9), monotonicity in the labels (Lemma 2.5), and `G <=_1 M` for relatively amenable pairs (Proposition 3.4), which is Theorem 1, part 4. The authors withdrew the paper because of an error in the proof of their Theorem 3.15 (residually amenable quotients). The items above do not depend on that theorem, and Theorem 1 of the present claim proves them again.

**The metric.** The metric on `K wr Sym(B)` for a metric group `K` is due to Holt and Rees, arXiv:1601.01836, section 5; see also Hayes and Sale, arXiv:1608.02610, and Brude and Sasyk, arXiv:2004.05735, formula (3.1). The metric of the claim is the case of the discrete metric on `K = H`. The claim now says so.

**Not found in print:** shares `c` between `0` and `1` for a fixed `H` and their product rule, the weak relation `<=`, the least upper bound, and Theorem 2 with its consequences. No source found maps the sofic radical of one group into that of another. This is the result of a few searches, not a claim of priority.

**Queries** (web search, 2026-12-16):
1. group approximated by permutations with labels in another group H, "H wr Sym(n)" metric approximation relative soficity comparing groups preorder
2. sofic radical of a group, largest sofic quotient, nonsofic groups, relative soficity degrees of non-soficity arXiv 2026
3. Boone Rogers "On a problem of J.H.C. Whitehead and a problem of Alonzo Church" no partial algorithm word problem all finitely presented groups with solvable word problem, no universal solvable word problem group
4. Thompson "Embeddings into finitely generated simple groups which preserve the word problem" theorem finitely generated group solvable word problem embeds in finitely generated simple group with solvable word problem
5. arXiv 1601.01836 Holt Rees "Some closure results for C-approximable groups"; arXiv 1601.03286 Hayes Sale "Metric approximations of wreath products"
6. "sofic" "relative to" a group H approximation by free H-orbits, groups acting freely with finitely many orbits, local limits of H-periodic graphs, Cayley graph approximated by graphs with cofinite free action of nonsofic group
7. Miller "Decision problems for groups" survey corollary "universal" "solvable word problem" no finitely presented group with solvable word problem contains copy of every finitely presented group with solvable word problem Boone Rogers
8. Kun Thom nonsofic generalized wreath product abelian lamp group sofic quotient kernel normal closure fibre G/Gamma to G/N, elements killed in every sofic quotient 2026
9. Elek Szabo "Sofic representations of amenable groups" amalgamated products over amenable subgroups sofic; Paunescu "On sofic actions and equivalence relations" amalgamated product amenable corollary
10. quasi-order on groups "locally embeds into" OR "approximable by" another group, ultrapower embedding preorder on countable groups, existentially closed groups maximal, constant of approximation multiplicative
11. Goldbring "locally universal" group solvable word problem "no locally universal" group ultrapower every countable group embeds, Boone Rogers
12. "relatively sofic" OR "relative soficity" group with respect to a family of groups near-cocycle labels Ji Ogle Ramsey, follow-up, citations
13. intersection of kernels of homomorphisms to sofic groups "sofic radical" OR "sofic residual" OR "approximable radical" cocycle values in subgroup nonsofic group rigidity
14. "locally universal" group finitely presented Higman universal group ultrapower contains every group, solvable word problem, enumerated groups Goldbring Kunnawalkam Elayavalli Lodha generic
15. Thom "About the metric approximation of Higman's group" constant c family of groups bi-invariant metric definition; "Hayes" "Sale" "The wreath product of two sofic groups is sofic" theorem statement

Added at the second reading:

16. big powers property torsion-free hyperbolic groups Olshanskii 1993 "Discriminating completions of hyperbolic groups" Baumslag Myasnikov Remeslennikov Geometriae Dedicata 92 statement g_0 u^{n_1} g_1 ... not commuting with u
17. non-abelian torsion-free hyperbolic group G, free product G*F or G*G is discriminated by G, universally equivalent, "Algebraic geometry over groups I" big powers
18. Goldbring "On the nonexistence of Folner sets" "locally universal" group "finitely presented" question answered Higman universal finitely presented group existentially closed subgroup

The text of arXiv:1807.07600v3, 2004.05735v4, 1901.02445 and of Miller's survey was read in the relevant parts.

## Quotations checked

Alekseev and Bradford, arXiv:2601.18742, Definition 3.1, is quoted correctly: approximation by a metric family with a constant `c`. Their maps are unital and their separation is `> c` instead of `>= c - eps`. Neither changes the best constant.

## Weakest point

The most delicate step is the Lemma, because the lower bound `b` is not uniform. It is handled correctly.
