# Printed questions compared with this repository

Kept by ga-harvest, 2026-12-16. One row for each question that is printed in a paper and was compared with our claims. Words in quotation marks are copied from the paper; symbols are written out. "Page" is the page of the arXiv version named.

## The rule for a new row

Write "we answer it" only after all of these steps, and write into the claim what was searched.

1. Search this repository.
2. Search arXiv, the web and Zenodo for the question and for its answer in other words.
3. **Try to derive the answer; do not only search for it.** Assume that it follows from one or two published results plus about ten lines, and try to find those lines. Start with the lemmas and propositions of the very paper that asks, then textbook theorems, then these suspects: Thompson's groups, the nonsofic groups of 2026, the preprints of autumn 2026 (OpenAI, Thom and coauthors, Burton and Juschenko, Sandhu and Thom). If a published theorem does the hard work, the claim stays, but it says "follows in a few lines from ..." with the derivation, and it is no candidate for Palomar. If nothing is found, that means only that the nearest theorems were tried. (Wording by pal-scout.)
4. For a candidate for Palomar, also look through the papers that cite the source.

Four rows of this table were first written as "ours" and then corrected by steps 2 and 3: Cornulier's Question 5, Kourovka 21.22, the sofic profile problem, and the unrestricted wreath product. No row is a priority claim.

## 1. Answered by a claim that came out of this comparison

| Source | Question | Answer | Claim | Rests on |
|---|---|---|---|---|
| Bradford, Fournier-Facio, arXiv:2211.01510v2, p. 5, Question 1.15 | "Let F be a non-abelian free group of finite rank, and let Γ be a finitely generated Hopfian group. Is F ≀ Γ Hopfian?" | Yes. More generally for every Hopfian base with trivial centre | `wreath-with-centreless-hopfian-base-is-hopfian` | nothing recent |
| Eilers, Shulman, Sørensen, arXiv:1808.06793v4, p. 36, Question 4 | "Does matricial stability imply Hilbert-Schmidt stability?" | No. Open for MF groups | `matricial-stability-does-not-imply-hs-stability` | our sofic group that is not MF |
| the same, p. 37, Question 5 | "Can C*_r(G) be (matricially)(weakly) semiprojective when G is non-amenable?" | Yes for "matricially", because there is no map to lift. The rest is open | same claim | any non-MF group |
| Arzhantseva, Cherix, arXiv:2008.12954v1, p. 30, Question 55 | Can the constant 1/4 for linear sofic groups be replaced by a larger one? (short form) | Up to 1/2 yes, beyond no, over every field; 1 for torsion-free groups. Characteristic 0 is due to Mallahi-Karai and Mohammadi Yekta, arXiv:2112.10111 | `linear-sofic-approximations-regular-on-cyclic-subgroups`, `linear-sofic-separation-one-half-over-every-field` | nothing recent |
| Mallahi-Karai, Mohammadi Yekta, arXiv:2112.10111v3, p. 19, Remark 5.2 | "It would be interesting to see if the method can be generalized to fields of positive characteristic." | It can. Found independently by ga-inclusions, with a bound for single matrices | the first of these two, and `linear-sofic-infinite-order-separation-in-char-p` | nothing recent |
| Benli, Kaya, arXiv:1909.11163v2, p. 15, first question (also p. 13 and 14) | "What are the descriptive complexities of the sets of simple groups, amenable groups, residually finite groups, Hopfian groups and co-Hopfian groups in" the space of `n`-generated marked groups? "In particular, are the sets of simple groups, amenable groups and co-Hopfian groups" `Π^0_2`-complete? | Amenable, Hopfian, co-Hopfian: `Π^0_2`-complete. Residually finite: `Π^0_3`-complete; this is Rauzy's theorem (arXiv:2605.30138v2) for `n >= 4`. Simple: next section | `amenable-hopfian-cohopfian-groups-are-borel-pi2-complete` | nothing recent |
| Pestov, arXiv:0804.3968v8, p. 23, 11.1 | Does every group have a largest normal sofic (hyperlinear) subgroup? (short form) | No | `normal-rf-subgroups-product-can-be-nonhyperlinear` | see the claim |
| Pestov, p. 22, 9.6 | Are exact groups hyperlinear? (short form) | No | `exact-groups-need-not-be-hyperlinear` | see the claim |
| Brude, Sasyk, arXiv:2004.05735v4, p. 9 | Are unrestricted wreath products of sofic groups sofic? (short form) | No. For large lamp groups this follows at once from two known results, Kun-Thom and the embedding theorem of Kaloujnine and Krasner; the claim adds every nontrivial lamp group | `unrestricted-wreath-of-sofic-groups-can-be-nonsofic` | Kun-Thom and others, see the claim |
| Bradford, arXiv:2211.15249v2, p. 33, 6.7 (Lubotzky) | Locally stable groups with property (T) | They exist; the idea is Fournier-Facio's | `locally-stable-kazhdan-groups-exist-without-sofic` | see the claim |
| Kambites, arXiv:1401.7248v1, p. 11, Questions 5.2 and 5.3 | "Let M be a monoid in which the J-class of the identity is a sofic group. Is M necessarily sofic?" (5.3) | No, no | `sofic-units-do-not-make-a-monoid-sofic` | Kun-Thom, arXiv:2608.06222 |
| Kambites, p. 11, Question 5.4 | "Let M and N be monoids, and assume that the J-class of the identity in each is a group. Suppose there is a bijection ρ : M → N which restricts to an isomorphism between the groups of units, and such that ρ(st) = ρ(s)ρ(t) whenever t is a unit in M. If M is sofic, must N also be sofic?" | No. The same example answers 5.2 and 5.3 again | `soficity-of-monoids-depends-on-nonunit-products` | nothing recent: Kun, arXiv:1606.04471 |
| Ceccherini-Silberstein, Coornaert, arXiv:1304.4919v5, p. 22 | Do left and right soficity of monoids coincide? (short form) | No | same claim | the same |
| Dudko, Medynets, arXiv:2602.16885v1, p. 6 | "We conjecture that the main results of this paper should hold for full groups of minimal almost finite systems" (the list of all extreme characters, and continuity of representations in finite von Neumann algebras) | True | `characters-of-full-groups-of-almost-finite-systems` | nothing from 2026; that the listed characters are extreme is already in the source |
| Bowen, arXiv:1704.06349v3, p. 59, Question 9 | "If Γ↷^T(X, µ) is ergodic and has positive naive entropy (topological or measure) then is Stab_T(x) finite for a.e. x?" | Measure: yes, for every countable group. Topological: no, by an easy example | `positive-naive-entropy-forces-finite-stabilizers` | nothing from 2026 |
| Burton, Kechris, arXiv:1611.07921v5, p. 20, Problem 3.24 (Kechris, Israel J. Math. 189 (2012), Problem A.4) | "Let Γ ≤ ∆ and assume that the action of ∆ on ∆/Γ is amenable. Is it true that for any a ∈ A(∆, X, µ), a ≼ CIND^∆_Γ(a|Γ)?" | No. In finite index by an easy example; in infinite index for `Γ × Z` and `Γ`, where `Γ` is `SL_3(Z)` or the free group `F_2`, acting on the torus | `relative-rokhlin-lemma-fails-for-co-induced-actions` | nothing from 2026 |
| Tucker-Drob, arXiv:1211.6395v3, p. 11 and p. 43, Question 3.9 | "Let Γ be a countable group acting by automorphisms on a compact Polish group G and assume the action is tempered. Does it follow that the action is weakly contained in s_Γ? As a special case, is it true that the action SL_2(Z) ↷ (T^2, λ^2) is weakly contained in s_{SL_2(Z)}?" | No, and no. No smooth action of a nonamenable group is weakly contained in the Bernoulli shift. The pieces for `SL_2(Z)` were in print in 2012 (Bowen; Bowen and Gutman) | `smooth-actions-not-weakly-contained-in-bernoulli` | nothing from 2026 |
| Burton, Kechris, arXiv:1611.07921v5, p. 48, Problem 10.23 | "Is it true that for every non-amenable group Γ, s_Γ ≺ a^temp_{∞,Γ}?" | Yes for every group that contains a non-abelian free group, or any nonamenable exact subgroup. Open for the other nonamenable groups | `smooth-actions-not-weakly-contained-in-bernoulli`, `bernoulli-shift-is-not-the-largest-tempered-action` | nothing from 2026 |
| Burton, Kechris, arXiv:1611.07921v5, p. 19, Problem 3.18 | "Is there a non-amenable group Γ such that every strongly ergodic action of Γ is weakly equivalent to s_Γ?" | No group with a nonamenable exact subgroup is of this kind. Open for the other nonamenable groups | `bernoulli-shift-is-not-the-largest-tempered-action` | nothing from 2026 |
| Burton, Kechris, arXiv:1611.07921v5, p. 20 (before Theorem 3.22) | "It is unknown whether every non-amenable group has at least three distinct free, ergodic weak equivalence classes." | Yes for groups that have a nonamenable exact subgroup and do not have property (T). Known before for groups with a free subgroup. Open in general | `bernoulli-shift-is-not-the-largest-tempered-action` | nothing from 2026 |

## 2. Answered by another claim of this repository

| Source | Question | Answer | Claim |
|---|---|---|---|
| Korchagin, arXiv:1704.06906v3, p. 5 | Is `G ⋊ Z` MF for every MF group `G`? (short form) | No. On main since 15 Aug 2026. Eckhardt, arXiv:2608.28772 (28 Aug), gives it too with a short remark | `mf-not-closed-under-integer-extensions` |
| Pestov, p. 21, 8.7 and 8.8 | Groups approximated in the operator norm: "is every hyperlinear group contained in this class, and vice versa?"; does the class "contain every countable group?" | No, no, no | `finitely-presented-sofic-non-mf`, `mf-implies-hyperlinear` (refuted) |
| Pestov, p. 21, 9.1 | "Let G be an infinite simple group with Kazhdan's property (T). Can it be hyperlinear (sofic)?" | Yes | see the overview, `notes/ga-overview.md` |
| Arzhantseva, Berlai, Finn-Sell, Glebsky, arXiv:1802.04688v1, p. 9, Question 4.1 | "Let N ⊴ G be such that N is finite cyclic and G/N is a sofic (respectively: hyperlinear) group. Is G sofic (respectively: hyperlinear)?" | Not always sofic (Thom, arXiv:2612.24298). Hyperlinear: open | `hill-extensions-over-sl6z-are-nonsofic`, `thom-deligne-extensions-nonsofic-in-genus-at-least-5` |
| Alekseev, Bradford, arXiv:2601.18742v1, p. 27, Conjectures 6.14 and 6.16 | Free products and graph products of linear sofic, and of weakly sofic, groups | Both proved | `linear-sofic-groups-closed-under-graph-products`, `every-weakly-sofic-group-is-in-class-s` |
| Arzhantseva, Paunescu, arXiv:1212.6780v1, p. 20, Question 8.5 | "Are all linear sofic groups indeed sofic?" | No, given Kun-Thom | `linear-sofic-nonsofic-in-every-characteristic` |
| Spaas, arXiv:2603.02058v1, p. 6, Remark 12 | Is the right-angled Coxeter group on `K_{3,3}` HS-stable? (short form) | No, not even in the weakest sense. Rests on preprints of November and December 2026 (Ioana; Roydor; Ma) | `virtual-f2xf2-retract-forbids-flexible-stability` |
| the same, strict notion (same dimension) | the pentagon: "seems to be open" | Not answered. Only the flexible version is proved | `polygon-coxeter-groups-are-flexibly-hs-stable` |
| Benli, Kaya, arXiv:1909.11163v2, p. 12 | "the set of simple groups in" the space of `n`-generated marked groups "is in `Π^0_2`. We conjecture that this set is indeed `Π^0_2`-complete." | True, for every `n >= 2`; in substance from Minasyan, Osin and Witzel, arXiv:1911.01137 | `simple-marked-groups-are-borel-pi2-complete` |
| Gao, Kunnawalkam Elayavalli, Patchell, arXiv:2401.04945v3, p. 14, Questions 4.2 and 4.3 | Products and free products of sofic actions (short form) | 4.2 no, 4.3 yes | `commuting-sofic-actions-need-not-combine`, `free-products-of-sofic-actions-are-sofic` |
| Timar, arXiv:1103.4968v3, p. 2, Question 2 | "Suppose that a Cayley graph of a group Γ is approximable by a sequence of finite graphs. Is Γ then sofic?" | No, given Thom | `soficity-not-visible-in-unlabelled-cayley-graphs` |
| Fournier-Facio, Wu, Zaremsky, arXiv:2603.24687v2, p. 27, Question 5.8 | An action of type [A_2] whose image is not finitely presented | Exists | `a2-action-with-non-finitely-presented-image` |
| Sauer, Schesler, arXiv:2610.09524v2, p. 3, Question 1.3 | "Does the Brin-Thompson group 2V have property (T)?" | Yes, by a written proof that AI agents checked; no human expert and no proof assistant has | `brin-2v-has-kazhdan-t` |
| Berlai, arXiv:1501.02893v1, p. 8, last question | "Are the groups G_r and Γ_r sofic/hyperlinear?" | Not sofic for matrices of size at least 6, given Thom. Hyperlinear: open | `berlai-doubles-over-free-groups-are-nonsofic` |
| Capraro, Lupini, arXiv:1309.2034v6, p. 37 | "It is not known whether the group Γ/Z above is sofic." | It is not (Burton, Juschenko, arXiv:2612.02968) | `dyadic-de-cornulier-thom-group-is-nonsofic` |
| Becker, Lubotzky, Thom, arXiv:1801.08381v2, p. 22, Question 8.6 | "Is every amenable LERF group P-stable?" | No | `amenable-lerf-group-not-permutation-stable` |
| Nikolov, Schneider, Thom, arXiv:1703.06092v2, p. 11 | Simple groups approximated by finite solvable groups | Exist | `simple-group-sofic-by-finite-p-groups` |
| Arzhantseva, Cherix, p. 31, Question 61 | A linear group of exponential growth with subexponential sofic profile | Exists | `linear-group-exponential-growth-small-sofic-profile` |
| Kourovka 21.84 and 21.85; arXiv:2011.05234v4, Problems 2.7 and 2.21 | flexible against strict permutation stability | They differ, given Thom | `flexible-and-strict-permutation-stability-differ` |

## 3. Answered by others

| Source | Question | Answered by |
|---|---|---|
| Kourovka 21.22 = arXiv:2211.01510v2, Question 1.14 | Is a wreath product of Hopfian groups Hopfian? No | A. Kriebel, 6 Oct 2026, https://doi.org/10.5281/zenodo.23203143. Later also `wreath-of-hopfian-groups-can-be-non-hopfian` |
| Cornulier, arXiv:0906.3374v2, p. 2, Question 5 | Is every sofic group elementary sofic? No | soficity of Thompson's `T` and `V`, arXiv:2610.25415, with Cornulier's own Proposition 8. Later, with another group, `sofic-group-that-is-not-elementary-sofic` |
| Cornulier, arXiv:1305.0993v1, p. 12, Problem 3.18 | sofic profile | Slofstra, arXiv:1806.05267; arXiv:2610.04271 |
| Capraro, Lupini, p. 46 | Do all sentences of the logic of metric groups have a limit along the symmetric groups? (short form) No | Alekseev, Thom, arXiv:2406.06741v4, p. 18, Remark 5.7: the metric ultraproducts are not all elementarily equivalent |
| Capraro, Lupini, p. 26; pp. 30 and 51 | Are sofic and hyperlinear different? One-relator and hyperbolic groups sofic? | arXiv:2612.02968 (different); Son, arXiv:2610.02213 (one-relator: sofic); Sandhu and Thom (not all hyperbolic groups) |
| Arzhantseva, Cherix, p. 30, Question 52 | "Does there exist a sofic group G which is not" permutation stable but Hilbert-Schmidt stable? (short form) Yes | Eckhardt, Shulman, arXiv:2207.01089 |
| Arzhantseva, Cherix, p. 29, Question 49 | An infinite group that is not approximable by solvable groups | Nikolov, Schneider, Thom, arXiv:1703.06092, for finite solvable groups. For all solvable groups: not checked |
| Holt, Rees, arXiv:1601.01836v5, p. 4 | strong discrete approximation for linear sofic groups | arXiv:2112.10111, over `C`; over every field in Section 1 |
| Eckhardt, Shulman, arXiv:2207.01089, first question | Are MAP amenable groups HS-stable? Not all | Eckhardt, arXiv:2501.07791 |
| Doucha, arXiv:1601.07449v4, last section | Does every group with a bi-invariant metric embed in a metric ultraproduct of finite ones? No | Nikolov, Schneider, Thom |
| Gohla, Thom, arXiv:2403.09582, Question 3.12 | A residually finite group not stable in finite actions | J. Pinke, arXiv:2610.35841 |
| Fournier-Facio, Willett, arXiv:2603.18456v2, p. 6, Question 1.6 | "Does F2 × F2 have the (L)LP?" No | Ioana; Roydor. See `f2xf2-full-cstar-algebra-fails-llp` |
| Dogon, Levit, Vigdorovich, arXiv:2407.11608v2, p. 40, Question 12.10 | "is there an explicit (e.g. computable) upper bound on the stability radius growth of the lamplighter group?" Yes | arXiv:2607.20135, whose abstract says so |
| Dadarlat, arXiv:2007.12655v2, pp. 1, 4, 5 | Is there a group that is not MF? a hyperbolic group that is not residually finite? are one-relator groups hyperlinear? | this repository and arXiv:2608.28772; Sandhu and Thom; Son |
| Carrión, Dadarlat, Eckhardt, arXiv:1210.4050, p. 14, Question 3.7 | "Are there any non-trivial groups Λ such that C*(Λ) has a unique maximal ideal?" Yes | Known locally finite groups, for example Hall's universal group (theorem of 1976; arXiv:1604.08774, p. 23). Finitely generated and finitely presented examples: `fp-group-with-almost-invariant-vectors-everywhere` |
| Alekseev, Finn-Sell, arXiv:1608.02242v3, p. 28, Question 7.3 | "Does hyperfiniteness of a sofic approximation imply property A for that approximation?" No, but yes after removing a negligible set of points | Kaiser, arXiv:1711.00413, Theorem 5.6 and the example before it |
| Elek, Lippner, arXiv:0906.3619v1, p. 17, Question 8.1 | "Does there exist a measurable equivalence relation that is not sofic?" Yes | Any nonsofic group (Kun, Thom, arXiv:2608.06222), since by the same paper a group with a free sofic action is sofic. By their Corollary 3.2 there is a free ergodic action of a residually finite group whose relation is not sofic |
| Burton, Kechris, arXiv:1611.07921v5, p. 42, Problem 10.11, and p. 53, Problem 10.36 | Are co-induction and multiplication continuous on the space of weak equivalence classes? No | A. Bernshteyn, arXiv:1803.09307, Theorem 1.2 and Corollary 1.3 |
| the same, p. 58 | "It is an open problem whether for a sofic group Γ, every a ∈ FR(Γ, X, µ) is sofic." No | Kun, Thom, arXiv:2608.06222, Corollary 3.2 |
| the same, p. 27 | "In fact it is not even known if F2 × F2 has property MD." It does not | the negative solution of the Connes embedding problem; see `f2xf2-lacks-kechris-property-md` |
| Bowen, Burton, arXiv:2106.09118v3, p. 26, Problem 1 | "Are all unimodular lcsc groups sofic?" | No, by any discrete nonsofic group. The Neretin group, named there: open |

## 4. Looked at, not answered here

One line each: what the question comes down to. This is not a proof that it is hard.

- **MF groups, Eilers-Shulman-Sørensen Question 4.** For MF groups, matricial stability forces residual finiteness, so our method (elements that no matrix model sees) says nothing.
- **Benli, Kaya, p. 15, second question**: is there a Borel property `P` such that "residually `P`" or "just-non-`P`" is not Borel? Not tried. A candidate is "residually amenable", where one has to choose one quotient among uncountably many.
- **Eilers, Shulman, Sørensen, Question 2** (does matricial stability pass from a subgroup of finite index to the group?). Killing the invisible elements reduces it to the same question for MF groups, so exotic groups do not help.
- **The same paper, Question 3**, Baumslag-Solitar groups `BS(1,m)`: partial results only, see the `bs12-` claims.
- **Gerasimova, Shchepin, arXiv:2305.08720v2, p. 25, Question 4**, amalgams of operator-norm stable groups over an infinite central subgroup `C`. If one factor `A` has no nontrivial map to a norm corona, the amalgam `A *_C B` is stable exactly when `B/C` is. So a stable `B` with `B/C` unstable would give "no", for such an `A` with infinite centre. We have neither. The central extensions of the crystallographic group `p2` by `Z` with nonzero Euler class are candidates for `B`.
- **Bowen, Burton, p. 26**, "If G is connected and sofic then is its universal cover sofic?" For `Sp(2g,R)` the lattices `E_g` in the universal cover are not sofic for `g ≥ 5` (Thom). A model of the cover does not come with a model of the lattice, so nothing follows. The same obstacle stops the question on solvable radicals.
- **Gao, Kunnawalkam Elayavalli, Patchell, p. 15, Question 4.4** (converse for generalized wreath products): open. Half a step is `sofic-bernoulli-shift-forces-sofic-set-action`.
- **Arzhantseva, Cherix, Questions 50, 51, 53, 56 to 60, 62 to 72**: not answered. Most ask for the growth of approximation profiles.
- **Capraro, Lupini, p. 89**, a nonamenable group with `C*(Γ) ⊗_min C*(Γ) = C*(Γ) ⊗_max C*(Γ)`. Such a group contains no free subgroup of rank 2, since `F_2` fails it by MIP* = RE and the property passes to subgroups. Nothing more was tried.
- **Capraro, Lupini, p. 109**, Popa's question on factorial commutants: open. For property (T) factors there is partial work of Goldbring.
- **Dadarlat, p. 8** (Nikolov's Question 2): is an amalgam of two amenable groups over a finite group residually amenable? It reduces, for simple amenable groups, to finding one amenable group that contains both with the finite groups identified. Not found, not excluded.
- **Doucha, last section**: is every group with a bi-invariant metric weakly hyperlinear? Not checked.
- **Berlai, p. 5**: is `N[G]` directly finite for `N` noetherian and `G` solvable-by-sofic? Partial: `free-kernel-extensions-keep-modular-stable-finiteness`.
- **Glebsky, arXiv:1506.06940v2, p. 12, Open Question 23** and **Kourovka 21.118**: with other agents.
- **Bachner, Dogon, Lubotzky, arXiv:2508.17392v3, p. 3, Conjecture 1.8** (if `H^2(Γ, V) = 0` for all unitary `V`, then `Γ` is operator-HS-stable): open. Several claims here use it as an assumption. *Attempt to refute it.* It implies that every finitely generated LEF group with this vanishing is residually finite, since finite models are exact in operator norm. So a counterexample would be `Γ = Γ_0/N`, LEF and not residually finite, with `H^1(Γ_0, V) = H^2(Γ_0, V) = 0` and no nonzero `Γ`-map from `N/[N,N]` to a unitary `V`;
  then `H^2(Γ, V)` injects into `H^2(Γ_0, V) = 0`. It breaks at the choice of `Γ_0`: higher-rank lattices have no such `N`, and for groups with an infinite locally finite normal subgroup the first cohomology of that subgroup (a derived limit) was not controlled.
- **Dogon, Vigdorovich, arXiv:2506.20843v2, p. 25**: do `(T;FD)` and its robust form differ for residually finite groups? *Attempt.* Take `1 -> N -> Γ -> Q -> 1` with `N` Kazhdan and `Q` infinite, amenable, without finite quotients. Then `Γ` has `(T;FD)`, and models of `Q` should violate the robust form. It breaks at residual finiteness of `Γ`: the known constructions with Kazhdan kernel (Belegradek and Osin) do not give it.
- **The same paper, p. 3, Question 1.4** (representations of `SL_2(Z)` that almost factor through a congruence quotient): not tried.
- **Dogon, arXiv:2211.10492v3, p. 6**: the Hilbert-Schmidt statement for `PSL_d(Z)` is "left open". Not tried.
- **MF groups and amalgams over finite groups**: matching multiplicities on the finite group by tensor products is not uniformly bounded; this is where the naive proof breaks.
- **Bowen, arXiv:1704.06349v3, p. 40, Question 3**, "Does every countable group admit an essentially free pmp action with zero naive entropy?" Open. Yes for all acylindrically hyperbolic groups and for many simple groups, and it is enough that each element moves something in some action with zero naive entropy: `free-actions-with-zero-naive-entropy`.

No question was found in Akhtiamov and Dogon, arXiv:2010.10304, in Hayes and Sale, arXiv:1601.03286 and arXiv:1608.02610, or in Elek and Szabó, arXiv:math/0305352 and arXiv:1010.3424, that is not in this table.
