# Group Approximation

Open problems answered here, with proofs, and the Lean 4 library that checks many of them.

**NOT PEER REVIEWED.** AI agents, directed by Sauers, found and wrote the proofs. Other AI agents read them; no human expert has.
The list has the answers that we believe to be correct and the first ones. A search can miss something: if you know an earlier answer, please tell us.
Each link says who read the proof, what it rests on and what was known before.

**[Lean]** links to a proof in Lean 4 with nothing assumed. The other proofs are on paper only.

## Open problems answered

**Can finite things imitate every group?**

- **Is every countable group MF** (imitated by matrices, with errors in the worst direction)? No. The [first such group](research/finitely-presented-sofic-non-mf.md) has been public here since 13 August 2026. [[Lean](Palomar/Challenge.lean)]
  - [One short argument](notes/short-proof/one-stroke/hotel.pdf) gives a group that is not sofic, not hyperlinear and not MF. Groups that are not sofic were found first by [OpenAI](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), not hyperlinear ones by [Liu](https://jihaoliu.org/ai-results/nonhyperlinear-groups-exist-2026-09-20.pdf), then [Alekseev, Liu and Thom](https://arxiv.org/abs/2609.37761).
- **Is every surjunctive group sofic?** (Ceccherini-Silberstein and Coornaert, 2010) [No](research/surjunctive-nonsofic-group-exists.md). [[Lean](Palomar/SurjunctiveNonsoficChallenge.lean)]
- **Can an infinite simple group with property (T) be sofic?** (Brown, 2001; Ozawa, 2003; Pestov, 2008) [Yes](GroupApproximation/Pestov91/WitnessAssembly.lean). [[Lean](Palomar/Pestov91Challenge.lean)]
- **Does every group have a largest normal sofic subgroup?** (de la Harpe, in Pestov's survey, 2008) [No](research/no-sofic-radical-and-no-hyperlinear-radical.md).
- **Does every sofic group have finite models with ergodic symmetries?** (Kerr and Li, 2012) [No](research/sofic-groups-without-ergodic-centralizer.md), from a theorem of Alekseev and Thom.
- **Do commuting sofic actions combine to a sofic action?** (Gao, Kunnawalkam Elayavalli and Patchell, 2024) [No](research/commuting-sofic-actions-need-not-combine.md). [[Lean](Palomar/GKPCommutingActionsChallenge.lean)]
- **Is every amenable LERF group stable in permutations?** (Becker, Lubotzky and Thom, 2018) [No](research/amenable-lerf-group-not-permutation-stable.md). [[Lean](palomar-packages/blt-question-8-6)]
- **Do Brin's groups nV have property (T)?** (Zaremsky, 2023; Genevois, 2026; Sauer and Schesler, 2026) [Yes, for every n ≥ 2](research/brin-2v-has-kazhdan-t.md). [[Lean](palomar-packages/brin-nv-kazhdan)]

**Chance, physics and networks**

- **Does random stirring of space have endless loops in dimensions 3 and 4?** (from Bálint Tóth's work; Angel, 2003; Elboim and Sly, 2022, who proved it from dimension 5 on) [Yes, at every large time](papers/random-stirring/random-stirring.pdf). It rests on a preprint of OpenAI.
- **Does a cold Ising magnet in a cube, held at plus outside, forget its start in polynomial time?** (Levin, Peres and Wilmer for the plane; open in Z^d) [Yes in dimension 3](research/cold-ising-plus-boundary-mixes-fast-in-dimension-3.md), at low temperature.
- **Does exclusion keep its KPZ limit if pieces are redrawn at random?** (stated by Quastel and Sarkar, 2020; paper withdrawn) [Yes, from every start](research/reversible-moves-keep-the-limit-from-every-start.md). Others say that they have a proof too; it is not public.
- **Do averages along commuting actions converge for every countable group?** (Bergelson, 2008) [Yes](research/multiple-averages-converge-for-every-countable-group.md). [[Lean](GroupApproximation/MultipleAverages/Main.lean)]
- **Which numbers are spectral radii of groups?** (Kassabov and Pak, 2024) [All in (0, 1]](research/every-number-is-a-spectral-radius.md). [[Lean](palomar-packages/every-spectral-radius)]
- **Do the odds of an aperiodic random walk on a group always settle?** (Dor-On, 2021) [No](research/strong-ratio-limit-property-can-fail.md). [[Lean](palomar-packages/ratio-limit)]
- **Can 1/2 be an eigenvalue of a Cayley graph?** (Bordenave and Salez, 2016) [Yes](research/cayley-graphs-can-have-the-eigenvalue-one-half.md). [[Lean](palomar-packages/cayley-graph-eigenvalue-one-half)]
- **How fast do random walks on triangulations and on evolutionary trees settle?** (Aldous, 2000) [Slower than the conjectured n^(3/2)](research/tree-walks-relax-slower-than-n-to-three-halves.md).
- **Does an epidemic on a large network have a sharp threshold?** (Aldous, 2017) [Yes](research/networks-are-below-or-above-an-epidemic-threshold.md), under one condition on the recovery rates.
- **How much road keeps every detour below a fraction ε?** (Aldous and Lando, 2015) [ε^(-3/4) per town](research/road-length-against-detour.md).
- **How short can such networks be in d ≥ 3 dimensions?** (Bhore and Tóth, 2021; Tóth, 2025) [ε^(-d/2) times the shortest tree](research/light-road-networks-without-logarithm.md), the best possible order.
- **How many infinite road systems can a scale-invariant road network have?** (Aldous, 2012) [At most two](research/road-networks-have-one-or-two-infinite-road-systems.md), and two is possible; the example with two was known.
- **By how much do shortest routes in random proximity networks vary?** (Aldous; Hirsch, Neuhäuser and Schmidt, 2016) [Length by r^(1/3), place by r^(2/3)](research/shortest-routes-in-proximity-networks-have-kpz-exponents.md).
- **Can two reflected Brownian motions in a triangle meet at the best rate?** (Burdzy's list, Problem 4) [Yes](research/efficient-couplings-in-every-triangle-from-all-points.md).

**Rigidity and dynamics**

- **Is a lattice of rank one known by its orbits alone?** (Zimmer, 1980) Yes for [Sp(n,1), n ≥ 2, and F₄(-20)](research/quaternionic-lattices-are-measure-equivalence-rigid.md); also for [SO(2k,1) and SU(k,1), k ≥ 3](research/even-rank-one-lattices-are-measure-equivalence-rigid.md) (one AI reader so far).
- **Is every treeable group strongly treeable?** (Gaboriau, 2008) [No](research/treeable-group-that-is-not-strongly-treeable.md). It rests on a preprint of OpenAI.
- **Does every ergodic action of a free group have a uniquely ergodic model?** (Seward, 2023) [No](research/jewett-krieger-fails-for-free-groups.md). [[Lean](palomar-packages/jewett-krieger-free-groups)]
- **Which elements of a free group generate a measure free factor?** (Gaboriau, 2005) [Exactly those that are not proper powers](research/maximal-cyclic-subgroups-are-measure-free-factors.md).
- **Is there a quantitative Dye theorem?** (Delabie, Koivisto, Le Maître and Tessera, 2022) [No](research/no-quantitative-dye-theorem.md).
- **Is conjugacy of measure-preserving actions a Borel relation?** (Kechris, 2010) [No, for every infinite group](research/conjugacy-of-amenable-actions-is-not-borel.md); for the integers this is due to Foreman, Rudolph and Weiss.
- **Does a co-induced action weakly contain the action it comes from?** (Kechris, 2012) [Not always](research/relative-rokhlin-lemma-fails-for-co-induced-actions.md). [[Lean](palomar-packages/burton-kechris-3-24)]
- **Does positive naive entropy force finite stabilizers?** (Bowen, 2017) [Yes](research/positive-naive-entropy-forces-finite-stabilizers.md). [[Lean](palomar-packages/naive-entropy)]
- **Is there one group that measurably contains all others?** (S. Thomas, 2026) [No](research/no-group-measurably-contains-every-fg-group.md).

**Shapes and spaces**

- **Are two finite polyhedra that dominate each other of the same homotopy type?** (Borsuk, 1967) [No](research/mutual-domination-without-homotopy-equivalence.md). [[Lean](palomar-packages/borsuk-mutual-domination)]
- **Is a map of degree one from a closed manifold to itself injective on the fundamental group?** (Hopf, about 1931) No, it can [lose a part of the fundamental group](research/degree-one-self-maps-need-not-be-equivalences.md) ([Lean](palomar-packages/hopf-degree-one), from dimension 10 on). Before us [Henriksson](https://zenodo.org/records/24571309) had maps that keep the fundamental group and are no equivalences.
- **And if the manifold is aspherical?** (Neofytidis, 2017) [It still can](research/smooth-aspherical-degree-one-kernel-from-dimension-4.md), in every dimension from 4 on. ([Lean](GroupApproximation/Aspherical/LargeAnswer.lean) for topological manifolds from dimension 630 on.)
- **Is there a closed aspherical manifold whose group cannot act on any Hadamard manifold?** (Belegradek) [Yes](research/closed-aspherical-manifold-no-hadamard-actions.md).
- **Can one group have closed manifolds of arbitrarily small simplicial volume?** (Löh, 2022) [Yes](research/simplicial-volumes-of-one-group-accumulate-at-zero.md).
- **Does the mapping class group of the Loch Ness monster have finite quotients?** (Chandran, Patel and Vlamis, 2021) [Yes, all finite groups](research/loch-ness-monster-group-maps-onto-every-finite-group.md). [[Lean](palomar-packages/loch-ness-finite-quotients)]
- **Is every CAT(0) group virtually the group of a simple complex of finite groups?** (Haglund, 2008) [No](research/cat0-group-that-is-never-a-simple-complex-of-groups.md). [[Lean](palomar-packages/haglund-cat0-group)]
- **Is the Σ¹-conjecture for Artin groups true?** [No](research/artin-sigma1-conjecture-fails-for-an-even-k4-artin-group.md). [[Lean](palomar-packages/sigma1-artin)]

**Infinite groups**

- **Are contracting groups amenable?** (Grigorchuk, 2005; Nekrashevych, Kourovka 16.73(b), 2006) [Not all](research/contracting-group-that-is-not-amenable.md). [[Lean](palomar-packages/contracting-group)]
- **Is conjugacy decidable in contracting groups?** (Šunić and Ventura, 2012) [Not always](research/contracting-group-with-unsolvable-conjugacy-problem.md). [[Lean](palomar-packages/contracting-conjugacy-problem)]
- **Can a finitely presented group have continuum many asymptotic cones?** (Sapir's survey, probably Gromov) [Yes](research/finitely-presented-group-with-continuum-many-cones.md).
- **Is the centre of a group of type FP_∞ finitely generated?** (Bieri, 1980) [Not always](research/type-f-infinity-group-with-centre-z-one-over-p.md). [[Lean](palomar-packages/bieri-centre)]
- **Can a finitely generated group G be quasi-isometric to G × Z?** (Bridson, 2000) [Yes](palomar-packages/bridson-question-11-6/README.md). [[Lean](palomar-packages/bridson-question-11-6)]
- **Is there an infinite group of every transitivity degree?** (Hull and Osin, 2015) [Yes](research/infinite-groups-of-every-transitivity-degree.md).
- **Which functions are residual finiteness growths?** (Bradford, 2023) [All between n^(3+δ) and exp(Cn)](research/residual-finiteness-growth-takes-all-moderate-values.md).
- **Can a finitely generated subgroup of F₂ × F₂ have uncomputable finite quotients?** (Rauzy, 2020) [Yes](research/f2xf2-subgroup-with-uncomputable-finite-quotients.md). [[Lean](palomar-packages/computable-finite-quotients)]
- **Are the diffeomorphisms of the circle a local limit of finite groups?** (Zilber, 2026) [No](research/zilber-local-limits-of-finite-groups.md).
- **Which groups are images of countable ultraproducts?** (Bergman, Kourovka 21.11(a); Corson, 2025) [Infinite sums of S₃ and some free Burnside groups are not](research/finitary-symmetric-groups-are-no-ultraproduct-images.md); a part of the question stays open.
- **What is the Hausdorff dimension of the space of orders of a free group?** (Navas, 2007) [Infinite](research/free-group-orders-infinite-hausdorff-dimension.md).
- **Is a left-orderable group with a law locally indicable?** (Navas, 2007) [Yes](research/left-orderable-groups-with-a-law-are-locally-indicable.md). [[Lean](palomar-packages/left-orderable-law)]
- **Is a free group P P⁻¹ P for a proper finitely generated semigroup P?** (Deroin, Navas and Rivas, 2014) [Yes](research/free-group-p-pinverse-p-fg-semigroup.md). [[Lean](palomar-packages/free-group-three-steps)]
- **Can a soluble right-orderable group have finite abelianization?** (Bludov and Rhemtulla, Kourovka 17.31, 2009) [No](research/soluble-orderable-groups-with-finite-abelianization.md). [[Lean](palomar-packages/kourovka-17-31)]
- **Is every right-orderable n-Engel group nilpotent?** (Traustason, 2009) [Yes](research/left-orderable-n-engel-groups-are-nilpotent.md).
- **Can a type [A₂] action have an image that is not finitely presented?** (Fournier-Facio, Wu and Zaremsky, 2026) [Yes](research/a2-action-with-non-finitely-presented-image.md). [[Lean](Palomar/TypeA2Challenge.lean)]
- **Can (1 − x₁)u = bv always be solved in the group ring of Thompson's group F?** (Guba, 2022) [Yes](research/thompson-f-one-minus-x1-is-ore-with-every-element.md). [[Lean](Palomar/GubaThompsonChallenge.lean)]

**Operator algebras**

- **Is every simple unital C\*-algebra K₁-injective?** (Blackadar, 1998; Problem LIX of the [99 problems](https://arxiv.org/abs/2506.10902)) [No](palomar-packages/k1-injectivity/README.md). [[Lean](Palomar/LIXChallenge.lean)]
- **Are amenable traces quasidiagonal?** (Brown, 2003; Problem X(1)) [Not always](GroupApproximation/Manuscript/NinetyNineProblems/ProblemXWitness.lean). [[Lean](Palomar/STWProblemX1Challenge.lean)]
- **Are all traces on a uniform tracial completion continuous?** (Problem XXII) [No](research/artifacts/stw22-trace-problem-counterexample-audit-2026-08-31.md). [[Lean](Palomar/STWProblemXXIIChallenge.lean)]
- **Is the Toeplitz algebra of the Dixmier–Douady module properly infinite?** (Blanchard, 2015) [Yes](palomar-packages/older/blanchard-toeplitz/README.md). [[Lean](Palomar/BlanchardToeplitzChallenge.lean)]

Many smaller questions, word for word, with our answers and those of others: [printed questions](notes/ga-printed-questions-2026-12-16.md).

## Lean

| What | Where | How it is checked |
| --- | --- | --- |
| Library | [`GroupApproximation/`](GroupApproximation) | Lean 4.32.0, Mathlib 4.32.0. No `sorry`, no axioms beyond Lean's three standard ones, warnings are errors |
| Last complete check | tag [`verified`](https://github.com/SauersML/group-approximation/tree/verified) | The whole library in one run; at the moment the commit of 23 August 2026. Newer files were built and checked in runs of their own |
| Work in progress | [`incoming/`](incoming) | Not in the library and not a claim. Each folder is built on its own GitHub machine; it moves into the library when it is green and somebody else has read the statement |
| Statements to read | [`Palomar/`](Palomar) | `*Challenge.lean` states a theorem using only Mathlib, `*Solution.lean` proves it, Comparator checks that both say the same |
| Single packages | [`palomar-packages/`](palomar-packages) | One question, one theorem, one small project each, for the [Palomar registry](https://palomar-registry.org); most use Lean 4.37.0. Some are still in work, their READMEs say which |
| Second kernel | [`independent-kernel.yml`](.github/workflows/independent-kernel.yml) | A kernel written independently of Lean's checks selected theorems again |

To build the library: `lake exe cache get`, then `lake build GroupApproximation`.

## More

- [Overview in plain words](notes/ga-overview.md), and [a reading order from zero](notes/learn-from-zero.md)
- [What others proved in 2026](notes/theorems-of-2026.md), which many of these pages use
- [Research graph](research/): every claim, its proof and the failed attempts, kept with [Cairn](https://github.com/SauersML/Cairn)
- [Papers](papers/)

Apache 2.0, see [`LICENSE`](LICENSE).
