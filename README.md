# Group Approximation

## Open problems answered

**Can finite things imitate every group?**

- **Is every countable group MF?** (Dadarlat, 2020) [No](research/finitely-presented-sofic-non-mf.md). [[Lean](Palomar/Challenge.lean)]
- **Is every surjunctive group sofic?** (Ceccherini-Silberstein and Coornaert, 2010) [No](research/surjunctive-nonsofic-group-exists.md). [[Lean](Palomar/SurjunctiveNonsoficChallenge.lean)]
- **Can an infinite simple group with property (T) be sofic?** (Brown, 2001; Ozawa, 2003; Pestov, 2008) [Yes](GroupApproximation/Pestov91/WitnessAssembly.lean). [[Lean](Palomar/Pestov91Challenge.lean)]
- **Does every group have a largest normal sofic subgroup?** (de la Harpe, in Pestov's survey, 2008) [No](research/no-sofic-radical-and-no-hyperlinear-radical.md).
- **Does every sofic group have finite models with ergodic symmetries?** (Kerr and Li, 2012) [No](research/sofic-groups-without-ergodic-centralizer.md).
- **Do commuting sofic actions combine to a sofic action?** (Gao, Kunnawalkam Elayavalli and Patchell, 2024) [No](research/commuting-sofic-actions-need-not-combine.md). [[Lean](Palomar/GKPCommutingActionsChallenge.lean)]
- **Is every amenable LERF group stable in permutations?** (Becker, Lubotzky and Thom, 2018) [No](research/amenable-lerf-group-not-permutation-stable.md). [[Lean](palomar-packages/blt-question-8-6)]
- **Do Brin's groups nV have property (T)?** (Zaremsky, 2023; Genevois, 2026; Sauer and Schesler, 2026) [Yes, for every n ≥ 2](research/brin-2v-has-kazhdan-t.md). [[Lean](palomar-packages/brin-nv-kazhdan)]

**Chance, physics and networks**

- **Does random stirring of space have endless loops in dimensions 3 and 4?** (Bálint Tóth; Angel, 2003; Elboim and Sly, 2022) [Yes, at every large time](papers/random-stirring/random-stirring.pdf).
- **Does a cold Ising magnet in a cube, held at plus outside, forget its start in polynomial time?** (after Levin, Peres and Wilmer) [Yes in dimension 3](research/cold-ising-plus-boundary-mixes-fast-in-dimension-3.md), at low temperature.
- **Does exclusion keep its KPZ limit if pieces are redrawn at random?** (Quastel and Sarkar, 2020) [Yes, from every start](research/reversible-moves-keep-the-limit-from-every-start.md).
- **Do averages along commuting actions converge for every countable group?** (Bergelson, 2008) [Yes](research/multiple-averages-converge-for-every-countable-group.md). [[Lean](GroupApproximation/MultipleAverages/Main.lean)]
- **Which numbers are spectral radii of groups?** (Kassabov and Pak, 2024) [Every number with 0 < r ≤ 1](research/every-number-is-a-spectral-radius.md). [[Lean](palomar-packages/every-spectral-radius)]
- **Do the odds of an aperiodic random walk on a group always settle?** (Dor-On, 2021) [No](research/strong-ratio-limit-property-can-fail.md). [[Lean](palomar-packages/ratio-limit)]
- **Can 1/2 be an eigenvalue of a Cayley graph?** (Bordenave and Salez, 2016) [Yes](research/cayley-graphs-can-have-the-eigenvalue-one-half.md). [[Lean](palomar-packages/cayley-graph-eigenvalue-one-half)]
- **How fast do random walks on triangulations and on evolutionary trees settle?** (Aldous, 2000) [Slower than the conjectured n^(3/2)](research/tree-walks-relax-slower-than-n-to-three-halves.md).
- **Does a deck of cards on the hypercube mix abruptly?** (Lacoin and Salez, 2019) [Yes](research/a-full-deck-on-the-hypercube-mixes-abruptly.md).
- **Does an epidemic on a large network have a sharp threshold?** (Aldous, 2017) [Yes](research/networks-are-below-or-above-an-epidemic-threshold.md), under one condition on the recovery rates.
- **How much road keeps every detour below a fraction ε?** (Aldous and Lando, 2015) [ε^(-3/4) per town](research/road-length-against-detour.md).
- **How short can such networks be in d ≥ 3 dimensions?** (Bhore and Tóth, 2021; Tóth, 2025) [ε^(-d/2) times the shortest tree](research/light-road-networks-without-logarithm.md), the best possible order.
- **How many infinite road systems can a scale-invariant road network have?** (Aldous, 2012) [At most two](research/road-networks-have-one-or-two-infinite-road-systems.md).
- **By how much do shortest routes in random proximity networks vary?** (Aldous; Hirsch, Neuhäuser and Schmidt, 2016) [Length by r^(1/3), place by r^(2/3)](research/shortest-routes-in-proximity-networks-have-kpz-exponents.md).
- **Can two reflected Brownian motions in a triangle meet at the best rate?** (Burdzy's list, Problem 4) [Yes](research/efficient-couplings-in-every-triangle-from-all-points.md).

**Rigidity and dynamics**

- **Is a lattice of rank one known by its orbits alone?** (Zimmer, 1980) Yes for [Sp(n,1), n ≥ 2, and F₄(-20)](research/quaternionic-lattices-are-measure-equivalence-rigid.md); also for [SO(2k,1) and SU(k,1), k ≥ 3](research/even-rank-one-lattices-are-measure-equivalence-rigid.md).
- **Is every treeable group strongly treeable?** (Gaboriau, 2008) [No](research/treeable-group-that-is-not-strongly-treeable.md).
- **Does every ergodic action of a free group have a uniquely ergodic model?** (Seward, 2023) [No](research/jewett-krieger-fails-for-free-groups.md). [[Lean](palomar-packages/jewett-krieger-free-groups)]
- **Which elements of a free group generate a measure free factor?** (Gaboriau, 2005) [Exactly those that are not proper powers](research/maximal-cyclic-subgroups-are-measure-free-factors.md).
- **Is there a quantitative Dye theorem?** (Delabie, Koivisto, Le Maître and Tessera, 2022) [No](research/no-quantitative-dye-theorem.md).
- **Can conjugacy of measure-preserving actions of an infinite group be a Borel relation?** (Kechris, 2010) [Never](research/conjugacy-of-amenable-actions-is-not-borel.md).
- **Does a co-induced action weakly contain the action it comes from?** (Kechris, 2012) [Not always](research/relative-rokhlin-lemma-fails-for-co-induced-actions.md). [[Lean](palomar-packages/burton-kechris-3-24)]
- **Does positive naive entropy force finite stabilizers?** (Bowen, 2017) [Yes](research/positive-naive-entropy-forces-finite-stabilizers.md). [[Lean](palomar-packages/naive-entropy)]
- **Is there one group that measurably contains all others?** (S. Thomas, 2026) [No](research/no-group-measurably-contains-every-fg-group.md).

**Shapes and spaces**

- **Are two finite polyhedra that dominate each other of the same homotopy type?** (Borsuk, 1967) [No](research/mutual-domination-without-homotopy-equivalence.md). [[Lean](palomar-packages/borsuk-mutual-domination)]
- **Is a map of degree one from a closed manifold to itself injective on the fundamental group?** (Hopf, about 1931) [No](research/degree-one-self-maps-need-not-be-equivalences.md). [[Lean](palomar-packages/hopf-degree-one), dimension ≥ 10]
- **Is it injective if the manifold is aspherical?** (Neofytidis, 2017) [No, in every dimension ≥ 4](research/smooth-aspherical-degree-one-kernel-from-dimension-4.md). [[Lean](GroupApproximation/Aspherical/LargeAnswer.lean), topological, dimension ≥ 630]
- **Is there a closed aspherical manifold whose group cannot act on any Hadamard manifold?** (Belegradek) [Yes](research/closed-aspherical-manifold-no-hadamard-actions.md).
- **Can one group have closed manifolds of arbitrarily small simplicial volume?** (Löh, 2022) [Yes](research/simplicial-volumes-of-one-group-accumulate-at-zero.md).
- **Does the mapping class group of the Loch Ness monster have finite quotients?** (Chandran, Patel and Vlamis, 2021) [Yes, all finite groups](research/loch-ness-monster-group-maps-onto-every-finite-group.md). [[Lean](palomar-packages/loch-ness-finite-quotients)]
- **Is every CAT(0) group virtually the group of a simple complex of finite groups?** (Haglund, 2008) [No](research/cat0-group-that-is-never-a-simple-complex-of-groups.md). [[Lean](palomar-packages/haglund-cat0-group)]
- **Is the Σ¹-conjecture for Artin groups true?** [No](research/artin-sigma1-conjecture-fails-for-an-even-k4-artin-group.md). [[Lean](palomar-packages/sigma1-artin)]

**Infinite groups**

- **Are contracting groups amenable?** (Grigorchuk, 2005; Nekrashevych, Kourovka 16.73(b), 2006) [Not all](research/contracting-group-that-is-not-amenable.md). [[Lean](palomar-packages/contracting-group)]
- **Does every finitely generated linear group embed in a finitely presented self-similar group?** (Llosa Isenrich, Schesler and Wu, 2025) [Yes](research/fg-linear-groups-embed-in-fp-self-similar-groups.md).
- **Is conjugacy decidable in contracting groups?** (Šunić and Ventura, 2012) [Not always](research/contracting-group-with-unsolvable-conjugacy-problem.md). [[Lean](palomar-packages/contracting-conjugacy-problem)]
- **Can a finitely presented group have continuum many asymptotic cones?** (Gromov; Sapir's survey) [Yes](research/finitely-presented-group-with-continuum-many-cones.md).
- **Is the centre of a group of type FP_∞ finitely generated?** (Bieri, 1980) [Not always](research/type-f-infinity-group-with-centre-z-one-over-p.md). [[Lean](palomar-packages/bieri-centre)]
- **Can a finitely generated group G be quasi-isometric to G × Z?** (Bridson, 2000) [Yes](palomar-packages/bridson-question-11-6/README.md). [[Lean](palomar-packages/bridson-question-11-6)]
- **Is there an infinite group of every transitivity degree?** (Hull and Osin, 2015) [Yes](research/infinite-groups-of-every-transitivity-degree.md).
- **Which functions are residual finiteness growths?** (Bradford, 2023) [All between n^(3+δ) and exp(Cn)](research/residual-finiteness-growth-takes-all-moderate-values.md).
- **Can a finitely generated subgroup of F₂ × F₂ have uncomputable finite quotients?** (Rauzy, 2020) [Yes](research/f2xf2-subgroup-with-uncomputable-finite-quotients.md). [[Lean](palomar-packages/computable-finite-quotients)]
- **Are the diffeomorphisms of the circle a local limit of finite groups?** (Zilber, 2026) [No](research/zilber-local-limits-of-finite-groups.md).
- **Which groups are images of countable ultraproducts?** (Bergman, Kourovka 21.11(a); Corson, 2025) [Infinite sums of S₃ and some free Burnside groups are not](research/finitary-symmetric-groups-are-no-ultraproduct-images.md).
- **What is the Hausdorff dimension of the space of orders of a free group?** (Navas, 2007) [Infinite](research/free-group-orders-infinite-hausdorff-dimension.md).
- **Is a left-orderable group with a law locally indicable?** (Navas, 2007) [Yes](research/left-orderable-groups-with-a-law-are-locally-indicable.md). [[Lean](palomar-packages/left-orderable-law)]
- **Is a free group P P⁻¹ P for a proper finitely generated semigroup P?** (Deroin, Navas and Rivas, 2014) [Yes](research/free-group-p-pinverse-p-fg-semigroup.md). [[Lean](palomar-packages/free-group-three-steps)]
- **Which permutations of Z are products of class transpositions?** (Kohl, Kourovka 17.59) [Exactly the residue-class-wise affine ones that keep the nonnegative integers](research/ct-z-is-the-rcwa-group-fixing-the-nonnegative-integers.md). [[Lean](GroupApproximation/Kourovka1759/Main.lean)]
- **Can a soluble right-orderable group have finite abelianization?** (Bludov and Rhemtulla, Kourovka 17.31, 2009) [No](research/soluble-orderable-groups-with-finite-abelianization.md). [[Lean](palomar-packages/kourovka-17-31)]
- **Is every right-orderable n-Engel group nilpotent?** (Traustason, 2009) [Yes](research/left-orderable-n-engel-groups-are-nilpotent.md).
- **Can a type [A₂] action have an image that is not finitely presented?** (Fournier-Facio, Wu and Zaremsky, 2026) [Yes](research/a2-action-with-non-finitely-presented-image.md). [[Lean](Palomar/TypeA2Challenge.lean)]
- **Can (1 − x₁)u = bv always be solved in the group ring of Thompson's group F?** (Guba, 2022) [Yes](research/thompson-f-one-minus-x1-is-ore-with-every-element.md). [[Lean](Palomar/GubaThompsonChallenge.lean)]

**Operator algebras**

- **Is every simple unital C\*-algebra K₁-injective?** (Blackadar, 1998; Problem LIX of the [99 problems](https://arxiv.org/abs/2506.10902)) [No](palomar-packages/k1-injectivity/README.md). [[Lean](Palomar/LIXChallenge.lean)]
- **Is every twist of a symmetric group a quantum permutation group?** (Banica, Bichon and Collins, 2006) [No](research/twisted-symmetric-groups-not-quantum-permutation.md). [[Lean](GroupApproximation/TwistedSymmetric/Main.lean)]
- **Are amenable traces quasidiagonal?** (Brown, 2003; Problem X(1)) [Not always](GroupApproximation/Manuscript/NinetyNineProblems/ProblemXWitness.lean). [[Lean](Palomar/STWProblemX1Challenge.lean)]
- **Are all traces on a uniform tracial completion continuous?** (Problem XXII) [No](research/artifacts/stw22-trace-problem-counterexample-audit-2026-08-31.md). [[Lean](Palomar/STWProblemXXIIChallenge.lean)]
- **Is the Toeplitz algebra of the Dixmier–Douady module properly infinite?** (Blanchard, 2015) [Yes](palomar-packages/older/blanchard-toeplitz/README.md). [[Lean](Palomar/BlanchardToeplitzChallenge.lean)]
- **Are rationally K-stable AH algebras K-stable?** (Vaidyanathan) [No](research/artifacts/stw59-rational-k-stability-torsion-euler-tower-2026-09-05.md).

## Lean

**The folders**

| Folder | What is in it |
| --- | --- |
| [`GroupApproximation/`](GroupApproximation) | The library: about 12,000 files, Lean 4.32.0 with Mathlib, no `sorry`, only Lean's three standard axioms |
| [`Palomar/`](Palomar) | Main theorems in two files each: `*Challenge.lean` is the statement in plain Mathlib, `*Solution.lean` the proof from the library |
| [`palomar-packages/`](palomar-packages) | One small project per solved problem, Lean 4.37.0, builds by itself, for the [Palomar registry](https://palomar-registry.org) |
| [`incoming/`](incoming) | New proofs that are being built; they move into the library when they are green |
| [`scripts/`](scripts), [`tools/`](tools) | Builds and checks: axioms, statements against the papers, a [second kernel](.github/workflows/independent-kernel.yml) |

**Inside the library**

| Area | Folders | Contents |
| --- | --- | --- |
| Finite models of groups | [`Sofic`](GroupApproximation/Sofic), [`KunThom`](GroupApproximation/KunThom), [`Kun`](GroupApproximation/Kun), [`Criterion`](GroupApproximation/Criterion), [`Stability`](GroupApproximation/Stability), [`SurjunctiveNonsofic`](GroupApproximation/SurjunctiveNonsofic) | Sofic, hyperlinear and MF groups, what keeps these properties, groups without them, stability |
| Property (T) | [`Kazhdan`](GroupApproximation/Kazhdan), [`PropertyT`](GroupApproximation/PropertyT), [`PropertyTT`](GroupApproximation/PropertyTT), [`Pestov91`](GroupApproximation/Pestov91) | Fixed points, spectral criteria, a simple sofic group with (T) |
| Thompson's and Brin's groups | [`TwoTapes`](GroupApproximation/TwoTapes), [`BrinKazhdan`](GroupApproximation/BrinKazhdan), [`ThompsonOre`](GroupApproximation/ThompsonOre), [`ClassTransposition`](GroupApproximation/ClassTransposition) | 2V has no finite models, nV and property (T), equations in the group ring of F, Kohl's groups |
| Embedding theorems | [`Higman`](GroupApproximation/Higman), [`BooneHigman`](GroupApproximation/BooneHigman), [`BooneHigmanLinear`](GroupApproximation/BooneHigmanLinear), [`Steinberg`](GroupApproximation/Steinberg) | Higman's embedding theorem, the Boone–Higman conjecture for linear and metabelian groups |
| Infinite groups | [`GGT`](GroupApproximation/GGT), [`Algebra`](GroupApproximation/Algebra), [`GroupTheory`](GroupApproximation/GroupTheory), [`Contracting`](GroupApproximation/Contracting), [`BieriCentre`](GroupApproximation/BieriCentre), [`QITimesZ`](GroupApproximation/QITimesZ), [`Sigma1`](GroupApproximation/Sigma1) | Van Kampen diagrams, hyperbolic groups, small cancellation, normal forms, HNN extensions, self-similar groups, finiteness properties |
| Topology | [`CharClass`](GroupApproximation/CharClass), [`AlgTop`](GroupApproximation/AlgTop), [`Aspherical`](GroupApproximation/Aspherical), [`HopfDegreeOne`](GroupApproximation/HopfDegreeOne), [`HomotopyDomination`](GroupApproximation/HomotopyDomination), [`LochNess`](GroupApproximation/LochNess) | Singular homology, vector bundles, Chern classes, maps of degree one, homotopy domination, mapping class groups |
| Operator algebras | [`Analysis`](GroupApproximation/Analysis), [`KOne`](GroupApproximation/KOne), [`KTheory`](GroupApproximation/KTheory), [`Leavitt`](GroupApproximation/Leavitt), [`GraphCStar`](GroupApproximation/GraphCStar), [`STW`](GroupApproximation/STW), [`Toeplitz`](GroupApproximation/Toeplitz) | C\*-algebras, traces, K-theory, graph algebras, answers to the 99 problems |
| Dynamics | [`Dye`](GroupApproximation/Dye), [`JewettKrieger`](GroupApproximation/JewettKrieger), [`MeasureFreeFactor`](GroupApproximation/MeasureFreeFactor), [`MultipleAverages`](GroupApproximation/MultipleAverages), [`CoInduction`](GroupApproximation/CoInduction), [`NaiveEntropy`](GroupApproximation/NaiveEntropy) | Measure-preserving actions, orbit equivalence, ergodic averages, entropy |
| Probability | [`RandomWalk`](GroupApproximation/RandomWalk), [`KassabovPak`](GroupApproximation/KassabovPak), [`HalfEigenvalue`](GroupApproximation/HalfEigenvalue), [`MixingDiameter`](GroupApproximation/MixingDiameter), [`Percolation`](GroupApproximation/Percolation), [`Ising`](GroupApproximation/Ising) | Random walks on groups, spectra of Cayley graphs, mixing times, percolation |
| Decidability | [`Computability`](GroupApproximation/Computability), [`EffectiveDynamics`](GroupApproximation/EffectiveDynamics), [`FiniteShadows`](GroupApproximation/FiniteShadows) | Word problems, how hard properties of groups are to decide |
| Our papers | [`Manuscript`](GroupApproximation/Manuscript) | The papers on MF groups, sentence by sentence |

To build the library: `lake exe cache get`, then `lake build GroupApproximation`.

## More

- [Short paper](notes/short-proof/one-stroke/hotel.pdf): a group that is not sofic, not hyperlinear and not MF
- [Overview in plain words](notes/ga-overview.md), and [a reading order from zero](notes/learn-from-zero.md)
- [What others proved in 2026](notes/theorems-of-2026.md)
- [Research graph](research/): claims, proofs and failed attempts, kept with [Cairn](https://github.com/SauersML/Cairn)
- [Papers](papers/)

Apache 2.0, see [`LICENSE`](LICENSE).
