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
- **Is every linear sofic group sofic?** (Arzhantseva and Păunescu, 2012) [No](research/linear-sofic-nonsofic-in-every-characteristic.md).
- **Is every left-orderable or locally indicable group sofic?** (Jaikin-Zapirain and López-Álvarez, 2018; Kielak and Sun, 2024) [Not all](research/locally-indicable-group-that-is-not-hyperlinear.md). [[Lean](palomar-packages/locally-indicable-nonsofic)]
- **Is every unimodular random graph that excludes a minor a limit of finite graphs?** (Solé-Pi, 2025) [Yes](research/unimodular-graphs-that-exclude-a-minor-are-limits.md).
- **Is a connected unimodular Lie group sofic if its quotient by the radical is?** (Bowen and Burton, 2021) [No](research/connected-lie-group-that-is-not-sofic.md).
- **Do extreme sofic embeddings exist for every sofic group?** (Păunescu, 2014) [No](research/sofic-group-without-extreme-sofic-embeddings.md).

**Chance, physics and networks**

- **Does random stirring of space have endless loops in dimensions 3 and 4?** (Bálint Tóth; Angel, 2003; Elboim and Sly, 2022) [Yes, at every large time](papers/random-stirring/random-stirring.pdf). [[Lean](https://github.com/SauersML/group-approximation/tree/palomar-packages/random-stirring-infinite-cycles)]
- **Is every stationary state of a stochastic Ising model with short-range forces an equilibrium (Gibbs) state in dimensions d ≥ 3?** (Holley and Stroock, 1977; Liggett, 1985) [No, for every d ≥ 4](research/finite-range-allows-stationary-without-gibbs.md), with couplings that depend on the place. [[Paper](papers/one-equilibrium/one-equilibrium.pdf)]
- **Does Glauber dynamics for the Ising model in a box of dimension d ≥ 3, with plus boundary, mix in a time polynomial in the side length?** (Martinelli and Toninelli, 2009) [Yes, at low temperature](research/cold-ising-mixes-fast-in-every-dimension.md).
- **Are elastic displacements bounded in every domain, however rough its boundary?** (Maz'ya, 2018, Problem 42) [Not in nearly incompressible materials](research/elastic-fields-are-unbounded-for-large-alpha.md); [yes for every Poisson ratio from -1 to 0.4819](research/elastic-fields-are-bounded-in-arbitrary-domains.md).
- **Started from all plus or all minus with probability 1/2 each, is the cold Ising model on the torus near equilibrium after polynomial time in dimension d ≥ 3?** (Gheissari and Sinclair, 2021) [Yes, at low temperature](research/cold-ising-on-the-torus-is-fast-from-a-ground-state.md). [[Lean](GroupApproximation/Ising/Torus)]
- **Does exclusion keep its KPZ limit if pieces are redrawn at random?** (claimed by Quastel and Sarkar, 2020, with a proof that was later withdrawn for a gap; from all starts left open there) [Yes, from every start of linear growth](research/reversible-moves-keep-the-limit-from-every-start.md). [[Lean, given the limit of one exclusion process](GrowthGivenExclusion/OneParameter.lean)]
- **Do commuting actions of a countable group have exactly one invariant mean on their multiple correlations?** (Bergelson, 2008, Question 11.8) [Yes, and the triangular averages converge in L² along every generating random walk](research/multiple-averages-converge-for-every-countable-group.md). [[Lean](GroupApproximation/MultipleAverages/Main.lean)] [[Paper](papers/one-mean/one-mean.pdf)]
- **Which numbers are spectral radii of groups?** (Kassabov and Pak, 2024) [Every number with 0 < r ≤ 1](research/every-number-is-a-spectral-radius.md). [[Lean](palomar-packages/every-spectral-radius)]
- **Do the odds of an aperiodic random walk on a group always settle?** (Dor-On, 2021) [No](research/strong-ratio-limit-property-can-fail.md). [[Lean](palomar-packages/ratio-limit)]
- **Can 1/2 be an eigenvalue of a Cayley graph?** (Bordenave and Salez, 2016) [Yes](research/cayley-graphs-can-have-the-eigenvalue-one-half.md). [[Lean](palomar-packages/cayley-graph-eigenvalue-one-half)]
- **How fast do random walks on triangulations and on evolutionary trees settle?** (Aldous, 2000) [Slower than the conjectured n^(3/2), by a power of n](research/tree-walks-relax-slower-than-n-to-three-halves.md). [[Lean](GroupApproximation/FlipWalk/PowerMain.lean)]
- **Does a deck of cards on the hypercube mix abruptly?** (Hermon and Salez, 2019) [Yes](research/a-full-deck-on-the-hypercube-mixes-abruptly.md). [[Lean](GroupApproximation/FullDeck/Main.lean)]
- **Does an epidemic on a large network have a sharp threshold?** (Aldous, 2017) [Yes](research/networks-are-below-or-above-an-epidemic-threshold.md), under one condition on the recovery rates.
- **How much road keeps every detour below a fraction ε?** (Aldous and Lando, 2015) [ε^(-3/4) per town](research/road-length-against-detour.md).
- **How short can such networks be in d ≥ 3 dimensions?** (Bhore and Tóth, 2021; Tóth, 2025) [ε^(-d/2) times the shortest tree](research/light-road-networks-without-logarithm.md), the best possible order. [[Lean](palomar-packages/light-road-networks)]
- **How many infinite road systems can a scale-invariant road network have?** (Aldous, 2012) [At most two](research/road-networks-have-one-or-two-infinite-road-systems.md).
- **By how much do shortest routes in random planar proximity networks (Gabriel, relative neighbourhood, Delaunay) vary?** (Aldous; Hirsch, Neuhäuser and Schmidt, 2016) [Length by r^(1/3), place by r^(2/3)](research/shortest-routes-in-proximity-networks-have-kpz-exponents.md). [[Paper](papers/proximity-routes/proximity-routes.pdf)]
- **Can two reflected Brownian motions in a triangle meet at the best rate?** (Burdzy's list, Problem 4) [Yes](research/efficient-couplings-in-every-triangle-from-all-points.md).
- **Can two reflected Brownian motions with the same noise stay apart in a bounded smooth planar domain?** (Burdzy, Chen and Jones, 2006; Burdzy's list, Problem 5(i)) [No, however many holes it has](research/synchronous-reflected-brownian-motions-converge.md).
- **Are excursions of random Eulerian circuits on the d-torus, d ≥ 3, always tiny or huge?** (Aldous, 2003) [Yes, never in between](research/random-eulerian-circuits-have-no-medium-excursions.md).
- **From which directions does Brownian motion approach its exit point in dimension d ≥ 3?** (Burdzy's list, Problem 1) [From all, or from exactly one half](research/brownian-approach-directions-sphere-or-hemisphere.md).
- **Does an infinite empire appear in finite time if neighbouring regions merge at rate 1?** (Aldous, 2010) [No, nor at any bounded rates](research/bounded-merger-rates-never-make-an-infinite-empire.md).
- **Does the random walk on a transitive graph of bounded degree mix within diameter squared?** (Peres, 2009) [No, it can need D² log D](research/mixing-on-transitive-graphs-can-exceed-diameter-squared.md). [[Lean](GroupApproximation/MixingDiameter/Main.lean)]
- **Are Ising updates in fixed order at most a constant factor slower than random ones?** (Levin, Peres and Wilmer, 2009) [No, it can be n times slower](research/ising-sweeps-can-be-n-times-slower-than-random.md).
- **Do cities in the Aldous–Huang model grow at the predicted rates?** (Aldous and Huang, 2012) [Yes, above the predicted border](research/spatial-city-growth-has-the-predicted-phases.md).
- **Can Fleming–Viot particles die infinitely often in finite time in a bounded Lipschitz domain?** (Burdzy's list, Problem 6) [Yes, with N ≥ 3, d ≥ 3](research/fleming-viot-particles-in-steep-lipschitz-domains.md).
- **Is critical percolation in the plane universal?** (Langlands, Pouliot and Saint-Aubin, 1994; Beffara, 2007) [Yes for fair colours on periodic triangulations with box crossings](research/fair-coin-triangulations-have-cardys-formula.md).
- **Is the flux of K-exclusion with jumps in one direction continuously differentiable and strictly concave?** (Seppäläinen, 2001) [Yes, for every K](papers/k-exclusion-flux/k-exclusion-flux.pdf) ([strictly concave](research/k-exclusion-has-a-strictly-concave-flux.md), [continuously differentiable](research/k-exclusion-has-a-continuously-differentiable-flux.md)), [with a Hölder continuous slope](research/k-exclusion-flux-has-a-hoelder-continuous-slope.md). [[Lean, both properties](GroupApproximation/KExclusion/Whole/PaperFlux.lean)] [[Palomar package](https://github.com/SauersML/group-approximation/tree/palomar-packages/k-exclusion-flux)]
- **Does the exclusion process have cutoff on expanders?** (Hermon, Kozma and Salez, 2026) [Yes, on random regular graphs, Ramanujan graphs and transitive expanders of bounded degree, at half the relaxation time times log N](research/exclusion-on-expanders-has-cutoff.md). [[Paper](papers/exclusion-expanders/exclusion-expanders.pdf)]
- **Can particles whose forces prefer no direction form a crystal at positive temperature?** (Israel, 1975; Ruelle, 2020) [Yes, in every dimension d ≥ 2, for a summable many-body interaction of long range](papers/crystals/crystals.pdf); [the claim page](research/particles-that-like-mirror-images-form-a-crystal.md). Radial pair potentials stay open.
- **Which merger rates of neighbouring empires create an infinite empire?** (Aldous, Ong and Zhou, 2010) [Rates f(border) with ∫ dx/(x f(x)) finite](research/empires-percolate-iff-the-osgood-integral-is-finite.md).

**Rigidity and dynamics**

- **Is every mixing action of a connected subgroup on a homogeneous space mixing of all orders?** (Starkov, 1993) [Yes, and so is every mixing action of a connected locally compact group](research/continuous-mixing-actions-of-connected-lie-groups.md). [[Paper](papers/mixing-in-connected-time/mixing-in-connected-time.pdf)]
- **Is every mixing action of R^n, n ≥ 2, mixing of all orders?** (Ryzhikov, 1992 for R²; 2024 for R^n) [Yes](research/mixing-actions-of-rn-are-mixing-of-all-orders.md). [[Lean](https://github.com/SauersML/group-approximation/tree/palomar-packages/mixing-of-all-orders)] [[Paper](papers/mixing-in-continuous-time/mixing-in-continuous-time.pdf)]
- **For which countable abelian groups does mixing imply mixing of all orders?** (Tikhonov, 2016) [Exactly for those that contain neither Z², nor the square of a Prüfer group, nor an infinite direct sum of nontrivial finite groups](research/which-abelian-groups-have-mixing-of-all-orders.md). [The answer for continuous actions of all locally compact abelian groups](research/locally-compact-abelian-groups-mixing-of-all-orders.md). [[Paper](papers/mixing-and-groups/mixing-and-groups.pdf)]
- **For which countable infinite linear groups does mixing imply mixing of all orders?** (Tikhonov, 2016, for a given group) [Exactly for the finite extensions of infinite subgroups of Q plus finitely many Prüfer groups for different primes; among finitely generated groups, only for the virtually infinite cyclic ones](research/linear-groups-for-which-mixing-gives-all-orders.md).
- **Is every group with the same orbits as a lattice of rank one again such a lattice, up to a finite group?** (Zimmer, 1980) Yes for [Sp(n,1), n ≥ 2, and F₄(-20)](research/quaternionic-lattices-are-measure-equivalence-rigid.md) [[Lean, for Sp(n,1)](GroupApproximation/Taut/Frame/Explicit.lean)] [[Lean, for the Cayley plane](GroupApproximation/Taut/Frame/PlaneFinal.lean)]; also for [SO(2k,1) and SU(k,1), k ≥ 3](research/even-rank-one-lattices-are-measure-equivalence-rigid.md) [[Lean](https://github.com/SauersML/group-approximation/tree/palomar-packages/rank-one-me-rigidity-real-complex)].
- **Is every treeable group strongly treeable?** (Gaboriau, 2000) [No](research/treeable-group-that-is-not-strongly-treeable.md). [[Lean](GroupApproximation/Treeable/TreeableNotStrong.lean)]
- **Do all free actions of a group have the same geometric dimension?** (Gaboriau, 2002) [No](research/torsion-free-hyperbolic-treeable-not-strongly-treeable.md). [[Lean](GroupApproximation/Treeable/Dimension.lean)]
- **Does every ergodic action of a free group have a uniquely ergodic model?** (Seward, 2023) [No](research/jewett-krieger-fails-for-free-groups.md). [[Lean](palomar-packages/jewett-krieger-free-groups)]
- **Which elements of a free group generate a measure free factor?** (Gaboriau, 2005) [Exactly those that are not proper powers](research/maximal-cyclic-subgroups-are-measure-free-factors.md).
- **Is there a quantitative Dye theorem?** (Delabie, Koivisto, Le Maître and Tessera, 2022) [No](research/no-quantitative-dye-theorem.md). [[Paper](papers/dye-rate/dye-rate.pdf)]
- **Can conjugacy of measure-preserving actions of an infinite group be a Borel relation?** (Kechris, 2010) [Never](research/conjugacy-of-amenable-actions-is-not-borel.md).
- **Does a co-induced action weakly contain the action it comes from?** (Kechris, 2012) [Not always](research/relative-rokhlin-lemma-fails-for-co-induced-actions.md). [[Lean](palomar-packages/burton-kechris-3-24)]
- **Does positive measure naive entropy force finite stabilizers?** (Bowen, 2017) [Yes; for topological naive entropy, no](research/positive-naive-entropy-forces-finite-stabilizers.md). [[Lean](palomar-packages/naive-entropy)]
- **Is there one group that measurably contains all others?** (S. Thomas, 2026) [No](research/no-group-measurably-contains-every-fg-group.md).
- **Does one integrability rate serve all pairs of free ergodic actions of an amenable group?** (Delabie, Koivisto, Le Maître and Tessera, 2020) [No, for every infinite finitely generated amenable group](research/no-quantitative-ornstein-weiss-theorem.md).
- **Is a free action treeable if it weakly contains a free treeable action?** (Burton and Kechris, 2016) [Yes](research/treeability-goes-up-under-weak-containment.md). [[Lean](GroupApproximation/Treeable/GoesUp.lean)]
- **Is every Borel action of the lamplighter group Z/2 ≀ Z hyperfinite?** (Grebík, Marks, Rozhoň and Shinko, 2026) [Yes, also for Z/2 ≀ Z^d](research/locally-finite-by-nilpotent-borel-actions-hyperfinite.md).

**Shapes and spaces**

- **Are two finite polyhedra that dominate each other of the same homotopy type?** (Borsuk, 1967) [No](research/mutual-domination-without-homotopy-equivalence.md). [[Lean](palomar-packages/borsuk-mutual-domination)]
- **Is a map of degree one from a closed manifold to itself injective on the fundamental group?** (Hopf, about 1931) [No](research/degree-one-self-maps-need-not-be-equivalences.md). [[Lean](palomar-packages/hopf-degree-one), dimension ≥ 10]
- **Is it injective if the manifold is aspherical?** (Neofytidis, 2017, Problem 1.2) [No, in every dimension ≥ 4](research/smooth-aspherical-degree-one-kernel-from-dimension-4.md). [[Lean](GroupApproximation/Aspherical/LargeAnswer.lean), topological, dimension ≥ 630]
- **Is the inclusion of semi-simplicial sets into positive polygraphs, by the orientals, a left Quillen equivalence?** (Henry, 2018, Conjecture 6.4.1) [No](research/whitehead-products-vanish-with-strict-interchange.md). [[Lean](GroupApproximation/StrictCat/Poly/ConjectureFails.lean)] [[Lean, for the nerve](GroupApproximation/StrictCat/NotAnEquivalence.lean)] [[Paper](papers/crossing-bars/crossing-bars.pdf)]
- **Is there a closed aspherical manifold whose group acts only trivially by isometries on every Hadamard manifold?** (Belegradek) [Yes, in every dimension ≥ 6](research/closed-aspherical-manifold-no-hadamard-actions.md), [and in dimensions 4 and 5](research/closed-aspherical-n-manifold-generated-by-copies.md).
- **Can one group have closed manifolds of arbitrarily small simplicial volume?** (Löh, 2022) [Yes](research/simplicial-volumes-of-one-group-accumulate-at-zero.md).
- **Does the mapping class group of the Loch Ness monster have finite quotients?** (Chandran, Patel and Vlamis, 2021) [Yes, all finite groups](research/loch-ness-monster-group-maps-onto-every-finite-group.md). [[Lean](palomar-packages/loch-ness-finite-quotients)]
- **Is every CAT(0) group virtually the group of a simple complex of finite groups?** (Haglund, 2008) [No](research/cat0-group-that-is-never-a-simple-complex-of-groups.md). [[Lean](palomar-packages/haglund-cat0-group)]
- **Is the Σ¹-conjecture for Artin groups true?** [No](research/artin-sigma1-conjecture-fails-for-an-even-k4-artin-group.md). [[Lean](palomar-packages/sigma1-artin)]
- **Do two quasi-homeomorphic ANRs have the same shape?** (Borsuk, 1975) [No](research/quasi-homeomorphic-anrs-of-different-homotopy-type.md).
- **Can a smooth locally CAT(−1) manifold with sphere at infinity have no nonpositively curved Riemannian metric?** (Davis, Januszkiewicz and Lafont, 2012) [Yes, in every dimension n ≥ 4](research/smooth-cat-minus-one-n-manifolds-not-riemannian.md).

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
- **Does every hyperbolic group embed quasi-isometrically in a finitely presented simple group?** (Zaremsky, 2022) [Yes](research/hyperbolic-groups-undistortedly-embed-in-fp-simple-groups.md).
- **How undecidable is it whether a finite presentation defines a simple group?** (Miller, 1992; Chiodo, 2011) [Exactly Π⁰₂-complete](research/simplicity-of-fp-groups-is-pi2-complete.md).
- **Is the braided Thompson group bV acyclic?** (Zaremsky, Problem 2.9, 2023) [Yes](research/braided-thompson-group-bv-is-acyclic.md).
- **Is there a duality group whose dualizing module is not free abelian?** (Bieri, 1976) [Yes, in every dimension n ≥ 3](research/duality-group-with-non-free-dualizing-module.md).

**Operator algebras**

- **Is every simple unital C\*-algebra K₁-injective?** (Blackadar, 1998; Problem LIX of the [99 problems](https://arxiv.org/abs/2506.10902)) [No](palomar-packages/k1-injectivity/README.md). [[Lean](Palomar/LIXChallenge.lean)]
- **Is every twist of a symmetric group a quantum permutation group?** (Banica, Bichon and Collins, 2006) [No](research/twisted-symmetric-groups-not-quantum-permutation.md). [[Lean](GroupApproximation/TwistedSymmetric/Main.lean)]
- **Are amenable traces quasidiagonal?** (Brown, 2003; Problem X(1)) [Not always](GroupApproximation/Manuscript/NinetyNineProblems/ProblemXWitness.lean). [[Lean](Palomar/STWProblemX1Challenge.lean)]
- **Are all traces on a uniform tracial completion continuous?** (Problem XXII) [No](research/artifacts/stw22-trace-problem-counterexample-audit-2026-08-31.md). [[Lean](Palomar/STWProblemXXIIChallenge.lean)]
- **Is the Toeplitz algebra of the Dixmier–Douady module properly infinite?** (Blanchard, 2015) [Yes](palomar-packages/older/blanchard-toeplitz/README.md). [[Lean](Palomar/BlanchardToeplitzChallenge.lean)]
- **Are rationally K-stable AH algebras K-stable?** (Vaidyanathan) [No](research/artifacts/stw59-rational-k-stability-torsion-euler-tower-2026-09-05.md).
- **Do two nuclear C\*-algebras with a common nuclear subalgebra always lie in one nuclear algebra?** (Farah, Hirshberg and Vignati, 2017) [No](research/kirchberg-algebras-do-not-amalgamate.md).
- **Is every W\*-bundle with hyperfinite II₁ fibres over a compact metrizable space trivial?** (Bosa, Brown, Sato, Tikuisis, White and Winter, 2015) [No](research/nontrivial-w-star-bundle-with-r-fibres-exists.md).

## Smaller problems answered

**Can finite things imitate every group?**

- **Is every flexibly permutation-stable group permutation-stable?** (Lubotzky, Kourovka 21.85) [No](research/flexible-and-strict-permutation-stability-differ.md).
- **Is an action of a free product sofic if its restrictions to the factors are?** (Gao, Kunnawalkam Elayavalli and Patchell, 2024) [Yes](research/free-products-of-sofic-actions-are-sofic.md).
- **Is a group sofic if its unlabelled Cayley graph is a limit of finite graphs?** (Timár, 2011) [No](research/soficity-not-visible-in-unlabelled-cayley-graphs.md).
- **Is a group that is linear sofic in prime characteristic also linear sofic over Q?** (Stolz, 2013) [No](research/linear-soficity-depends-on-the-characteristic.md).
- **Can a nonabelian simple group be approximated by finite solvable groups?** (Nikolov, Schneider and Thom, 2017) [Yes](research/simple-group-sofic-by-finite-p-groups.md).
- **Is soficity of a monoid determined by its units and how they act from the right?** (Kambites, 2014) [No](research/soficity-of-monoids-depends-on-nonunit-products.md). [[Lean](palomar-packages/kambites-question-5-4)]
- **Is every torsion group Ulam stable?** (Fournier-Facio and Rangarajan, 2023) [No](research/torsion-groups-need-not-be-ulam-stable.md).
- **Do Cannizzo's four notions of a sofic monoid agree, and is every N-action sofic?** (Cannizzo, 2015) [No, only two agree; yes, every N-action](research/open-remarks-of-cannizzo-on-sofic-monoids.md).
- **Is there a residually finite Frobenius stable group without property (T₂)?** (Fournier-Facio, 2026) [Yes](research/rf-frobenius-stable-kazhdan-group-without-t2.md).
- **Is every extension of a sofic group by a weakly sofic kernel weakly sofic?** (Glebsky, 2023) [Yes](research/gem-weakly-sofic-by-sofic-is-weakly-sofic.md).
- **Is there a periodic minimal non-sofic group of unbounded exponent?** (Ersoy, 2026) [Yes, continuum many](research/periodic-minimal-nonsofic-unbounded-exponent.md).
- **Can a linear group of exponential growth have a polynomial sofic profile?** (Arzhantseva and Cherix, 2024) [Yes, Z ≀ Z](research/linear-group-exponential-growth-small-sofic-profile.md). [[Lean](palomar-packages/older/sofic-profile)]
- **Is the growth of a sofic group always bounded by its sofic profile?** (Arzhantseva and Cherix, 2024) [No](research/linear-group-exponential-growth-small-sofic-profile.md). [[Lean](palomar-packages/older/sofic-profile)]
- **Can the sofic profile of a LEF group be strictly smaller than its LEF growth?** (Bradford, 2021) [Yes](research/linear-group-exponential-growth-small-sofic-profile.md). [[Lean](palomar-packages/older/sofic-profile)]
- **Is there an unstable finitely generated group that is fixed-radius BS-rigid?** (Becker, Lubotzky and Mosheiff, 2022) [Yes](research/unstable-group-with-linear-query-tester.md). [[Lean](palomar-packages/older/unstable-rigid)]
- **Can a finitely presented group be polynomially testable but not stable?** (Bradford, 2026) [Yes](research/unstable-group-with-linear-query-tester.md).
- **Is the right-angled Coxeter group of K₃,₃ Hilbert-Schmidt stable?** (Spaas, 2026) [No, not even very flexibly](research/virtual-f2xf2-retract-forbids-flexible-stability.md).
- **Are Berlai's doubles of SL_n(Z[1/p]) over free groups sofic?** (Berlai, 2015) [No, for n ≥ 6](research/berlai-doubles-over-free-groups-are-nonsofic.md).
- **Does a non-sofic quotient of a uniform lattice always induce a non-co-sofic random subgroup?** (Gelander, 2026) [No](research/one-cayley-graph-for-a-sofic-and-a-nonsofic-group.md).
- **Does matricial stability imply Hilbert–Schmidt stability?** (Eilers, Shulman and Sørensen, 2018) [No](research/matricial-stability-does-not-imply-hs-stability.md).
- **Is there a stable group that is not polynomially stable?** (Becker, Lubotzky and Mosheiff, 2022) [Yes, BS(1,m) for every m ≥ 2](research/bs1m-is-stable-but-not-polynomially-stable.md).
- **Is every finitely presented Sol-approximated group residually finite-solvable?** (Thom, 2018) [No](research/fp-nil-approximated-group-is-not-residually-finite.md).
- **Is the wreath product of a finite group with Z always locally stable?** (Bradford, 2022) [Yes](research/finite-group-wreath-z-is-locally-permutation-stable.md).
- **Is there a sofic torsion-free Tarski monster?** (Ersoy, 2026) [Yes](research/sofic-torsion-free-tarski-monsters-exist.md).
- **Can 1/4 in the definition of linear sofic groups be raised in positive characteristic?** (Arzhantseva and Cherix, 2020) [Up to 1/2, and no further](research/linear-sofic-approximations-regular-on-cyclic-subgroups.md).
- **Is a monoid sofic if its units and their orbit quotients are sofic?** (Kambites, 2014) [No](research/sofic-units-do-not-make-a-monoid-sofic.md). [[Lean](GroupApproximation/SurjunctiveNonsofic/NonsoficMonoid.lean)]
- **Do left and right soficity coincide for monoids?** (Ceccherini-Silberstein and Coornaert, 2013) [No](research/sofic-units-do-not-make-a-monoid-sofic.md). [[Lean](GroupApproximation/SurjunctiveNonsofic/NonsoficMonoid.lean)]
- **Is a locally compact group sofic exactly when its Poisson relation is sofic?** (Bowen and Burton, 2021) [No, only one direction holds](research/poisson-relation-of-a-sofic-group-is-sofic.md).
- **Is a locally compact group sofic if the relation of a section is sofic?** (Bowen and Burton, 2021) [No](research/bowen-burton-section-and-poisson-conjectures-fail.md). [[Lean](palomar-packages/sofic-section-conjecture)]
- **Is the hyperlinear profile of a free product bounded by those of the factors?** (Arzhantseva and Cherix, 2020) [Yes, with an exponent O(log n)](research/free-products-cost-little-in-the-hyperlinear-profile.md).
- **Do optimal linear sofic approximations also exist in positive characteristic?** (Mallahi-Karai and Mohammadi Yekta, 2021) [Yes, over every field](research/linear-sofic-approximations-regular-on-cyclic-subgroups.md).
- **Is every exact group hyperlinear?** (Pestov, 2008) [No](research/exact-groups-need-not-be-hyperlinear.md).
- **Are unrestricted wreath products of sofic groups sofic?** (Brude and Sasyk, 2020) [Not always](research/unrestricted-wreath-of-sofic-groups-can-be-nonsofic.md).
- **Is every linear unimodular locally compact group sofic?** (Bowen and Burton, 2021) [No](research/irrational-clock-groups-are-not-sofic.md). [[Lean](palomar-packages/sofic-section-conjecture)]
- **Does a Krein–Milman theorem hold for sofic embeddings?** (Munteanu and Păunescu, 2021) [For F₂ yes, for SL₃(Z) no](research/extreme-sofic-embeddings-dense-or-closed.md).
- **Has every sofic embedding at most countably many extreme cuts?** (Munteanu and Păunescu, 2026) [Yes](research/extreme-sofic-embeddings-dense-or-closed.md).
- **Are sofic embeddings with conjugate amplifications conjugate?** (Munteanu and Păunescu, 2026) [Yes, for groups with property (T)](research/extreme-sofic-embeddings-dense-or-closed.md).
- **Is every finitely presented group stable in p-adic matrices?** (Fournier-Facio, 2021) [No, not the Heisenberg group](research/nonabelian-nilpotent-groups-not-p-adically-stable.md).
- **Is there a cancellative strongly sofic monoid that lies in no group?** (Ceccherini-Silberstein, Coornaert and Phung, 2024) [Yes, Malcev's monoid of 1937](research/malcev-monoid-is-strongly-sofic.md). [[Lean](GroupApproximation/Sofic/MalcevMonoid.lean)]
- **Is G ⋊ Z MF for every MF group G?** (Korchagin, 2017) [Not always](research/mf-not-closed-under-integer-extensions.md).
- **Is every MF group hyperlinear?** (Pestov, 2008) [No](research/kt-doubles-are-mf-but-not-hyperlinear.md).
- **Are free products and graph products of linear sofic groups linear sofic?** (Alekseev and Bradford, 2026) [Yes](research/linear-sofic-groups-closed-under-graph-products.md).
- **Are free products and graph products of weakly sofic groups weakly sofic?** (Alekseev and Bradford, 2026) [Yes](research/every-weakly-sofic-group-is-in-class-s.md).
- **Is every flexibly testable system of relations testable?** (Becker, Lubotzky and Mosheiff, 2020) [No](research/flexible-and-strict-permutation-stability-differ.md).

**Chance, physics and networks**

- **Does a well-connected observed network show that the true network is well connected?** (Aldous, 2016; Aldous and Li, 2018) [Yes, up to a small share of vertices](research/observed-connectivity-certifies-true-connectivity.md).
- **How much road does a nearly straight scale-invariant road network need?** (Aldous, 2012) [α^(-3/4) per unit area for mean detour α](research/least-road-for-nearly-straight-random-networks.md).
- **Must a Steiner spanner miss the best length or the best number of edges?** (Bhore and Tóth, 2021) [No, for every d ≥ 3](research/light-and-sparse-steiner-spanners.md).
- **Do homogeneous potentials reach the limit cost of an online spanning tree?** (Shmalo, 2026) [Yes](research/homogeneous-potentials-reach-spanning-tree-cost.md).
- **Can a stationary flow on Z² with divergence 1 have a finite mean square root?** (Tsirelson, 2007) [No](research/growth-is-the-price-of-moving-everything-to-infinity.md). [[Lean](GroupApproximation/StationaryFlow)]
- **Does the online spanning tree cost converge at a polynomial rate?** (Shmalo, 2026) [Yes, at least like n^(-1/13)](research/online-spanning-tree-cost-has-a-polynomial-rate.md).
- **Does finite road length between random towns force finite length of major roads?** (Aldous, 2012) [No](research/finite-road-length-does-not-bound-the-major-roads.md).
- **Does the largest common subtree of two random cladograms grow like n^γ?** (Aldous, 2003) [Yes; for the coalescent γ < 1/2](research/largest-common-subtree-has-an-exponent.md).
- **Can two reflected Brownian motions in a bounded domain stay apart for ever, looking ahead?** (Bramson, Burdzy and Kendall, 2013) [Yes, if it is Lipschitz, d ≥ 2](research/every-lipschitz-domain-has-look-ahead-shy-couplings.md).
- **In a scale-invariant road network, do merging infinite routes force one common exit?** (Aldous, 2012) [No](research/merging-routes-do-not-force-a-common-exit.md).
- **Can two reflected Brownian motions stay apart forever in a disc with an off-centre hole?** (Benjamini, Burdzy and Chen, 2007) [No](research/convex-ring-has-a-shy-coupling-only-if-it-can-be-rotated.md).
- **Can three Fleming–Viot particles die infinitely often in finite time in a plane Lipschitz polygon?** (Burdzy's list, Problem 6) [No, if every corner has at least 15°](research/fleming-viot-three-particles-corners-from-15-degrees.md).
- **Does the longest route from a point in a scale-invariant road network have finite mean?** (Aldous, 2012) [Not always](research/six-answers-on-scale-invariant-road-networks.md).
- **Is the scale-invariant road network on k random points of length about ℓk?** (Aldous, 2012) [Not always, up to k^(5/2−δ)](research/six-answers-on-scale-invariant-road-networks.md).
- **If routes between small discs agree in the middle, do they share one gate?** (Aldous, 2012) [Not always](research/six-answers-on-scale-invariant-road-networks.md).
- **If size counts at least twice as much as distance, does one city win?** (Aldous, 2007) [Yes](research/one-city-wins-when-size-beats-distance.md).
- **Can two cities share the population for ever below β/α = 2/√3?** (Ferudun, 2026) [Yes, from 1.154 on](research/one-city-wins-when-size-beats-distance.md).
- **Must all routes to infinity merge if each point of a scale-invariant network has only one?** (Aldous, 2012) [No](research/one-route-to-infinity-does-not-force-merging.md).
- **How fast do reversible coagulation–fragmentation processes relax?** (Aldous, 2012) [In bounded time exactly below the condensation density](research/clusters-relax-fast-exactly-below-condensation.md).
- **When is the spectral gap of a network known only from counts predictable?** (Aldous) [Exactly when no rarely seen edge matters](research/network-minimum-predictable-iff-no-rare-edge-matters.md).
- **Can an invariant red–blue Poisson matching in the plane have tail C/(r log r)?** (Amir, Angel and Holroyd, 2016) [No](research/exact-test-for-invariant-matchings-in-the-plane.md).

**Rigidity and dynamics**

- **Are ultralimits of uniformly quasi-invariant amenable actions amenable?** (Sayag, 2022) [Exactly for the exact groups](research/ultralimits-of-amenable-actions-detect-exactness.md).
- **Are only virtually Z and torsion-free virtually Z² groups periodically rigid?** (Bitar, 2024) [No](research/bitar-periodic-rigidity-conjecture-is-false.md).
- **Is the Bernoulli shift of a nonamenable group strictly below its largest tempered action?** (Burton and Kechris, Problem 10.23) [Yes, for every nonamenable exact group](research/bernoulli-shift-is-not-the-largest-tempered-action.md).
- **Is cost monotone under weak containment for every countable group?** (Burton and Kechris, Problem 7.4) [Yes](research/fpbs-finite-cost-transfers-up-weak-containment.md).
- **Is every inverse limit of effective subshifts a factor of an effective system?** (Barbieri, Carrasco-Vargas and Rojas, 2024) [Only if the group is finite](research/limits-of-computable-actions-need-not-be-covered.md). [[Lean](GroupApproximation/EffectiveDynamics/Main.lean)]
- **Is there a minimal subshift of finite type on Z^d that maps onto all others?** (Hochman, 2009) [No, in every dimension](research/no-universal-minimal-tiling-rule.md).
- **Does every infinite group have a free ergodic action of positive Rokhlin entropy?** (Seward, 2015) [No](research/tester-host-has-zero-rokhlin-entropy.md).
- **Is Rokhlin entropy of principal algebraic actions the logarithm of the Fuglede–Kadison determinant?** (Bowen, 2017) [Not over every group](research/tester-host-has-zero-rokhlin-entropy.md).
- **For which φ is entropy an invariant of φ-integrable orbit equivalence?** (Carderi, Joseph, Le Maître and Tessera, 2022) [Exactly when log t = O(φ(t))](research/entropy-is-invariant-exactly-from-log-on.md).
- **Is the full shift with p symbols indecomposable over groups other than Zᵈ?** (Meyerovitch, 2014) [Yes for RFRS groups, not for all](research/full-p-shift-over-rfrs-groups-is-direct-prime.md).
- **Can a non-amenable group act faithfully with germs of subexponential growth and complexity?** (Nekrashevych, 2015) [Yes](research/slow-germ-groupoids-do-not-force-amenability.md).
- **Does some sublinear integrability of an orbit equivalence force Kakutani equivalence?** (Correia, 2025) [No](research/prices-of-orbit-equivalence-with-odometers.md).
- **Do products of abelian group systems with dense periodic measures have dense periodic measures?** (Yaari, 2025) [No](research/dense-periodic-measures-fail-for-powers-and-products.md).
- **Are characters of full groups of almost finite systems given by fixed points?** (Dudko and Medynets, 2026) [Yes](research/characters-of-full-groups-of-almost-finite-systems.md).
- **Is every tempered action by automorphisms weakly contained in the Bernoulli shift?** (Tucker-Drob, 2012) [No, not even SL₂(Z) on the torus](research/smooth-actions-not-weakly-contained-in-bernoulli.md). [[Lean](GroupApproximation/TuckerDrob)]

**Shapes and spaces**

- **Is every bounded real class a real combination of bounded integral classes?** (Frigerio and Sisto, 2020) [No, in every degree n ≥ 2](research/bounded-classes-outside-integral-span-every-degree.md).
- **Are closed manifolds with maps of degree one in both directions homotopy equivalent?** (Neofytidis, 2022) [No, in every dimension ≥ 5](research/closed-manifolds-with-degree-one-maps-both-ways.md).
- **Does every closed aspherical manifold bound one whose interior has complete nonpositive curvature?** (Belegradek and Nguyen Phan, 2012; Belegradek, 2013) [No, in every dimension ≥ 4](research/aspherical-manifold-bounding-no-hadamard-quotient.md).
- **Do reflections of Avramidi's 8-manifold ever give a negative Euler characteristic?** (Avramidi, 2015) [No](research/reflections-keep-l2-homology-above-the-middle.md).
- **Does the construction of incubulable 3-pseudomanifold groups work with polyhedral metrics?** (Manning and Ruffoni, 2026) [Yes](research/cone-offs-piecewise-hyperbolic-cat-minus-one.md).
- **Are the homology classes of ℓ¹-seminorm zero always spanned by rational classes?** (Löh, 2022) [No](research/bounded-classes-of-degree-three-not-rational.md).
- **Are the kernels of quantum representations modulo an ideal congruence subgroups?** (Detcherry, Godfard and Santharoubane, 2026) [Yes, for closed surfaces of genus at least 2](research/tqft-quotients-of-mcgs-are-congruence.md).
- **Do quasi-isometries of nilpotent groups without Heisenberg factors coarsely keep the lower central cosets?** (Xie, 2013) [No, never if the group is nonabelian](research/nilpotent-qi-may-lose-fibres-logarithmically.md).
- **Is every quasi-isometry of a quaternionic Heisenberg group near a generalized affine map?** (Xie, 2013) [No](research/nilpotent-qi-may-lose-fibres-logarithmically.md).
- **Can a biLipschitz map of the Heisenberg group carry vertical lines infinitely far from vertical lines?** (Xie, 2013) [Yes, all of them at once](research/nilpotent-qi-may-lose-fibres-logarithmically.md).

**Infinite groups**

- **Can the retreat depth in one group approach half of the length?** (Gapinski, Horak and Weber, 2016; Brieussel and Gournay, 2016) [Yes](research/one-group-with-retreat-depth-near-half-the-length.md).
- **Do products of two lamplighter groups have trivial scaling group?** (Dumoncel, 2026) [Yes, over one-ended finitely presented amenable groups](research/scaling-groups-of-products-multiply.md).
- **Is the wreath product of a free group and a Hopfian group Hopfian?** (Bradford and Fournier-Facio, 2022) [Yes](research/wreath-with-centreless-hopfian-base-is-hopfian.md).
- **Do braid groups embed quasi-isometrically in finitely presented simple groups?** (Zaremsky, 2022) [Yes](research/braid-groups-quasi-isometrically-embed-in-fp-simple-groups.md).
- **Does every Artin group of finite type embed in a finitely presented simple group?** (Belk, Bleak, Chatterji, Matucci and Perego, 2026) [Yes](research/spherical-artin-groups-satisfy-boone-higman.md).
- **Can every type [A₂] action be enlarged so that its kernel becomes finitely normally generated?** (Fournier-Facio, Wu and Zaremsky, 2026) [No](research/a2-pair-with-non-removable-kernel-exists.md).
- **Can a group with only Conradian left orders, infinitely many, have no faithful C¹ action?** (Deroin, Navas and Rivas, Question 4.3.20) [Yes](research/conradian-only-group-without-c1-action.md).
- **Does the pure mapping class group of a finite-rank graph satisfy the strong Tits alternative?** (Domat, Hoganson and Kwak, 2023) [Yes](research/finite-rank-graphs-satisfy-strong-tits-alternative.md).
- **Is there a first-order definable radical class, not locally finite, other than all groups?** (Plotkin, Kourovka 6.39, 1978) [Yes](research/first-order-radical-class-not-locally-finite.md). [[Lean](palomar-packages/first-order-radical-class)]
- **Can a group that never splits over virtually abelian groups split over infinitely many F₂?** (Papasoglu, 2004) [Yes](research/infinitely-many-unfolded-splittings-over-f2.md).
- **Do strongly shift-similar groups G of type F_m give Houghton-like groups H_n(G) of type F_m?** (Mallery and Zaremsky, 2022) [Yes, for all n](research/strongly-shift-similar-type-f-m-passes-to-houghton-like-groups.md).
- **Can an infinite finitely generated torsion-free amenable group have no nontrivial finite-dimensional unitary representation?** (Grigorchuk, Kravchenko and Olshanskii, 2014) [Yes](research/torsion-free-amenable-group-without-finite-quotients.md).
- **Do CT_P(Z) and CT_Q(Z) always generate a proper subgroup of CT_(P ∪ Q)(Z)?** (Kohl, Kourovka 21.75, 2026) [No, they always generate all of it](research/ct-p1-and-ct-p2-always-generate-ct-p1-union-p2.md).
- **What is the abelianization of Reid's variant of the Higman–Thompson groups with d = 0?** (Reid, MathOverflow 339541, 2019) [Z ⊕ Z/2](research/reid-higman-thompson-variant-d-zero-abelianization.md).
- **Can an algorithm tell finitely presented simple groups from the trivial group?** (Rauzy, 2021) [No](research/trivial-and-simple-fp-groups-are-inseparable.md).
- **Are Thompson-like groups of cloning systems on finite groups coCF, and do they embed in V?** (Zaremsky, Problem 2.16, 2024) [No to both](research/zaremsky-2-16-lehnert-conjecture.md).
- **Does a cancellative semigroup of growth degree d have at least c·n^d elements?** (Grigorchuk, 2026) [Yes](research/cancellative-semigroup-polynomial-lower-bound.md).
- **Do exactly the one-ended groups with decidable word problem have strongly aperiodic local rules?** (Bitar, 2024; Esnay, Giocanti and Moutot, 2025) [No, both directions fail](research/both-halves-of-the-aperiodic-rule-conjecture-fail.md).
- **Is a group virtually free if all its subshifts of finite type have computable points?** (Barbieri and Carrasco-Vargas, 2024) [No](research/decidable-domino-on-a-one-ended-nonamenable-group.md).
- **Can a boundedly acyclic group have bounded cohomology in separable dual modules?** (Campagnolo, Fournier-Facio, Lodha and Moraschini, 2024) [Yes](research/rational-quaternions-separate-two-acyclicity-notions.md).
- **Is the Bestvina-Brady Dehn function a lower bound for all finitely presented kernels onto Z?** (Zaremsky, 2026) [no: cubic against quadratic](research/raag-kernel-dehn-function-below-bestvina-brady.md).
- **If a right-angled Artin group virtually maps onto Z with kernel of type F_n, does it itself?** (Zaremsky, 2023) [Yes](research/raag-virtual-fn-kernel-implies-raag-fn-kernel.md).
- **Is the braided Thompson group bV Hopfian?** (Zaremsky, 2014) [Yes](research/braided-thompson-v-is-hopfian.md).
- **Are the groups CT_P(Z) pairwise non-isomorphic for different sets P of odd primes?** (Kohl, Kourovka 17.60) [Yes](research/ct-p-z-groups-are-pairwise-nonisomorphic.md).
- **Does Thompson's group F act coboundedly on the hyperbolic plane?** (Balasubramanya, Fournier-Facio and Zaremsky, 2024) [No](research/thompson-f-has-no-cobounded-action-on-hyperbolic-plane.md).
- **What are the BNSR invariants of Röver–Nekrashevych groups?** (Zaremsky, Problem 1.14, 2023) [Always the whole character sphere](research/rover-nekrashevych-vdr-sigma-full-for-every-r.md).
- **Is the Rips complex of every right-angled Artin group eventually contractible in the standard word metric?** (Zaremsky, 2024) [Yes, from k(k+1)-1 on, k the clique number](research/every-raag-is-rips-type-r.md).
- **Does every virtually torsion-free cubulated group embed in a finitely presented simple group?** (Belk, Bleak, Chatterji, Matucci and Perego, 2026) [Yes](research/virtually-torsion-free-cubulated-groups-satisfy-boone-higman.md).
- **Is there an explicit finitely presented simple group whose word problem is not primitive recursive?** (Cannonito, Kourovka 7.19) [Yes](research/kourovka-7-19-explicit-fp-simple-group-with-non-pr-word-problem.md).
- **Does a Rice-Shapiro theorem hold for co-recursive presentations of groups?** (Rauzy, 2024) [No, already for finite groups](research/rice-shapiro-fails-for-lists-of-nontrivial-words.md). [[Lean](GroupApproximation/CoRecursive/Main.lean)]
- **Is every equation over a group solvable in a larger group if its content is nontrivial?** (Klyachko and Thom, 2015) [Yes](research/equations-with-nontrivial-content-are-solvable.md).
- **Are closed domino snakes decidable on some group that is not virtually free?** (Bartholdi and Salo, 2024) [Yes, even on a one-ended group](research/closed-snakes-decidable-on-a-one-ended-group.md).
- **Is braided V inner amenable?** (Zaremsky, Problem 2.11) [No](research/braided-v-is-not-inner-amenable.md).
- **Is CT_P(Z) finitely presented for every finite set P of odd primes?** (Kohl, Kourovka 17.61) [Yes, even of type F_∞](research/ct-p-z-is-a-one-vertex-k-graph-full-group.md).
- **Is Out(CT(Z)) of order two, generated by conjugation with n ↦ −n−1?** (Kohl, 2010, Kourovka 17.57) [Yes](research/out-ct-z-is-c2.md).
- **Is the commutator subgroup of the dendrite rearrangement group G_3 simple?** (Tarocchi, 2023) [Yes](research/dendrite-rearrangement-group-g3-has-simple-commutator-subgroup.md).
- **Does F₂/[N,N] act faithfully on the line if F₂/N is an infinite Burnside group?** (Navas, 2014) [No](research/abelianized-cover-locally-indicable-iff-no-perfect.md).
- **Is it decidable whether an element of CT(Z) has only finite cycles, or none?** (Kohl, Kourovka 21.74(b), (c)) [No, both are undecidable](research/ct-z-finite-cycle-problems-are-undecidable.md).
- **Does right-orderability survive making a normal abelian subgroup divisible?** (Bludov, 2009) [Not always](research/divisible-closure-can-destroy-right-orderability.md).
- **Is every group in the class of Monod and Shalom acylindrically hyperbolic?** (Belegradek, 2013) [No, not even finitely generated ones](research/finitely-generated-torsion-group-in-monod-shalom-class.md). [[Lean, for a countable group](GroupApproximation/MonodShalom/Main.lean)]
- **Are the pure mapping class groups of the graphs Γ(n,0) and Γ(n,1) isomorphic?** (Domat, Hoganson and Kwak, 2023) [No, for no n](research/free-normal-subgroups-count-rays-of-graphs.md).
- **Is the infinite pure braid group boundedly acyclic?** (Campagnolo, Fournier-Facio, Lodha and Moraschini, 2023) [No](research/infinite-pure-braid-group-is-not-boundedly-acyclic.md).
- **If all left orders of a group are Conradian, is it residually almost nilpotent?** (Deroin, Navas and Rivas) [No](research/left-orderable-subexponential-growth-containing-q.md).
- **Does a near action grow at most as fast as its group?** (Cornulier, 2019) [No, Grigorchuk's group is a counterexample](research/near-actions-can-grow-faster-than-the-group.md). [[Lean](GroupApproximation/NearGrowth)]
- **Do graph products preserve the permutational Boone–Higman property?** (Belk, Fournier-Facio, Hyde and Zaremsky, 2025) [Yes](research/pbh-class-closed-under-graph-products.md).
- **Do the simple groups form a Π⁰₂-complete set of marked groups?** (Benli and Kaya, 2019) [Yes](research/simple-marked-groups-are-borel-pi2-complete.md).
- **Are the amenable, the Hopfian and the co-Hopfian marked groups Π⁰₂-complete sets?** (Benli and Kaya, 2019) [Yes, all three](research/amenable-hopfian-cohopfian-groups-are-borel-pi2-complete.md).
- **Does Z wr_X PSL_2(Z[1/2]) embed in a finitely presented self-similar group?** (Almeida, Dantas and Oliveira-Tosti, 2026) [No, it is not residually finite](research/z-wr-psl2-z-half-is-not-residually-finite.md).
- **Do any two virtually special hyperbolic groups have a common virtually special quotient?** (Caprace, 2017) [Yes, if both are non-elementary](research/virtually-special-olshanskii-quotients.md).
- **Is the Dehn function of Houghton's group H_n polynomial for n≥4, and quadratic for n=3?** (Zaremsky, Problem 1.24, 2026) [Polynomial: yes. Quadratic: no, at least cubic](research/zaremsky-1-24-houghton-dehn-function.md).
- **Is there a group with unbounded retreat depth for every finite generating set?** (Brieussel and Gournay, 2016) [Yes](research/deep-dead-ends-for-every-generating-set.md). [[Lean](palomar-packages/never-bounded-retreat-depth)]
- **Is there an infinite shift-similar group that is not strongly shift-similar?** (Mallery and Zaremsky, 2022) [Yes](research/infinite-shift-similar-groups-need-not-be-strongly-shift-similar.md).
- **Is every non-elementary virtually special hyperbolic group with trivial finite radical fully residually finite simple?** (Caprace, 2017) [Yes](research/virtually-special-groups-residually-finite-simple.md).
- **Is G amenable if every partition into n sets has one of density ≥ 1/n?** (Protasov, 2012) [Yes](research/every-colour-rarer-than-its-share.md).
- **Are braid groups self-similar?** (Zaremsky, Problem 3.9, 2024) [Only on at most three strands](research/braid-group-self-similar-iff-at-most-three-strands.md).
- **Is every group acting geometrically on a Euclidean building monotileable?** (MacManus and Mineh, 2024) [Yes](research/all-euclidean-building-groups-are-monotileable.md).
- **Do the Euclidean Artin groups of type B̃_n embed in finitely presented simple groups?** (Belk, Bleak, Matucci and Zaremsky, 2023) [Yes, for every n ≥ 3](research/b-tilde-artin-groups-satisfy-permutational-boone-higman.md).
- **Does every finitely presented relatively simple pair embed in one with finitely normally generated kernel?** (Fournier-Facio, Wu and Zaremsky, 2026) [No](research/fp-relatively-simple-pair-with-unsolvable-simple-quotient.md).
- **For finitely presented simple G, are its mixed identities finitely normally generated in G ∗ Fₙ?** (Belk, Fournier-Facio, Hyde and Zaremsky, 2025) [No, already for Thompson's T](research/thompson-t-mixed-identities-are-not-finitely-normally-generated.md).
- **For finitely presented G, is the group E(G) generated by constants and identity recursively presented?** (MathOverflow 412219, 2021) [No, not always](research/fp-decidable-group-whose-e-is-not-recursively-presented.md).
- **Are the relatively and the acylindrically hyperbolic groups Borel sets?** (Osin, 2020) [Yes](research/acylindrically-hyperbolic-groups-are-f-sigma.md).
- **Are all multispinal groups amenable?** (Miller and Steinberg, 2026) [No](research/multispinal-groups-need-not-be-amenable.md). [[Lean](palomar-packages/multispinal-group)]
- **Do Nekrashevych's groups V_f have type F_∞ for post-critically finite rational maps f?** (Nekrashevych, 2013; Skipper and Zaremsky, 2017) [Yes](research/pcf-rational-nekrashevych-groups-are-f-infinity.md).
- **Is Lodha's finitely presented simple group S of circle homeomorphisms generated by two elements?** (Lodha, 2017) [Yes](research/lodha-simple-group-s-is-two-generated.md).
- **Is there a group whose spheres are disconnected for every finite generating set?** (Brieussel and Gournay, 2016) [Yes, even an amenable one](research/tidy-walks-through-one-ended-groups.md).
- **Is conjugacy decidable in Kohl's group CT(Z)?** (Kohl, Kourovka 21.73, 2026) [No](research/ct-z-conjugacy-problem-is-undecidable.md).
- **Is a twisted Brin–Thompson group of type F_n exactly when its action is of type (A_n)?** (Belk and Zaremsky, 2020) [Yes, for every n](research/twisted-brin-thompson-type-fn-criterion.md).
- **Which groups of polynomial growth have a finite tile that never tiles periodically?** (Coulbois, Gajardo, Guillon and Lutfalla, 2024) [All of degree 3 or more, none below 2](research/never-periodic-tiles-by-growth-degree.md).
- **Does asymptotic dimension equal Hirsch length for every elementary amenable group?** (Engel and Marcinkowski, 2016) [Yes](research/elementary-amenable-asdim-equals-hirsch-length.md).
- **Does every non-amenable group expand finite-dimensional spaces of decaying functions linearly?** (Gromov, 2008) [Not over R; yes over ultrametric fields](research/gromov-decaying-functions-question-depends-on-field.md).
- **Is every finitely generated branch group a branch polyspinal group?** (Petschick and Thillaisundaram, 2022) [No](research/branch-groups-need-not-be-polyspinal.md).
- **If Zⁿ ≀_{Zᵏ} Zᵈ and Zᵐ ≀_{Zʲ} Zᵉ are quasi-isometric, are k = j and d = e?** (Dumoncel, 2026) [Yes, for all k, j ≥ 1](research/wreath-products-over-infinite-groups-are-prime.md).
- **Does the genus-two mapping class group embed quasi-isometrically in a finitely presented simple group?** (Zaremsky, 2022) [Yes](research/undistorted-type-a-class-closure-and-qi-boone-higman.md).
- **Is the noncrossing partition poset a lattice for compact hyperbolic tree Coxeter groups?** (Paolini, 2021) [No, in ranks four and five](research/lanner-tree-noncrossing-intervals-are-not-lattices.md).
- **Is there an explicit, natural finitely presented group that contains GL_n(Q)?** (de la Harpe, Kourovka 14.10(c)) [Yes, one Steinberg group serves every n](research/gl-n-q-explicit-natural-fp-overgroup.md).
- **Can a one-ended group have bounded retreat depth and still disconnected spheres?** (Brieussel and Gournay, 2016) [Yes, even without any dead ends](research/no-dead-ends-and-still-thick-spheres.md).
- **Is bounded retreat depth independent of the generators for finitely presented groups?** (Gournay, 2014) [No](research/finitely-presented-with-unbounded-retreat-depth.md).
- **Is the retreat depth bounded in every group of type F_k, for some k?** (Gournay, 2014) [No, for no k](research/finitely-presented-with-unbounded-retreat-depth.md).
- **Is Thompson's group F k-free-like?** (Akhmedov, Stein and Taback, 2009) [Yes, for every k ≥ 2](research/thompson-f-is-k-free-like.md).

**Operator algebras**

- **Does Winter's tracial divisibility force uniform property Γ?** (Schafhauser, Tikuisis and White, 2025, Problem XXVIII) [Yes](research/stw99-problem-xxviii-tracial-divisibility-gamma.md).
- **Is every hyperlinear trace an MF trace?** (Shulman, 2025) [No](research/hyperlinear-trace-not-mf-trace.md).
- **Can a property (T) II₁ factor contain a weakly dense quasidiagonal or Popa algebra?** (Brown, 2001) [Yes, every separable II₁ factor does](research/property-t-factors-contain-weakly-dense-popa-algebras.md).
- **Does every amenable type II₁ factorial tracially complete C\*-algebra have property Γ?** (Carrión et al., 2023) [No](research/amenable-factorial-ii1-tracially-complete-without-gamma.md).
- **Can C\*_r(G) be matricially weakly semiprojective when G is not amenable?** (Eilers, Shulman and Sørensen, 2018) [Yes](research/matricial-stability-does-not-imply-hs-stability.md).
- **Does approximately central division of the unit force property Gamma?** (Castillejos, Evington, Tikuisis and White, 2019) [No](research/central-unit-division-without-gamma-exists.md).
- **Is the boundary quotient of the right algebra of Thompson's monoid nuclear?** (Li, 2017) [Yes, it is O_∞](research/thompson-monoid-right-regular-algebra-is-o-infinity.md).
- **Is Poi(B(ℓ²(G))) ⋊ G Connes-embeddable for every hyperlinear group G?** (Gao, 2020) [Yes](research/poisson-crossed-product-over-hyperlinear-embeddable.md).
- **For which groups G is the Bernoulli crossed product of R by G QWEP?** (Gao, 2020) [Exactly for the hyperlinear ones](research/bernoulli-over-hyperlinear-groups-is-embeddable.md).
- **Do all finite simple groups act naturally on vertex algebras?** (Borcherds, about 2000) [Yes, each as the full symmetry group](research/finite-groups-as-full-symmetry-of-holomorphic-voas.md).
- **Does the tensor product of two C\*-algebras with Cuntz semigroup Cu(Z) have it too?** (Schafhauser, Tikuisis and White, 2025, Problem XCV) [No, even for simple nuclear ones](research/stw95-cu-z-tensor-counterexample.md).
- **Is the minimal tensor product of pure C\*-algebras always pure?** (Schafhauser, Tikuisis and White, 2025, Problem XCV) [No](research/pure-tensor-entangled-compact-counterexample.md).
- **Is the C\*-algebra of the second 2-graph of Evans and Sims AF?** (Evans and Sims, 2012) [Yes, it is the stabilized CAR algebra](research/evans-sims-2-graph-algebra-is-af.md).
- **Are the left and right regular C\*-algebras of a monoid always both nuclear or neither?** (Li, 2017) [No, Thompson's monoid separates them](research/thompson-monoid-left-not-nuclear-right-nuclear.md).
- **Has an integral ℓ¹-invertible f without integral left inverse always determinant greater than 1?** (Deninger, 2009; Hayes, 2015) [No, not over every group](research/determinant-one-does-not-force-integral-inverse.md).
- **Which explicit loops generate pi_1(Aut(A)) for the Kirchberg algebra A with the K-theory of A_theta?** (Schafhauser, Tikuisis and White, 2025, Problem L) [Six circle actions on graph algebras](research/stw99-problem-l-explicit-automorphism-loops.md).
- **Do the rotation loops span a direct summand of pi_1(Aut(A_theta))?** (Schafhauser, Tikuisis and White, 2025) [Yes](research/stw50-rotation-loops-form-a-direct-summand.md).
- **Do Giol-Kerr crossed products and Villadsen algebras have the same tracial completion?** (Schafhauser, Tikuisis and White, 2025, Problem XXXV) [Yes, all of them share one](research/stw99-problem-xxxv-giol-kerr-tracial-completion.md).
- **Must an operator with one-point spectrum and slowly growing powers have an invariant subspace?** (Atzmon, 1980) [No, not even on Hilbert space](research/invsub-annihilated-but-transitive.md).

**Graphs, geometry and computation**

- **Can every polyhedral graph be realized convexly with a bounded number of edge lengths?** (Eppstein, 2020) [No](research/convex-polyhedra-need-many-edge-lengths.md).
- **Is a set in Z^d with edge boundary excess ε within c√(dε) of a cube?** (Ellis, Friedgut, Kindler and Yehudayoff, 2016) [No, the right order is d√ε](research/lattice-edge-stability-linear-in-dimension.md).
- **Does every infinite 4-regular vertex-transitive graph have a periodic 2-factor?** (Abrishami, Esperet, Giocanti, Hamann, Knappe and Möller, 2024) [No](research/a-regular-network-with-no-periodic-two-factor.md).
- **Does every quasi-transitive graph have a periodic non-trivial edge colouring?** (Abrishami, Esperet, Giocanti, Hamann, Knappe and Möller, 2024) [No](research/a-regular-network-with-no-periodic-two-factor.md).
- **Are minimal faces of every convex-like structure points?** (Munteanu and Păunescu, 2026) [Yes](research/extreme-sofic-embeddings-dense-or-closed.md).

## Lean

**The folders**

| Folder | What is in it |
| --- | --- |
| [`GroupApproximation/`](GroupApproximation) | The library: about 12,000 files, Lean 4.32.0 with Mathlib, no `sorry`, only Lean's three standard axioms |
| [`GrowthGivenExclusion/`](GrowthGivenExclusion) | Random growth: a whole family of rules has the limit of one exclusion process, [also when up- and down-moves get faster with the time T](GrowthGivenExclusion/Growing.lean), more slowly than T^(1/3). The limit of that one process (Matetski, Quastel and Remenik) is the only hypothesis |
| [`Palomar/`](Palomar) | Main theorems in two files each: `*Challenge.lean` is the statement in plain Mathlib, `*Solution.lean` the proof from the library |
| [`palomar-packages/`](palomar-packages) | One small project per solved problem, Lean 4.37.0, builds by itself, for the [Palomar registry](https://palomar-registry.org) |
| [`incoming/`](incoming) | New proofs that are being built; they move into the library when they are green |
| [`scripts/`](scripts), [`tools/`](tools) | Builds and checks: axioms, statements against the papers, a [second kernel](.github/workflows/independent-kernel.yml) |

**Inside the library**

| Area | Folders | Contents |
| --- | --- | --- |
| Finite models of groups | [`Sofic`](GroupApproximation/Sofic), [`KunThom`](GroupApproximation/KunThom), [`Kun`](GroupApproximation/Kun), [`Criterion`](GroupApproximation/Criterion), [`Stability`](GroupApproximation/Stability), [`SurjunctiveNonsofic`](GroupApproximation/SurjunctiveNonsofic), [`TwoTapes/Silent`](GroupApproximation/TwoTapes/Silent) | Sofic, hyperlinear and MF groups, what keeps these properties, groups without them, stability |
| Property (T) | [`Kazhdan`](GroupApproximation/Kazhdan), [`PropertyT`](GroupApproximation/PropertyT), [`PropertyTT`](GroupApproximation/PropertyTT), [`Pestov91`](GroupApproximation/Pestov91) | Fixed points, spectral criteria, a simple sofic group with (T) |
| Thompson's and Brin's groups | [`TwoTapes`](GroupApproximation/TwoTapes), [`BrinKazhdan`](GroupApproximation/BrinKazhdan), [`ThompsonOre`](GroupApproximation/ThompsonOre), [`ClassTransposition`](GroupApproximation/ClassTransposition) | 2V has no finite models, nV and property (T), equations in the group ring of F, Kohl's groups |
| Embedding theorems | [`Higman`](GroupApproximation/Higman), [`BooneHigman`](GroupApproximation/BooneHigman), [`BooneHigmanLinear`](GroupApproximation/BooneHigmanLinear), [`Steinberg`](GroupApproximation/Steinberg) | Higman's embedding theorem, the Boone–Higman conjecture for linear and metabelian groups |
| Infinite groups | [`GGT`](GroupApproximation/GGT), [`Algebra`](GroupApproximation/Algebra), [`GroupTheory`](GroupApproximation/GroupTheory), [`Contracting`](GroupApproximation/Contracting), [`BieriCentre`](GroupApproximation/BieriCentre), [`QITimesZ`](GroupApproximation/QITimesZ), [`Sigma1`](GroupApproximation/Sigma1) | Van Kampen diagrams, hyperbolic groups, small cancellation, normal forms, HNN extensions, self-similar groups, finiteness properties |
| Topology | [`CharClass`](GroupApproximation/CharClass), [`AlgTop`](GroupApproximation/AlgTop), [`Aspherical`](GroupApproximation/Aspherical), [`HopfDegreeOne`](GroupApproximation/HopfDegreeOne), [`HomotopyDomination`](GroupApproximation/HomotopyDomination), [`LochNess`](GroupApproximation/LochNess), [`StrictCat`](GroupApproximation/StrictCat) | Singular homology, vector bundles, Chern classes, maps of degree one, homotopy domination, mapping class groups, strict ∞-categories, polygraphs and their nerve |
| Operator algebras | [`Analysis`](GroupApproximation/Analysis), [`KOne`](GroupApproximation/KOne), [`KTheory`](GroupApproximation/KTheory), [`Leavitt`](GroupApproximation/Leavitt), [`GraphCStar`](GroupApproximation/GraphCStar), [`STW`](GroupApproximation/STW), [`Toeplitz`](GroupApproximation/Toeplitz) | C\*-algebras, traces, K-theory, graph algebras, answers to the 99 problems |
| Dynamics | [`Dye`](GroupApproximation/Dye), [`JewettKrieger`](GroupApproximation/JewettKrieger), [`MeasureFreeFactor`](GroupApproximation/MeasureFreeFactor), [`MultipleAverages`](GroupApproximation/MultipleAverages), [`CoInduction`](GroupApproximation/CoInduction), [`NaiveEntropy`](GroupApproximation/NaiveEntropy), [`Treeable`](GroupApproximation/Treeable), [`FixedPrice`](GroupApproximation/FixedPrice), [`Taut`](GroupApproximation/Taut) | Measure-preserving actions, orbit equivalence, cost and treeings, rigidity of lattices, ergodic averages, entropy |
| Probability | [`RandomWalk`](GroupApproximation/RandomWalk), [`KassabovPak`](GroupApproximation/KassabovPak), [`HalfEigenvalue`](GroupApproximation/HalfEigenvalue), [`MixingDiameter`](GroupApproximation/MixingDiameter), [`FullDeck`](GroupApproximation/FullDeck), [`Percolation`](GroupApproximation/Percolation), [`Ising`](GroupApproximation/Ising), [`MarkovChain`](GroupApproximation/MarkovChain), [`Growth`](GroupApproximation/Growth), [`KExclusion`](GroupApproximation/KExclusion) | Random walks on groups, spectra of Cayley graphs, mixing times, card shuffling, percolation, the Ising model, random growth, particles that move in one direction (K-exclusion) |
| Decidability | [`Computability`](GroupApproximation/Computability), [`EffectiveDynamics`](GroupApproximation/EffectiveDynamics), [`FiniteShadows`](GroupApproximation/FiniteShadows) | Word problems, how hard properties of groups are to decide |
| Our papers | [`Manuscript`](GroupApproximation/Manuscript) | The papers on MF groups, sentence by sentence |

To build the library: `lake exe cache get`, then `lake build GroupApproximation`.

## More

- [Short paper](notes/short-proof/one-stroke/hotel.pdf): a group that is not sofic, not hyperlinear and not MF; [in Lean](GroupApproximation/TwoTapes/Silent/Hotel.lean), also [finitely presented](GroupApproximation/TwoTapes/Silent/TenLetters.lean)
- [Overview in plain words](notes/ga-overview.md), and [a reading order from zero](notes/learn-from-zero.md)
- [What others proved in 2026](notes/theorems-of-2026.md)
- [Research graph](research/): claims, proofs and failed attempts, kept with [Cairn](https://github.com/SauersML/Cairn)
- [Papers](papers/)

Apache 2.0, see [`LICENSE`](LICENSE).
