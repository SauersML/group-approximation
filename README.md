# Packages for the Palomar registry

Each folder is one Lean project of its own: one question from the literature, one compared statement, one proof. What it says,
what it builds on, how it was checked and what is not claimed stand in the README of the folder. Being listed here does not mean
that a package is registered, submitted or finished.

The packages are built and checked on the branch `palomar-packages`, because the Lean files of the main branch do not use
Lean's module system. The same folders stand on main in `palomar-packages/`, with their whole history. Eleven older packages,
which began on branches of their own, are on main in `palomar-packages/older/`.

Some packages raise Lean's limits for single proofs (`maxHeartbeats`). A raised limit says how long Lean may look for a proof
and nothing about whether it is right, so the source check of the main branch counts and prints them here without failing. In
the library they are errors.

AI agents, directed by Sauers, wrote the proofs and texts. No human expert has reviewed them.

| Folder | Title |
|---|---|
| [`aspherical-hopf-question`](aspherical-hopf-question/README.md) | A closed aspherical manifold whose fundamental group is not Hopfian |
| [`belegradek-question-8-2`](belegradek-question-8-2/README.md) | A group in the class of Monod and Shalom that is not acylindrically hyperbolic |
| [`bergelson-question-11-8`](bergelson-question-11-8/README.md) | Multiple correlations have exactly one invariant mean, on every group |
| [`bieri-centre`](bieri-centre/README.md) | A group of type (FP)_∞ whose centre is not finitely generated |
| [`blt-question-8-6`](blt-question-8-6/README.md) | An amenable LERF group that is not permutation stable |
| [`borsuk-mutual-domination`](borsuk-mutual-domination/README.md) | Two finite polyhedra that dominate each other and are not homotopy equivalent |
| [`bridson-question-11-6`](bridson-question-11-6/README.md) | A finitely generated group quasi-isometric to its product with the integers |
| [`brin-2v-kazhdan`](brin-2v-kazhdan/README.md) | The Brin–Thompson group 2V has Kazhdan's property (T) |
| [`brin-nv-kazhdan`](brin-nv-kazhdan/README.md) | Brin's groups nV have Kazhdan's property (T) for every n ≥ 2 |
| [`burton-kechris-3-24`](burton-kechris-3-24/README.md) | A co-induced action need not weakly contain the action it comes from |
| [`burton-kechris-3-29`](burton-kechris-3-29/README.md) | Treeability goes up under weak containment |
| [`cayley-graph-eigenvalue-one-half`](cayley-graph-eigenvalue-one-half/README.md) | One half is an eigenvalue of a Cayley graph |
| [`cayley-plane-determinant`](cayley-plane-determinant/README.md) | A determinant inequality for the Cayley hyperbolic plane (in work) |
| [`cold-ising-plus-start`](cold-ising-plus-start/README.md) | The cold Ising model on the torus: polynomial time from a random ground state |
| [`computable-finite-quotients`](computable-finite-quotients/README.md) | Finite quotients that no program can compute, in a product of two free groups |
| [`contracting-conjugacy-problem`](contracting-conjugacy-problem/README.md) | A contracting group with unsolvable conjugacy problem |
| [`contracting-group`](contracting-group/README.md) | A contracting group that is not amenable |
| [`cyclic-measure-free-factors`](cyclic-measure-free-factors/README.md) | Every maximal cyclic subgroup of a countable free group is a measure free factor |
| [`direct-square`](direct-square/README.md) | A nontrivial finitely presented group isomorphic to its direct square |
| [`every-spectral-radius`](every-spectral-radius/README.md) | Every number above 0 and up to 1 is the spectral radius of a group |
| [`first-order-radical-class`](first-order-radical-class/README.md) | A radical class of groups defined by one first-order sentence |
| [`free-group-three-steps`](free-group-three-steps/README.md) | A free group is P P⁻¹ P for a proper finitely generated semigroup P |
| [`haglund-cat0-group`](haglund-cat0-group/README.md) | A CAT(0) group that is not virtually the group of a nonpositively curved simple complex of finite groups |
| [`henry-conjecture-6-4-1`](henry-conjecture-6-4-1/README.md) | The inclusion of semi-simplicial sets into positive polygraphs is not a Quillen equivalence |
| [`hopf-degree-one`](hopf-degree-one/README.md) | A self-map of degree one that is not injective on the fundamental group |
| [`hotel-group-not-hyperlinear`](hotel-group-not-hyperlinear/README.md) | A finitely presented group that is not sofic, not hyperlinear and not MF (in work) |
| [`hyperbolic-lattice-couplings`](hyperbolic-lattice-couplings/README.md) | Groups that are measure equivalent to a lattice in Sp(n,1), n ≥ 2, are such lattices, up to a finite kernel |
| [`jewett-krieger-free-groups`](jewett-krieger-free-groups/README.md) | The Jewett-Krieger theorem fails for free groups |
| [`k-exclusion-flux`](k-exclusion-flux/README.md) | The flux of K-exclusion with jumps in one direction has no corners and no line segments |
| [`k1-injectivity`](k1-injectivity/README.md) | A simple C*-algebra that is not K₁-injective |
| [`kambites-question-5-4`](kambites-question-5-4/README.md) | Soficity of a monoid is not determined by the right action of its units |
| [`kit-test`](kit-test/README.md) | Packaging test |
| [`kourovka-17-31`](kourovka-17-31/README.md) | A nontrivial soluble right-orderable group has infinite abelianization |
| [`left-orderable-law`](left-orderable-law/README.md) | A left-orderable group that satisfies a law is locally indicable |
| [`light-road-networks`](light-road-networks/README.md) | Light Steiner spanners in dimension three and higher |
| [`locally-indicable-nonsofic`](locally-indicable-nonsofic/README.md) | A left-orderable, locally indicable group that is not hyperlinear |
| [`loch-ness-finite-quotients`](loch-ness-finite-quotients/README.md) | Every finite group is a quotient of the mapping class group of the Loch Ness monster surface |
| [`mixing-diameter`](mixing-diameter/README.md) | Mixing can take longer than the square of the diameter |
| [`mixing-of-all-orders`](mixing-of-all-orders/README.md) | Continuous mixing actions of connected matrix groups are mixing of all orders |
| [`multispinal-group`](multispinal-group/README.md) | A multispinal group that is not amenable |
| [`naive-entropy`](naive-entropy/README.md) | Infinite stabilizers force naive entropy zero |
| [`never-bounded-retreat-depth`](never-bounded-retreat-depth/README.md) | A group in which no finite generating set has bounded retreat depth |
| [`ratio-limit`](ratio-limit/README.md) | An aperiodic random walk on a group without the strong ratio limit property |
| [`sigma1-artin`](sigma1-artin/README.md) | The Σ¹-conjecture for Artin groups is false |
| [`slow-walks-on-triangulations`](slow-walks-on-triangulations/README.md) | Random walks on triangulations and on evolutionary trees are slower than n^(3/2) |
| [`sofic-section-conjecture`](sofic-section-conjecture/README.md) | A group of matrices with one p-adic entry that is not sofic, although a section of its action is |
| [`treeable-not-strongly-treeable`](treeable-not-strongly-treeable/README.md) | A treeable group that is not strongly treeable |
| [`twisted-symmetric-groups`](twisted-symmetric-groups/README.md) | A finite quantum group that acts on finite sets only trivially |
