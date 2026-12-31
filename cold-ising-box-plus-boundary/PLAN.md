# Plan

## Route
Paper: `research/cold-ising-mixes-fast-in-every-dimension-proof.md` (main branch). Its section 1
reduces the theorem to (a) Lemma 1, resets, and (b) Proposition 2, a weak Poincaré inequality for
the equilibrium of every stage.

## Reused
Copied from the package `cold-ising-plus-start` (namespaces unchanged): finite Markov chains, weak
Poincaré inequalities, monotone coupling, stages with frozen spins (`Ising/Stages.lean`), contour
gas (`Ising/Bubbles.lean`), the start from all plus (`Ising/PlusStartPower.lean`).

## Lemma tree
1. All plus start: done (copied).
2. Worst start from all plus and a process below all minus: done, `Mixing/WorstStart.lean`.
3. Chain with warm and reset steps: done, `Mixing/Chain.lean`.
4. Constants: done, `Mixing/Reduction.lean`.
5. `HasChain d`: 5a to 5c done (`Mixing/Paper.lean`, `Mixing/Densities.lean`); 5d to 5g open,
   except the non-wrapped resets (`Mixing/Barrier.lean`, `Rigidity.lean`, `Resets.lean`).
   5a. Define `W`, ground states `γ_p`, boundary conditions `(p,i)`, the list of stages (section 1).
   5b. Densities between consecutive stages (`Stages.warm_insert` and a one-boundary-spin variant).
   5c. Stages 1 and 3 have no interface: `PlusStart.relaxes_frozen` (stage 1 after a spin flip).
   5d. Levels, walls, groups, energy (3) (section 2). Start from `GroupApproximation/Ising/Walls`
       and `Ising/Groups*.lean` in the main library, which treat `d = 3`, one level.
   5e. Cluster expansion for the interface laws and Lemma 1 (section 3). Start from
       `ClusterExpansion/Gas.lean`.
   5f. Group removal by single flips, comparison of conditional means (sections 4, 5).
   5g. The random word, lowest level (section 6, and section 5 of the dimension 3 page, and the
       SOS proof page).

## Missing from Mathlib
Cluster expansions, Dobrushin walls, weak Poincaré inequalities. The first and third exist here.
