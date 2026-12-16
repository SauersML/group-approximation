---
rg: 2
id: kesten-stigum-exact-for-three-and-four-states
kind: claim
title: "On regular and Poisson trees the root can be guessed from far away exactly when d lambda^2 > 1, for the symmetric channel with three states and the ferromagnetic one with four (OpenAI)"
---

**ESTABLISHED (literature import)** by `kesten-stigum-exact-for-three-and-four-states-citation`. The result is OpenAI's, not ours.

The root of a tree gets a uniform random state out of `k`. Along every edge, independently, the state is kept with probability `L + (1 - L)/k` and becomes each other state with probability `(1 - L)/k`. Reconstruction means: the states at distance `l` from the root, together with the tree, tell something about the state of the root
that does not tend to zero as `l` grows (measured by the mean total variation distance from the uniform distribution).

**Theorem (four states).** Let `0 <= L <= 1`. On the tree in which every vertex has `d >= 2` children, and on the Galton--Watson tree with Poisson offspring of mean `d > 0`, reconstruction happens if and only if `d L^2 > 1`.

**Theorem (three states),** from the paper [*The exact reconstruction threshold for the three-state symmetric channel*](https://github.com/openai/math/tree/main/preprints/The-exact-reconstruction-threshold-for-the-three-state-symmetric-channel-September-25-2026) (25 September 2026). The same holds for `-1/2 <= L <= 1`, for regular trees with `d >= 2` children and for Poisson trees of mean `d > 1`.

For the Poisson tree the mean is over all trees, also the finite ones.

**What it gives us.**

- For uniform random proper colourings with three colours (`L = -1/2`) the condition is `d > 4`: put `L = -1/2` in the second theorem.

**What it does not say.** For four states and negative `L` reconstruction can happen below this threshold, and for five or more states the threshold is different, as was known.

Source: OpenAI, *The Reconstruction Threshold for the Ferromagnetic Four-State Potts Model*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/The-Reconstruction-Threshold-for-the-Ferromagnetic-Four-State-Potts-Model-October-5-2026
