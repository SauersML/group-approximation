# Mixing of all orders for actions of groups (in work)

Library files of an unfinished package, for a build on Lean and Mathlib 4.37.0. Nothing here is a claim yet.

* **Main theorems.** The build prints which axioms they use:
  `MixingOfAllOrders.mixing_of_all_orders_euclidean`,
  `MixingOfAllOrders.mixing_of_all_orders_of_matrices`,
  `MixingOfAllOrders.mixing_of_all_orders_of_commGroup`,
  `MixingOfAllOrders.mixing_of_all_orders_of_closedEmbedding`,
  `MixingOfAllOrders.tendsto_of_central`.
* **Source.** The folder `MixingOfAllOrders/MultipleMixing` and parts of `Defs`, `LimitLaws`, `Blocks` and `Core` come from OpenAI's
  formal proof that a mixing transformation which preserves a probability measure is mixing of all orders:
  https://github.com/openai/math, commit d8a83e95f2784780115951f4e26343f0de305676, folder `lean/OAI/Dynamics/MultipleMixing`,
  written for Lean and Mathlib 4.34.1. The paper is *Rokhlin's multiple-mixing problem for one transformation*, 23 September 2026,
  in the same repository.
* **Licence.** Apache License 2.0, in the source and here, see the file LICENSE.
* **What was changed.** Each of these files says it in its head. Mainly, time is a group of maps and no longer one map.

AI agents, directed by Sauers, wrote and changed these files. No human expert has reviewed them.
