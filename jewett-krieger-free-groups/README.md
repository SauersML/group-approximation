# The Jewett-Krieger theorem fails for free groups

A homeomorphism of a compact space is *uniquely ergodic* if it preserves exactly one Borel probability measure. The theorem of R.
Jewett (1970) and W. Krieger (1972) says that this topological property costs nothing in ergodic theory: every ergodic
measure-preserving transformation is isomorphic to a uniquely ergodic homeomorphism. A single transformation is an action of the
group ℤ, the free group on one generator. What about the other free groups?

> Do we have uniquely ergodic topological models for every measure-preserving group action of a free group?

B. Seward asked this in the problem list of J. Buzzi, N. Chandgotia, M. Foreman, S. Gao, F. García-Ramos, A. Gorodetski, F. Le
Maître, F. Rodríguez-Hertz and M. Sabok, [*Open questions in descriptive set theory and dynamical
systems*](https://arxiv.org/abs/2305.00248) (2023), Question 5.4. An action with such a model is ergodic, so the question is about
ergodic actions.

**The answer is no, even for essentially free actions**, in which every element except 1 moves almost every point, and for every
countable free group on at least two generators. For actions that are not free, the answer is a few lines away from a theorem of E.
Glasner and B. Weiss (2015) on the lamplighter group; we learned of it after our proof and did not find the conclusion in print. So
unique ergodicity is a real restriction for these groups: it forces the action to look the same inside every small, almost
invariant part of the space as it does in the whole space.

## The theorems

A *model* of an action on a probability space is a continuous action of the group on a compact metrizable space with exactly one
invariant Borel probability measure, isomorphic to the given action up to null sets.

1. **The main theorem** (`exists_free_ergodic_action_without_model`). Every countable free group on at least two generators has an
   ergodic, essentially free, measure-preserving action on a standard probability space that has no model.
2. **A short example that is not free** (`exists_circle_action_without_model`). Every free group on at least two generators,
   countable or not, has an ergodic action on the circle ℝ/ℤ, with its Haar measure, that has no model. One generator is the
   rotation by √2, a second one moves each point by 0 or by 1/2, and all others act trivially. This action is not essentially free,
   because the square of the second one acts trivially, and the proof is much shorter. The free group acts here through the
   lamplighter group ℤ/2 ≀ ℤ, the group of the earlier example of Glasner and Weiss.
3. **The reason** (`reappears_of_hasUniquelyErgodicCompactModel`). Let any group act on a probability space (X, μ) by
   measure-preserving maps, let the action have a model, and let A₁, A₂, … be sets of positive measure with μ(gA_n ∆ A_n)/μ(A_n) →
   0 for every g. Then the action *reappears* in the A_n: for every measurable colouring α of X with finitely many colours, every
   finite set F of group elements and every ε > 0, there is for all large n a colouring γ such that each pattern of colours along F
   has in A_n, for γ, up to ε the frequency that it has in X for α.

In theorems 1 and 2 there is also no model on a compact Hausdorff space that is not metrizable, if one counts regular Borel
measures, and the assumption in theorem 3 is only that such a model exists.

## The proof

The idea: in a uniquely ergodic system, averages of a continuous function over almost invariant sets converge to its integral, even
if the measures of these sets tend to 0. So small almost invariant sets must know the whole action. It remains to find an ergodic
action with small almost invariant sets that are too simple, or too rigid, for that.

1. *The condition.* Move the normalized restrictions of μ to the A_n into the model. Every limit of these measures is invariant, so
   it is the only invariant measure ν. Approximate the k colours by continuous functions f₁, …, f_k in L¹(ν), and give each point
   the colour whose unit vector is nearest to (f₁, …, f_k). The pattern frequencies in A_n are then almost averages of continuous
   functions, and these converge.
2. *The circle.* Let P_n be the union of n + 1 consecutive translates, under the rotation by √2, of a very short arc. The P_n are
   asymptotically invariant under the rotation, and together they cover less than half of the circle. Let the other generator *a*
   be the half turn where neither x nor x + 1/2 lies in any P_n, and the identity elsewhere. It fixes every point of every P_n. By
   step 1 it would have to act trivially on the whole circle, and it does not. The rotation alone is already ergodic.
3. *The free action,* after a plan of K. Schmidt (1981). Let U = (1 3; 0 1) and V = (1 0; 3 1). By ping-pong on ℤ² the matrices w_k
   = U^k V U^k, for k = 0, 1, 2, …, are free generators of a free group. Take copies of the torus (ℝ/ℤ)² × (ℝ/ℤ)², the *levels* n =
   0, 1, 2, …, with the weights 2^(−n−1). Number the generators of the group so that 0 and 1 occur. The generator with number k
   acts on each level by w_k; for k = 0, this comes after a map that exchanges a small part of each level with a small part of the
   next. These links become rarer as n grows. The action is essentially free, since the matrices are free generators. It is
   ergodic, since w_1 = (10 33; 3 10) is ergodic on each level and the links join the levels.
4. *The spectral gap.* If C is a subset of the torus with measure p, then p(1 − p) is at most 32 times the sum of the measures of
   w_0⁻¹C ∆ C and w_1⁻¹C ∆ C. In Fourier coefficients this is a statement about pairs of integer vectors, on which the two matrices
   play ping-pong.
5. *The contradiction.* The levels are asymptotically invariant. If there were a model, then by step 1 every level m, of measure q
   ≤ 1/2, would have a copy C in all far levels n, of nearly the same relative measure q and nearly as invariant. By step 4, q(1 −
   q) ≤ 32 q d, where d is the relative change of level m under the generators 0 and 1. So d ≥ 1/64 for every m. But d tends to 0
   as m grows.

## What this builds on

**Amenable groups.** For free ergodic actions of amenable groups there are uniquely ergodic models, by A. Rosenthal (unpublished)
and [B. Weiss](https://arxiv.org/abs/2501.04445), by a theorem of B. Frej and D. Huczek (2018). [A. M.
Vershik](https://doi.org/10.1007/BF02355799) (1995, Corollary 1) constructed strictly ergodic, minimal models for actions of the
infinite sum of copies of ℤ/2.

**Actions that are not free.** [Glasner and Weiss](https://arxiv.org/abs/1402.5028) (2015, Theorem 4.5) found an ergodic action of
the lamplighter group, not free, without a minimal model. It has no uniquely ergodic model either: the group is amenable, so its
action on the support of a unique invariant measure would be minimal. Every free group on at least two generators maps onto the
lamplighter group, and a uniquely ergodic model of the action through this map would give one for the lamplighter group. Glasner
and Weiss themselves let the free group on two generators act through such a map on the same space (proof of Theorem 5.1), for
another purpose. With the method of Theorem 4.5 [A. Carderi, D. Gaboriau and F. Le Maître](https://arxiv.org/abs/2009.03080)
(2023, Theorem 2.5) found many ergodic actions of free groups without minimal models. For essentially free actions of free groups
we found no earlier answer to Seward's question.

**The condition in theorem 3** is a form of weak containment, a notion for actions that A. S. Kechris introduced (2010). For almost
invariant sets whose measures stay away from 0 it holds for every ergodic action; see V. Jones and K. Schmidt (1987, proof of Lemma
2.3), [M. Abért and B. Weiss](https://arxiv.org/abs/1103.1063) (Lemma 11) and [L. Bowen and R.
Tucker-Drob](https://arxiv.org/abs/1705.03528) (Theorem 3.1). Step 1 uses the argument of Lemma 11 of Abért and Weiss, which they
take from a proof of Schmidt: a limit of the restrictions of μ to almost invariant sets is an invariant measure. What is added here
is that a uniquely ergodic model forces the condition also for sets whose measures tend to 0, and the two actions in which it
fails. [M. Frączyk](https://arxiv.org/abs/2512.09301) studies a related notion, infinitesimal containment.

**Small almost invariant sets.** Sets A_n as in theorem 3 whose measures tend to 0 come from the theory of invariant means: A. del
Junco and J. Rosenblatt (1979), V. Losert and H. Rindler (1981), Rosenblatt (1981) and [K.
Schmidt](https://doi.org/10.1017/S014338570000924X) (1981). For ergodic actions of countable groups they exist exactly if there is
no spectral gap (Schmidt, Lemma 2.1 and Proposition 2.3). That the integral is the only mean on a torus of dimension at least 2
that all automorphisms leave invariant, which also means a spectral gap, is due to Rosenblatt (1981; known to us from the
abstract).

**The free example** has the plan of Schmidt's Example 2.7. There, too, the space consists of infinitely many copies of a torus
with summable weights, two generators of a free group act on every copy by the same two integer matrices, and a third one joins
consecutive copies; the union of all far copies is almost invariant. Schmidt used it to show that a strongly ergodic action can
have several invariant means. Here the links become rarer, so that every single far copy is almost invariant, and the matrices of
all generators generate a free group, which makes the action essentially free. The ping-pong argument on integer vectors follows an
idea of M. Burger (1991), which Y. Shalom (1999) developed further. From Mathlib come the theorem of Riesz, Markov and Kakutani (J.
Reimann, K. Kytölä, Y. Tanimoto, O. Butterley), Fourier series (H. Macbeth, D. Loeffler), the ergodicity of rotations (Y.
Kudryashov) and the ping-pong criterion for free groups (D. Wärn, J. Breitner); ping-pong itself goes back to F. Klein. We did not
open Rosenthal's work, nor the articles of Jewett, Krieger, Jones and Schmidt, Rosenblatt, Burger, del Junco and Rosenblatt, and
Losert and Rindler. Of Frączyk's article we read only the abstract. Further sources are listed in
[`formalization.yaml`](formalization.yaml). We claim no approval by anybody cited here.

## What can be used elsewhere

* `tendsto_integral_cond`: let G act on a finite measure space (X, μ), preserving μ, and continuously on a compact Hausdorff space
  Y with at most one invariant regular Borel probability measure ν, and let φ : X → Y be measurable and commute with G almost
  everywhere. If the A_n are asymptotically invariant, the average of F ∘ φ over A_n tends to ∫ F dν for every continuous F.
* `HasUniquelyErgodicCompactModel.measure_change_eq_zero`: if an action of any group has a model and the proportion of points of
  A_n that g moves tends to 0, for asymptotically invariant A_n, then μ(g⁻¹S ∆ S) = 0 for every measurable set S.
* `CircleExample.exists_action_of_surjective`: every group that maps onto the free group on two generators has an ergodic action on
  the circle without a model.
* `tsum_le_of_pingPong`: let u and v be permutations of a set I, and let P, Q ⊆ I cover the support of a square summable function
  c. If u and v map P to disjoint subsets of P, and u⁻¹ and v⁻¹ map Q to disjoint subsets of Q, then Σ|c|² ≤ 32 (Σ|c∘u − c|² +
  Σ|c∘v − c|²).

## Scope

The essentially free action is given for countable free groups; for uncountable ones there is only the example on the circle. The
free group on one generator is ℤ, and there the answer is yes, by the theorem of Jewett and Krieger. Isomorphisms are measurable
point maps in both directions, defined up to null sets. For compact spaces that are not metrizable this is narrower than an
isomorphism of measure algebras.

AI agents, directed by Sauers, found and formalized the proof and wrote this text; no human expert has checked it. The AI systems
used are not named here. Released under the [Apache License 2.0](LICENSE).
