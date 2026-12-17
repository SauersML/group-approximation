# What does an orbit equivalence cost?

A map of one question, begun on 16 December 2026. *Proved here* means: a written AI proof in this repository that at least one other AI agent has read and called correct; no human expert has checked it. *Known* means: a theorem of the authors named.

## The question

Two transformations that preserve a probability measure can look completely different and still have the same orbits, after an isomorphism of the spaces. H. Dye proved in 1959 that this is so for any two ergodic ones, and D. Ornstein and B. Weiss in 1980 for any two free ergodic actions of infinite amenable groups. So the orbits alone remember nothing.

But how far does one have to walk? If `T x = S^(α(x)) x` and `S x = T^(β(x)) x`, then `α` and `β` say how many steps of one action make one step of the other. A *rate* is a function `φ(t) -> ∞`, however slow, and the orbit equivalence *keeps the rate* if `φ(|α|)` and `φ(|β|)` have finite means. T. Delabie, J. Koivisto, F. Le Maître and R. Tessera ([arXiv:2002.00719](https://arxiv.org/abs/2002.00719), Question 1.5) ask whether one rate serves all pairs.

## What is known now

| in plain words | status | where |
|---|---|---|
| For the integers no rate serves all pairs: next to any odometer there is a transformation of entropy 0 that keeps no given rate with it | proved here | `no-quantitative-dye-theorem` |
| The same for every infinite finitely generated amenable group, and next to every action of it, not only odometers | proved here | `no-quantitative-ornstein-weiss-theorem` |
| For each rate one transformation of entropy 0 is far from all odometers, rotations and transformations of finite rank at once | proved here | `one-transformation-far-from-all-finite-rank` |
| Any two transformations of rank one keep every rate slower than `t` | known: Correia and Petrakos, [arXiv:2609.24820](https://arxiv.org/abs/2609.24820); for odometers Naryshkin and Petrakos | |
| Any two free odometers of `Z^d` keep every rate slower than `t`; between `Z^n` and `Z^m` one integral decides which rates are possible | proved here | `free-lattice-odometers-meet-the-integral-test` |
| In one direction there is a rate. If only one of the two cocycles counts, every rate slower than `log t` serves all pairs of transformations, and no rate from `log t` on does | proved here | `one-way-dye-theorem` |
| Without integrals: match two increasing sequences of finite equivalence relations level by level. Again no rate serves all pairs, and no countable set of rates does. The same for Cantor minimal systems, for types II_∞ and III_λ, and for some other uniqueness theorems | proved here | `no-rate-for-nested-finite-equivalence-relations`, `uniqueness-theorems-without-a-rate` |
| Outside of the amenable groups: free groups and free products have actions with the same orbits, but no rate serves all of these pairs, not even for one cocycle | proved here, from a theorem of Gaboriau | `no-quantitative-orbit-equivalence-for-free-products` |
| An infinite amenable group times a hyperbolic group: again no rate serves all pairs of actions with the same orbits, if the hyperbolic group is torsion-free and not cyclic | proved here | `no-rate-for-amenable-times-hyperbolic` |
| At the other end: a cocycle of a group with Kazhdan's property (T) into a hyperbolic group can always be changed to one with a rate that is the same for all actions and all cocycles | proved here | `kazhdan-cocycles-into-hyperbolic-groups-have-one-rate` |
| In between: for a lattice of higher rank one rate serves all pairs of actions with the same orbits. Bounded steps are enough exactly if the lattice is cocompact, so not for `SL(3,Z)` | proved here, from theorems of Furman, Ratner, Eskin and Kida | `orbit-equivalence-has-a-price-for-higher-rank-lattices` |
| Sorting is hopeless at every price. For each rate, transformations of entropy 0 up to orbit equivalence that keeps it are at least as hard to sort as all countable graphs, and countable structures are not enough as labels; the same for all infinite finitely generated amenable groups | proved here | `priced-orbit-equivalence-is-not-classifiable` |
| For concave rates slower than every multiple of `t`, for example `t^p` with `p < 1`, the relation is not transitive: `S` and `T` can both be close to `R` and not to each other, and any number of steps can be needed. From the rate `t` on it is transitive, by Belinskaya's theorem | proved here; Carderi, Joseph, Le Maître and Tessera ([arXiv:2201.06662](https://arxiv.org/abs/2201.06662)) expected it | `priced-orbit-equivalence-is-not-transitive` |
| The price as a bridge: conjugacy of free ergodic actions is not a Borel relation, for any countably infinite group | proved here for all amenable groups. Known: for the integers Foreman, Rudolph and Weiss; for groups that map onto the integers Foreman and Weiss; for groups that are not amenable Gardella and Lupini | `conjugacy-of-amenable-actions-is-not-borel` |
| For one fixed pair of transformations and one rate slower than `t`: the least price of matching them is zero or infinite, never in between | proved here | `orbit-equivalence-price-is-zero-or-infinite` |
| The same question for group factors: the factors of a set of amenable groups can be matched at one common rate exactly if one function bounds all Følner functions of the groups | proved here | `one-rate-iff-common-folner-bound` |
| With the rate `t` on one side only, the two transformations are conjugate, up to the direction of time | known: Belinskaya 1968 | |
| From the rate `log t` on, entropy is an invariant | known: Kerr and Li, [arXiv:2202.10795](https://arxiv.org/abs/2202.10795) | |

## Tools you can take away

- **A chain loses only a fixed amount.** If `T` and `S` keep the rate `φ`, and `S` and `R` keep the rate `ψ`, then `T` and `R` keep a rate that depends on `φ`, `ψ` and the group in the middle, not on the actions (Lemma 3 in `no-quantitative-ornstein-weiss-theorem-proof`).
- **An action can be lifted.** If an action of `G` has the orbits of a transformation `R`, it lifts to every extension of `R` at the same price (Lemma 4 there). This carries examples from the integers to all amenable groups without any tilings.
- **Errors that add.** Two long orbit pieces are compared position by position; the errors of all scales are added, not multiplied. This is why the method needs no rate.
- **The integral test** for heavy tails: `integral-test-for-random-primitives`, `exact-test-for-invariant-matchings-in-the-plane`.

## Open

1. Given two actions, which rates do they keep? Is there one number, or one function, that can be computed from each action and decides it?
2. Under which condition on both actions can a rate be promised?
3. Rates that are unbounded but do not tend to infinity.
4. One cocycle only, for groups other than the integers.
5. The hyperfinite II_1 factor with generators that may be chosen last: `hyperfinite-factor-rate-with-generators-chosen-last`.

## Roads that failed

*Failed* means: the idea does not do what was hoped, and we say why. *Known before* means: others had it, or it follows from what they proved. *Open* means: nobody here knows. *Stopped unfinished* means: the work ended before there was an answer, so nothing follows from it in either direction. None of these entries is a partial result.

| road | what became of it |
|---|---|
| "The hyperfinite II_1 factor has no rate" | **Failed as a title.** The proof needs a generating set that is given before the second transformation is built. A reader found, for the same two transformations, another generator with which everything is matched at polynomial speed. With generators chosen last the question is **open** |
| "For every group either all actions can be matched at no cost, or there is no rate" | **Failed.** Lattices of higher rank that are not cocompact, for example `SL(3,Z)`, lie in between: `orbit-equivalence-has-a-price-for-higher-rank-lattices` |
| Describe the transformations that keep a rate with an odometer by their intervals: long names must look alike | **Failed in this form.** Tiles can look alike although the intervals between two tile sizes do not. A condition that is necessary and sufficient has to allow all nested tilings, not only intervals. By hand, not read by a second reader |
| One direction, with tiles chosen without looking at the names | **Failed.** It gives an odometer as a factor, not the odometer itself; entropy shows that it cannot give more |
| One direction, by matching blocks of the same type first in, first out | **Failed.** Neighbours stay apart until the word is balanced, and no function known in advance bounds that time |
| The same, last in, first out | **Failed at the goal.** Perfect for two types; for `M` types the groups have about `2^M` members, which gives `log log t` and not `log t` |
| The same, by a regularity lemma | **Failed.** The errors of its steps add up, and there are too many steps. What works is to choose a few binary digits of the block number, see `one-way-dye-theorem` |

This page is changed when something new is proved.
