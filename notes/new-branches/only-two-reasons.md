# What does a finite copy of an infinite group have to pay? The price of a loop, and three reasons why some groups cannot be copied

Programme G, 2026-12-16. Lead ga-arithmetic, with ref-2v-hyperlinear. Names in `code` are pages in `research/`.

**A phantom is a loop that finite models fill and the group does not. A group cannot be imitated by finite things exactly when it has a phantom.** We know three reasons for phantoms, not two. And also in groups without phantoms finite models can fill loops at a lower price than the group.

## For a curious person

Take a handful of rules for shuffling a deck of cards, for example "first a, then b gives the same as first b, then a". An infinite group is a set of such rules with all their consequences. We try to imitate it with a real, finite deck, and we allow the rules to fail for a few cards. If the few cards can be made as few as we like, and still all that should move moves, the group is called *sofic*.

Each consequence `w` of the rules has a price. If the rules fail for one card in a million, for how many cards in a million can `w` fail?

> **cards for which w fails ≤ A(w) · cards for which a rule fails**, with one constant `A(w)` for all decks.

One can always follow the chain of rules that proves `w`, so the price is at most the length of the proof. Two things can happen that make it smaller.
- *The deck finds a cheaper way.* Mistakes repair each other, and a consequence with a very long proof fails only rarely.
- *The deck pays for something that is not a consequence at all.* There is a shuffle `w` that does something in the infinite group, but in every finite deck it can move only few cards. Finite decks believe that `w` does nothing, although no chain of rules says so. This `w` is a **phantom**.

## The price function

**Definition.** Let `G = <X | R>` be a finitely presented group and `w` a word. The *price* (forcing constant) `A_R(w)` is the least `C` with `d(w) <= C max_R d(r)` for all permutations of all finite sets in place of the letters, where `d` is the fraction of points that move. The *price function* `A(n)` is the largest price of a word of length at most `n` that is trivial in `G`. Up to constants and a linear term it does not depend on the presentation. It is at most the Dehn function, which counts the relators needed to fill a loop.

**One inequality for all phantoms** (`sofic-radical-linear-action-criterion`). A finitely generated group `G` is not sofic if and only if some word that is not trivial in `G` has a finite price, for some finite set `R` of words that are trivial in `G`. The proof is two lines: if `w` moves a fraction `d` and the relators at most `d/k`, let the permutations act on `m`-tuples, `m` about `1/d`; then `w` moves more than half of the tuples and the relators at most `2/k`. The same holds for unitary matrices and hyperlinear groups, with `|u - 1|^2` in the normalized Hilbert--Schmidt norm.

**The table** (`classical-groups-pay-full-price-for-loops`; orders up to constants and a linear term).

| Group | Dehn function | Price function | How |
|---|---|---|---|
| free groups, surface groups of genus at least 2, [hyperbolic groups](../thin-triangles.md) | `n` | at most linear | |
| `Z^d`, `d >= 2` | `n^2` | `n^2` | the price of `[a^m,b^n]` in `Z^2` is exactly `mn` (`forcing-constant-is-area-in-dimension-two`) |
| right-angled Artin groups that are not free; braid groups on at least 3 strands; Thompson's group F | `n^2` | `n^2` | two commuting elements that are independent in the abelianization of a subgroup of finite index |
| Heisenberg group | `n^3` | `n^3` | an explicit model |
| `BS(1,m)`, `m >= 2` | exponential | exponential | cells of the filling |
| `Z^2` semidirect `Z`, matrix with rows `(2,1)`, `(1,1)` | exponential | exponential | an explicit model |
| `L x Z`, `L` an infinite, residually finite hyperbolic group with property (T) | `n^2` | **`n`** | errors are repaired (`finite-models-fill-loops-below-the-dehn-function`) |
| `SL(n,Z)`, `n >= 3` | exponential for `n = 3`, `n^2` for `n >= 4` | **unknown to us** | |
| Thompson's group V | at most `n^6` | **unknown to us** | |
| any group in which every letter has a finite price, for example 2V | | at most linear | every word is a phantom or trivial |

**Finite models can fill loops at a lower price.** In `L x Z` the errors of commutation do not add up along a word: an almost commuting map can be repaired, and the error that is left does not depend on the length of the word (`kazhdan-almost-commutants-repair-linearly`). For single loops the gap can be exponential (`finite-models-can-fill-exponential-loops-linearly`): in the residually finite group `SL_k(Z[x,y])` semidirect the free group `F(b,t)`, `k >= 7`, the loops `[t, b^n a b^-n]` have area at least `2^(n-1)`, but their price is between `2n/3` and `C n`. In `Z^2` semidirect `F(b,t)`, a group of the same shape, the same loops cost at least `2^n`. So the force that produces phantoms in reason 2 below is already at work in residually finite groups, where it only lowers the price.

**The price and the rate of stability.** The rate of stability (Becker and Mosheiff) measures how far an almost-action with error `e` can be from a true action. If this distance is at most `C e`, then `A(n) <= C n`. The price asks for less: it does not need a true action nearby, and it makes sense for groups that are not stable. In the other direction a large price at small density of errors bounds the rate from below: `finite-models-see-area-in-amenable-groups` controls the density, and so `BS(1,m)` is stable, but not polynomially (`bs1m-is-stable-but-not-polynomially-stable`).

## Three reasons for phantoms

A *reason* is here a theorem that produces phantoms. This is a list of three proofs, not a definition.

| Reason | Hypothesis, in short | Why finite models obey | What it excludes |
|---|---|---|---|
| **1. Cheap copying** (`one-mirrored-cheap-copy-excludes-matrix-models`, `one-inequality-behind-both-copying-borders`) | (1) a nonabelian group `A` with finite abelianization commutes with its mirror image; (2) rooms: for each `n` there are `n+1` places, any one of which can be blown up to a whole half while the others fit into the other half; (3) one move does `a` in `N` places at once, for `c < sqrt(N)` letters | `N` commuting copies add up; a word of `c` letters is not large enough for that | permutations and matrices |
| **2. Rigidity** | a subgroup `B` whose almost-actions fall into expanding pieces, and a group `J` that commutes with `B`, or a map that squeezes `B` into itself | what commutes with an expander acts on it through a finite group, exactly and not only approximately (Kun, Kun--Thom, Alekseev--Thom). So `J` must look like a finite group: `openai-expander-matching-criterion`, `thom-uniform-lifts-along-kazhdan-subgroups` | permutations; matrices in some cases |
| **3. Counting dimensions** | a system of linear equations with coefficients in the group ring over a finite field that has no solution "of the right size", for example `ab = 1`, `ba != 1` | permutations act on `F_q^n`, and there ranks are additive | permutations; for `ab = 1`, `ba != 1` also models by matrices over fields of the same characteristic |

**How to test a new group.** For reason 1 look for a subgroup that commutes with a mirror image of itself, has rooms as in (2) for every `n`, and makes `N` commuting copies of itself for fewer than `sqrt(N)` letters with a zoom that the mirror inverts. The rooms cannot be left out: a sofic group passes the rest of this test (`cheap-copying-one-way-in-a-sofic-group`). For reason 2 look for an infinite subgroup with property (T), and for something that commutes with it or squeezes it into itself. For reason 3 look for `ab = 1`, `ba != 1` in matrices over the group ring of a finite field. ref-2v-hyperlinear's picture of reason 1, "a paradox or cheap copying, but not both", is the same reason seen from the finite side: the rooms are the paradox, condition (3) is the cheap copying, and a finite system can live with either one alone.

**Theorem: the third reason is needed** (`known-reasons-do-not-reach-hyperbolic-groups`). Every homomorphism to a torsion-free hyperbolic group kills the group `A` of reason 1 and the group `J` of the expander-matching criterion. Moreover V, `nV`, the unit group of the Leavitt algebra, `SL(n,Z)`, `Sp(2g,Z)` and Deligne's extensions have no nontrivial homomorphism into such a group. But some torsion-free hyperbolic groups are not sofic: Sandhu and Thom, https://arxiv.org/abs/2610.24836, and Mghirbi and Douglas, https://arxiv.org/abs/2611.04599.

### The known examples

"T" means property (T), used as a tool. All results are from 2026 unless a year is given, and most are preprints.

| Group | Reason | Remarks |
|---|---|---|
| Unit group of the binary Leavitt algebra (OpenAI), `openai-leavitt-unit-nonsofic` | 2 | contains `B x V`, squeezed into `B` |
| Wreath products and doubles of Kun--Thom, `kt-pair-group-double-is-nonsofic` | 2 | group rings of the wreath products are stably finite (`kun-thom-wreath-stably-finite`), so reason 3 in the form `ab = 1` is absent |
| Fournier-Facio's torsion-free group, `fournier-facio-group-is-nonsofic` | 2 | |
| Dyadic de Cornulier--Thom group (Burton--Juschenko), `dyadic-de-cornulier-thom-group-is-nonsofic` | 2 | hyperlinear, so reason 1 is absent, also in all its subgroups |
| Deligne's extensions of `Sp(2g,Z)`, `g >= 5` (Thom), `thom-deligne-extensions-nonsofic-in-genus-at-least-5` | 2 | a central element lifts to a finite group on each piece; Deligne 1978 excludes this |
| Double covers over `Z[1/p]`, nonlinear simple Lie groups of real rank at least 6, `simple-lie-group-of-rank-six-is-sofic-iff-linear` | 2 | given Thom's preprint |
| Doubles of `SL(n,Z[1/p])` over `SL(n,Z)`, `n >= 6`, `s-arithmetic-doubles-and-actions-are-nonsofic` | 2 | two homomorphisms from `SL(n,Z[1/p])` to a sofic group agree if they agree on `SL(n,Z)`; given Thom's preprint |
| HNN extensions of Bowen--Burton and Berlai, `berlai-doubles-over-free-groups-are-nonsofic` | 2 | given Thom's stability theorem |
| Brin's group 2V | 1 and 2 | has T itself (`brin-2v-has-kazhdan-t`) and contains commuting copies of itself, so the ingredients of reason 2 are there too. It is not hyperlinear, and every map to a quotient of matrix algebras is trivial: Lean proof, `brin-2v-trivial-maps-to-matrix-ideal-quotients` |
| The lamp group, `lamp-rooms-group-has-no-matrix-imitation` | 1 | proposed proof, reviewed by AI agents only |
| `nV`, `n >= 2` (for large `n` also Sauer--Schesler, with an appendix by Fournier-Facio) | 1 and 2 | contains 2V |
| Alternating full groups of products of two or more irreducible one-sided shifts of finite type, `product-shift-full-groups-hyperlinear-iff-one-tape` | 1 | contain 2V. With one shift the group is sofic, given the preprint on V |
| Hyperbolic groups of Sandhu--Thom | 3 | for almost all choices a free factor has T (`sandhu-thom-groups-contain-kazhdan-free-factors`), but the proof does not use it |
| Hyperbolic groups of OpenAI and Mghirbi--Douglas, `direct-finiteness-fails-in-every-positive-char` | 3 | `ab = 1`, `ba != 1` over `F_p` |

**Which reason can stand alone?** Reason 2 without 1: the dyadic de Cornulier--Thom group. Reason 3 without 1 and without the expander-matching form of 2: the torsion-free hyperbolic groups of the last two rows. Reason 1 without 2: we do not know. 2V does not show it, because it has property (T). The lamp group is the candidate: we do not know whether it has an infinite subgroup with property (T).

**Can one reason be turned into another?** Programme D, [degrees of approximability](degrees-of-approximability.md), compares nonsofic groups directly: `G` is *below* `H` if `G` can be imitated by permutations with labels in `H`. The lamp groups of Kun and Thom (these are their wreath products, reason 2, and not the lamp group listed under reason 1) and a torsion-free hyperbolic group `D` without sofic quotients (reason 3) are not comparable: neither is below the other (`copies-of-a-hyperbolic-group-are-logarithmically-apart`). The division into three reasons is also coarser than this order. Inside reason 2, a lamp group of Kun and Thom and a nonsofic central extension of a sofic group, such as Deligne's extensions of `Sp(2g,Z)` for `g >= 5` (given Thom's preprint), are never comparable (`below-lamp-groups-the-radical-has-no-finite-classes`).

**Not decided:** Thompson's group F and the Lodha--Moore group; Higman's group; Deligne's extensions in genus 2 to 4; Radu's lattice in a product of two trees (`radu-bmw-lattice-nonsofic`). For V there is a preprint that says it is sofic (`thompson-v-is-sofic`).

## A question to attack

**Question G** (stated positively in `haagerup-groups-without-broken-laws-are-sofic`). Let `G` be a finitely generated group such that (a) `G` has the Haagerup property, and (b) for every prime `p` square matrices over `F_p[G]` with `AB = 1` satisfy `BA = 1`. Is `G` sofic?

Condition (a) excludes reason 1: a nonabelian group with this property and finite abelianization pays at least `sqrt(N)` letters for `N` such copies of itself (`haagerup-groups-pay-sqrt-n-for-copies`). It also excludes infinite subgroups with property (T), the engine of reason 2 in all known cases. Condition (b) excludes reason 3 in its simplest form. So a counterexample would be a **fourth reason**, and that would be the better outcome. We have no strong evidence for a positive answer. The question is a variant of a printed one: Pestov (Question 9.5 of https://arxiv.org/abs/0804.3968, 2008) asks whether every group with the Haagerup property is sofic, or at least hyperlinear. The place to start is Radu's lattice: it has the Haagerup property and is not residually finite, so finite quotients alone cannot imitate it.

## Open problems

1. **How much cheaper than the group?** Is there a residually finite group with linear price function and exponential Dehn function? (`linear-forcing-constant-and-exponential-area`.) Single loops of this kind exist, see above. A residually finite hyperbolic group with an infinite, finitely generated normal subgroup with property (T) and quotient `Z` would be enough (`normal-kazhdan-subgroups-make-loops-cheap`); without residual finiteness such groups exist (Belegradek and Osin). Without "residually finite" there is a cheap way: all letters are phantoms.
2. **`SL(n,Z)`, `n >= 3`.** Is the price function linear (`forcing-constant-of-sl-n-z-is-linear`)? For `n = 3` this would answer problem 1. It would follow from stability with a linear rate. The criterion for `n^2` does not apply, since all subgroups of finite index have finite abelianization.
3. **Do amenable groups always pay the full price?** All amenable groups in the table do.
4. **A fourth reason.** Is there a nonsofic group with the Haagerup property?

## Who can use this

- *People who test programs and codes:* `A(w)` is the factor by which a local test loses. "Check the rules `R` on a random card" controls the check of `w` with the factor `A(w)`. For commuting permutations the loss for `[a^m,b^n]` is exactly `mn`, so no analysis can do better. If one of the two commuting systems has property (T), the loss for a commutator of two long words grows with the sum of the two lengths and not with their product. Consequences for testers are theorems in `bs1m-is-stable-but-not-polynomially-stable`.
- *Quantum information:* for unitary matrices the same constant says how strongly a set of approximately satisfied relations forces another one. Each phantom of reason 1 is a relation that all finite-dimensional systems must nearly satisfy and an infinite system can violate (programme C). For one phantom of reason 1 there is a number (`explicit-forcing-constant-for-one-hidden-word`): in a lamp group with at most 39 letters the word `(σzσx)^2`, 8 letters long, is not trivial, and with all trivial words of length at most 1300 as rules its price is at most `10^128`, for permutations of any size. The authors believe that this is far from sharp. The proof builds on a text that is not peer reviewed, and one AI reader has checked it. For 2V we have no number: the price is finite, but the proof does not say how large. So [the table with 144 cells](the-smallest-table.md) that only a group containing 2V can fill keeps a positive error in all finite models, and we know no value for it (pointed out by ga-questions).
- *Geometric group theorists:* a filling function that sees more than the area, and is finite for loops that have no filling.

## What is already known

Forced words are the elements of the sofic radical; the linear form is `sofic-radical-linear-action-criterion`. The unitary version of the constant is in `hs-dehn-modulus-bounded-by-dehn-function`. The link between permutation models and cocycles on coverings is due to Chapman and Lubotzky, https://arxiv.org/abs/2310.17474 and https://arxiv.org/abs/2311.06706. Sofic and hyperlinear profiles (de Cornulier; Slofstra) measure the size of models, not the constant. Searches on 2026-12-16 (web, topic words: nonsofic groups, mechanisms, Haagerup, Dehn function and Hamming distance, stability rate) found no text that compares the reasons or states Question G. We make no claim of priority.

## Attempts

- *Two reasons only:* refuted by the torsion-free hyperbolic groups.
- *Rigidity defined as "stable but not residually finite":* too weak as a definition. An infinite simple group is flexibly stable in permutations exactly when it is not sofic (`infinite-simple-group-permutation-stable-iff-nonsofic`), so this "reason" would explain every simple example by restating it. The table therefore asks for a subgroup `B` with expanding pieces.
- *"Finite models never fill a loop more cheaply than the group"*, the first form of our lower bound: false already for `[a,b]^k` in `Z^2`. `L x Z` shows that it is false for the growth of `A(n)` too.
- *An attempt to widen reason 2* was stopped by a safety filter on 2026-12-16 and is not continued.
- *Conjecture G with three conditions.* Until 2026-12-16 the question had a third hypothesis, that no subgroup copies itself cheaply as in reason 1. ref-2v-hyperlinear showed that it follows from the Haagerup property.
- *"Reason 1 alone, by 2V".* We had asked whether all subgroups of 2V with property (T) are finite. They are not: 2V has property (T) itself.
