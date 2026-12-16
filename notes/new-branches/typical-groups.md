# What does the typical group do?

New branch, programme E. Written 2026-12-16. Status words: *proved here* means a written proof in this repository, reviewed by AI agents; *known* means a cited theorem.

## The picture

Finite models of a group can be permutations, or matrices up to a small error in one norm or another. Until recently no group was known that has no such models. In 2026 many were found, one at a time and by special constructions. So it looked as if they were rare.

They are the rule. Pick a countable group in the sense of Baire: it cannot be imitated by permutations, nor by matrices in either norm, and not even one nontrivial quotient of it can. The groups that can be imitated are the exception, like the rational numbers among the reals.

There is also a finer picture, and it is the reason for this page. Take a torsion-free hyperbolic group and add random relations, more and more of them. At a critical density the group disappears. Its *shadow* is what finite models can see of it. If some of the group was hidden from the start, the shadow disappears earlier. In between is a range of densities where the group is infinite and nothing of it can be seen. So the shadow has its own phase transition, and one can ask where it is. For free groups, where nothing is hidden at the start, this is open.

## The definition

Let `P` be a class of groups: finite groups, sofic groups, hyperlinear groups, linear groups, any class. The *`P`-shadow* of `G` is the quotient of `G` by all elements that every homomorphism to a group in `P` kills. (Programme B studies it for its own sake.)

Let `G` be a hyperbolic group with a finite generating set, and `Q` its quotient by `|V_l|^d` random elements of length `l-1`, `l` or `l+1`, where `V_l` is the set of all these elements. The **vanishing density** `d*_P(G)` is the density at which the shadow of `Q` becomes trivial. By a theorem of Ollivier `Q` itself becomes trivial at density `1/2`, so `0 <= d*_P(G) <= 1/2`.
The more a class can see, the larger its vanishing density. (That there is one such density is not proved. In general one has to speak of a lower and an upper vanishing density. For free groups and relators of one odd length `l` the passage is sharp for each `l`, but its place is not known to converge.)

What is known about it:

| base `G` | class `P` | vanishing density |
|---|---|---|
| free group | abelian or soluble groups; linear groups of bounded degree | `0` (Kozma and Lubotzky for the linear ones) |
| free group | all groups; torsion-free groups; hyperbolic groups | `1/2` (Gromov, Ollivier) |
| free group, relators of one odd length | finite, sofic, hyperlinear, MF groups | between `1/6` and `1/2`; open |
| torsion-free non-elementary hyperbolic, not residually `P` | any `P` | at most `h(shadow)/(2h(G)) < 1/2`; proved here |
| hyperbolic without shadow | the same `P` | `0` |
| a nonsofic hyperbolic group, free product with a free group | sofic groups | strictly between `0` and `1/2`; proved here |

Here `h` is the exponential growth rate. So the vanishing density is at most half the growth of what can be seen, divided by the growth of what is there.

## First theorems

**Birthday bound** (`birthday-bound-for-normal-generation`). Draw random elements of `G` from a ball or a sphere. Once many pairs of them are expected to look the same in the shadow, they kill the whole shadow. This is a statement about every finitely generated group and every normal subgroup, with an explicit error and a proof of half a page.

**All or nothing** (`near-critical-random-quotients-have-no-shadow`). Let `G` be torsion-free, hyperbolic and not cyclic, and `P` any class. Either `G` is residually `P`, or at all densities in some interval ending at `1/2` its random quotients are infinite hyperbolic groups without any nontrivial homomorphism to a group in `P`. The interval is explicit.

**A real phase change** (`shadow-of-random-quotients-phase-change`). There is a hyperbolic group whose random quotients, at every density below `1/2`, are nonsofic with probability tending to `1`. At small density they have an infinite residually finite quotient. At larger density, still below `1/2`, they have no nontrivial sofic quotient.

**Typical groups** (`typical-countable-group-has-no-shadow`, `typical-hyperbolic-limit-all-or-no-shadow`). The typical countable group is simple and has no shadow for any of these classes. The typical limit of hyperbolic groups has no nontrivial sofic quotient. For any class closed under subgroups, products and limits, either all limits of hyperbolic groups belong to it, or the typical one has no quotient in it.

**One-line explanations of older results.** A torsion-free hyperbolic group that is not residually finite gives one without finite quotients (Olshanskii; Kapovich and Wise): take a random quotient near density `1/2`. Random groups are trivial above density `1/2` (Gromov): the birthday bound with the trivial subgroup. No finite list of equations and
inequations can show that a whole group is sofic: the typical group satisfying it is not.

## What is known for ordinary random groups

`Q` is a quotient of a free group, at density `d` in Gromov's model, with relators of one length `l`. In the row marked (*) the relators have lengths `l-1`, `l` and `l+1`.

| density | known | source |
|---|---|---|
| `d < 1/6` | acts freely and cocompactly on a cube complex, so residually finite and sofic | Ollivier and Wise; Agol |
| `d < 3/14` | acts without fixed point on a cube complex | Montee; `1/5` and `5/24` earlier, Ollivier and Wise; Mackay and Przytycki |
| `d < 1/4` | the same, with a finite-dimensional cube complex; gives no finite quotient by itself | Ashcroft |
| `1/6 <= d < 1/2` | infinite, hyperbolic, torsion-free; whether it has a finite quotient, or is sofic, is not known as far as we could find | Gromov; Ollivier |
| any `0 < d < 1/2` | no nontrivial representation of any fixed degree (order at most 2 if `l` is even), so finite quotients must grow with `l` | Kozma and Lubotzky |
| `d` close to `1/2` (*) | for every fixed radius: every nontrivial quotient is injective on the ball of that radius, so it has at least as many elements as the ball | proved here |
| `d > 1/2` | trivial, or of order 2 | Gromov |

In the triangular model random groups are free below density `1/3` (Żuk; Antoniuk, Łuczak and Świątkowski), so there the vanishing density is at least `1/3`.

**First provable steps.** (a) For each length the threshold is sharp, and it lies between `1/6` and `1/2` in the limit: `random-group-shadow-threshold-is-sharp`. (b) Raise `1/6`, for finite quotients, by any amount. (c) Show that a random group with a nontrivial hidden part, at some density `d_0 < 1/2`, loses its whole shadow at some density below `1/2`. For
a fixed base this is the all-or-nothing theorem. Here the base changes with `l`, and what is needed is that the hidden part has exponentially many elements of length `2l` beyond the minimum `(2m-1)^l`.

## Open problems

1. **Where does the shadow of a random group vanish?** Find `d*` for free groups and finite, sofic or hyperlinear groups. Is it `1/2`, `1/3`, `1/6`? Does it converge? A value below `1/2` for hyperlinear groups gives a hyperbolic group that is not hyperlinear.
2. **Is there a range in which random groups are not sofic but still have an infinite sofic quotient?** For some hyperbolic bases there is. For free groups nothing is known.
3. **Is the birthday bound sharp?** Let `G` be torsion-free hyperbolic with hidden part `N ≠ 1`. Is the vanishing density equal to `1 - h(N)/h(G)`? For free products with a free group, as above, this is a form of problem 1 with relators of varying length.
4. **Which alternative holds for matrices?** Either all limits of hyperbolic groups are hyperlinear, or the typical one has no hyperlinear quotient. The same for MF. One hyperbolic group that is not hyperlinear would settle it in favour of the second alternative.
5. **Smaller worlds.** Is the typical left-orderable group sofic? One nonsofic left-orderable group would show that it is not.

## Who outside group theory could use it

- *Operator algebras.* The typical countable group has a von Neumann algebra outside the hyperfinite ultrapower. So this failure is the normal case.
- *Random constraint problems.* A random system of relations in the dark range has solutions in an infinite group, but every approximate solution by permutations is close to the trivial one, with a constant that does not depend on the number of points (`sofically-trivial-iff-positive-permutation-cheeger`). This is a random problem with a gap between finite and infinite solutions, and the place where it opens can be bounded.
- *Probability.* The birthday bound says when random elements kill a quotient, in terms of one number, the chance that two of them agree there. A version for random walks should follow in the same way; it is not written.
- *Logic.* The theorems are zero--one laws with a named answer.

## What is not new

That typical enumerated groups are nonsofic once one nonsofic group exists: Glebsky; Goldbring, Kunnawalkam Elayavalli and Lodha (https://arxiv.org/abs/2006.14048). The zero--one law for limits of hyperbolic groups: Osin (https://arxiv.org/abs/2004.07479). Random quotients and critical densities: Gromov; Ollivier
(https://arxiv.org/abs/math/0301187). Growth tightness: Arzhantseva and Lysenok. The nonsofic hyperbolic group: Sandhu and Thom (https://arxiv.org/abs/2610.24836), after OpenAI. Another random model, with random labels on a fixed kind of graph, gives nonsofic hyperbolic groups with high probability: Lee and Miasnikov
(https://arxiv.org/abs/2612.02155). Gromov suggested that generic hyperbolic groups are not residually finite; see the survey of Caprace (https://arxiv.org/abs/1709.05949). The vanishing density, the all-or-nothing theorem and the phase change were not found in a search on 2026-12-16.
