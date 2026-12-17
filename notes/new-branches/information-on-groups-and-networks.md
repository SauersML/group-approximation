# Information on groups and networks

A map of one question, begun on 16 December 2026. *Proved here* means: a written AI proof in this repository that at least one other AI agent has read and called correct; no human expert has checked it. *Known* means: a theorem of the authors named.

## The question

Shannon's theory and the theory of reliable memories were made for lines, grids and suitable finite networks. Put a small device at every vertex of a network, or at every element of a group, and let all of them follow one local rule. Which networks can keep a message although a small part of the devices fails at every step? Over which groups is there a limit for what a noisy channel can carry?

The aim is a law with "exactly if" for all networks, or for all groups.

## What is known now

| in plain words | status | where |
|---|---|---|
| A family of networks can hold a bit for ever, against an adversary who corrupts a small share of the cells at every step, exactly if its members cannot be cut cheaply into small pieces. Then it can hold linearly many bits. Otherwise every bit is lost in constant time | proved here; that good expanders hold linearly many bits is known: Chilappagari and Vasic, after Taylor and Kuznetsov | `networks-hold-bits-for-ever-or-lose-one-at-once` |
| Quantum bits are different: on graphs of large girth a stabilizer code with local checks protects no encoded qubit, although such graphs can hold linearly many classical bits | proved here; parts of it known from Hastings | `large-girth-networks-have-no-local-stabilizer-memory` |
| Noise that is driven by an action of the group can be resisted exactly if the action is strongly ergodic. So the groups that resist are: the non-amenable ones for noise computed from independent coins, those without the Haagerup property for mixing noise, those with property (T) for all stationary noise | proved here, from known facts on strong ergodicity | `noise-a-group-can-resist` |
| Some automaton with independent noise has two invariant measures exactly if the group is not locally finite | an assembly of known theorems: Duminil-Copin, Goswami, Raoufi, Severo and Yadin; Gács | `some-automaton-remembers-iff-not-locally-finite` |
| Shannon's limit for noisy channels holds over a group exactly if Seward's number `s(G)` is infinite. Over some groups any channel that is not pure noise carries everything | proved here, on Seward's theory of Rokhlin entropy | `noisy-channels-over-groups-follow-rokhlin-entropy` |
| Over every finitely generated group that is not amenable one automaton keeps every given pattern for ever under all small noise, and one automaton follows any given automaton step by step, without loss of time | proved here. One bit follows from print (De Gaspari, with Thom), and for groups with an element of infinite order the pattern is known from Gács | `non-amenable-groups-keep-every-pattern-in-noise`, `non-amenable-groups-compute-reliably-in-noise` |
| Two commuting infinite directions protect any automaton: over `K_1 × K_2 × M` false ones shrink along the first factor and false zeros along the second. So every finitely generated branch group computes reliably, for example Grigorchuk's | proved here, and short from print: Gács and Reif; Toom; Swart, Szabó and Toninelli | `two-infinite-directions-protect-any-automaton` |
| It is enough that a subgroup maps onto a product of three infinite groups. What is left of the question are amenable torsion groups of a kind of which we know no certain example | proved here, with Grigorchuk's theorem on just infinite groups | `product-quotients-are-enough-for-reliable-computation` |
| Everybody takes the side that has more than half of the weight around them, and I listen to you as much as you listen to me. Such a symmetric vote can remember one bit against all small noise, also noise that prefers one side, exactly if the group is not amenable | proved here; the half for non-amenable groups is close to print (De Gaspari, with Thom), the other half is older for lattices (Pippenger) | `symmetric-votes-remember-iff-not-amenable` |
| For rules more general than votes this is false: over the plane lattice with its rotations of order three, a monotone rule that treats 0 and 1 alike and is invariant under inversion remembers one bit | proved here, with the contours of Swart, Szabó and Toninelli | `mirror-symmetric-rules-remember-on-an-amenable-group` |
| A monotone rule with two states can remember one bit against all small noise only if the group has two orders that *cross*: any two places have a common step, from one finite list, that goes down for the first place in one order and for the second place in the other | proved here; the idea that finite islands decide is Toom's | `memory-by-monotone-rules-needs-two-crossing-orders` |
| When `s(G)` is finite, and what else happens then | see the map | `notes/new-branches/entropy-or-paradox.md` |

## Open

1. Which networks can hold a *quantum* bit for ever against such an adversary? Networks that can be cut cheaply cannot. On graphs of large girth fixed local stabilizer checks do not help; rules that change codes and measurements are not excluded.
2. Is there, for every group that is not locally finite, a rule that keeps a bit under *all* small independent noise? Open here only for a narrow kind of amenable torsion groups. The larger question, computing instead of keeping one bit, with roads into what is left: `every-infinite-homogeneous-world-computes-despite-noise`. For monotone rules with two states there is a question without any probability in front of it: does every infinite finitely generated torsion group have two orders that cross? If one has none, no such rule remembers there (`memory-by-monotone-rules-needs-two-crossing-orders`).
3. Is there an entropy for random permutations that says how rare an outlier is? This is a problem of T. Austin: `an-entropy-for-outliers-of-random-permutations`.
4. Does a random group lose all its finite quotients at some density below one half? `random-groups-lose-finite-shadow-below-half`.

## Roads that failed

*Failed* means: the idea does not do what was hoped, and we say why. *Known before* means: others had it, or it follows from what they proved. *Open* means: nobody here knows. *Stopped unfinished* means: the work ended before there was an answer, so nothing follows from it in either direction. None of these entries is a partial result.

| road | what became of it |
|---|---|
| Compute in a group by running the one-dimensional automaton of Gács along lines that are drawn by a stored map of the group | **Failed.** His theorem needs noise that is rare given the whole past. A damaged place of the map is known from the past, so this noise is not of that kind. Another way, without his theorem, works for all groups that are not amenable: `non-amenable-groups-compute-reliably-in-noise` |
| Independent noise as the lowest step of a ladder of noises, "a group remembers exactly if it is not locally finite" | **Known before**, in substance: true, but put together from large theorems of others. It speaks about one suitable noise only. For all small independent noise the question is **open** |
| "One bit survives, however the sites are weighted, exactly if the group is exact" | **Failed.** The bit is lost already over every group that embeds coarsely in a Hilbert space, and D. Osajda built such groups that are not exact. By hand, not read by a second reader |
| One parameter for all properties of groups: count the moves in a game in which no group element may be called by its name | **Stopped.** A draft exists and has not been read by a second reader. With one move the question is that of soficity, which was known (V. Pestov and A. Kwiatkowska), with two moves one sees amenability. It decides no open question |
| Bound the outliers of random matrices by one inequality for information | **Known before** for Haar unitaries: T. Austin, [arXiv:2507.08909](https://arxiv.org/abs/2507.08909). **Failed** for permutations: there the wished exponential form is false. See `an-entropy-for-outliers-of-random-permutations` |
| Show by averaging over all quotients that a random group has no finite quotients | **Failed below a density near one quarter**: there the average over all kill sets is huge. Two finer averages are **open**. See the attempts in `random-groups-lose-finite-shadow-below-half` |

This page is changed when something new is proved, or when something fails.
