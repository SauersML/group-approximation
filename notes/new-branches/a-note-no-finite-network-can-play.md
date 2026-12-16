# A note that no finite network can play

16 December 2026. What are groups good for that nothing finite can imitate? First one answer with a proof, then a table: which statements outside group theory waited for such groups, and what became of them.

![Notes of seven finite networks, and of an infinite one](note-one-half.svg)

## The idea, for a student

Take a network: places, and links between some of them. Write the table `A` with a 1 where two places are linked and a 0 elsewhere. Its eigenvalues are the *notes* of the network, like the tones of a drum: put a number on every place, not all 0, so that the sum over the neighbours of each place is `x` times its own number. Then `x` is a note.

**No finite network has the note 1/2.** If it had, the determinant of `2A - 1` would be 0. But `2A - 1` has odd numbers on the diagonal and even numbers everywhere else, so its determinant is odd. An odd number is not 0. That is the whole proof.

**Some infinite network has it.** All its places look alike, each has the same finite number of neighbours, there are no weights and no loops, and one can put numbers on the places, not all 0, with a finite sum of squares, so that the neighbours of every place add up to exactly half of its own number. (The finite sum of squares matters. Without it already the infinite line has the note 1/2: take the numbers `cos(nt)` with `2 cos t = 1/2`. They never die out.)

So this network is not a limit of finite ones. More is true: there is a distance `R` and a share `s > 0` such that in *every* finite network, however large, at least the share `s` of the places can find out, by looking around up to distance `R`, that they are not in the infinite one.

**Where is the parity gone?** In a finite network the same table of whole numbers is seen by two judges: the real numbers, which measure size, and the numbers modulo 2, which see odd and even. The determinant makes them agree. In an infinite network that finite ones do not approximate, the real judge survives, but nothing has to tie the other one to it. In the group behind this example one can do something modulo 2 that is impossible in finite worlds: `ab = 1` and `ba` is not 1, like a full hotel that still has a free room. That is where the note comes from.

**You cannot cut it out.** The note belongs to no finite part of the network: numbers that are 0 outside a finite part would give the note to that part, and finite networks do not have it.

Exact statements and proofs: [cayley-graphs-can-have-the-eigenvalue-one-half](../../research/cayley-graphs-can-have-the-eigenvalue-one-half.md). The hard part is the work of others (OpenAI; Jaikin-Zapirain; Mghirbi and Douglas), and a page of this project, [integral-matrices-can-have-eigenvalue-one-over-p](../../research/integral-matrices-can-have-eigenvalue-one-over-p.md). What is added is the passage to a plain network, and the answer to a question printed twice, by [C. Bordenave](https://www.math.univ-toulouse.fr/~bordenave/coursSRG.pdf) (after Corollary 2.6) and by [J. Salez](https://arxiv.org/abs/1609.09374): are all notes of infinite homogeneous networks algebraic integers, as in the finite case? No. Every totally real algebraic number occurs.

## Who can use it

- *Physics of networks.* A particle that hops along the links has the energies `x`. An energy with a state of finite total probability is a bound state: the particle does not run away. In every finite network, and in every infinite homogeneous one that finite ones approximate, such energies are algebraic integers (in units of the hopping strength). The network here has a bound state at the energy 1/2. No finite piece, with free or with glued edges, has a state at exactly 1/2. If nobody has more than `D` neighbours, the share of states within `e` of 1/2 is at most `log(2D+1)/log(1/(2e))` in every finite piece, and this tends to 0 with `e`.
- *Spectra of random graphs.* The rule "atoms are algebraic integers" needs an assumption. It holds for trees and for all limits of finite graphs, not for all unimodular networks.
- *Distributed algorithms.* An inspector at each place who sees only distance `R` accepts everywhere in the infinite network, and in every finite network a fixed share of the inspectors objects. No labels are needed.
- *Group theory.* A sound test: if a Cayley graph has a rational eigenvalue that is not a whole number, its group is not sofic.

## The table

Statements outside group theory that were known for sofic groups (or for limits of finite networks), or under a similar assumption, or that asked for an example which finite networks do not approximate. "Source" is where the statement is printed. We read the cited passages, except where it says "abstract".

| | Statement | Source | Now |
|---|---|---|---|
| 1 | Every unimodular random network is a limit of finite ones | Aldous and Lyons, [math/0603062](https://arxiv.org/abs/math/0603062), Question 10.1 | **No**, since 2024: Bowen, Chapman, Lubotzky and Vidick, [2408.00110](https://arxiv.org/abs/2408.00110). From every finitely generated nonsofic group: single networks with finitely many kinds of places, Gelander, [2610.08581](https://arxiv.org/abs/2610.08581), and Cayley graphs, [here](../../research/rigid-graphs-are-limits-iff-their-group-is-sofic.md) |
| 2 | Every measured equivalence relation is sofic | Elek and Lippner, [0906.3619](https://arxiv.org/abs/0906.3619), last question | **No**, by 1 |
| 3 | Every graphing is a local-global limit of finite graphs | Hatami, Lovász and Szegedy, [1205.4356](https://arxiv.org/abs/1205.4356), concluding remarks | **No**, it is stronger than 1 |
| 4 | All atoms of the spectrum of a homogeneous network are algebraic integers | Bordenave; Salez (see above) | **No**, [this page](../../research/cayley-graphs-can-have-the-eigenvalue-one-half.md) |
| 5 | The same for matrices of whole numbers over a group | Thom, [math/0701294](https://arxiv.org/abs/math/0701294), Theorem 1.1, for sofic groups | **No**, [here](../../research/integral-matrices-can-have-eigenvalue-one-over-p.md) |
| 6 | The von Neumann algebra of every group embeds in a limit of matrix algebras | Aldous and Lyons, introduction | **No**, by work of J. Liu and A. Thom: [groups that are not hyperlinear](../../research/non-hyperlinear-group.md) |
| 7 | Determinants are at least 1; `ab = 1` gives `ba = 1`; injective cellular automata are surjective | Aldous and Lyons, introduction | **No**, see [what finite models were for](what-finite-models-were-for.md) |
| 8 | A program can compute which local statistics finite networks have | Csóka, [1108.4995](https://arxiv.org/abs/1108.4995) (abstract) | **No**: no program decides from a radius and a list of balls whether finite networks can have almost only balls from the list (Csóka). See also Lyons, Terlov and Vidnyánszky, [2505.06215](https://arxiv.org/abs/2505.06215): the size of a finite network that has given statistics up to a small error has no computable bound |
| 9 | The number of spanning trees does not shrink exponentially (tree entropy is at least 0) | R. Lyons, [0712.3035](https://arxiv.org/abs/0712.3035) | **True for every** infinite unimodular network with finite expected log-degree. The proof needs no finite approximation of the network itself |
| 10 | There is an invariant random proper colouring with `D` colours, `D` the largest degree | Aldous and Lyons, Question 10.5, there for sofic networks | **True for every** Cayley graph of degree `D >= 3` that is not the complete graph: put independent random numbers on the places and apply Conley, Marks and Tucker-Drob, [1601.03361](https://arxiv.org/abs/1601.03361), Theorem 1.2 |
| 11 | Every local interaction without forbidden patterns has an invariant equilibrium state (Gibbs measure) | Aldous and Lyons, Example 10.3; Alpeev, as quoted in [2112.02334](https://arxiv.org/abs/2112.02334); for sofic groups | **Open**, as far as we found. Not continued in this project. |
| 12 | There are invariant random sandpiles | Aldous and Lyons, Example 10.4, for sofic networks | **True for every** infinite Cayley graph. Transient case: Járai and Werning, [1110.4523](https://arxiv.org/abs/1110.4523), the theorem on the existence of the sandpile measure, with the theorem "One End" of Aldous and Lyons; the limit does not depend on the exhaustion, so it is invariant, and it is critical on every finite part. Recurrent case: the group is virtually `Z` or `Z^2`, so it is sofic. (Found by the reader of this page) |
| 13 | The wired and the free spanning forest have an invariant monotone coupling; the same for determinantal measures | R. Lyons and Thom, [1402.0969](https://arxiv.org/abs/1402.0969), for sofic groups | **Open**, as far as we found |
| 14 | A shift-invariant state that Glauber dynamics leaves alone is a Gibbs state | Shriver, [2011.00653](https://arxiv.org/abs/2011.00653), for groups whose invariant states have periodic approximations | **Open**, as far as we found, also for some sofic groups. Not continued in this project. |
| 15 | If invariant random conductances grow, return probabilities fall, also without a coupling | Fontes and Mathieu, quoted as open by Lyons and Thom, for all groups | **Open**, as far as we found, also for sofic groups |
| 16 | Bernoulli shifts of different entropy are different | Seward, [1805.08279](https://arxiv.org/abs/1805.08279) | **Open**, [here](../../research/bernoulli-shift-entropy-classifies-for-every-group.md) |
| 17 | All eigenvalues are algebraic numbers | Dodziuk, Linnell, Mathai, Schick and Yates, [math/0107049](https://arxiv.org/abs/math/0107049), Conjecture 4.14 | **Open** |

**What the table shows.** Arithmetic fails (4, 5, 7): whole numbers obey laws in finite networks that infinite ones need not obey. Constructions that work directly in the infinite network survive (9, 10, 12). Most questions about random states that look the same everywhere (11, 13 to 15) are open.

## Three open problems

1. **How few neighbours are enough for the note 1/2?** Our network has a finite number of neighbours at each place, but we do not know it. With two neighbours it is impossible (a circle or a line). Not continued in this project.
2. **Can a network without repetition have it?** Is there such a Cayley graph of a group in which no element except 1 has finite order? For matrices this is [open too](../../research/torsion-free-integral-matrix-eigenvalue-1-over-p.md).
3. **Is there matter without a homogeneous equilibrium?** Row 11: a homogeneous network and a local interaction without forbidden patterns such that no equilibrium state looks the same everywhere. Such a network is not a limit of finite ones. Not continued in this project.

## Status

The proofs were written by an AI agent. Another AI agent read the proofs, this page and the table once. It found the proofs correct and three errors in the text, which are repaired; nobody has read the repairs. The review is on the [review page](../../research-reviews/cayley-graphs-can-have-the-eigenvalue-one-half-proof.md). No human expert has checked them. Searches on 16 December 2026 found no earlier answer to row 4; this is not a claim of priority. "Open, as far as we found" means a few searches on one day.
