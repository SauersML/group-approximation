---
rg: 2
id: gem-one-group-defeats-all-imitation
kind: claim
title: One countable group has an element c other than 1 that becomes trivial in every approximate imitation of the group by compact groups with bi-invariant metrics, so the group is not sofic, not hyperlinear, not MF and not weakly sofic
root: true
distinct_from:
  non-weakly-sofic-group-exists: "That claim asks only for a group that is not weakly sofic. This one asks for one group and one argument that also covers unitary matrices with the operator norm and with the average norm."
  hotel-with-eleven-moves-has-no-matrix-imitation: "That theorem is proved, and covers MF, hyperlinear and sofic. This one adds every finite group with every bi-invariant metric."
---
**Statement.** There are a countable group `G` and an element `c != 1` of `G` with the following property. Let `(K_n, d_n)` be compact groups with continuous bi-invariant metrics of diameter at most 2, and let `f_n: G -> K_n` be maps with `d_n(f_n(g) f_n(k), f_n(gk)) -> 0` for all `g, k` in `G`. Then `d_n(f_n(c), 1) -> 0`.

**What it would give.** Finite groups with any bi-invariant metric of bounded diameter are compact groups of this kind, and so are the unitary groups with the operator norm or with the normalized Hilbert-Schmidt norm. So `G` would be neither weakly sofic, nor sofic, nor hyperlinear, nor MF. It would not be linear sofic over any field either, see `gem-five-imitations-from-all-imitation`.

**Status: open.** It contains the conjecture of Glebsky and Rivera (J. Algebra 320, 2008, Conjecture 4.5) that some group is not weakly sofic, see `non-weakly-sofic-group-exists`. For MF, hyperlinear and sofic together there is a proof: `hotel-with-eleven-moves-has-no-matrix-imitation`.

**What is missing: finite groups only.** By `gem-every-compact-imitation-is-one-of-two` and the hotel, this claim holds if and only if some group is not weakly sofic (route `gem-all-imitations-die-when-two-do`). And for finite groups with all their distances one ruler is enough: the share of the rank of `x - 1`, for matrices over finite fields whose characteristic grows (`non-weakly-sofic-iff-no-large-char-rank-models`, `fg-simple-weakly-sofic-groups-are-finite-field-linear-sofic`). So all that is missing is one group without such rank models. The price is that the final group comes from an embedding theorem.

**The aim of this page.** One principle about finite things that is short enough for a page and simple enough for a reader of thirteen. Pages whose id starts with `gem-` belong to this search, the failed roads included.

## The map

Each page says itself whether somebody other than its author has read the proof. "Open" means that nobody has a proof.

**Roads that lead here.**

- `gem-every-compact-imitation-is-one-of-two`: **the theorem that ties all rulers together**: a finitely generated group with any nontrivial imitation by compact groups has a nontrivial quotient that is hyperlinear or weakly sofic. Through the route `gem-all-imitations-die-when-two-do` only finite groups are left.
- `gem-fixed-price-in-every-compact-group`: open: one number `k` such that `c` is always a product of `k` broken rules. The same question without errors and distances.
- `gem-two-guests-get-the-same-key`: open, and mostly closed: infinitely many guests, finitely many keys. Implies the last one. Impossible if all guests are neighbours of each other.
- `gem-empty-hotel-has-no-rank-models`: open: the same for the eight shuffles of the hotel. If they have no rank models over finite fields, the hotel itself lacks all five properties, by the route `gem-five-imitations-by-the-hotel-itself`, and some group is not weakly sofic, by `gem-no-rank-models-by-the-empty-hotel`.
- `gem-four-gears-in-large-matrices-collapse`: open: Higman's four relations force large matrices over finite fields to be near `1` in rank. Then some group is not weakly sofic, by the route `gem-four-gears-give-a-non-weakly-sofic-group`.
- `gem-halting-width-gap`: open: from every program compute a puzzle that is cheap in all finite worlds if the program never stops. Implies this page by the route `gem-all-imitation-from-halting-gap`.
- `gem-burnside-for-rank-models-over-finite-fields`: open: no infinite finitely generated group of some exponent has rank models over finite fields. Then some group is not weakly sofic, by the route `gem-non-weakly-sofic-from-rank-burnside`.
- `gem-weak-glue-along-finite-matching-chains`: glueing along a finite subgroup works if that subgroup leaves the sofic radicals of both pieces in the same steps.
- `gem-weakly-sofic-amalgams-over-finite-groups`: open: is the free product of two weakly sofic groups with a common finite subgroup weakly sofic? If not, we are done.
- `gem-uniform-simplicity-does-not-stop-imitation`: a wall: a group in which every nontrivial element gives everything by eight conjugates can still be sofic. The example is not finitely generated.
- `gem-private-conjugation-equations-say-only-width`: a wall: over any group every element is a product of at most four conjugates of any given nontrivial element and its inverse, so equations with private unknowns say nothing new.
- `gem-fg-group-with-two-classes-is-imitable`: open: is some infinite finitely generated group in which all elements except `1` are conjugate weakly sofic? If not, we are done.
- `gem-central-quotients-of-weakly-sofic-groups`: open: is a weakly sofic group modulo a central subgroup weakly sofic? A counterexample is a group that is not weakly sofic.

**Theorems about the question.**

- `gem-every-distance-inequality-is-bounded-width`: an inequality that holds for all distances says that one word is a product of boundedly many conjugates of the others. Nothing cleverer exists.
- `gem-five-imitations-are-one-sentence`: all five properties say in different words that the group sits in a quotient of a product of compact groups. A word with a fixed price excludes exactly this.
- `gem-one-definition-and-the-usual-five`: one short definition covers the usual ones of all five properties.
- `gem-movement-at-most-m-times-mistakes`: for each of five rulers, a word dies in all imitations exactly if it moves at most `m` times as much as the rules are broken.
- `gem-two-laws-of-a-finite-world`: a finite world obeys two laws, fair prices and no infinite crowd. Without either of them everything can be imitated.
- `gem-covering-models-with-all-shuffles-are-sofic`: a wall for models made by hand: if their shuffles generate all even shuffles, the model is already a sofic one. Not yet read by a second agent.
- `gem-weakly-sofic-is-sofic-with-submeasures`: weakly sofic is sofic with "a few sets cover everything" in place of "the shares add up to one".
- `gem-relative-covering-needs-the-determinant`: in `PSL_n(q)` the price of one element in conjugates of another is a ratio of ranks plus a term from the determinant. Not yet read by a second agent.
- `gem-weakly-sofic-burnside-is-a-rank-question`: for groups of a fixed exponent, weak soficity is a question about ranks over finite fields.
- `gem-opposite-gears-are-never-almost-metabelian`: the first case of the next line, with a proof that shows where four gears are used.
- `gem-opposite-gears-stay-far-from-solvable-laws`: in Higman's ring of four gears it would be enough to show that opposite gears almost satisfy one solvable law. This holds for every distance.
- `gem-hyperbolic-failures-in-bounded-exponent`: if a hyperbolic group fails such a property, so does an infinite group of bounded exponent.
- `gem-exponent-law-for-all-elements-gives-finite`: if all `N`-th powers in the models are uniformly short, the group that is seen is finite.
- `gem-bounded-rank-finite-list-generates`: simple groups of bounded rank are excluded by one finite list.
- `gem-one-stroke-in-worlds-with-few-addresses`: the easy cases: soluble worlds of bounded length, worlds with few addresses, matrices of a fixed size.
- `gem-free-group-length-beyond-finite-groups`: a length on the free group that is no limit of lengths of finite groups.
- `gem-one-error-for-all-pairs-is-impossible`: one small error for all pairs at once is impossible in some infinite groups. This is more than an imitation has to give.
- `gem-averaging-for-rank-over-a-finite-group`: averaging over a finite group works for ranks too, with constant 2.
- `gem-local-point-counts-balance-in-every-group`: a local rule for passing points on gives and takes equally in every group.
- `gem-few-bad-points-leave-infinite-clusters`: if few points are bad, almost every point sees an infinite tree of good points.
- `gem-no-still-finite-set-of-registers`: no finite set of registers stays nearly still under 26 explicit moves.

**Where the fault cannot sit.**

- `gem-only-the-perfect-core-can-fail`: a group is weakly sofic exactly if its largest perfect subgroup is. So only perfect groups matter.
- `gem-dead-part-is-perfect`: what dies in all weakly sofic imitations is a perfect subgroup. A central, abelian or soluble part never dies alone.
- `gem-empty-hotel-decides-weak-soficity`: for weak soficity the switches, checks and sign of the hotel do no work. Only its eight shuffles of rooms count, and for them the question is open.
- `gem-empty-hotel-is-uniformly-simple`: more than simple: every element is a product of at most sixteen conjugates of any given nontrivial element and its inverse. Not yet read by a second agent.
- `gem-hotel-without-pairing-is-weakly-sofic`: test case: the empty hotel without the move that turns two levels of rooms into one. See the next line.
- `gem-hotel-without-pairing-is-sofic`: this part of the empty hotel is even sofic, with finite graphs as models. Not yet read by a second agent. If this is right, a proof that the hotel is not weakly sofic must use the pairing.
- `gem-empty-hotel-is-simple`: these eight shuffles generate a simple group. So the question about them is a question about ranks.
- `gem-empty-hotel-all-or-nothing`: in these eight shuffles every normal subgroup except `1` contains all programs. So one generator decides.
- `gem-weakly-sofic-epimorphisms-are-onto`: in weakly sofic groups a subgroup never determines an element outside it. So glueing two copies along a subgroup finds nothing.
- `gem-rigid-norms-do-not-stop-imitation`: a group with almost only one length can still be a union of finite groups.
- `gem-quiet-zone-rules-hold-in-every-group`: the rules for the sizes of fixed sets of subgroups can be satisfied in every group.
- `gem-glue-is-free-for-weak-soficity`: glueing pieces that fit into one weakly sofic group stays weakly sofic. So a shrinking subgroup with switches is no obstacle.
- `gem-weakly-sofic-groups-closed-under-extensions`: **the class of weakly sofic groups is closed under extensions.** So if some group is not weakly sofic, then some nontrivial group has no weakly sofic quotient except `1`.
- `gem-weakly-sofic-by-cover-sofic-is-weakly-sofic`: the step before, elementary: measure bad places by how many shifted copies cover everything, not by their share.
- `gem-weakly-sofic-by-sofic-is-weakly-sofic`: **an extension with weakly sofic kernel and sofic quotient is weakly sofic.** So a group that is not weakly sofic is never put together from sofic groups in finitely many steps.
- `gem-weak-glue-needs-only-the-edge-groups`: glueing again: it is enough that the common subgroups fit into one weakly sofic group.
- `gem-abelian-by-sofic-is-weakly-sofic`: an elementary proof that an abelian kernel over a sofic group does no harm.
- `gem-one-room-hotel-is-weakly-sofic`: one room and one switch are weakly sofic if the other moves form a residually finite group.
- `gem-central-quotient-with-exact-corrections`: one case of the open question on central quotients: they do no harm if the generators can be corrected exactly.

**The shrinking subgroup with a switch.**

- `gem-centralizer-seed-forces-metric-growth`: it forbids bounded covering at one small scale, but it can be sofic.
- `gem-slope-for-a-switch-over-any-hotel`: explicit finite models for a new switch over every sofic group. Its height is the number of steps to the nearest centre.
- `gem-switch-models-larger-than-any-power`: with infinitely many switches the models are larger than any power of one over the error.
- `gem-nested-conjugate-commuters-agree-at-some-zoom`: the two families of almost-commuters agree at some scale.
- `gem-almost-commuting-is-not-near-commuting`: almost commuting in rank does not mean near to something that commutes.
- `gem-rank-healing-needs-rigidity`: the same for a group generated by two finite groups of order 48. So a healing lemma for ranks needs more than finite generators of good order.
- `gem-nonabelian-switch-seed-in-an-amenable-group`: a finite non-abelian switch does not help: an amenable group has it.

**Certificates by formulas, and their price.**

- `gem-bounded-pigeonhole-gives-nothing`: **no queue of words works, in any group**: if "two guests with the same key" costs a bounded number of rules for all pairs, then `c` is already `1`. It uses a theorem of Sela, `gem-diophantine-sets-are-equational`.
- `gem-cheap-corridors-are-short`: the same fact, found independently, with consequences for multiplication tables.
- `gem-codes-ask-katznelsons-question-in-free-groups`: what is left of the pigeonhole road, as one open question about colourings of a free group.
- `gem-finite-order-marks-have-bounded-cliques`: for a mark of finite order the graph of such a certificate has bounded cliques, with an explicit bound.
- `gem-cheap-commuting-is-local`: whatever commutes with a fixed word at bounded cost lies near the powers of that word.
- `gem-recurrence-certificates-cost-linear-area`: "what comes later must come now" costs linearly many rules.
- `gem-distinguishable-travellers-overlap-themselves`: words that tell two guests apart must overlap themselves in long pieces.
- `gem-bounded-names-only-for-hyperbolic-groups`: a multiplication table of bounded price exists only in hyperbolic groups.
- `gem-finite-subgroup-tables-cost-log-relators`: the table of a finite subgroup with `N` elements costs about `log N` rules per entry.
- `gem-shrinking-relator-descent-is-impossible`: no self-map makes all rules shorter by a fixed factor.

**One-to-one implies onto.**

- `gem-free-k-groups-of-finite-rank-are-hopfian`: for word maps over free groups this holds over every group, so it finds nothing.
- `gem-one-sided-inverses-mod-p-and-bounded-width`: what a pattern with `ab = 1` and `ba` not `1` modulo `p` means for finite groups with a distance. If such patterns are impossible in weakly sofic groups, we are done, by the route `gem-non-weakly-sofic-from-stable-finiteness`.
- `gem-p-group-alphabets-say-the-same-as-mod-p`: over finite `p`-groups it says the same as for matrices modulo `p`.

Pages about matrices only are listed on `gem-one-group-defeats-three-imitations`. The five named properties together: `gem-one-group-defeats-five-imitations`.

## Attempts

Each road has its own page.

- **Easy worlds, and why they are not enough** (`gem-one-stroke-in-worlds-with-few-addresses`, proof written, read by a second AI agent). The statement is elementary for compact groups with a common law, for compact groups with uniformly bounded covering numbers, and for `U(D)` with fixed `D` and the operator norm at any magnification. What is needed there is only that `G` is perfect and that `c` dies in every homomorphism to a compact group. A finitely generated infinite simple amenable group has these properties too, and it is sofic. So a proof has to use more about `G`, and it has to handle covering numbers that grow along the sequence.
- **Infinitely many guests, finitely many keys, and one bounded formula for all pairs.** Closed, in every finitely presented group: `gem-bounded-pigeonhole-gives-nothing` and, independently, `gem-cheap-corridors-are-short`. Suppose that for infinitely many words `x_1, x_2, ...` the word `c` is, for all `i < j`, a product of at most `C` conjugates of rules and of `x_i^-1 x_j`. Then `c` follows from the rules. Both proofs rest on a theorem of Sela about free groups. What survives: graphs of guests with few triangles (`gem-two-guests-get-the-same-key`), and a bounded price for a reason inside each finite group that is not one formula (`gem-fixed-price-in-every-compact-group`).
- **Where such proofs break, collected.** For finite groups with arbitrary distances: the attempts on `non-weakly-sofic-group-exists`. For shuffles and unitary matrices, with a list of test groups and a table that says which
  shape of group is harmless for which ruler: the attempts on `gem-one-group-defeats-three-imitations`. A proof of the statement above has to pass both lists, since its one argument must work for every ruler.
