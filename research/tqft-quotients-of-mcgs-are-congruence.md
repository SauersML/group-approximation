---
rg: 2
id: tqft-quotients-of-mcgs-are-congruence
kind: claim
title: A finite-index subgroup of the mapping class group of a closed surface of genus at least 2 is a congruence subgroup if and only if a three-dimensional TQFT detects it; reductions of quantum representations modulo ideals at good places are congruence quotients
---

**Setting.** `S` is a closed oriented surface of genus `g >= 2`, `pi = pi_1(S)` and `Mod(S)` is its mapping class group. A subgroup of `Mod(S)` is a *congruence subgroup* if it contains the kernel of `Mod(S) -> Out(pi/K)` for some characteristic subgroup `K` of finite index in `pi`. Ivanov asked whether every subgroup of finite index is of this kind. This is the congruence subgroup problem. The answer is yes for `g = 2` (Boggi), and the problem is open for `g >= 3`.

Let `C` be a modular category defined over a number field `k`, with Reshetikhin--Turaev theory `V`. It gives a projective representation `rho_C : Mod(S) -> PGL(V(S))`. For all but finitely many finite places `v` of `k` the image preserves a lattice over the ring of integers `O_v`, and we get finite quotients `Mod(S) -> PGL_N(O_v/I)`.

**Theorem.**

1. For all but finitely many `v` the homomorphism `rho_C : Mod(S) -> PGL_N(O_v)` is continuous for the congruence topology. So for every nonzero ideal `I` of `O_v` the kernel of `Mod(S) -> PGL_N(O_v/I)` is a congruence subgroup. The excluded places are those at which one of finitely many representations on spaces `V(S; X_1,...,X_n)` of the same theory is unbounded.
2. Let `p >= 5` be a prime, and `rho_p` the `SO(3)` quantum representation, defined over `Z[zeta_p, 1/p]`. For every ideal `J` of finite index in this ring the kernel of `rho_p` modulo `J` is a congruence subgroup of `Mod(S)`.
3. For a subgroup `Gamma` of finite index in `Mod(S)` the following are equivalent.
   (a) `Gamma` is a congruence subgroup.
   (b) `Gamma` contains the kernel of one of the finite quotients in item 1, for some modular category.
   (c) There is a finite group `G` such that `Gamma` contains all mapping classes that act trivially on the set `Hom(pi,G)/G`.

**Corollary.** If `rho_C` has finite image, then its kernel in `Mod(S)` is a congruence subgroup. This applies to all twisted Dijkgraaf--Witten theories, whose images are finite (Theorem 4.2 in Funar's survey, https://arxiv.org/abs/2302.02883). *Proof:* a finite subgroup of `PGL_N(k)` maps injectively to `PGL_N` over the residue field for all but finitely many places; take one of them that is good.

**In words.** The set `Hom(pi,G)/G` is a basis of the state space of `S` in the Dijkgraaf--Witten theory of `G`. So the congruence subgroup property for `Mod(S)` says exactly that every finite quotient of `Mod(S)` is seen by a topological field theory in dimension three, and then already by one that counts coverings. The equivalence of (a) and (c) is elementary. The new content is that (b) implies (a): reducing a quantum representation modulo an ideal at a good place never gives a counterexample.

**A printed question.** Detcherry, Godfard and Santharoubane, https://arxiv.org/abs/2607.09633 (July 2026), show that `rho_p` modulo `J` is onto a finite simple group of type `PSL` or `PSU` in many cases, and write at the end of Section 9.4: "It would be interesting to verify the Congruence Subgroup Property for the subgroups ker rho_{J,g} of Mod(Sigma_g)." We read this as Question 9.6 of the same paper for these subgroups: does `ker rho_(J,g)` contain the kernel of `Mod(S) -> Out(pi/K)` for some `K`? Item 2 says yes.

**What is known.** *Genus one.* The kernels of the representations of `SL(2,Z)` that come from modular categories are congruence subgroups in the classical sense: Coste and Gannon, Bantay, Ng and Schauenburg (https://arxiv.org/abs/0806.2493), and in general Dong, Lin and Ng (https://arxiv.org/abs/1201.6644); see Theorem 3.3 in Funar's survey. The theorem above is a version for higher genus, with another proof. The survey also notes (Section 4.2) that for the torus with one puncture some Dijkgraaf--Witten representations are not of congruence type in this classical sense. That is no conflict: here congruence subgroups are defined by the finite quotients of `pi`, and not by reducing matrices. *Marked points.* Funar and Lochak, https://arxiv.org/abs/1702.07866, show for one marked point that `rho_p` is determined by its action on the image of the point-pushing subgroup, if this image is Zariski dense (Proposition 4.3), and that certain finite quotients, for the colour `p-3`, are principal congruence quotients (Proposition 4.4). For closed surfaces there is no point-pushing subgroup, and we found no earlier result. *Braids.* Kent, https://arxiv.org/abs/1109.1267, shows for surfaces with punctures that the congruence kernel centralizes every braid; Section 2 of the proof is in the same spirit. Searched on 2026-12-16: arXiv listings for the congruence subgroup problem and for profinite completions of mapping class groups, and web searches on quantum representations and congruence subgroups. Wilton, https://arxiv.org/abs/2410.00556, derives the congruence subgroup property from residual finiteness of all hyperbolic groups.

**Trust.** Hoshi and Mochizuki, *On the combinatorial anabelian geometry of nodally nondegenerate outer representations*, Hiroshima Math. J. 41 (2011), Theorem B; Boggi for `g = 2`, and his Lemma 2.3 on centralizers in https://arxiv.org/abs/1804.06322; the theorem of Bass, Milnor and Serre for `Sp(2g,Z)`; Johnson's formula for the Chillingworth class; standard facts on Reshetikhin--Turaev theories (Turaev's book; Blanchet, Habegger, Masbaum and Vogel for `SO(3)`); and, for (c) implies (b) only, the identification of the theory of the Drinfeld double of `G`.

**What does not follow.** The congruence subgroup problem itself stays open for `g >= 3`: nothing is said about finite quotients that do not come from a TQFT. Also not covered: finite quotients of the abstract group `rho_C(Mod(S))` that are not reductions modulo an ideal, the excluded places in item 1, and theories that are not semisimple.

## Attempts

**From here to the full problem.** By item 3 one has to extend an arbitrary finite quotient `Mod(S) -> Q` to a family of representations for surfaces with marked points that is compatible with cutting along the boundary of a disc. The proof uses three properties of a TQFT only: such a family, the compatibility on the disc, and that the operators obtained by moving points around generate all matrices. For a general `Q` one can always pull back along the map that forgets the points. This family has the first two properties, but the braids act trivially, so the third fails and the argument says nothing. What would revive it: a construction, from `Q` alone, of a family on which the braids act by enough operators.
