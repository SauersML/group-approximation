# Groups that are measure equivalent to a lattice in Sp(n,1) are such lattices, up to a finite kernel

Two countable groups are *measure equivalent* if they act on one measure space, commuting with each other, and each of them has a
piece of finite measure whose translates fill the space without overlap. The space is called a *coupling*. The notion is M. Gromov's,
and the first example is two lattices in the same Lie group. The relation forgets a lot: all infinite amenable groups are equivalent.
How much does it remember of a lattice?

For simple Lie groups of higher rank A. Furman gave the answer in 1999: only lattices in the same group, up to finite groups, are
equivalent to a lattice. For rank one the question goes back to R. J. Zimmer (1980). U. Bader, A. Furman and R. Sauer
([*Integrable measure equivalence and rigidity of hyperbolic lattices*](https://arxiv.org/abs/1006.5193), Invent. Math., 2013) proved
the same for the isometry groups Sp(n,1) of the quaternionic hyperbolic spaces, if the coupling is square integrable, and wrote:

> it is possible that this L²-integrability assumption can be relaxed or removed altogether.

On the complex hyperbolic spaces they wrote that the question of rigidity, also with integrability, "remains open".

**For Sp(n,1), n ≥ 2, the assumption can be removed altogether.** Every countable group that is measure equivalent to a lattice in
the isometry group of the quaternionic hyperbolic space is a lattice there itself, up to a finite kernel. For the complex hyperbolic
spaces, integrable couplings of a torsion-free cocompact lattice with itself are given by isometries.

## The theorems

**All groups** (`measureEquivalent_quaternionic_lattice`). Let n ≥ 2, let G be the isometry group of the quaternionic hyperbolic
space of dimension n, and let Γ be any lattice in G. If a countable group Λ is measure equivalent to Γ, then there is a homomorphism
Λ → G with finite kernel whose image is a lattice in G. Nothing is assumed on the coupling. The proof uses that lattices in Sp(n,1)
have Kazhdan's property (T), a theorem of B. Kostant and D. Kazhdan; it is proved here too, for the lattices that are needed.

**Complex hyperbolic spaces** (`complex_integrable`). Let n ≥ 2, and let Γ be a torsion-free cocompact lattice in U(n,1). For every
integrable ergodic coupling Ω of Γ with itself there is a measurable family of isometries Φ(ω) of the complex hyperbolic space with
Φ((g,h)ω) = g Φ(ω) h⁻¹ for all g, h in Γ and almost all ω. *Integrable* means that, for suitable pieces, an element of one group
moves the points on average by elements of finite word length of the other.

## The idea

A coupling of a lattice with itself is a family of dictionaries between two copies of the same geometry, one for each point ω. Each
dictionary has a trace at infinity, and the trace can be filled in by a map that never increases volume. If no volume is lost on the
way there and back, the maps are isometries.

1. *One lattice is enough.* By Bader, Furman and Sauer everything follows if each ergodic coupling of one torsion-free cocompact
   lattice Γ with itself is given by isometries. Let H be the hyperbolic space.
2. *Integrability for free.* In a coupling the moves can be arbitrarily long. For a group with property (T) this only comes from a
   badly chosen piece. Take a piece that no change improves. If its moves were still too long, look at them from far away: Γ is
   hyperbolic, so from there it looks like a tree. On the tree, property (T) gives a fixed point, and a step towards it would improve
   the piece. So every coupling is integrable for a suitable choice. In the complex case this is assumed.
3. *At infinity.* Each ω gives a map of the boundary of H to itself. This needs no integrability.
4. *Inside.* The barycentre method of Besson, Courtois and Gallot turns it into a map F of H to itself that does not increase volume.
   Where it preserves volume, its derivative is an isometry.
5. *One bad direction.* There is no bound for the derivative of F. But where it is large, it is large in one direction only, and all
   minors of order at least 3 are bounded. In real dimension at least 4 this is enough for F to have a degree, and the degree is one
   integer for almost all ω.
6. *The integer is not 0.* Go to the other side with a map that has integrable minors, which exists because the coupling is
   integrable, and back with a map of step 4. Deform this round trip to the identity by mixing measures at infinity. The bounds stay
   the same all the time, and an integer does not change under a deformation.
7. *Nothing is lost.* So the maps in both directions cover H. Then the two sides have the same volume, no volume is lost, and F is an
   isometry.

## What this builds on

**The question and the frame.** Zimmer asked in 1980 whether his rigidity theorem for orbit equivalence extends to groups of rank
one; we know this from Bader, Furman and Sauer. Their notion of a taut group and their reduction to couplings of one lattice are used
unchanged. The square integrable case for Sp(n,1) rests on a theorem of D. Fisher and T. Hitchman
([2005](https://arxiv.org/abs/math/0511666)). Furman's theorem in higher rank is in Ann. of Math. 150 (1999); that rank one was open
is said in Furman's [survey](https://arxiv.org/abs/0901.0678). P. Pansu and Zimmer (1989) treat foliations with quaternionic
hyperbolic leaves. K. Corlette and Zimmer ([1994](https://doi.org/10.1142/S0129167X94000176)) proved superrigidity for cocycles of
cocompact lattices that act continuously on a compact space, so for bounded cocycles; Furman writes that this "requires boundness
assumptions which preclude it from being used for ME-cocycles" (survey, page 23). That paper itself was not read; its hypotheses are
quoted from the review MR1274120 and from Furman. M. Cowling and Zimmer (1989) showed that lattices in
Sp(n,1) for different n do not have the same orbits.

**An earlier announcement.** A. Savini announced the integrable case for the complex and the quaternionic hyperbolic spaces in 2020
([arXiv:2003.05237](https://arxiv.org/abs/2003.05237)) and withdrew the paper in 2022, because of an issue in the proof of a lemma.
The plan of steps 3 to 5, natural maps for couplings with bounded minors of order one less than the dimension, is from there. It
follows Sungwoon Kim and Inkang Kim ([2014](https://arxiv.org/abs/1205.4787)), who treat representations. No statement from the
withdrawn paper is used; step 6 replaces the comparison with bounded cohomology.

**Natural maps.** G. Besson, G. Courtois and S. Gallot (1995; 1999 for the minors). In measured families: C. Connell and B. Farb
([2002](https://arxiv.org/abs/math/0204093)), after J. Boland and Connell; for cocycles: Savini
([2023](https://arxiv.org/abs/1909.07712)).

**Property (T) and cocycles.** S. Adams and R. Spatzier (1990) proved that cocycles of groups with property (T) into the isometries
of a tree are trivial, up to stabilizers; the tree in step 2 is used in the same spirit. B. Ma and L. Messaci
([2025](https://arxiv.org/abs/2506.19043), Theorem 7.1) credit them with a more general form: if the distance of the target is a
negative definite function, as on trees and on real and complex hyperbolic spaces, there is an invariant family of bounded sets. For targets with Haagerup's
property such a cocycle is cohomologous to one with values in a compact subgroup, without a condition of integrability: this is due to
P. Jolissaint (2000), after R. J. Zimmer (1984) for amenable targets, as A. Navas ([2005](https://arxiv.org/abs/math/0508640), page 1)
tells it. The isometry groups of real and complex hyperbolic spaces have this property; Sp(n,1), n ≥ 2, does not. Fixed points in Lʳ for r slightly above 2 are
due to Fisher and G. A. Margulis, and to Bader, Furman, T. Gelander and N. Monod
([2007](https://arxiv.org/abs/math/0506361)). Fisher and Margulis ([2003](https://arxiv.org/abs/math/0303236)) call a cocycle
quasi-integrable if other coordinates make it integrable; there it is an assumption.

**Property (T) of the lattices.** Sp(n,1), n ≥ 2, has it by B. Kostant (1969), and lattices inherit it by D. Kazhdan (1967). The
proof in this package is of a known kind and nothing about it is claimed as new. It integrates an identity for second derivatives,
from a parallel tensor that is orthogonal to the curvature. Such identities are due to K. Corlette (1992) and, in general, to N. Mok,
Y.-T. Siu and S.-K. Yeung (1993). Mok (1995) and P. Pansu ([1998](https://www.numdam.org/item/10.24033/bsmf.2322/)) deduced property
(T) from them; Pansu's Corollary 6 has it for all discrete cocompact groups of isometries of these spaces. The number 8n in the
inequality also follows from Kostant's list of representations, as Corlette (1990) notes.

**The lattices.** Cocompact lattices from forms over a quadratic field are due to A. Borel and Harish-Chandra and to G. D. Mostow and
T. Tamagawa (1962).

**Tools.** Maps of the boundary for a cocycle: the method goes back to H. Furstenberg, Margulis and Zimmer. For couplings of real
hyperbolic lattices the map of step 3 is in Bader, Furman and Sauer, who refer to M. Burger and S. Mozes (1996) and to Monod and
Y. Shalom (2004). Barycentres of measures at infinity were used by A. Douady and C. J. Earle (1986); the measures are built as by
S. J. Patterson and D. Sullivan. The determinant inequality behind step 4 is due to Besson, Courtois and Gallot. One step of our
proof of it is the case of matrices of a theorem of S. Nayak ([2018](https://arxiv.org/abs/1704.05421)); for the Cayley plane the
inequality is due to Y. Ruan ([2024](https://arxiv.org/abs/2203.14418)). Ergodicity is shown with an argument of F. Mautner (1957),
later part of a theorem of R. Howe and C. C. Moore (1979). That groups with property (T) have fixed points
when they act on Hilbert spaces by affine isometries is due to P. Delorme (1977); the converse, for σ-compact locally compact groups,
is due to A. Guichardet (1972). The proof here uses the positive definite functions of I. J. Schoenberg. The best piece in step 2 is
found with the variational principle of I. Ekeland (1974). The lattice is a hyperbolic group by V. A. Efremovich, A. S. Schwarz,
J. Milnor and Gromov, here with a criterion of B. H. Bowditch; one lemma on thin polygons is from F. Dahmani, V. Guirardel and
D. Osin. Compact quotients: the criterion of R. Godement. Integration over them: M. Gaffney (1954). Degrees: the area formula of
H. Federer, facts from the books of C. B. Morrey and L. Schwartz, and the volume polynomials of Milnor (1978) and C. A. Rogers
(1980). Isometries of hyperbolic spaces: S. S. Chen and L. Greenberg (1974); that their group is locally compact: D. van Dantzig and
B. L. van der Waerden (1928). One file, on isometries between Lᵖ spaces, is adapted from the Lean library
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) (Apache License 2.0).

**Added here:** step 2, integrability for all groups with property (T) and hyperbolic targets; step 6; and with them the two theorems.

**Not opened:** Zimmer 1980 and 1984, Jolissaint 2000, Kostant 1969, Kazhdan 1967, Corlette 1992, Mok 1995, Corlette and Zimmer 1994, Cowling and Zimmer 1989,
Adams and Spatzier 1990, Besson, Courtois and Gallot 1995 and 1999, Boland and Connell 2002, the papers of 1962 on lattices, and all
texts named under *Tools* except Bader, Furman and Sauer, Nayak and Ruan. What is said about them follows the papers and books that
cite them, for Kostant, Kazhdan, Delorme, Guichardet and Mautner the book of B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's
Property (T)* (2008). We claim no approval by anybody cited here.

## What can be used elsewhere

The names below are in the namespace `HyperbolicLatticeCouplings.Lib.Taut`.

* `Integrable.integrabilityStatement`: let G have property (T). There is p > 1 such that every measurable cocycle of G with values in a hyperbolic
  group, over an ergodic action that preserves a probability measure, has word length in Lᵖ after a change of coordinates.
* `Couplings.rigidityStatement`: Theorem 2.1 of Bader, Furman and Sauer for countable groups and unimodular locally compact Polish groups G. If
  every ergodic coupling of one lattice with itself maps to G, and G has no conjugation invariant probability measure under the
  lattice except the point mass at 1, then every group that is measure equivalent to a lattice in G is one, up to a finite kernel.
* `existsUniformLattice_real`, `existsUniformLattice_complex`, `existsUniformLattice_quaternion`: O(n,1), U(n,1) and Sp(n,1) have
  torsion-free cocompact lattices.
* `Quaternionic.isTaut`: for n at least 2, the isometry group of the quaternionic hyperbolic space of dimension n is taut: each of its couplings
  with itself has exactly one equivariant map to it, up to null sets.
* `Kazhdan.kazhdan_Sp_n_1`: for n at least 2, the group Sp(n,1) has property (T).
  `Kazhdan.hasKazhdanPropertyT_of_isUniformLattice`: so have its torsion-free cocompact lattices.

## Scope

The quaternionic line is left out: it is the real hyperbolic space of dimension 4 on another scale. The isometry group of the Cayley
plane is not treated. In the complex case the lattice is torsion-free and cocompact, the coupling is ergodic and integrable, and
nothing is said about other groups that have an integrable coupling with the lattice. Without integrability the question for real
hyperbolic spaces of dimension at least 3 and for complex ones of dimension at least 2 is not treated here.

AI agents, directed by Sauers, found and formalized the proof and wrote this text; no human expert has checked it. The AI systems used
are not named here. Released under the [Apache License 2.0](LICENSE).
