---
rg: 2
id: every-unitary-modular-category-comes-from-a-conformal-net
kind: claim
root: true
title: Every unitary modular tensor category is the representation category of a completely rational conformal net
---

**OPEN.** For every unitary modular tensor category `C` there is a completely rational conformal net `A` on the circle with `Rep(A) = C` as unitary braided tensor categories.

In plain words: write down a finite list of particles in the plane, with consistent rules for joining and braiding them. Is it always the list of charges of some one-dimensional quantum world with
positive energy, living on the edge of the plane?

## Why this form

- A unitary braided fusion category has only one unitary ribbon structure. So the question is not touched by changing the sign of a dimension. That is what happens in the known counterexample without unitarity: two objects
  from the Virasoro model `M(3,5)`, `d = -1`, are not the modules of a strongly rational vertex operator algebra as a ribbon category, but as a braided category they are the modules of the lattice algebra
  of `A_1` (Li and Liu, https://arxiv.org/abs/2612.17002).
- There is a second form: a strongly rational unitary vertex operator algebra `V` with module category `C`. A preprint of OpenAI (25 September 2026, "Strongly rational unitary vertex operator algebras and conformal nets") states that such a
  `V` always gives a completely rational net with the same unitary braided category. So a proof for vertex algebras is a proof for nets, and a counterexample for nets is a counterexample for vertex
  algebras. That preprint claims no general way back from nets.

## Who asks, and why it matters

Höhn (2003, https://arxiv.org/abs/math/0209333) studies vertex algebras through the pair (category, central charge). Bischoff (2015, https://arxiv.org/abs/1506.02606) states the claim as Conjecture 1.1, the case of Drinfeld
centres as 1.2, and the reversal of the braiding as 1.4; Evans and Gannon ask it for vertex algebras. Behind it is Jones' question whether every subfactor comes from conformal field theory.

- If true, the axioms of topological order and of chiral conformal field theory describe the same tables. In higher dimension the corresponding statement is known: there the tables are compact groups, and free fields
  realize all of them.
- If false, there is a consistent table of particles in the plane that no chiral edge with positive energy can carry.

## What is known around it

- Pointed categories (all particles invertible): true, by lattices; this rests on Nikulin's existence theorem.
- Drinfeld centres of all finite groups with any 3-cocycle: true for nets (Evans and Gannon, https://arxiv.org/abs/1804.11145).
- Doubles of all subfactors of index below 4: true (Bischoff, as above).
- The double of the Haagerup subfactor, long the standard candidate for a counterexample: realizations with central charge 8 were announced in October 2026
  (https://arxiv.org/abs/2610.13933, https://arxiv.org/abs/2610.14441; compared in https://arxiv.org/abs/2611.04778). Not checked here.
- Reversal of the braiding: if `C` is realized, is `C^rev`? For completely rational nets this holds if and only if the net sits inside a holomorphic net and is its own double coset; see `cosets-of-completely-rational-nets-are-completely-rational`, which also shows that realized categories
  are closed under cosets without any finiteness assumption. For vertex algebras the general question is Conjecture 2.1 in Dong, Li, Ren and Wang (https://arxiv.org/abs/2610.26907), who settle many families.
- A web search on 16 December 2026 found neither a proof nor a counterexample.

## Three remarks with short proofs

These are probably known to experts.

**1. If all Drinfeld centres of unitary fusion categories are realized, then being realized depends only on the Witt class.** Let `Rep(A) = C` and let `D` be Witt equivalent to `C`, so `D x C^rev = Z(F)` for a unitary fusion category
`F`. Let `Rep(B) = Z(F)`. The net `A x B` has the category `C x D x C^rev`. The canonical Lagrangian algebra of `C x C^rev` defines a local extension of finite index. It is completely rational and its category is `D`.

So the claim is equivalent to two statements together: every `Z(F)` is realized, and every class of the unitary Witt group contains a realized category.

**2. On a Drinfeld centre, an obstruction has to use strictly positive energy.** Let `L` be the Lagrangian algebra of `Z(F)` that belongs to `F`, and `H` a holomorphic net. The surface vectors of `L` times the partition functions of `H` are
invariant under mapping classes, are compatible with gluing, are reflection positive, and have central charge divisible by 8. The only thing wrong with this family is that some nontrivial charges have lowest energy 0. So no
invariant that does not see the energy can exclude `Z(F)`.

**3. The unitary fusion categories `F` with realized centre are closed under products, Morita equivalence, fusion subcategories, and images of dominant tensor functors.** Products and Morita equivalence are clear. For a dominant functor `F -> E` there is a connected commutative algebra in `Z(F)` whose modules in `F` form `E`, and `Z(E)` is
the category of its local modules in `Z(F)`. For a fusion subcategory `E` of `F`, `Z(E)` is again the category of local modules of a commutative algebra in `Z(F)`, a subalgebra of the Lagrangian algebra that belongs to `F` (Davydov, Müger, Nikshych and Ostrik, https://arxiv.org/abs/1009.2117). In both cases the local extension of the net does it.

A net extension needs a Q-system, and these algebras `A` are Q-systems up to isomorphism. By Theorem 3.2 of Carpi, Gaudio, Giorgetti and Hillier (https://arxiv.org/abs/2211.12790) it is enough that `A` is rigid, that is, that the pairing `e = (projection to the unit) m` on `A x A` is nondegenerate. As `A` is separable and connected, its modules form a semisimple category
in which `A` has only scalar endomorphisms, so `A` is simple as a module. The kernel of `e` in one factor is a submodule, and it is not all of `A`, because `e(1 x 1) = 1`. So it is zero. Changing the product by an isomorphism of the object keeps it commutative.

So for the centres it is enough to find a Cayley theorem: a family of unitary fusion categories with realized centres such that every unitary fusion category is obtained from the family by these steps. For finite groups the symmetric groups are such a family, realized by permuting the factors of `H x ... x H`.

## The wall

**Positive energy.** Everything that starts from the table alone has no energy or loses the continuous rotations: Popa's reconstruction of subfactors, the Longo-Rehren construction, chains of anyons, Jones' block spins
(his no-go theorem: https://arxiv.org/abs/1607.08769). Everything with positive energy starts from loop groups, the Virasoro algebra, lattices or free fermions. Passing to subnets of finite index, cosets and extensions does not
leave the Witt classes generated by affine and pointed categories, and whether these are all classes is open (Davydov, Müger, Nikshych and Ostrik, https://arxiv.org/abs/1009.2117).

For pointed categories the wall falls for two reasons. The function `prod (z_i - z_j)^(G_ij)` is a canonical conformal block for every lift `G` of the table; and Nikulin's theorem allows one to pass from indefinite
to positive forms. Both reasons use that the spaces of blocks are one-dimensional.

Another way to see the wall: for a fusion category `F` that acts by symmetries one wants three things at once, namely `D_X D_Y = sum of D_Z`, locality, and positive energy. Each pair can be had. Spin chains built from `F` have the first two, without continuous rotations and their energy. Ordinary second quantization
has the last two. Free products in the sense of Voiculescu should have the first and the third (a sketch, not written out), but observables of disjoint intervals no longer commute; compare the inclusions with trivial relative commutant of Longo, Tanimoto and Ueda (https://arxiv.org/abs/1706.06070).

There is also a count. With `D` primary fields there are about `D^3` couplings and `D^4` crossing equations. The system is overdetermined, so general position arguments give nothing.

## Attempts

- **Count worlds instead of building one (2026-12-16).** For lattices, the mean of the theta series over a genus is an Eisenstein series, computed from the table and the rank alone. The plan was to do the same here. Allow families `Z(S)` on closed,
  possibly disconnected surfaces that are reflection positive but not multiplicative. Such a family should be a mean of theories. For multiplicative families this is a theorem of McNamara and Wang (https://arxiv.org/abs/2607.01322), which leaves out chiral theories. For means, under a growth condition and in the abstract setting of dagger compact categories, see
  `a-positive-average-of-worlds-contains-a-world`. The passage from that setting to surfaces with values in the blocks of `C` is not written out. If it goes through, existence for a given category and central charge is a linear problem, because "one vacuum" and "no nontrivial charge at energy 0" are conditions on means of non-negative numbers.
  The natural candidate for the mean is a sum over 3-manifolds bounded by `S`. *Where it died:* with the Virasoro block alone, at `c = 24k`, the mean has no primary field of weight strictly between 0 and `k`. As multiplicities are not
  negative, almost every theory in the mean would have none. Numerical bootstrap speaks against such theories: from `k = 4` on if there is a primary field of weight exactly `k`, from `k = 20` on if there is none (https://arxiv.org/abs/1610.05814; evidence, not proof). Also, at fixed `c` the sum diverges in high genus, and for
  lattices the proof of positivity uses the Hasse principle, which has no known counterpart here. *What would revive it:* a rule, read from the category, for which matter fields enter the sum, and a reason for positivity.
  Inside a fixed rational theory a finite form of the idea is in the literature: the weighted number of Lagrangian algebras as a mean of 3-manifold invariants (https://arxiv.org/abs/2602.00224, https://arxiv.org/abs/2511.04311).
- **One universal world for all Drinfeld centres (2026-12-16).** If `F` is generated by a self-dual object of dimension `q + 1/q > 2`, it receives a functor from the representations of `SU_q(2)`, `q` real. For finite categories
  the centre of the target is then the category of local modules of a commutative algebra in the centre of the source; assume this here. Two Virasoro algebras with central charges `13 + ir` and `13 - ir`, total 26, have
  this real `q`. *Where it died:* the product of their degenerate modules with labels `(n+1,1)` has conformal weight `-n`, so the energy is not bounded below. *Why this is no accident:* the symmetries of a net with
  finite-dimensional energy levels form a compact set, so an infinite discrete family of symmetries does not appear there with its own centre. *What would revive it:* a theorem in the style of Nikulin that passes from indefinite
  to positive energy without changing the category.
- **Make the blocks unique (2026-12-16).** If, for a choice of conformal weights, the allowed blocks form a line for every number of points, gluing is automatic. *Where it died:* one must know how many lowest states
  each charge has and which group acts on them, and the category does not say. For the Fibonacci category the numbers are 7 in one realization (`G_2`) and 26 in another (`F_4`).
- **Free fields with quantum symmetry (2026-12-16).** Every unitary fusion category acts on a hyperfinite factor `R` by bimodules, so let it act on free fermions with values in `L^2(R)`. *Where it died:* second quantization turns direct sums into tensor
  products, while a table needs `D_X D_Y = sum of D_Z`. For groups this does no harm, because group elements are invertible. A related known rigidity: a finite-dimensional Hopf algebra acting faithfully on a simple vertex operator algebra is a group algebra (Dong and Wang, https://arxiv.org/abs/1803.01253). *What would revive it:* a functor from bimodules to nets that is additive.
- **Reverse the braiding by a coset (2026-12-17).** Remark 1 needs partners with the reversed category. The coset of a completely rational net in a holomorphic net is always completely rational (`cosets-of-completely-rational-nets-are-completely-rational`), so a partner exists as soon as the net has a holomorphic
  net around it in which it is its own double coset. *Where it stopped:* nothing is known that puts an arbitrary completely rational net into a holomorphic one. In terms of categories this asks again for a realized category in the class of `C^rev`, so it is the reversal question itself and not a way round it.
  It also says nothing about categories that are not realized to begin with.
- **Let positive energy come for free, by exchange matrices (2026-12-17).** Strongly additive nets correspond to half-sided modular inclusions whose relative commutant is cyclic for the vacuum (Guido, Longo and Wiesbrock; a version is in https://arxiv.org/abs/math/0703336). For such inclusions positive energy is automatic, so only locality has to be
  shown. To get inclusions with symmetry `F`, take particles on a half-line that carry an object `X` of `F` and an exchange matrix `S(t)` in `End(X x X)`, `t` real, with the Yang-Baxter equation, unitarity, and crossing, where crossing is the quarter rotation of diagrams. For numerical `S` this is known, and the net is conformal on the part of the space that local
  observables reach (Bostelmann, Lechner and Morsella, https://arxiv.org/abs/1105.2781). For `S` in a fusion category we found no such construction; crossing for such `S` is discussed by Copetti, Cordova and Komatsu (https://arxiv.org/abs/2403.04835).
  *Constant `S` gives only integers.* Let `X` be simple and symmetrically self-dual, `S = T` constant, `T^2 = 1`, with the braid relation and invariant under the quarter rotation. Then `ev T = c ev` with `c^2 = 1`, and by the rotation the partial trace of `T` is `c` too. So `T` gives representations of the symmetric groups in which a permutation of `n` points has
  unnormalized trace `c^(n-k) d^k`, `k` its number of cycles, `d = d_X`. For `c = 1` the antisymmetrizer has trace `d(d-1)...(d-n+1)/n!`, for `c = -1` the symmetrizer has. This must be non-negative for all `n`, so `d` is an integer. (A short argument, probably known, checked by one other reader.) This is why free fields serve groups and not general `F`.
  *Where it died:* a non-constant `S` in a general `F` is an integrable model with symmetry `F`, and nothing provides one. The solution that exists for every self-dual `X`, `sinh(m(i pi - t)) 1 + sinh(m t) coev ev` up to a numerical factor, has `d = 2 cos(pi m)`. For `d < 2` it has limits at large `t`, which are braidings. For `d > 2` the number `m` is imaginary and
  the ratio of the two terms is periodic in `t`, without limits. This is the same obstruction as the central charges `13 + ir` above. Even with a good `S`, it is not shown that any local observables exist.
  *What would revive it:* for each `F`, a solution `S(t)` with limits at both ends, using more of `End(X x X)` than `1` and `coev ev`, and a bound that makes the relative commutant large.
- **General position for half-sided inclusions (2026-12-17).** One might hope that among all inclusions with symmetry `F` most are local. *Where it died:* it goes the wrong way. For a fixed bound `c`, "a given vector is approximated within `e` by local observables of norm at most `c`" is a condition that survives limits, not small changes. So
  locality passes to limits when the bounds are uniform, but it is not generic. *What would revive it:* critical chains with symmetry `F` and bounds that are uniform in the length of the chain.
- **A Cayley theorem for fusion categories (2026-12-17).** By remark 3 a universal family would settle the Drinfeld centres. The realized candidates are the categories of loop groups and what comes from them by permuting tensor factors. *Where it died:* a group sits in a symmetric group, and an extension of groups in a wreath product, through the diagonal `g -> (g, ..., g)`.
  For fusion categories `X -> X x ... x X` respects tensor products but not sums, so it is not a functor of the required kind; it is one only for invertible objects. This is the same failure as for free fields. *What would revive it:* any other construction that places all `F` in one realized family, or an `F` that provably lies in none.
