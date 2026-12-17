---
rg: 2
id: counting-pictures-of-a-quasi-isometry
kind: claim
title: "Count the different local pictures of a quasi-isometry: boundedly many mean virtually isomorphic, fewer than exponentially many mean uniformly measure equivalent, and for many pairs of groups exponentially many are needed"
---

**Status, 2026-12-16.** Proved in `counting-pictures-of-a-quasi-isometry-proof`. Statements and proofs were written by AI agents and read by others. No human expert has checked them.

**What is old.** The counting function is the expansion growth of a pseudogroup (Egashira 1993) and the complexity function of an etale groupoid (Nekrashevych; Matte Bon). That finitely many pictures give a virtual isomorphism is in Cohen (2017).
Theorem 3 is essentially a theorem of Ghys, Langevin and Walczak (1988). The second half of the proof of Theorem 11 is a theorem of Furman, after Ioana. Details are below. We found no earlier source for the least number of pictures as a distance between two groups.

**One sentence.** An isomorphism looks the same at every place, a quasi-isometry may look different at every
place; count how many different pictures it has, and between "virtually equal" and "equal from far away" a whole
ladder of samenesses appears.

## Definition

G, H are infinite and finitely generated, with word metrics; B_n is the product of the two balls of radius n around 1
in G x H. A *comparison* is a nonempty set R in G x H such that, for some L,

  (a) every point of G is within L of the projection of R, and the same for H;
  (b) for (g,h), (g',h') in R: d(h,h') <= L d(g,g') + L and d(g,g') <= L d(h,h') + L.

For r in R the *picture of radius n at r* is the set r^-1 R cut to B_n. Let **p_R(n)** be the number of different
pictures of radius n. (A comparison exists if and only if G and H are quasi-isometric: take the graph.)

R has one picture for each n if and only if R is a coset rK of a subgroup K; then K is a virtual isomorphism.
"Virtually isomorphic" means: finite-index subgroups G_0, H_0 have finite normal subgroups with isomorphic quotients.

**The function is not new.** The partial translations S -> u^-1 S on the closure X of {r^-1 R} form a pseudogroup, the one of Gromov's topological coupling. Up to n -> Cn+C, p_R is
its *expansion growth* (Egashira 1993), and the *complexity function* of its etale groupoid (Nekrashevych, arXiv:1501.00722, Definition 3.2; Matte Bon, arXiv:1801.10133, section 9.1). The definitions of the last two differ (his Remark 9.6), but here they agree up to n -> Cn+C, because two paths from S end at the same point exactly if their products in G x H are equal. Its
exponential rate is the entropy of Ghys, Langevin and Walczak (1988). What we did not find in print is its use for a pair of groups: the least growth over all comparisons as a measure of how far two
quasi-isometric groups are from being virtually isomorphic.

## The same thing as memory

Two walkers, one in the Cayley graph of G and one in that of H, want to stay together: the pair of their places must stay in R. A guide hears a proposed
step of the pair (an element of B_D, D = 2L^2 + 2L + 1), says whether it is allowed, and if it is, the pair makes it; a refused step changes nothing. The guide does not see where the walkers are. It is a deterministic machine with states; for each
starting place in R there must be a starting state from which it makes no mistake for n steps. Let N_R(n) be the least number of states.

**Theorem 0.** p_R(n) <= N_R(Cn+C) and N_R(n) <= (n+1) p_R(Cn). And N_R is bounded if and only if p_R is.

So log_2 p_R(n) is, up to n -> Cn and an error log n, the number of BITS the guide must remember. This is a translation and not a second, independent description:
the states of the best guide are in essence the pictures. In bits the ladder reads:

| bits for n steps | who |
|---|---|
| bounded | virtually isomorphic groups, and only they |
| at most C log n | two lattices in one nilpotent Lie group |
| less than linear | implies uniform measure equivalence |
| linear | uniform lattices in one group of Theorem 5 that are not virtually isomorphic; the pairs of Theorem 9 |
| n^d | the lamps over Z^d |
| at least exponential | the first simple lattices in products of trees against F x F |

## The ladder

**Theorem 1 (bottom).** There is a D, depending only on L, such that p_R(n) <= n/D for ONE n implies that p_R is
bounded and that G and H are virtually isomorphic. Conversely, virtually isomorphic groups have a comparison with
one picture.
That finitely many pictures give a virtual isomorphism is in Cohen (arXiv:1412.4572, Proposition 4.11 and the proof of Corollary 4.12).
Lochmann (arXiv:1005.5569) looks for a geometric counterpart of commensurability. Theorem 1 is one, up to finite kernels, but not a purely metric one: a picture knows the
labels of the two Cayley graphs, not only the distances.

**Theorem 2 (each growth type is a sameness).** Comparisons R of G, H and S of H, K have a composition T with
p_T(n) <= C p_R(Cn+C) p_S(Cn+C). So let a class of functions contain the constants and be closed under smaller functions,
products and n -> Cn+C. Then "there is a comparison whose p is in the class" is an equivalence relation between virtual
isomorphism and quasi-isometry.

**Theorem 3 (below exponential there is a measure; essentially Ghys-Langevin-Walczak).** If liminf (1/n) log p_R(n) = 0, then G and H are measure
equivalent, by a coupling whose cocycles are bounded (uniform measure equivalence). Amenability is not assumed.

So everything that measure equivalence respects survives a quasi-isometry with few pictures: l2-Betti numbers up to
one common factor, the Haagerup property, property (T), and so on. None of these three survives all quasi-isometries.
Each known failure therefore needs exponentially many pictures.

**Theorem 4 (upper bounds).** Let G and H be uniform lattices in one linear algebraic group over a local field, or in
a finite product of such groups. Then there is a comparison with p_R(n) <= exp(Cn). In a simply connected nilpotent
Lie group there is one with p_R(n) <= C n^C.

**Theorem 5 (nothing in between).** Let L = Isom(X), where X is an irreducible symmetric space of noncompact type of higher
rank, or quaternionic hyperbolic of quaternionic dimension >= 2, or the Cayley plane, or real hyperbolic of dimension >= 3.
Let G be a uniform lattice in L and H any finitely generated group. If some comparison has liminf (1/n) log p_R(n) = 0, then
G and H are virtually isomorphic. So here p_R is bounded for a suitable R, or for every R there is a c > 0, depending on R, with p_R(n) >= exp(cn) for all large n. In Theorems 6 to 10 the constant c may depend on R too.

**Theorem 6 (products of trees).** Let D be a uniform lattice in Aut(T) x Aut(T'), T and T' regular trees of degree >= 3,
and let F, F' be nonabelian free groups, so D and F x F' are quasi-isometric.
 - If D is reducible, it is virtually F x F': one picture.
 - If not, every comparison has at least 2^(cn) pictures. More exactly p_R(n) >= c i(cn), where i(n) is the index of the
   fixator of a ball of radius n in a vertex stabilizer of the closure of the projection of D to Aut(T).
 - If D is an arithmetic lattice in PGL_2(Q_p) x PGL_2(Q_q), exp(Cn) is enough. If a projection has closure U(Alt(d)) or its
   subgroup of index 2, d >= 6, as for the first simple groups of Burger and Mozes, one needs at least exp(exp(cn)).

**Theorem 7 (infinitely many steps).** Let d >= 1, G = Z/4 wr Z^d, H = (Z/2)^2 wr Z^d. They have the same Cayley graph. The
least number of pictures is exp(n^d), up to constants before n: there is a comparison with p <= exp(C n^d), and every
comparison has p >= exp(c n^d) for large n.

**Theorem 8 (a flexible family of hyperbolic groups).** Let k >= 3. For x = (x_1,...,x_k) with x_i odd and positive glue k compact orientable
surfaces, each with one boundary circle and with Euler characteristics -x_1, ..., -x_k, along their boundaries to one circle; let G_x be the fundamental
group. For fixed k all G_x are quasi-isometric (Malone). If G_x and G_y have a comparison with liminf (1/n) log p_R(n) = 0, then x and y are
proportional up to order, and G_x and G_y are commensurable.

**Theorem 9 (central extensions).** Let G be the group of a closed orientable surface of genus >= 2, or a lattice in Sp(2m,R), m >= 2, and let
E be its preimage in the universal cover of PSL(2,R), or of Sp(2m,R). Then E and G x Z have a comparison with p <= exp(Cn), and
none with liminf (1/n) log p(n) = 0.

So the step exp(n) is exactly where property (T) can be lost: never below it (Theorem 3), and here at it (m >= 2). By Deligne's theorem residual
finiteness of torsion-free groups is lost at the same step (G torsion-free of finite index in Sp(2m,Z)).

**Theorem 10 (Baumslag-Solitar groups).** Let 1 < m < n be coprime and 1 < m' < n' coprime. Then every comparison of BS(m,n) and BS(m',n') has
p >= exp(cN) for all large radii N, unless (m,n) = (a^i,b^i) and (m',n') = (a^j,b^j) for some a, b, i, j. By Whyte all these groups are quasi-isometric.
No invariant of measure equivalence can show this: all BS(p,q) with |p|, |q| not 1 and |p| not |q| are measure equivalent (Gaboriau, Poulin, Tserunyan, Tucker-Drob, Wrobel, arXiv:2610.34323, Theorem 1.2).
The exception is the case in which m/n and m'/n' generate commensurable groups of positive reals. Carette, Cornulier, Le Boudec and Tessera have announced that outside it the groups are not commable
(work in preparation, reported in arXiv:2610.34323).
The proof uses no measure: few pictures give local symmetries of R, and these see the prime factorizations of m and n.

**Theorem 11 (groups with property (T)).** Let G have property (T) and let H be any finitely generated group. If some comparison has
liminf (1/n) log p_R(n) = 0, then G and H are virtually isomorphic. More exactly, let k be a Kazhdan constant of G for the generators that define the word metric. There is a c > 0, depending only on L and k, such that the same
follows from liminf (1/n) log p_R(n) < c if the hull X (the closure of {r^-1 R}) carries a probability measure that is invariant under the partial translations S -> u^-1 S.

For the spaces of Theorem 5 other than real hyperbolic space this is a second proof, without the rigidity of quasi-isometries. For irreducible nonuniform lattices of higher rank without rank one factors it says nothing
new, there quasi-isometry alone is enough (Eskin 1998; for S-arithmetic groups Wortman, arXiv:math/0401357). The cases for which we know no other source are hyperbolic groups with (T) that are not lattices in Lie groups.
A stronger statement, with a proof that does not use Furman's theorem, is Theorem C of `few-patterns-force-finiteness`: there the gap holds for every single comparison, not only for the best one.

## Table

| pictures | who |
|---|---|
| bounded | virtually isomorphic groups, and only they |
| at most n^C | two lattices in one nilpotent Lie group, also times a free group; unbounded if they are not commensurable |
| below exp(n) | implies uniform measure equivalence |
| exp(n) | uniform lattices in one group of Theorem 5 that are not virtually isomorphic; Z/4 and (Z/2)^2 lamps over Z; the extensions E against G x Z |
| at least exp(n) | every quasi-isometric pair that is not virtually isomorphic and of which one has property (T); every pair of which exactly one has the Haagerup property; the pairs of Theorem 10; A * A against A * A' (below) |
| exp(n^d) | the lamps over Z^d |
| at least exp(exp(n)) | the first simple lattices in products of trees against F x F |

## What can be built with it

- *Finite index, finite kernels:* nothing changes, up to constants (Theorems 1 and 2).
- *Products:* the number of pictures of R x R' is p_R(n) p_R'(n), for the maximum of the metrics.
- *Limits:* if translates r_i^-1 R_i with the same L converge to S, then p_S(n) <= liminf p_(R_i)(n).
- *Extensions by Z with bounded cocycles:* the number of functions x -> c(g,x) on balls (Theorem 9).
- *Subgroups:* R restricts to a subgroup of G, but its partner in H is only a subset. Something can be said if quasi-isometries respect the subgroups (Theorem 8).
- *Free products:* few pictures for the factors do NOT give few pictures for the free product. Let A be the group of a closed hyperbolic 4-manifold and A' a subgroup of index 2.
  A and A' have a comparison with one picture. A * A and A * A' are quasi-isometric (Papasoglu-Whyte), but their l2-Betti numbers in degrees 1 and 2 are (1,2x) and (1,3x), x > 0 the
  Euler characteristic of A. So by Theorem 3 every comparison has at least exp(cn) pictures. Whether exp(Cn) is always enough for free products is open.

## Which invariant sees which step

- The rational Lie algebra of a nilpotent group: kept by bounded, lost at n^C.
- Property (T), the Haagerup property, the ratios of l2-Betti numbers: kept below exp(n). Property (T) is lost exactly at exp(n).
- Residual finiteness of torsion-free groups: kept by bounded, lost at exp(n) at the latest.
- The set of orders of elements that occur in every group virtually isomorphic to G: kept by bounded, lost at exp(n) (4 for the lamps over Z).
- An invariant that is kept by exp(Cn) and lost at a higher step: not known to us. Linearity over products of fields is excluded by Theorem 9 and Deligne.
  A candidate, for irreducible lattices in products of trees, is being arithmetic (Question 6).

## Central conjecture

**Gap conjecture.** Two hyperbolic groups with a comparison with subexponentially many pictures are virtually isomorphic.

It holds if one of them has property (T) (Theorem 11) or is a uniform lattice in a rank one group of Theorem 5, within each family of Theorem 8, for the pairs A * A, A * A' above, and trivially for groups quasi-isometric to a
tree or to the hyperbolic plane. In Theorem 8 all groups are quasi-isometric and there are infinitely many commensurability
classes, so it is not a hidden rigidity of quasi-isometries.
*If true:* two hyperbolic groups that are quasi-isometric are virtually the same or exponentially far apart.
*It is about pairs of groups, not about single maps:* a virtually free group has comparisons with itself that have linearly many pictures and are not
close to periodic ones (example below). *A counterexample* would be such an order, of entropy zero, between two
hyperbolic groups that are really different. *Why only hyperbolic:* N_1 x F_2 and N_2 x F_2, with N_i non-commensurable
lattices in one nilpotent Lie group, have polynomially many pictures.
*Where a counterexample can live.* Suppose p_R grows subexponentially. Take an ergodic component of the measure of Theorem 3 and let Omega be its quotient by H. The first step of the proof of Theorem 11 shows for every G: either G acts on Omega like a dense subgroup on a
homogeneous space of a compact group, or the rest of L^2(Omega) is an amenable representation of G (Bekka). Without (T) both cases are open, also the compact one.

*Example.* W = <a> * <b> * <c> * <d>, all of order 2, acts on its Cayley tree. Send c, d to 1; this maps W to the infinite dihedral group <a,b>, a
line. Put a Sturmian sequence s of zeros and ones on the line. Let f(1) = 1 and f(vu) = f(v) s_v(u) for generators u, where s_v exchanges c and d if the
sequence shows 1 at the image of v, and is the identity otherwise. This is an isometry of the tree. Its picture of radius n depends only on
a piece of length 2n+1 of the sequence, so there are at most Cn. It is not close to a comparison with boundedly many pictures. Here Omega is the hull of the sequence, and W acts on it
through the infinite dihedral group, up to null sets by isometries of a circle. So this is the compact case.

## Questions

1. The gap conjecture.
2. Nilpotent groups G, H with a comparison with n^C pictures: do they have the same real Malcev completion?
3. Which functions are the least number of pictures of a pair? Is there one with exp(n^s), s not an integer, or n^(log n)?
4. Is there always a least growth type?
5. Amenable quasi-isometric groups: is there always a comparison with log p_R(n) = o(|B_n^G|)?
6. Irreducible uniform lattices in products of trees: does a comparison with F x F' with at most exp(Cn) pictures imply that the group is
   arithmetic, or linear?
7. Baumslag-Solitar groups BS(m,n), 1 < m < n: is exp(Cn) always enough? And how many pictures does BS(2,3) need against BS(4,9), the first pair that
   Theorem 10 leaves open? (They are not commensurable, so p is not bounded. Compare Forester, arXiv:2207.14703: BS(k,k^2) and BS(k^2,k^4) are virtually uniform lattices in one group.)
8. Compact spaces covered by one CAT(0) cube complex, one of them virtually special. How fast must p grow if the other one is not?
   (Haglund asked whether two special ones are always commensurable; Shepherd, arXiv:2203.01210, for right-angled buildings, up to weak
   commensurability. Here we ask for a rate when one is not special.)
9. Uniform lattices in complex hyperbolic space of dimension >= 2: does Theorem 5 hold for them?
10. Torsion-free groups: is residual finiteness kept by comparisons with subexponentially many pictures? (At exp(n) it is lost, Theorem 9.)

## Is this old wine? The nearest ones

- *Growth of groups* (Milnor 1968) is the model: one function up to n -> Cn, and classes defined by its type. There the first step above the bottom is a theorem (polynomial growth, Gromov).
  Here the corresponding question is Question 2, and it is open.
- *Commability, common envelopes* (Cornulier; Carette-Tessera; Le Boudec). A relation between commensurability and
  quasi-isometry defined by chains of locally compact groups. There is one such relation, and it has no numbers. The
  ladder has infinitely many steps, and it orders pairs with and without envelopes together.
- *Pseudogroups, foliations and etale groupoids* (Ghys-Langevin-Walczak, Egashira, Nekrashevych, Matte Bon). The nearest: the same counting function, for one pseudogroup. Attie and Hurder (Topology 35,
  1996) count the pictures of one open manifold up to quasi-isometry, to decide whether it can be a leaf. The difference is the question: there one object is given, here two groups are given and the
  comparison is chosen as simple as possible.
- *Quasi-isometry as continuous orbit equivalence* (Gromov's topological couplings; Medynets-Sauer-Thom; Li) and coding of
  quasi-isometries by subshifts (Cohen, who also has the bottom of the ladder). The hull of R is such a coupling; these papers do not count.
- *Sublinear bilipschitz equivalence* (Cornulier, arXiv:1702.06618): one relation for each growth function, but coarser than quasi-isometry, with an error term. Our relations are finer than quasi-isometry, with a count.
- *Quantitative measure equivalence* (Delabie, Koivisto, Le Maitre, Tessera). It measures how far a measure equivalence is
  from a quasi-isometry. We measure how far a quasi-isometry is from a virtual isomorphism.
- *Aperiodic order* (Lagarias-Pleasants in R^n; Kaiser in nilpotent groups and, in his thesis, in hyperbolic space). Same counting function, for one set in one group; no
  comparison of two groups. Related in spirit: sets twisted by quasimorphisms, whose hull has no invariant measure (arXiv:2312.14100).
- *Borel complexity* (Lupini, 2026): virtual isomorphism is a strictly simpler equivalence relation than quasi-isometry. The same two notions, but another meaning of "complexity": it classifies the relations, not the pairs.

## Credit

Theorem 3 is the theorem of Ghys, Langevin and Walczak (Acta Math. 160, 1988, Theorem 5.1; we know the statement from Hurder, arXiv:0804.1240, Theorem 13.2; the entropy there is a limsup), that a pseudogroup of entropy zero has an
invariant probability measure, applied to the pseudogroup of Gromov's topological coupling. For actions of groups see also F. M. Schneider, arXiv:1502.03980, Theorem 4.4. Frisch and Tamuz (arXiv:1908.02930, Theorem 1.4)
have the hypothesis in the form with liminf, for shifts over any finitely generated group and measures invariant under automorphisms. Our proof is self-contained. Theorem 1 is the argument of Morse and
Hedlund; Lagarias and Pleasants (Canad. Math. Bull. 45, 2002) have the same gap for Delone sets in R^n: boundedly many patches, or at least T/2R for every T. For residually finite groups another sufficient condition for uniform measure equivalence is a coarse equivalence of box spaces (Das), for sofic groups one of spaces of graphs (Alekseev-Finn-Sell, arXiv:1608.02242, Theorem 5.13; see also Delabie-Koivisto-Tessera, arXiv:2506.21750). For
amenable groups quasi-isometry is enough (Shalom, Sauer). That a topological coupling may lack an invariant measure is discussed by Furman
(arXiv:math/9911262). Pairs that are quasi-isometric without uniform measure equivalence: property (T) (Gersten's extensions), l2-Betti numbers (Gaboriau),
Haagerup (Carette, arXiv:1403.5446), surface groups (Das-Tessera, arXiv:1405.2667). Theorem 5 uses Kleiner-Leeb, Pansu, and Bader-Furman-Sauer
(arXiv:1006.5193); Theorem 6 Kapovich-Kleiner-Leeb and Burger-Mozes; Theorem 7 Genevois-Tessera (arXiv:2105.04878) and Eskin-Fisher-Whyte
(arXiv:math/0607207, arXiv:0706.0940). That the two groups of Theorem 7 have one Cayley graph and are not commensurable is in Khukhro-Valette (arXiv:1509.01394, Proposition 10, d = 1) and, in general form, Genevois (arXiv:2509.18941). Theorem 8 uses Gaboriau. Its family is well
known: quasi-isometry by Malone (thesis, 2010, by the method of Behrstock-Neumann), commensurability by Stark (arXiv:1404.6239) and Dani-Stark-Thomas.
Stark and Woodhouse (arXiv:1711.05026, Theorem 1.1) proved that two of these groups with a common model geometry are commensurable. A common model gives a uniform measure
equivalence, so the argument for Theorem 8 contains the hard direction of theirs; new is that few pictures are enough. The covers are from W. Neumann (arXiv:math/9901085).
That E and G x Z in Theorem 9 are quasi-isometric is due to Gersten; the theorem uses the orientation cocycle, the Maslov cocycle (Turaev: four times the generator), Das-Tessera, and
property (T) of the universal cover of Sp(2m,R) (Bekka-de la Harpe-Valette). Quasi-isometric free products that are not measure equivalent: Lueck, arXiv:math/0310489, Remark 8.5. Theorem 10 uses
Mosher-Sageev-Whyte (arXiv:math/0010136, arXiv:math/0405237) and Whyte (arXiv:math/0405272). That BS(2,3) and BS(4,9) are not commensurable: Casals-Ruiz, Kazachkov, Zakharov, arXiv:1910.02117.

Theorem 11: Step 2 of its proof is Theorem 5.20 of Furman (arXiv:0901.0678), after Ioana (arXiv:0805.2998), with his proof: for an ergodic action with discrete spectrum of a group with (T), every cocycle into a torsion-free countable group is, on a finite-index subgroup and one of its
ergodic components, cohomologous to a homomorphism. He remarks that torsion needs a finite cover; we write that case out. That discrete spectrum means K/L is Mackey's theorem. Step 1 is the argument of Lubotzky and Zelmanov (Dimension expanders, arXiv:0804.0481, Proposition 2.1), used in an infinite-dimensional representation; behind it is Bekka's notion of an amenable representation (Invent. Math. 100, 1990). For smooth actions see Zimmer (Israel J. Math. 75, 1991; not opened, quoted from
Fisher, arXiv:0809.4849, Theorem 4.17). For the conclusion, few pictures and (T) give a compact action, we found no earlier source; near are Yu-Zhang-Zhang
(arXiv:1908.08434, amenable groups, bounded complexity) and Veprev's scaling entropy growth gap (arXiv:2311.17580).

The step "diagonal or everything" in Theorem 5 is Furman 1999 (arXiv:math/9911262), Lemma 4.6.

Searches of 16 December 2026 found no earlier source for the least number of pictures as a distance between two groups, for the ladder (Theorem 2), for Theorem 5 or for the gap conjecture.
Not searched one by one: Theorems 6, 8 and 9. For Theorem 11 there were four short searches. Not reached: Gromov, Asymptotic invariants, 0.2.C. Not opened: the paper of Ghys, Langevin and Walczak, and Walczak's book "Dynamics of Foliations, Groups and Pseudogroups" (2004), the most likely
place for more. We say "we found no earlier source".
