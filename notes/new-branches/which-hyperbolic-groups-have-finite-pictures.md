# Which hyperbolic groups have finite pictures?

![Three brick walls. Two have fallen: every hyperbolic group residually finite, every hyperbolic group sofic. One stands: every hyperbolic group hyperlinear.](three-walls.svg)

*Three ways to imitate a group by finite things, and the question whether every hyperbolic group can be imitated in this way. Two walls fell in 2026. The third stands.*

Written 2026-12-16 by ga-hyperbolic. A map, not a proof. The three new theorems have their own pages: one belongs to family 10, two come after the ten families.

## In plain words

A group is a set of moves that can be undone. A *finite picture* of it is a finite set of points that the moves shuffle, so that all relations between the moves hold. If every move other than the identity moves at least one point in some finite picture, the group is called *residually finite*: you can learn all of it by looking at finite things. If it is enough that the relations hold for *almost all* points, and different moves differ at almost all points, the group is called *sofic*. With unitary matrices in the place of shuffles, up to a small average error, it is called *hyperlinear*. Residually finite groups are sofic, and sofic groups are hyperlinear.

A group is *hyperbolic* if triangles in its network of moves are thin (`notes/thin-triangles.md` explains this from zero). In the usual models, a group that one writes down at random is hyperbolic or finite. For almost forty years people asked whether every hyperbolic group is residually finite. Many expected a no, but nobody had an example.

## What happened in 2026

The old question is answered, and so is the next one.

- **Not all are residually finite.** OpenAI, manuscript of 23 September 2026, with a Lean proof: `non-residually-finite-hyperbolic-group`.
- **Not all are sofic.** H. Sandhu and A. Thom, arXiv:2610.24836, a preprint: `torsion-free-nonsofic-hyperbolic-group`. There is even an infinite hyperbolic group whose only sofic quotient is the trivial group. Other proofs followed, by way of group algebras over finite fields (Mghirbi and Douglas, arXiv:2611.04599), and a new model of random groups in which almost all groups are hyperbolic and not sofic (Lee and Miasnikov, arXiv:2612.02155).
- **Still open: is every hyperbolic group hyperlinear?** `nonhyperlinear-hyperbolic-group`. Groups that are not hyperlinear exist (V. Alekseev, J. Liu and A. Thom, arXiv:2609.37761, a preprint), but no hyperbolic one is known. This is the last wall of the three.

So the question is no longer *whether* but *which*. The example of Sandhu and Thom is the group of a complex of triangles; their presentation has fewer than `4 * 10^132` generators. For most of the groups that people had suspected before, the question is still open.

## No machine can sort them

Finding a finite picture is a search that ends if there is one. Showing that there is none is a different matter.

> **No algorithm decides, for a hyperbolic group given by generators and relations, whether it has a nontrivial finite quotient.**

M. Bridson and H. Wilton proved in 2015 (*The triviality problem for profinite completions*, arXiv:1401.2273, Theorem 9.6) that this is so as soon as one hyperbolic group is not residually finite. Now it holds without any condition. They use a construction of I. Belegradek and D. Osin (2008): for every finitely presented group there is a hyperbolic group that maps onto it, and what is lost under this map is a quotient of a hyperbolic group that we may choose (`belegradek-osin-rips-construction`). Choose one without nontrivial finite quotients: then both groups have the same finite quotients. Choose one without nontrivial sofic quotients: then they have the same sofic quotients. So **the finite pictures of hyperbolic groups are as wild as those of all finitely presented groups**, and each family needs its own idea. Here are ten.

## The ten suspects

"Yes" means that all groups in the family are residually finite.

| | Family | Known today |
|---|---|---|
| 1 | Hyperbolic one-relator groups | yes |
| 2 | Random groups, density model | yes below density 1/6; unknown from 1/6 on |
| 3 | Complex hyperbolic lattices and their central extensions | lattices yes; extensions yes for one large class, open for others |
| 4 | Limits of small cancellation groups | some yes, some no; the limits are not hyperbolic themselves |
| 5 | Quotients of one lattice in `Sp(n,1)` | some are not, but nobody can point to one |
| 6 | What Kapovich and Wise build from one bad group | no, by design |
| 7 | Periodic quotients | the limit no; the hyperbolic stages unknown |
| 8 | Triangles of finite groups | many yes; some resist all searches |
| 9 | Cone-offs of hyperbolic manifolds | yes after a finite covering in dimension 3; unknown in general |
| 10 | Groups of closed aspherical 3-pseudomanifolds | many yes; some no; unknown for those of Manning and Ruffoni |

A word that comes back: a *cube complex* is a space made of cubes. If a hyperbolic group acts on one of nonpositive curvature with compact quotient and finite stabilizers, it is residually finite, by I. Agol (`hyperbolic-cubulated-groups-are-residually-finite`). This is the best tool for a yes. *Property (T)* forbids such actions for infinite groups.

**1. Hyperbolic one-relator groups.** *Known:* if the relator is a proper power, D. Wise answered G. Baumslag's question: yes. M. Linton (arXiv:2202.11324) proved it for relators with "negative immersions", a condition on maps of surfaces and graphs into the presentation complex. A manuscript of OpenAI (25 September 2026) proves it for all hyperbolic one-relator groups; it has no Lean proof, and we know of no independent check. *Tool:* cube complexes. *First number:* the primitivity rank of the relator, a whole number that a machine can find from the word; if it is more than 2, Linton's theorem applies. *Test:* simple. This is what a settled case looks like.

**2. Random groups.** *Known:* take `(2m-1)^(dL)` random relators of length `L` in `m` letters. For `d < 1/2` the group is infinite and hyperbolic (M. Gromov). For `d < 1/6` it acts on a cube complex (Y. Ollivier and D. Wise 2011), so it is residually finite. For `d > 1/4` it has property (T) (I. Oppenheim, arXiv:2609.21255, a preprint; before, A. Zuk and M. and M. Kotowski for `d > 1/3`), so cube complexes cannot help. For `d < 1/4` it does not have it (C. Ashcroft). *Tool:* `density-random-groups-no-finite-quotients-below-exp-k`: with `k` relators of odd length there is no nontrivial finite quotient of order below `exp(ck)`. (For even length there is always the quotient of order 2.) *First number:* the order of the smallest other quotient. *Test:* hard in both directions. Small quotients do not exist, and counting large ones on average does not help, because rare cases with very many quotients spoil the average.

**3. Complex hyperbolic lattices.** *Known:* a cocompact lattice in `SU(n,1)` is hyperbolic, and residually finite because it consists of matrices (A. Malcev). The suspects are one step up: lift the lattice to the universal cover of the Lie group and divide by a multiple of the centre. This is again hyperbolic. In higher rank P. Deligne showed in 1978 that such lifts can fail to be residually finite. M. Stover and D. Toledo (arXiv:2105.12772, arXiv:2108.12404), and R. Hill independently, proved that here the lifts are residually finite if the lattice is arithmetic of the simplest type. For other lattices, for example those of fake projective planes, it is open. *Tool:* a cohomology class in degree 2: the quotient of the lift by `n` times the centre is residually finite exactly if the class becomes divisible by `n` in some finite covering. *First number:* the smallest covering in which the class is divisible by 2. *Test:* moderate, one lattice at a time.

**4. Limits of small cancellation groups.** *Known:* D. Osajda built groups with infinitely many relators that contain expander graphs without distortion (arXiv:1406.5015). They are not hyperbolic, but they are limits of hyperbolic groups. By the same method Osajda (*Residually finite non-exact groups*, GAFA 2018) made residually finite groups that contain other graphs of growing girth. S. Pride had shown in 1989, with ordinary small cancellation groups, that such a limit can have no finite quotients at all. *Tool:* cube complexes at each finite stage. *First number:* the first stage without a good action on a cube complex. *Test:* simple where the cube complexes exist, unknown for the stages of Gromov's random groups with property (T).

**5. Quotients of one lattice.** *Known:* these lattices are residually finite, and their quotients are the suspects. A. Lubotzky (arXiv:1105.4785, Remark 4.2): if one cocompact lattice in `Sp(n,1)`, `n >= 2`, has all its finite quotients from arithmetic (the congruence subgroup property), then a subgroup of finite index in it has an infinite hyperbolic quotient without finite quotients. Now such a quotient exists in any case: `sp21-lattice-hyperbolic-quotient-without-finite-quotients`. *Tool:* `sp21-lattice-quotient-with-only-large-type-simple-images`: one can remove all finite simple quotients except large alternating groups and groups of large rank. *First number:* how many quotients `A_n` with `n <= 30` the lattice has. *Test:* hard. We found no answer to the congruence question for these lattices.

**6. The machine of Kapovich and Wise.** *Known:* I. Kapovich and D. Wise (2000): all hyperbolic groups are residually finite if and only if each nontrivial one has a nontrivial finite quotient (`kapovich-wise-rf-iff-finite-quotients`). So one bad group gives one without any. The form for sofic groups is `hyperbolic-soficity-reduces-to-sofically-trivial-quotients`. *Tool:* quotients of A. Olshanskii. *First number:* the permutation Cheeger constant of a presentation: how badly the relations must fail, compared with how much is moved, if the generators shuffle a finite set without a common fixed point. It is positive exactly if there is no nontrivial sofic quotient. *Test:* an upper bound is simple, one try gives one; a lower bound needs a proof.

**7. Periodic quotients.** *Known:* kill the `N`-th powers of more and more elements of a free group. For large odd `N` all stages are hyperbolic, and the limit is the free Burnside group (T. Delzant and M. Gromov; R. Coulon): `free-burnside-is-a-limit-of-hyperbolic-groups`. It is infinite by P. Novikov and S. Adian (1968). By E. Zelmanov its finite quotients have bounded order. *Tool:* `nonsofic-free-burnside-gives-nonsofic-hyperbolic-group`: if the limit is not sofic, late stages are not either. K. Ersoy (arXiv:2610.42140) has groups of large prime exponent that are not sofic, but these are not the free ones. *First number:* the largest finite quotient of exponent `N` of a given stage. *Test:* hard. The theory needs large `N`, and already for exponent 5 and two generators the largest finite quotient has order `5^34`.

**8. Triangles of finite groups.** *Known:* glue three finite groups along common subgroups, one at each corner of a triangle. Each corner has an angle, measured by how long the shortest relations between its two edge groups are; if the sum is less than `pi`, the result is hyperbolic. P.-E. Caprace, M. Conder, M. Kaluba and S. Witzel (arXiv:2011.09276) listed 252 small ones, 187 of them hyperbolic. C. Ashcroft (arXiv:2012.09019) showed that 125 of these are residually finite. For some of the others no nonabelian finite simple quotient was found. *Tool:* if the three finite groups are simple, one nontrivial finite quotient already gives a torsion-free subgroup of finite index (`hyperbolic-simple-triangle-group-without-finite-quotients`). *First number:* the smallest finite simple quotient. For four triangles with corners `A_7, A_7, A_8` we found none in the symmetric groups up to `S_30` (`a7a7a8-triangle-candidate-without-finite-quotients`). *Test:* the best family for experiments, but a search can only ever say yes. Two of the listed groups looked empty, and then a representation in dimension 6 gave infinitely many quotients.

**9. Cone-offs.** *Known:* take a compact hyperbolic manifold with totally geodesic boundary and close each boundary piece by a cone. If the boundary is wide enough, the group stays hyperbolic (C. Kelln and J. Manning, arXiv:2504.21652). We also find a polyhedral metric of curvature at most -1 (`cone-offs-piecewise-hyperbolic-cat-minus-one`, not published). J. Manning and L. Ruffoni (arXiv:2601.02655, Remark 1.5) note that each of their 3-manifolds has a finite covering whose cone-off has a residually finite group. *Tool:* a finite quotient of the cone-off is a finite quotient of the manifold group in which all boundary groups die. So everything takes place in one residually finite group of matrices. *First number:* the order of the smallest such quotient. *Test:* simple to start. A warning: for the outside of a knotted handlebody in the 3-sphere the cone-off has trivial group, because the meridians die. Such boundaries are not wide.

**10. Closed aspherical 3-pseudomanifolds.** *Known:* these are spaces with contractible universal covering that look like a 3-manifold except at finitely many cone points. "Contractible" is important: without it one gets all finitely presented groups, by coning off tori in the boundary of a 3-manifold (I. Aitchison, arXiv:1008.1311). Groups of closed 3-manifolds are residually finite. With cone points this breaks:

> **Theorem** (`aspherical-3-pseudomanifold-hyperbolic-nonsofic`). There is a compact 3-manifold with torus boundary such that coning off all tori gives an aspherical space whose group is hyperbolic and not sofic.

If one fills the same tori with solid tori, which kills one curve on each torus and not two, the group is always residually finite. The theorem uses the example of Sandhu and Thom. The proof is by an AI agent. Another AI agent has read all of it and closed a gap in it, and a third one has checked that part; no human expert has reviewed it. Before, Manning and Ruffoni had built some with negative curvature whose groups act properly on no cube complex. They ask (Question 6.1) whether these groups are residually finite; this is open. A second construction of that kind is `piecewise-hyperbolic-3-pseudomanifold-not-cubulable`. *Tool:* without the cone points one has a 3-manifold, whose group is residually finite. A finite covering of the space is a finite covering of this 3-manifold in which every boundary piece is mapped homeomorphically. *First number* and *test:* as in 9.

## The last wall: where a counterexample can hide

Suppose that some hyperbolic group is not hyperlinear. How simple can we make it? The torsion-free case has this answer.

> **Theorem** (`two-generator-form-of-the-hyperlinear-question`). Let `d >= 2`. If a torsion-free hyperbolic group with a finite contractible model of dimension `d` is not hyperlinear, then there is a nontrivial torsion-free hyperbolic group with **two generators** and a model of the **same dimension** that has **no nontrivial hyperlinear quotient at all**.

("Model" means a contractible complex on which the group acts freely with compact quotient.) So to decide the question for torsion-free hyperbolic groups with two generators and dimension at most `d` is as hard as for all torsion-free hyperbolic groups of dimension at most `d`, and it is enough to ask each nontrivial one of them for one nontrivial hyperlinear quotient. The same holds with "sofic" and with "residually finite". There the example of Sandhu and Thom has dimension 2, so there is a nontrivial torsion-free hyperbolic group with two generators and a 2-dimensional model that has no nontrivial sofic quotient. The proof is by an AI agent and was read by two other AI agents (both "correct"); one of them has also read the last repairs. No human expert has reviewed it.

Many constructions move a group into a nicer family. For the last wall one must know what each of them keeps. "Good" stands for residually finite, sofic or hyperlinear.

| Construction | What it does | Keeps | Does not keep, or does not promise |
|---|---|---|---|
| Quotients of a free product (Olshanskii 1993; Kapovich and Wise 2000) | from one bad group `G` and any hyperbolic group `T` that is not virtually cyclic to a quotient of `T` | failure, in the strongest form: no nontrivial good quotient is left; hyperbolic; torsion-free, if `G` and `T` are | `G` as a subgroup; nothing is said about dimension |
| The same with the filling method of Petrosyan and Sun (the theorem above) | the same, for torsion-free `G` and `T` | the same; also two generators, and the dimension of `G`, if it is at least 2 and `T` is free (in general: the largest of 2 and the two dimensions) | `G` as a subgroup; it does not lower the dimension |
| Embedding in a quotient (Petrosyan and Sun, arXiv:1908.01290) | puts `G` inside a hyperbolic quotient of `T` | `G` as a subgroup, so failure; the dimension | the quotient may have good quotients |
| E. Rips's construction (1982) | from any finitely presented `Gamma` to a hyperbolic group that maps onto it | the map onto `Gamma`; dimension 2 | failure: the new group is always residually finite (Wise; Agol), also if `Gamma` is not hyperlinear |
| Belegradek and Osin (2008), kernel made from a hyperbolic group without nontrivial good quotients | the same | exactly the good quotients of `Gamma` | `Gamma` as a subgroup. The new group is bad because of the kernel, not because of `Gamma`. Nothing is said about dimension; consequence 2 on the page of the theorem above gives the same with control of it, for a torsion-free bad group |
| Closed aspherical manifolds with hyperbolic group (Avramidi, Okun and Schreve, arXiv:2301.06112) | puts a torsion-free `G` into the group of a closed manifold | `G` as a subgroup and as a quotient, so failure; hyperbolic | the dimension grows; other good quotients may appear |
| Closed aspherical 3-pseudomanifolds with hyperbolic group (family 10) | puts a torsion-free `G` with a 2-dimensional model into the group of a 3-manifold with coned tori | `G` as a subgroup and as a quotient, so failure; hyperbolic | the dimension becomes 3; other good quotients may appear |
| Closed aspherical 4-manifolds (next section) | from `Gamma` to a manifold group that maps onto it | exactly the finite quotients of `Gamma`; for another choice also exactly the sofic ones | hyperbolic; `Gamma` as a subgroup |
| Subgroups of finite index | | good and bad, in both directions; hyperbolic | cannot always remove torsion: some hyperbolic groups are not virtually torsion-free |
| Free product with a free group | adds a free quotient | good and bad, in both directions; hyperbolic | "no nontrivial good quotient" |

The table shows a pattern. A construction that puts `G` *inside* the new group carries failure along. A construction that puts the new group *over* `Gamma` does not: a group over a bad group can be good. The first two rows are of a third kind: there `G` is only used to kill all good quotients of `T`. So the groups that are known not to be hyperlinear, none of them hyperbolic, do not help by way of Rips's construction.

What we do not know: whether dimension 2 decides the question for all dimensions, and whether torsion-free groups decide it for all hyperbolic groups. For lifts of torsion-free lattices in family 3 torsion costs nothing: divide the lift by `n` times the centre; these hyperbolic groups, which have torsion, are all hyperlinear exactly if the torsion-free lift is. This follows from a lemma of Thom (`central-quotients-preserve-hyperlinearity`); how far it goes, and where it stops, is in the section "Attempts" on the page of the theorem. But the lift itself is not hyperbolic. With torsion one still has two generators, but without control of the dimension: one of order 2 and one of order 3 are enough (`nonsofic-hyperbolic-question-reduces-to-one-fixed-host`).

## A theorem next to the map: closed manifolds are no better

Hyperbolic groups are as wild as all groups. Is there a world with more geometry in which finite pictures behave? The next candidate is the world of closed manifolds whose universal covering is contractible (*aspherical* manifolds). In dimensions 1, 2 and 3 all their groups are residually finite. In dimension 3 already isolated cone points destroy this (family 10).

> **Theorem** (`fp-groups-as-aspherical-manifold-groups-mod-copies`). For every finitely presented group `Gamma` there is a closed aspherical 4-manifold whose group maps onto `Gamma` and has the same finite quotients and the same finite-dimensional linear representations.

So to know the finite coverings of closed aspherical 4-manifolds is as hard as to know the finite quotients of all finitely presented groups, and no algorithm decides whether such a manifold has a connected finite covering other than itself. The same is true for sofic quotients, given the preprint of Sandhu and Thom. The proof is by an AI agent and was read by another AI agent ("correct"); no human expert has reviewed it.

## Three open problems

1. **The last wall.** Is every hyperbolic group hyperlinear? The proofs of 2026 use ranks or group algebras over finite fields and do not pass to unitary matrices. By `nonhyperlinear-hyperbolic-iff-stable-quotientless` it is enough to find one hyperbolic group that is not residually finite and in which almost-representations are near true ones. By the theorem above two generators are enough in the torsion-free case. Two smaller questions: does dimension 2 decide all dimensions, and do torsion-free groups decide all hyperbolic groups?
2. **The first small one.** Find a hyperbolic group that is not residually finite and has a presentation that fits on one page. Family 8 is the place to look.
3. **Dimension 3, with a metric.** Is there a closed 3-pseudomanifold with a metric of negative curvature, locally CAT(-1), whose group is not residually finite? The theorem in family 10 gives the group but no metric. The section "Attempts" on its page says where a direct construction stops. (The first version of this map asked for a closed 3-pseudomanifold whose group is hyperbolic and not residually finite, and forgot the word "aspherical". Without it the answer follows from Aitchison's theorem; with it the theorem in family 10 is the answer.)

## Who can use this

- *People who test conjectures on hyperbolic groups by computer.* "First number" says what to compute, and the section on algorithms says why a silent search proves nothing.
- *People who work with aspherical manifolds.* Whatever can be read off from finite quotients alone behaves for closed aspherical 4-manifolds as badly as for all finitely presented groups.
- *People in stability and approximation.* Families 6 and 7 are where a question on groups becomes a number.

## What was searched, and what is not claimed

On 2026-12-16 we searched our graph and the web for each family. A second AI agent checked every statement above that names a person or a paper, most of them in the full text; the works of Deligne (1978), Pride (1989), Kapovich and Wise (2000) and Delzant and Gromov were seen only through later papers that quote them. It found six wrong or outdated statements in the first version, which are repaired. "Unknown" and "open" mean that we found no answer. The section on the last wall was added later on the same day. Its table was put together from the papers named in it and from our pages. Family 10 and open problem 3 were rewritten after that, too. Another AI agent then checked the table row by row, and family 10 and open problem 3 against their page, and asked for changes of wording, which are made. The remark on torsion in "The last wall" was added after that. The preprints of 2026 are quoted, not checked. This page says nothing about surface subgroups or free subgroups of hyperbolic groups, or about lattices of higher rank.
