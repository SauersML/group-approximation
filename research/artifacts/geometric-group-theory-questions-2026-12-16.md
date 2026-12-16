# Questions of geometric group theory in print: what is answered, by whom, what we did not touch

16 December 2026. A reading list, not a theorem. It has no proofs.

**What was read.**

- [Be] Mladen Bestvina, *Questions in Geometric Group Theory*, version of July 2004.
  Read in full.
- [Ka] Misha Kapovich, *Problems on boundaries of groups and Kleinian groups*,
  collected at the American Institute of Mathematics in 2005. Problems 1 to 49
  and 67 to 95 read, 50 to 66 only looked at, the end of the list not.
- [Sa] Mark Sapir, *Some group theory problems*, arXiv 0704.2899 (2007). Read in part;
  the printed problems all looked at.
- [FHT] Benson Farb, Chris Hruska and Anne Thomas, *Problems on automorphism groups of
  nonpositively curved polyhedral complexes and their lattices*, arXiv 0803.2484
  (2008). Only most of the printed problems looked at.
- [AIM] *JSJ Decompositions*, problem list of the American Institute of Mathematics,
  aimpl.org/jsjdecomp. Read in full.

**How to read the entries.** Words in quotation marks are the printed words. "Read"
means that we opened the paper at the place that matters. "Abstract" means that we saw
only the abstract. "Excerpt" means that we saw only what a search engine showed.
"Title" means only the title. Answers that the lists print themselves are left out. We
had no citation index, so "no answer found" means only that our web searches found none.

## 1. Answered

**Bestvina's list**

1. **1.12, Whyte.** "Can a finite index subgroup of Γ be isomorphic to a subgroup of Γ
   of infinite index?" Here Γ is one-ended and hyperbolic. Yes, this happens: Emily
   Stark and Daniel Woodhouse, arXiv 1812.07799 (abstract). For a stranger: a group can
   contain a thin copy of one of its thick subgroups, although it never contains a
   smaller copy of itself.
2. **1.15.** "Is every word-hyperbolic group residually finite?" No: OpenAI, *A
   torsion-free hyperbolic group that is not residually finite*, preprint of 23
   September 2026. See `hyperbolic-group-without-finite-quotients`. For a stranger: some
   negatively curved groups cannot be told from the trivial group by looking at finite
   groups.
3. **1.19, Mitra; also [Ka] Problem 67.** "Does the inclusion H → G extend to a
   continuous map between the boundaries" of a hyperbolic group and a hyperbolic
   subgroup? Not always: Owen Baker and Timothy Riley, arXiv 1206.0505 (abstract). For a
   stranger: a subgroup can be so crumpled that its points at infinity have no place in
   the big group.
4. **2.1, Swarup; also [AIM] 1.4.** "In particular, if G is a CAT(0) group and Out(G) is
   infinite, does G admit a Dehn twist of infinite order?" No: Elia Fioravanti, arXiv
   2601.22789, the example based on work of Italiano, Martelli and Migliorini (read). For
   a stranger: a flat or negatively curved group can have infinitely many symmetries
   without a single one that comes from cutting and twisting.
5. **2.7, Wise.** "Does there exist n > 0 such that either the subgroup" of the n-th
   powers of two elements is free or it is abelian? No for CAT(0) groups: Ian Leary and
   Ashot Minasyan, arXiv 1907.03515 (abstract and excerpt). For a stranger: two motions
   can stay entangled, however often each is repeated.
6. **8.3, Ramachandran.** Property (A): "some finite index subgroup of G admits a
   nontrivial action on a simplicial tree". Property (B): "some covering space of X has
   at least two ends". "To what extent are (A) and (B) equivalent?" They are not
   equivalent. Daniel Farley, arXiv 0708.1334 (abstract), shows that Thompson's groups T
   and V have infinitely many ends relative to certain subgroups, and that they fix a
   point whenever they act on a tree. They are infinite and simple, so they have no
   other subgroups of finite index. For a stranger: a space can fall apart at infinity
   in a cover, although its group cannot be cut.
7. **8.6, Talelli.** "Is there a torsion-free group G of infinite cohomological
   dimension such that" the finite dimensions of its subgroups are bounded? Yes: Francesco
   Fournier-Facio and Bin Sun, arXiv 2503.01987 (introduction read). For a stranger: the
   dimension of subgroups can jump from 1 to infinity with nothing in between.

**Kapovich's list and the list on JSJ decompositions**

8. **[Ka] 30, Papasoglu.** "Do these results hold for general finitely generated
   groups?" The results are his theorems on splittings and separating lines for finitely
   presented groups. Two of the three do not: Panos Papasoglu, arXiv 0911.0186 (read),
   with the lamplighter group. For a stranger: a group given by infinitely many rules can
   be cut by a line and still not come apart.
9. **[AIM] 3.2, Papasoglu.** "Is it true that (any subset of) a quasi-ray does not
   separate coarsely the Cayley graph of G?" No, by the same paper and the same group
   (excerpt for this part).
10. **[Ka] 32 and [AIM] 3.5, Kleiner.** "Suppose G is finitely generated and there is a
    sequence of quasicircles that separate its Cayley graph. Is G virtually a surface
    group?" No, by the same paper and the same group (read). For a stranger: large
    circles can cut a space that is nothing like a surface.
11. **[Ka] 33, conjecture of Papasoglu.** If a set whose dimension is smaller by two
    "coarsely separates the Cayley graph, then G splits over some subgroup". Thomas
    Delzant and Panos Papasoglu, arXiv 0807.2932 (abstract and excerpt), have hyperbolic
    groups with a boundary of large dimension that is separated by a Cantor set, and
    these groups do not split. That this refutes the printed form is our reading; we did
    not check the dimension of the separating set in the paper. For a stranger: a small
    cut at infinity need not come from a cut of the group.
12. **[AIM] 1.2, Papasoglu.** "Can G have infinitely many unfolded splittings over
    distinct subgroups isomorphic to" a free group of rank 2? Yes:
    `infinitely-many-unfolded-splittings-over-f2`, read by one AI reader and by no human
    expert. The example is torsion-free, so it also answers the older print, [Be] 7.5: "Is
    there a f.p. torsion-free group G that does not split over a virtually abelian subgroup,
    but has infinitely many splittings" over a free group of rank 2? The older print does
    not ask for unfolded splittings, and then a much easier example is enough.
    For a stranger: a group can be cut
    along free groups in infinitely many ways that cross each other.

**Sapir's list**

13. **Guba and Sapir.** "Is there a hyperbolic non-free diagram group?" No: Anthony
    Genevois, arXiv 1505.02053 (abstract). For a stranger: among the groups made of
    planar pictures, the negatively curved ones are only the simplest.
14. **Thompson and Geoghegan.** "Is F amenable?" No: OpenAI, *Thompson's group F is
    nonamenable*, preprint of 23 September 2026 (title). For a stranger: the best known
    borderline group lies on the wild side.
15. **Benjamini and Schramm.** Are the two critical values of percolation different for
    "every Cayley graph of a non-amenable group"? Yes: OpenAI, *Nonuniqueness of
    percolation on nonamenable quasi-transitive graphs*, preprint of 24 September 2026
    (title). For a stranger: on such a graph there is a phase with infinitely many
    infinite clusters.
16. **Benjamini and Schramm.** If "G has growth function faster than linear", is the
    critical value smaller than 1? Yes: Hugo Duminil-Copin, Subhajit Goswami, Aran
    Raoufi, Franco Severo and Ariel Yadin, arXiv 1806.07733 (abstract). For a stranger:
    every such graph has a real phase transition.
17. **Benjamini.** "Is it true that every scale invariant finitely generated group is
    virtually nilpotent?" No: Volodymyr Nekrashevych and Gábor Pete, arXiv 0811.0220
    (abstract). Stronger forms stay open there. For a stranger: a group can contain
    smaller copies of itself all the way down without being almost commutative.

**The list of Farb, Hruska and Thomas**

18. **Conjecture on nonuniform lattices**, "where X is a locally finite polyhedral
    complex", that they are "not finitely presentable". True in dimension two: Giovanni
    Gandini, arXiv 1112.3621 (abstract). We did not look at higher dimensions. For a
    stranger: symmetry groups of such spaces with an infinitely long, thin quotient need
    infinitely many rules.

**Added later**

41. **[Sa], "can be probably attributed to Gromov".** "Is there a finitely presented group
    with continuum asymptotic cones (assuming CH)?" Yes, and CH is not needed:
    `finitely-presented-group-with-continuum-many-cones`, and a stronger form in
    `one-group-shows-all-profinite-abelian-groups`, both read by one AI reader and by no
    human expert. For a stranger: one group with finitely many rules can look, from
    infinitely far away, like as many different spaces as there are real numbers.

## 2. We searched and found no full answer

19. **[Be] 1.10, Canary.** "Suppose that for all g ∈ G there is n > 0 such that" the n-th
    power of g lies in H. "Does it follow that H has finite index in G?" One search.
20. **[Be] 2.11, Swenson; also [Ka] 24.** "If the action is cocompact, can G contain an
    infinite torsion subgroup?" Partial answers: not on 2-dimensional complexes under mild
    hypotheses, Sergey Norin, Damian Osajda and Piotr Przytycki, arXiv 1902.02457
    (abstract). One search.
21. **[Be] 7.2, Swarup; also [AIM] 2.1 and 2.2.** Does the process of splitting again and
    again always end? "For hyperbolic groups (and for CAT(0) groups) this process always
    terminates." Partial answer: Larsen Louder and Nicholas Touikan, arXiv 1302.5451
    (abstract), for hyperbolic groups that are virtually without 2-torsion.
22. **[Be] 7.5, Papasoglu.** Now answered, see entry 12.
23. **[Be] 11.6, Bridson.** Is the product of G with the integers quasi-isometric to G
    for "Thompson's group? Any f.g. group?" The second part is answered with yes in
    `fg-group-bilipschitz-to-its-product-with-integers`. One AI reader read a first draft
    and gave a shorter proof, which is the one printed; no human expert has read it. The
    first part, on Thompson's group F, stays open there.
24. **[Ka] 17, Ruane.** "That is, does local connectedness imply uniqueness of the
    boundary (in the 1-ended case) for CAT(0) groups?" One search.
25. **[Ka] 18, Wise.** "Suppose that G is a CAT (0) group which does not split over a
    small subgroup." Is its boundary unique? One search.
26. **[AIM] 2.5.** Does an infinite sequence of splittings over smaller and smaller
    slender groups have a limit splitting, if the group is only finitely generated? One
    search. The printed inclusion of the edge groups seems to point the wrong way.
27. **[FHT], Haglund.** "Find a nonpositively curved complex of groups" that is "not
    finitely covered by a simple complex of groups". This sentence follows from older
    examples of Wise and Bridson. The last question of the problem is answered in
    `cat0-group-that-is-never-a-simple-complex-of-groups`, read by AI agents and by no
    human expert. The negatively curved case with a compact quotient stays open there.
28. **Papasoglu, last page of arXiv 0911.0186.** "Assume that no subset of asymptotic
    dimension" zero coarsely separates the Cayley graph. "Is it true that no
    half-quasi-line coarsely separates" it? Two searches.

## 3. We do not continue this

29. **[Be] 1.16 and 1.17, Wise.** What we have is in
    `bounded-direct-power-rank-needs-separated-tuples` and
    `wise-and-wiegold-direct-power-predictions-clash`. We do not continue this.
30. **[Be] 7.3 and [AIM] 2.3, Sageev.** We do not continue this.
31. **[Ka] 4 and 10.** We do not continue this.

## 4. Read, not searched and not touched

32. **[Be] 1.11, Whyte.** "Can every infinite index subgroup be free?"
33. **[Be] 3.3, Cornick.** If a finitely generated group has homological dimension 1, "is
    G free?"
34. **[Be] 8.2, Shalen.** "If a finitely presented group G acts nontrivially (i.e. without
    global fixed points) on an R-tree, does it act nontrivially on a simplicial tree?"
35. **[Be] 13.1, Whyte.** "Is there a uniform bound to the betti numbers of finite covers
    of K?" Here the fundamental group of K is amenable.
36. **[Ka] 19, Wise.** "Is the boundary well-defined for groups acting geometrically on
    CAT (0)-cube complexes?"
37. **[Ka] 29, Whyte.** "Does every CAT(0) group have finite asymptotic dimension?"
38. **[Sa].** Asymptotic cones. Now answered, see entry 41.
39. **[Sa], Brin.** "Is it true that every subgroup of F either contains a copy of F or is
    elementary amenable."
40. **[AIM] 3.1, Papasoglu.** For a hyperbolic group whose boundary "is not separated by a
    Cantor set": "Is it true that" the boundary "is not separated by a simple path?"

The words "not touched" are meant literally: some of these may have been answered long
ago.

## How this page was checked

A small program compared every quotation with the texts of the lists, letter by letter,
without spaces, digits and formulas. No second reader has seen the page. The one-line
explanations for a stranger are ours and simplify.
