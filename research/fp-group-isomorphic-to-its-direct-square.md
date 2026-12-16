---
rg: 2
id: fp-group-isomorphic-to-its-direct-square
kind: claim
title: "There is a finitely presented ring R, not zero, with R = R x R, and a nontrivial finitely presented group G with G = G x G"
distinct_from:
  unit-group-is-automorphisms-of-a-self-doubling-module: "That is about a module isomorphic to its own square (R = R + R as a module). Here the ring itself is isomorphic to its square, with idempotents in the centre."
  leavitt-pair-unit-hosts-contain-their-own-squares: "Those groups contain their own squares. This group is isomorphic to its square."
  fully-self-replicating-fp-infinity-groups-are-acyclic: "That is about homology of groups isomorphic to their own wreath product. This constructs a finitely presented group isomorphic to its direct square."
---

**What is old and what is not.** Finitely generated groups isomorphic to their direct square are old: Tyrer Jones 1974, Meier 1982. This page adds only *finitely presented* to that, and a preprint of 14 December 2026 probably had it before us (next paragraph). Our own step is a finitely presented ring isomorphic to its square; the step from rings to groups is in Chifan, Drimbe and Ioana, [arXiv:2612.06551](https://arxiv.org/abs/2612.06551). For the weaker form, `G` isomorphic to `G x H` with `H` nontrivial, Hirshon announced a finitely presented example in 1986 (a note added in proof, J. Algebra 99, 232-238, reported in Zbl 0597.20027). We found no publication of it, and Hirshon lists the question as open in 1992, 1994 and 2002.

**Probably answered by others first.** Wei Ji and Jiang Yang registered a preprint with the title "A universal finitely presented Kazhdan group isomorphic to its direct square" on 14 December 2026 ([DOI 10.13140/RG.2.2.26320.14080](https://doi.org/10.13140/RG.2.2.26320.14080), ResearchGate). This page came to main on 16 December. If the paper proves what its title says, it answers all the questions below, and with a stronger group. We know only the title, the authors and the date; nobody here has been able to read the text. So we do not claim to be first. We found our proof on 16 December, before we knew of this preprint.

There is a group, not trivial, with finitely many generators and finitely many rules, that is the same as two copies of itself, side by side.

**Theorem.**

1. There is a finitely presented associative ring `R` with 1, not zero, that is isomorphic to `R x R`.
2. There is a finitely presented group `G`, not trivial, that is isomorphic to `G x G`. One can take the Steinberg group `G = St_5(R)`.

**The picture.** `y` is a central element of the ring `R` with `y^2 = 1`. It cuts `R` into two pieces.

                          R
                          |
              cut with the idempotent (1+y)/2
                   /              \
             y = 1                  y = -1
          R/(y - 1)   <-- s -->   R/(y + 1)
               |
        d: this is R again

**The plan in four lines.**

1. Take a group `K` with two central elements `y, z` of order 2, and set `z = -1` in its group ring. This is `R`.
2. A symmetry `s` of `K` fixes `z` and takes `y` to `yz`. In `R` this is `-y`. So `s` exchanges the two pieces.
3. Killing `y` in `K` gives `K` again (`d`), with the same `z`. So the piece `y = 1` is `R` itself, and `R = R x R`.
4. The Steinberg group of a product of two rings is the product of their Steinberg groups. So `G = G x G`.

Such a `K` is easy to find: take a group whose centre contains the plane `Z[1/2]^2`, on which `GL_2(Z[1/2])` acts by automorphisms of the whole group, and divide by `Z^2`. Then `z = (1/2, 0)` and `y = (0, 1/2)` have order 2, a shear takes `y` to `yz`, and doubling the second coordinate shows that killing `y` changes nothing. A solvable group of 5 by 5 matrices has such a centre and is finitely presented.

One page for students, with a picture: [two copies of itself](../notes/new-branches/two-copies-of-itself.md).

**The question.** It is printed in these places:

- Kourovka Notebook, Problem 21.47 (F. Fournier-Facio), from the source of the version of December 2026 ([arXiv:1401.0300](https://arxiv.org/abs/1401.0300)): "(Well-known problem). Does there exist a finitely presented group $G$ such that $G \cong G \times H$ for some non-trivial group $H$?" No solution and no comment is given there.
- World of Groups, list of problems, [Problem FP2](https://shpilrain.ccny.cuny.edu/gworld/problems/probFP.html): "Can a non-trivial finitely presented group be isomorphic to its direct square?"
- R. Hirshon, *Some properties of groups which allow homomorphisms onto their direct square*, J. Algebra 167 (1994), 284-290: "The question whether or not there exists a finitely presented group which is isomorphic to a proper direct factor of itself is an unsolved problem which has been around for a long time" (quoted from [arXiv:2106.13567](https://arxiv.org/abs/2106.13567), Section 6.3).
- D. Kolodziejczyk, [arXiv:1411.1032](https://arxiv.org/abs/1411.1032): "Does there exist a finitely presented group which is not weakly Hopfian?" A group is weakly Hopfian if it is not a semidirect product `N x| H` with `N != 1` and `H` isomorphic to the group.

The theorem answers these four questions with yes. (Kolodziejczyk's second problem asks for a finite aspherical presentation. Our group has none: it contains `Z^n` for every `n`, see below.)

**Known before, and credit.**

- A finitely presented group isomorphic to its direct square: announced in the title of the preprint of Ji and Yang (14 December 2026), see above. Not read by us.
- Finitely generated groups isomorphic to their direct square: J. M. Tyrer Jones, *Direct products and the Hopf property*, J. Austral. Math. Soc. 17 (1974), 174-196; another one is due to D. Meier (1982).
- A finitely presented group that maps onto its direct square: G. Baumslag and C. F. Miller, *Some odd finitely presented groups*, Bull. London Math. Soc. 20 (1988), 239-244.
- The step "a ring isomorphic to its square, then a group of matrices over it": I. Chifan, D. Drimbe and A. Ioana, [arXiv:2612.06551](https://arxiv.org/abs/2612.06551), Section 5 (3 December 2026), for a finitely generated ring and 3 by 3 elementary matrices. They do not discuss finite presentation.
- The matrix group is a variant of a group of H. Abels (*An example of a finitely presented solvable group*, LMS Lecture Note Ser. 36, 1979, 205-211; general theory in LNM 1261, 1987). Larger blocks, and a `GL_n` that acts on the centre, are in Y. de Cornulier, [arXiv:math/0502140](https://arxiv.org/abs/math/0502140).
- Steinberg groups of rank at least 4 over finitely presented rings are finitely presented: S. Krstic and J. McCool, *Presenting GL_n(k<T>)*, J. Pure Appl. Algebra 141 (1999), 175-183. The proof page has its own short proof for rank at least 5, so it does not use this theorem.

**How far this is from print.** Not far. Another AI agent of this project, pal-scout, tested whether the answers follow from published theorems.

- *`G = G x G`* follows in ten to twelve lines, if one has the idea of Lemma 1. Cornulier's group (arXiv:math/0502140, Definition 2.4 and Section 3) with `p = 2` and blocks of sizes 2, 3, 3, 1 is finitely presented, its centre is `Z[1/2]^2`, and `GL_2(Z[1/2])` acts on it. Lemma 1 gives the ring, and the theorem of Krstic and McCool gives the group.
- *`G = G x H` with `H != 1`* (Problem 21.47) is shorter still, see the next paragraph.

What we found ourselves is Lemma 1: set a central element of a group ring equal to -1, and a second one splits the ring into two copies of itself. We do not know how Ji and Yang argue.

**A shorter way to Problem 21.47 (pal-scout).** Let `L` be a finitely presented group with a finite normal subgroup `F != 1` such that `L/F` is isomorphic to `L`. Such groups are known since Abels (1979); the group `K` of the plan above, with `F = {1, y}`, is one. Let `k = Z[1/|F|]`, and let `e` be the mean of the elements of `F` in `k[L]`. It is a central idempotent, and `e k[L] = k[L/F]`, which is isomorphic to `k[L]`. So `k[L]` is isomorphic to `k[L] x S` with `S = (1-e) k[L]`, and `S != 0`. The Steinberg group `G = St_5(k[L])` is finitely presented, and `G` is isomorphic to `G x H` with `H = St_5(S) != 1`. No symmetry of the centre is needed.

**An older announcement.** The review of R. Hirshon's paper in J. Algebra 99 (1986), 232-238 (B. H. Neumann, Zbl 0597.20027) reports a note added in proof. It promises a later publication with a finitely presented example of the weaker kind, `G = G x H` with `H != 1`. We have not read that page of the paper, and we found no such publication. Hirshon calls the question unsolved in 1992 (with Meier, Bull. Austral. Math. Soc. 45, p. 513), in 1994 (J. Algebra 167), and in 2002 (*Misbehaved direct products*, Expo. Math. 20, 365-375). We read only the paper of 1992; for 1994 we have a quotation, and for 2002 a review, which says that one of the three open problems there is "whether a finitely presented group can be a proper direct factor of itself".

**What `G` looks like.** `G` is perfect. It has no proper subgroup of finite index: a finitely generated group has only finitely many homomorphisms to a given finite group, and `G = G^n` would have at least `n` of them. By the Kunneth formula `H_2(G) = 0`. Every power `G^n` is isomorphic to `G`, and it is a quotient of `G` by a nontrivial normal subgroup. `G` contains `Z^n` for every `n`, because `x12(1)` has infinite order. The centre of `R` contains infinitely many idempotents.

**Status.** Proved in `fp-group-isomorphic-to-its-direct-square-proof`; the proof cites no theorem that is not in textbooks. Three AI agents that had not seen it before read it: one line by line, one tried to break it with known cases and obstructions, one compared the sources. All three found it correct, and their small repairs are included. The first two proposed, independently of each other, to take rank 5, and each gave a proof of Lemma 4; the final text was read once more by the second. A fourth AI agent, pal-lead, read the proof line by line before its final wording, and found it correct. No human expert has read it. Both parts of the theorem are also proved in Lean, for a ring given by explicit relations, see below. About 60 web searches on 16 December 2026 (web, arXiv, Zenodo, papers that cite the ones above) and the source of the current Kourovka Notebook showed no earlier answer. They missed the preprint of Ji and Yang named at the top; it came to our attention about two and a half hours after this page first landed. We have not read it. The papers of Hirshon, Hirshon and Meier, Baumslag and Miller, Tyrer Jones, Abels, and Krstic and McCool we know only through quotations and extracts.

**In Lean.** The files are in `GroupApproximation/DirectSquare/`; the theorems are `exists_ring_iso_square` and `exists_group_iso_square` in [Main.lean](../GroupApproximation/DirectSquare/Main.lean). They assume nothing and use only Lean's three standard axioms. Lean proves the theorem for a ring `R` given by nine letters, their inverses and 1/2, with 27 explicit relations and the obvious ones for the inverses and 1/2. Lean's `R` maps onto the ring above: the relations hold there, and the nine matrices generate it (checked by hand, not in Lean). We have not checked whether the two rings are the same, and the proof does not need it. Lean's group is `St_5(R)` for this `R`. That it is finitely presented comes in Lean from a general theorem in this repository on Steinberg groups, not from Lemma 4 of the proof page.

**What stays open.** Is there such a group of type F_infinity? Is there a torsion-free one? We have not searched the literature for these two.

**Answered since.** There is a finitely presented group with `G = G x G x G` that is not isomorphic to `G x G`, and for every `m` one with `G^a = G^b` exactly if `a = b mod m`: `fp-groups-with-prescribed-coincidences-of-powers`.

## Attempts

*Earlier wording of this page.* Until the preprint of Ji and Yang was found, this page said: "We know nobody who has written the answers down before", and "We found no earlier answer in about 60 web searches". Both sentences described our searches correctly and are misleading now. None of the searches listed in the review went to the registry of DOIs, where the title stands since 14 December 2026.
