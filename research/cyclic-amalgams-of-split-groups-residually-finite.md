---
rg: 2
id: cyclic-amalgams-of-split-groups-residually-finite
kind: claim
title: The Kassabov--Kuperberg--Riley theorem on cyclic amalgams holds with "residually finite", "residually finite-p" and "residually amenable" in place of "residually solvable", and fails with "residually nilpotent"
distinct_from:
  long-cyclic-amalgams-are-sofic: that needs only a one-sided retraction and at least five groups, and gives soficity; this needs a homomorphism onto both glued subgroups, allows four groups, and gives residual properties.
  pbh-class-closed-under-common-retract-amalgams: that is about embeddings into finitely presented simple groups; this is about residual properties.
---
Let `C` be one of the following classes: finite groups; finite `p`-groups for a fixed prime `p`; solvable groups; amenable
groups. A group is *residually `C`* if each nontrivial element survives in a quotient that belongs to `C`.

**Theorem 1.** Let `k >= 4`. For `i` in `Z/k` let `G_i` be a residually `C` group with subgroups `A_i`, `B_i` and a
homomorphism `pi_i : G_i -> A_i x B_i` with `pi_i(a) = (a,1)` for `a` in `A_i` and `pi_i(b) = (1,b)` for `b` in `B_i`. Let
`phi_i : B_i -> A_(i+1)` be isomorphisms. Then the cyclic amalgam

`Gamma = (G_1 * ... * G_k) / << b^(-1) phi_i(b) : i in Z/k, b in B_i >>`

is residually `C`, and every `G_i` embeds in it.

**Corollary 2.** Let `G`, `A`, `B`, `phi : B -> A` be as in Theorem 1.1 of Kassabov, Kuperberg and Riley (arXiv:1712.07191), that is,
there is a homomorphism `pi : G -> A x B` extending the two inclusions, and let `k >= 4`. In their notation, if `G` is residually
finite, then `Hig_k(G,phi)` and its subgroup `Hbar_k(G,phi)` of index `k` are residually finite. If `G` is residually amenable, both are
residually amenable, hence sofic. If `G` is residually a finite `p`-group, so is `Hbar_k(G,phi)`, and so is `Hig_k(G,phi)` if `k` is
a power of `p`.

**Proposition 3.** "Residually nilpotent" is not inherited. Let `G = Z x Z x Z/6` with `A`, `B` the first two factors and `phi`
an isomorphism. Then `G` is abelian and `pi` exists, but for every `k >= 4` neither `Hbar_k(G,phi)` nor `Hig_k(G,phi)` is residually
nilpotent.

**What this answers.** After the proof of Theorem 1.1 (Section 4, page 10 of the arXiv version; the paper appeared in J. Comb. Algebra 3 (2019), 41--70) Kassabov, Kuperberg and Riley write
that the theorem "may also hold when 'residually solvable' is replaced with 'residually nilpotent' or 'residually finite'; however, our proof would need further ideas ...". So it does for "residually finite", and
does not for "residually nilpotent"; a replacement that works for `Hbar_k` is "residually a finite `p`-group" for one fixed prime `p`; for `Hig_k` it works exactly when `k` is a power of `p`, since `t` has order `k`. The obstruction in Proposition 3 is torsion of two coprime orders. For `Hbar_k`, but not for `Hig_k`, "residually torsion-free nilpotent"
also works: Theorem 6.3 of Leoni, Martínez Pérez and Weigel, arXiv:2606.27528, can take the place of Lemma 1 of the proof.

**The hypothesis on `pi_i` matters.** Allenby and Tang (1989) and Allenby (1994), cited below, give cyclic amalgams of four finitely generated nilpotent groups along cyclic subgroups with trivial intersections that are not
residually finite, and one of four groups `Z^2` that is not residually a finite `p`-group for any `p`. In these examples no `pi_i` exists.

**Known before.** Cyclic amalgams are called *polygonal products* in the literature. Residual finiteness was known for finitely generated abelian `G_i` (Kim, Bull. Austral. Math.
Soc. 45 (1992), 453--462; before that Allenby and Tang, Canad. Math. Bull. 32 (1989), 11--17, for four free abelian groups and cyclic edge groups) and for some finitely generated torsion-free nilpotent `G_i` with `k = 4` (Kim and Tang, Canad. Math. Bull. 35 (1992), 390--399, as quoted by Allenby, Canad. Math. Bull. 37 (1994), 433--436). This includes `Hbar_k(Z^2)`, and
`Hbar_4` of the Heisenberg group. We have not seen Kim and Tang, *Polygonal products which are residually finite p-groups* (1993), which may contain part of the statement for `p`-groups. The main tool, that an amalgam over a common retract
inherits these properties, is also known: Boler and Evans, Proc. Amer. Math. Soc. 37 (1973), 50--52, for residual finiteness; Tumanova (Model. Anal. Inform. Sist. 20:1 (2013), 133--137; Siberian Math. J. 60 (2019), 699--708; abstracts seen) for root classes, which include
the finite, the finite `p`- and the solvable groups. Amenable groups are not a root class; that case is proved here. The proof is self-contained.

**Literature check.** On 2026-12-15 we looked at this graph, the papers citing arXiv:1712.07191, and the web, and found no paper that states Theorem 1 under the hypothesis on `pi_i`.
