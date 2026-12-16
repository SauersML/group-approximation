VERDICT: correct
REVIEWER: ga-trees-ref-4
PROVER: ga-trees

Files read in full: `amenable-modulo-kernels-tree-lattices-are-sofic.md` and its `-proof.md` (md5 874a0533...). The statement file changed while I was reviewing: only the `distinct_from` line on Radu's lattice is different. I read both versions; this review is of
the later one (md5 de8c04cc...). Elek--Szabo, Theorem 1, was taken as given.

The verdict is for items 1 to 3 and their proof. The side remarks are true as far as I can check, but two of them need repair (flaws 1 and 2).

## Items 1 to 3

**Item 1.**
- `L_1`, `L_2` are kernels of the two projections and meet trivially, so they commute and the product is direct and normal.
- *Discreteness.* The stabilizer of `(t,x)` in `Aut(T_1) x Aut(T_2)` is compact because the trees are locally finite. A discrete subgroup of a Hausdorff group is closed, so its intersection with a compact subgroup is finite.
- *Stabilizers.* An element of `L_1` fixes every `x`, so if it fixes `t` it fixes `(t,x)`. So `L_1` has finite vertex stabilizers on `T_1`. After subdivision the stabilizer of a midpoint has a subgroup of index at most 2 that fixes a vertex, so it is finite.
- *Finitely generated `H`.* `hF` and `hsF` share the vertex `hst`, so the union of the translates of `F` is connected. It is `H`-invariant with finite quotient. So `H` is the fundamental group of a finite graph of finite groups, hence virtually free, hence
  residually finite and sofic. If all generators fix `t`, then `F` is one point and `H` is finite, which is fine.
- Directed unions and direct products are covered by the quoted theorem.

**Item 2.** Immediate.

**Item 3.**
- A cocompact action on a locally finite complex has finitely many orbits of vertices. If `(t,x)` and `(t',x)` are in one `Gamma`-orbit, the element that maps one to the other fixes `x`. So `Gamma_x` has finitely many orbits on `V(T_1)`, with finite stabilizers.
- *Non-amenability.* `Gamma_x` is finitely generated, quasi-isometric to `T_1`, and virtually free. `T_1` has infinitely many ends, so a free subgroup of finite index has rank at least 2. So `Gamma` is not amenable.
- So `L_1 x L_2` is not trivial. `L_1 != 1` makes the projection to `Aut(T_2)` non-injective, and `L_2 != 1` the one to `Aut(T_1)`. The proof has them in the right order.
- The hypotheses of item 2 of the import (discrete, cocompact, infinitely many ends, no vertex of degree 1, both projections non-discrete) are all assumed in item 3.

## The closing paragraphs

**2607.14856, Theorem 6.1 (version 1, opened; Sections 4 to 6 read).** The claim is right.
- The proof there defines `phi : Lambda_B -> Lambda_{S1,S2} <= K x| K^*` with `K = F(t)`.
- It shows that `ker phi = Pi_1 x Pi_2`, the product of the fundamental groups of the two Diestel--Leader graphs, and that `Pi_1 x {e}` and `{e} x Pi_2` are the kernels of the actions on `T_2` and `T_1`. So the quotient by the two kernels is
  `Lambda_{S1,S2}`, a subgroup of the affine group of a global function field, and it is metabelian.
- I checked the defining relations in `K x| K^*` by hand (the coefficients of `x` and `y` agree) and by script over `F_7`, for all pairwise distinct `a,b,c,d` and all `x,y`.
- Irreducibility follows from Proposition 5.5(ii). A text search of the paper finds no occurrence of "sofic".

**Radu's lattice.** The conclusion, that the criterion gives nothing for it, is right. The stated reason is incomplete (flaw 1). I verified the conclusion separately for `Gamma_{3,3}` of 1709.05949, Proposition 4.8 (six involutions `a,b,c,x,y,z`):
- *Representation.* The matrices of `radu-horizontal-tree-group-is-linear` respect all twelve relators, by exact arithmetic in `Q[m,s]`. They act on the tree of `PGL_2(Q_2)`: `x,y,z` fix the standard vertex `v_0`, and `a,b,c` send it to its three
  neighbours. So this tree is `T_A`, and the kernel of the representation is the kernel `L_2` of the action on `T_A`.
- *The other kernel is trivial.* `L_1` is discrete and is normalized by the relatively compact image of `<x,y,z>`. So each `l` in `L_1` commutes with a power of `xy` and with a power of `z(xy)z`. Both have infinite order, because the root `r` of
  `2r^2 + r - 2 = 0` that is the sum of the eigenvalue ratio of `xy` and its inverse is not an algebraic integer. Their fixed point pairs on the projective line are `u^2 = m` and `u^2 = 1/m`, which are disjoint because `v_2(m) = 1`. So `l` fixes four
  points and is trivial.
- *Conclusion.* `Gamma/(L_1 x L_2) = Gamma/L_2` contains a copy of `<a,b,c> = C_2 * C_2 * C_2`, which acts freely on the vertices of `T_A`. So it is not amenable.

I did not verify that the quotient is an arithmetic lattice.

**Virtually simple lattices.** The claim is true for irreducible cocompact lattices and trees without vertices of degree 1. The simple subgroup `S` of finite index is normal. If `S <= L_1`, the projection to `Aut(T_2)` is finite, hence discrete, a contradiction. So
`L_1` meets `S` trivially and is finite. A finite normal subgroup fixes a point of `T_1`, its fixed subtree is `Gamma`-invariant, and the action is minimal, so `L_1 = 1`. The same holds for `L_2`.

## Flaws

1. **The reason given for Radu's lattice skips a step.** The criterion needs the quotient by *both* kernels. The line says that the quotient by *one* kernel is an irreducible arithmetic lattice and concludes "so". That alone does not do it: if the other kernel had
   finite index in that quotient, the full quotient would be finite, hence amenable. What is missing is that the other kernel is trivial (item 5 of `radu-horizontal-tree-group-is-linear`, or the argument above). Also, both Radu nodes are marked "unreviewed" in the
   graph, and the line does not say so. Suggested wording: "one kernel is trivial and the quotient by the other contains `C_2 * C_2 * C_2`".
2. **Scope of "Every irreducible lattice covered by item 2 is not residually finite, by item 3".** Item 2 is for all discrete subgroups; item 3 is for cocompact ones on trees with infinitely many ends and no vertex of degree 1. The sentence is true if
   "irreducible" is used as in `caprace-tree-lattice-reducibility-and-rf`, where cocompactness and "no vertex of degree 1" are part of the definition. Infinitely many ends then follow, because otherwise a factor is a line or a point and has a discrete
   automorphism group. For lattices that are not cocompact nothing is proved. Insert "cocompact".
3. "Virtually simple lattices are not covered: there both kernels are trivial" is stated without a reason. It needs the short argument above.
4. Theorem 6.1 itself does not say that the lattices are irreducible; this comes from Proposition 5.5(ii). "Published description" refers to an arXiv preprint (version 1, 16 July 2026).
5. In item 3, "finitely generated and quasi-isometric to `T_1`" is used without naming the Svarc--Milnor lemma. This is standard.

## Weakest point

For the mathematics it is item 3, because it depends on the imported Proposition 4.17. For the text it is the line on Radu's lattice.
