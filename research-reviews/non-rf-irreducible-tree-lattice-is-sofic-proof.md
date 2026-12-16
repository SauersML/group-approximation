VERDICT: correct
REVIEWER: ga-trees-ref-3
PROVER: ga-trees

Reviewed: `non-rf-irreducible-tree-lattice-is-sofic` with its proof. `matrix-type-bmw-lattices-are-sofic` was taken as given, as instructed. The two imports are
reviewed in `rev-caprace-wesolek.md` and `rev-caprace-vast.md`. All four items follow. The flaws below are of wording and attribution; none changes a step.

## What I rederived

**Presentation.** `c x + d(y,z) = (x,x) + (y,y+z) = (x+y, x+y+z)` and `a x + b(y,z) = x+z`, so the relation is `x . (x+y,x+y+z) = (y,z) . (x+z)`, as stated. The same data
are in the introduction of Caprace--Vast, after Theorem 1.5: `a(x)=x, b(y,z)=z, c(x)=(x,x), d(y,z)=(y,y+z)`.

**Bijectivity.** `a = id`; `d^{-1}(y,z) = (y,z-y)`; if `(x+z,x+y,x+y+z)=0`, the difference of the last two coordinates gives `z=0`, then `x=0`, then `y=0`. I also checked the four corner maps
of the square complex, (bottom,left), (bottom,right), (top,left), (top,right), by listing all squares for `q = 2,3,4,5`: all bijective.

**Determinant.** Columns are images of basis vectors, rows are coordinates, block order `V_1` then `V_2`, which is the convention of the source. Rows: `(1-x,0,x)`, `(y,1-y,0)`, `(y,-y,1-y)`.
Expansion along the first row: `(1-x)(1-y)^2 + x(-y^2 - y(1-y)) = (1-x)(1-y)^2 - xy`. `det(1-dy) = (1-y)^2`. The difference is `-xy`, not zero over any field. The result does not depend on
convention: changing the sign of both off-diagonal blocks is conjugation by `diag(1,-1)`, and the row convention is the transpose. Confirmed numerically with both signs.

**Item 2 without the import.** The polynomial is `(1-y)^2 - x(1-y+y^2)`. The two coefficients are coprime (at `y=1` the second is 1), so it is irreducible, and its function field is
`K = F_q(y)` with `x = (1-y)^2/(1-y+y^2)`. Put `phi_1(u) = -(1-y)^2 u` and `phi_2(v,w) = xy v + x(1-y) w`. Then `u -> (phi_1(u), y)`, `(v,w) -> (phi_2(v,w), x)` respects the relations
in the affine group `K x| K^*` (checked by hand and with exact arithmetic). The generators `1` in `V_1` and `0` in `V_2` go to affine maps with different fixed points and multipliers `y`, `x`
of infinite order, so no positive powers of them commute. If a projection were discrete, both would be (Burger--Mozes, Proposition 1.2). A generator in `V_1` fixes a vertex of `T_2` and one in `V_2`
fixes a vertex of `T_1`, so suitable powers would act trivially on `T_2` and on `T_1`, and would commute: contradiction. So item 2 holds even without Theorem 1.5.

**Local action.** With (SQ): bottom `v_1`, left `v_2`, top `a v_1 + b v_2`, right `c v_1 + d v_2`; bottom-then-right equals left-then-top is the defining relation.
- Outgoing `e` at `t`: `{t} x (x->x')` is the left side, so the label changes by `+ b v_2 = z`.
- Incoming `e` at `t`: it is the right side, `u = d^{-1}(v_2 - c l)`, and the new label is `(a - b d^{-1} c) l + b d^{-1} v_2 = l + (z - y)`, because `d^{-1}(l,l) = (l,0)`.

Both shifts were confirmed on all squares for `q = 2,3,4,5`. The deduction `l_x(ge) = l_{gx}(ge) + const = l_x(e) + const` is right: `g` preserves labels and directions, and the constant depends only on
`x`, `gx`, `t` and the direction. So the local action at each vertex of `T_1` lies in `F_q x F_q`, acting by translations on the two halves of the edge set.

**Hypotheses of Corollary 6.4** (`T = T_1`, `H = Aut(T_2)`).
- `T_1` is regular of degree `2q >= 4`: locally finite, leafless, `Aut(T_1)` vertex-transitive.
- `H` is totally disconnected, locally compact and compactly generated: as the proof says.
- Trivial amenable radical: Proposition 2.3 of Caprace--Wesolek (credited there to Tits), same number in the arXiv and the journal version. It needs more than two ends, a minimal action and no fixed end; all hold for
  `Aut(T_2)`, degree `2q^2 >= 8`.
- Cocompact lattice: free action on vertices gives faithfulness and discreteness; transitivity gives cocompactness.
- Non-discrete projection to `H`: item 2.
- Condition (1): `E(v)` is the set of oriented edges with origin `v`. Each half of `E(v)` has `q >= 2` elements, and an element that fixes one edge of a half fixes the half.

**Item 3, partial independent check.** The key fact in the source's argument is that the projection to `Aut(T_2)` is not injective. Directly: let `Z` be the component of an edge `e` in the part of `T_1` between
two consecutive heights. `Z` is an infinite `q`-regular tree. By the local action, `L = Gamma_e` fixes `Z` pointwise, so it is normal in the stabilizer `Gamma_Z`, and it acts on `T_2` freely with finitely many orbits.
Fix a vertex `x` of `T_2`. The group `P` of elements of `Gamma_Z` that fix `x` is infinite. It normalizes the finitely generated group `L` and preserves the displacements `d(x,sx)`, so a finite-index subgroup of `P` centralizes `L`,
hence fixes the orbit `Lx`, hence acts trivially on `T_2`. So the kernel is not trivial, as the source needs.

**Torsion-freeness.** The argument is right: a finite-order element fixes a point, preserves its open cell, preserves the factors and the edge directions, so it fixes the vertices of the cell, and the action on vertices is free.
It also follows from Caprace, arXiv:1709.05949, Proposition 4.2(ii): no involutive generators and `|R_4| = mn` (here `q . q^2 = q^3`).

**Count.** `q = 2`: `2 + 4 = 6` generators, `2 . 4 = 8` relations, degrees 4 and 8. Right.

**Map onto `Z^2`; not virtually simple.** `V_1 -> (1,0)`, `V_2 -> (0,1)` respects the relations. A finite-index simple subgroup would be infinite and non-abelian, so it would die in `Z^2`, and the image would be finite. Right.

## Context paragraph, sources opened

- *Cornulier.* After Proposition 8 he lists "Burger-Mozes' groups [BM], which are amalgams of free groups" and says "it is unknown if they are sofic". The file reports this correctly.
- *Gelander, arXiv:2610.08581v2, Section 7.* The sentence is footnote 1: "While we prove the conjecture for certain lattices in Aut(T), we do not know how to deal with lattices in Aut(T_2r) x Aut(T_2s)." See flaw 2.
- *The search claim.* Two searches of mine (public terms) also found no soficity proof for such a lattice. That is weak evidence, not proof of absence.

## Flaws

1. **Condition (1) is paraphrased too weakly.** The italic sentence says that each `g` that fixes `e` fixes another edge; there the other edge could depend on `g`. The source asks for one edge `f` fixed by the whole stabilizer. The computation
   proves the strong form (every other edge of the same half works), so only the sentence needs repair.
2. **Gelander is paraphrased loosely.** The footnote is about his Conjecture 7.4 on induced invariant random subgroups, not directly about soficity, and does not say "uniform". The main text says that the conjecture "would establish soficity of every
   uniform lattice in this product, including the Burger--Mozes examples". For the trivial normal subgroup the conjecture amounts to soficity of the lattice, so the sense is right, but the file should say what the footnote is about.
3. **"The question stays open"** for virtually simple lattices, Radu's and Wise's lattice is stated as a fact but rests on a search. Better: "we know of no proof".
4. **Faithfulness is not mentioned.** Corollary 6.4 needs `Gamma <= Aut(T) x H`. It is immediate from the free action on vertices; one clause would do.
5. **The simply transitive action is cited from a descriptive paragraph** of the soficity claim, outside its numbered statement. It is also part of the Caprace--Vast import, which would be a cleaner reference.
6. Optional: condition (2) of Corollary 6.4 applies at once (vertex-transitive, abelian local action), and the corollary gives more, "not residually Noetherian". Another optional addition: the source says that irreducibility of this
   example can also be deduced from Francoeur (Bull. Lond. Math. Soc. 55 (2023), 990--997). I did not open that paper.

## Weakest point

Item 3 rests on Corollary 6.4 as a black box. I read its proof and checked part of it for this group, but not its inputs from the literature. Item 4 rests on the other claim, which I did not referee.

## Second round

Re-read: `v2/non-rf-irreducible-tree-lattice-is-sofic.md` and its proof, compared line by line with the first version. For the Context paragraph I also read `v2/amenable-modulo-kernels-tree-lattices-are-sofic.md`,
`v2/aleshin-automaton-lattice-is-sofic.md`, section 5 of the v2 proof of `matrix-type-bmw-lattices-are-sofic`, and opened arXiv:2607.14856, 1707.00215 and 1103.4968. The verdict stays "correct". Flaw numbers are those of the list above.

**Proof.** Flaws 1 and 4 are repaired. Condition (1) now asks for one edge `f` fixed by the whole stabilizer, and the last lines prove that: any other edge at `t` with the direction of `e` works. "Acts freely on vertices, so it is a subgroup" is right.
Nothing else in the proof changed. Flaw 5 (the simply transitive action is cited from a descriptive paragraph) remains; it is cosmetic.

**Context, sentence by sentence.**
- Cornulier: right.
- Gelander: right now. Conjecture 7.4, its consequence for every uniform lattice in `Aut(T_2r) x Aut(T_2s)` (`r,s >= 2`), and the footnote are described as in the source. Flaw 2 is repaired.
- "Some irreducible lattices that are not residually finite are sofic by published descriptions ...": right. In the proof of Theorem 6.1 of arXiv:2607.14856 the kernel of a homomorphism to `K x| K^*` is the product of the two action kernels, so the quotient is metabelian.
  Both vertex stabilizers have infinite image on the other tree, so both projections are non-discrete. The source mentions neither soficity nor residual finiteness; the second comes from item 3 of the claim that is cited. The claim is described correctly.
- "The groups here are of the same kind": right. Section 5 of the matrix-type proof shows that `Gamma/(L_1 x L_2)` is locally finite by abelian; I followed that argument and agree.
- "they map onto `Z^2`, so they are not virtually simple": right.
- "We know of no proof or disproof ...": flaw 3 is repaired. The Aleshin claim is marked OPEN in its file, so it is described correctly, but see the first point below.
- Timar's Question 2: the paraphrase is right ("Suppose that a Cayley graph of a group is approximable by a sequence of finite graphs. Is [the group] then sofic?"). The product of two regular trees is the Cayley graph for `V_1` and `V_2`, and it is a limit of finite graphs.
  Every sofic group agrees with a positive answer, so the remark is true but weak, and the text claims no more.

**Changes that I recommend** (none makes a statement false).
1. **The lattice of the Aleshin automaton is Wise's lattice, and the text should say so.** The first version named Wise's lattice as open; the second drops it and names the Aleshin lattice as if it were another group. Bondarenko--Kivva, arXiv:1707.00215, Figure 1 and Introduction, say that the
   automaton of the Wise complex is the Aleshin automaton. I checked it on the presentations: Wise's group in Caprace, arXiv:1709.05949, Example 4.1, `<a,b,x,y,z | aya^-1x^-1, byb^-1x^-1, azb^-1z^-1, axb^-1y^-1, bxa^-1z^-1, bza^-1y^-1>`, becomes the group in the Aleshin file under
   `x->c, y->a, z->b, a->x, b->y`; all six relators match, up to cyclic order and inversion. The two trees change places. The Aleshin file should say this too.
2. Give a reference for Timar: *Approximating Cayley diagrams versus Cayley graphs*, Combin. Probab. Comput. 21 (2012), 635--641, https://arxiv.org/abs/1103.4968. The paragraph has none.
3. "The groups here are of the same kind: they are explicit, they exist for every `q`, ..." reads as if the list explained "the same kind". Better: "The groups here are also amenable modulo the two kernels (item 3 of `matrix-type-bmw-lattices-are-sofic`). They are explicit, ...".
