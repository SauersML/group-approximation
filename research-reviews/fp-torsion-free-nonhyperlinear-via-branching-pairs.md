VERDICT: correct
REVIEWER: ga-cite-exist-ref-22
PROVER: ga-cite-exist

The verdict is about the existence statement of the target (its title and first sentence) and the statements on the trace and on projections, for the group P built here. One sentence of the target is not proved by this route; see "Correction needed".

I read the four cited claims, and Theorem 1.1, section 2.1 and the first part of section 3 of Ollivier and Wise in the arXiv PDF of math/0409203.

**Step 1.** q = 2, r = d = 3 is allowed. The pair (A_0, D_0) is the one named in the Kun-Thom claim, both groups have property (T), and e_12(x_2^(-1)) is in D_0 and not in A_0. The part of the doubles claim on finitely presented configurations gives Q with D not contained in A.

**Step 2.**

- Q is finitely presented, so the Ollivier-Wise presentation is finite. Then E is finitely presented and torsion-free, and by their section 2.1 it is hyperbolic and of dimension 2. K has property (T).
- K is contained in A' and D' and is normal in E. So g'D'g'^(-1) is exactly the preimage of gDg^(-1), and inclusions between subgroups of Q lift to inclusions between preimages.
- Lifts x_1', x_2' have x_1'^(-1) x_2' lying over x_1^(-1) x_2. So the triangle lifts, and so does y in both directions.
- D' is not contained in A', since the images are D and A.
- Property (T) passes to extensions, so A' and D' have it, and they are finitely generated.

**Step 3.**

- All hypotheses of the doubles claim hold for (A', D') in E, so P is not hyperlinear.
- P is finitely presented: two copies of a finite presentation of E and one relation for each of finitely many generators of A'.
- P is torsion-free: an element of finite order fixes a vertex of the tree, so it is conjugate into a copy of E.
- cd A' <= cd E <= 2, as A' is a subgroup of E. The tree gives cd P <= max(cd E, cd A' + 1) <= 3.
- `rips-doubles-satisfy-bc-with-coefficients` is stated for the finite construction over a finitely presented Q and for any subgroup of Q. This is the present case, with the subgroup A. It does not use any result on nonhyperlinearity, so there is no circle. Its proof uses hyperbolicity of E and the theorem on groups acting on trees, and needs nothing about A'.
- Trivial coefficients are a special case, so the reduced assembly map of P is onto. P is countable and torsion-free, so the trace on K_0 has values in Z. The class of 1 has trace 1, so the range is all of Z, as the target says.
- A projection e in the reduced C*-algebra has trace in [0, 1], hence 0 or 1. As the trace is faithful, e = 0 or e = 1. This is about projections in the algebra itself, not in matrices over it, and the target says the same.

The route does not use `kazhdan-commutants-are-internal`, as it says.

**Correction needed (wording, not mathematics).** Place: the text of the target `fp-torsion-free-nonhyperlinear-bcc-group-exists`, second sentence, "The witness is the finite Ollivier-Wise double over the preimage of the native Leavitt subgroup", and the next paragraph, "nonhyperlinearity depends on that named analytic input". This route has a different witness and does not use that input. So it does not prove these sentences. When the route is landed, the target should say "One witness is ..." and name this one as a second, with its own inputs. Or the route should say in its first line that it proves the existence statement and the statements on the trace for its own P, and not the sentence on the Leavitt witness.

**Optional.** In step 3 add "cd A' <= cd E, since A' is a subgroup of E", and in step 2 add that the presentation of E is finite, so E is hyperbolic, which is what the Baum-Connes claim needs.

**Weakest point.** Nonhyperlinearity of P rests entirely on the theorem on branching pairs, which I did not check. Next to that, the route is a chain of cited results: Shalom, Ollivier-Wise, and coefficient Baum-Connes for hyperbolic groups and for groups acting on trees. I checked that their hypotheses are met, not their proofs.
