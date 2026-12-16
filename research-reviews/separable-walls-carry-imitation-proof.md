VERDICT: correct
REVIEWER: ref-15
PROVER: ga-inclusions

Second round. Reviewed state: proof `8feb4800965f16f1`, statement `8f500e8a948bb0f5` (first digits of SHA-256). The theorem,
the test and the examples are correct, and I found no gap in the proof. In the first round I asked for two corrections of
credit (Merladet Uriguen and Minasyan, with the two papers of Gao and coauthors; Liu and Thom). Both are made, and the new text is accurate.
No correction is open. The theorem does not depend on Shulman's preprint.

# Step by step

**(a), (b), (c).**
- *Residually finite.* (a), (b) and (c) are elementary.
- *Sofic.* (a) is Elek--Szabo 1 (free groups are residually finite). (b): the normal core has finite index and is sofic, the
  quotient is finite and so amenable; Elek--Szabo 3.
- *Hyperlinear.* (a): direct sums, and `f_A(a) ⊕ f_B(b)`. (b): start with models whose normalized trace is almost 0 at every
  `g != 1` of a finite set (add a trivial summand and take tensor powers of `f ⊗ conjugate(f)`), and induce them from the
  subgroup `H` to the group. The normalized trace at `g != 1` is the average, over all cosets, of the traces at `s^-1 g s` for the
  fixed cosets `sH` and 0 for the others. No `s^-1 g s` is 1, so the average is almost 0.
- *(c) for sofic and hyperlinear groups.* For a finite set `F` choose one homomorphism for each `g != 1` in `F`. The product
  map goes to a finite product with `P` and kills no `g != 1` in `F`. Pull back a model of the image of `F`. Correct.

**Reduction.** The kernel meets the conjugates of the vertex groups trivially, so it acts freely on the vertices, and there
are no inversions; the text now says this on its own page. The embedding in `F(X) x| Q` is item 1 of the quoted page, which I
re-derived. `X` is the countable set of oriented edges of the quotient. The stabilizer of the image of an edge is the image of
its stabilizer: if `g` moves the lifted edge to its translate by an element `l` of the kernel, then `l^-1 g` fixes the lifted
edge. So it is a conjugate in `Q` of `f(G_e)`. If `K = ∩ L_i` with `L_i` of finite index in `A` and `K` in `Q`, then
`K = ∩ (L_i ∩ Q)`. Conjugates of separable subgroups are separable. `Q` has `P` as a subgroup of `A`.

**The group `W`.** For `q != 1` the projection to `Q` works. For `q = 1`: the condition `g^-1 g' not in K_i` is symmetric in
the two letters, and it says exactly `g K_i != g' K_i`. If an orbit contains only one of the letters, then `K_i = Q`, which is
allowed. The map `F(X) x| Q -> F(Y) x| Q` respects the action, because each `g H_i -> g K_i` is equivariant and the
omitted orbits are invariant. Letters of `u` go to letters, and different letters go to different letters, so a reduced
word goes to a reduced word of the same length. `Y` is finite, `Q_0` is the kernel of `Q -> Sym(Y)`, it commutes with
`F(Y)`, and `F(Y) x Q_0` has index `[Q : Q_0]`. Then (a), (b) and (c) give the claim.

**The test.** `H N / N` and `g H g^-1 N / N` are conjugate in the finite group `A/N`, and one contains the other, so they
are equal. For a separable `K = ∩ L_i` let `N_i` be the normal core of `L_i`; then `K N_i` is in `L_i`, so `K` is the
intersection of the sets `K N`. Correct.

**The examples.**
- *`BS(1,2)`.* `a^-1 <c> a = <c^2>`, so `<c>` is not separable. The double is Higman's group `<a, b, c | a^-1 c a = c^2 = b^-1 c b>`.
  In a finite quotient `c` has odd order and `a c a^-1`, `b c b^-1` are both the square root of `c` in `<c>`, so they are
  equal; in the double they are different by the normal form. So it is not residually finite.
- *Kun and Thom.* The edge maps are equal, the fold is injective on both vertex groups, and the vertex groups are residually
  finite. By the theorem the edge group cannot be separable.
- *The loop.* True for every target group, as the text now says: if `f` is injective on `<c>`, then `f(a)^-1` conjugates
  `f(<c>)` to `f(<c^2>)`, which is a proper subgroup. The test applies in any group, and `f(<c^2>)` is a conjugate of `f(<c>)`.

**"Known before".** Corollary 6.5 of arXiv:2505.18054v3 has no condition on `A` and is for finite graphs. It makes `<g>` a virtual
retract of `G` for each hyperbolic `g`, so `g` survives in a finite quotient of `G`; an elliptic `g != 1` survives in `A`. With (c)
this is the theorem for finite graphs and all three properties, as the page says. Remark 1.5 of arXiv:2408.11724 announces
different edge groups, for finite graphs and without proof. Theorem 3.7 and Corollary 3.10 of arXiv:2401.04945 apply because separable
stabilizers give sofic coset actions: a finite part of `Q/H` embeds in some finite `Q/K`, and actions on finite sets are sofic.

# Not checked

The theorems of Kun and Thom and of Liu; Higman's paper (I re-derived the example instead); the lemmas of arXiv:2505.18054
behind Corollary 6.5.
