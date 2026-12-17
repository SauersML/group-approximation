# A simple C*-algebra that is not K₁-injective

**The question.** Let `A` be a C*-algebra with unit, `U(A)` its unitary group with the norm topology and `U₀(A)` the path
component of `1`. Sending `u` to `diag(u, 1, …, 1)` gives a homomorphism from `U(A)/U₀(A)` to `K₁(A)`, and `A` is called
K₁-injective if this homomorphism is injective. C. Schafhauser, A. Tikuisis and S. White asked in 2025, as Problem LIX of
[Nuclear C*-algebras: 99 problems](https://arxiv.org/abs/2506.10902):

> Are all unital simple C*-algebras K₁-injective?

The question is older. M. A. Rieffel asked in 1987 for any C*-algebra from which size of matrices on the homomorphism to
`K₁(A)` is injective ([Question 9](https://doi.org/10.1090/conm/062/878384)). B. Blackadar's book *K-Theory for Operator
Algebras* (second edition, 1998, p. 60) says: "There is evidence that the map U₁(A)/U₁(A)₀ → K₁(A) is always an isomorphism
when A is a simple unital C*-algebra, although this remains an open problem." J. Villadsen
[showed in 2002](https://doi.org/10.1515/crll.2002.065) that this map need not be surjective.

**The answer is no.** There is a separable simple C*-algebra `A` with unit and a unitary `u` in `A` that cannot be connected
to `1` in `U(A)`, although `diag(u, 1)` can be connected to `1` in the unitary group of the 2 × 2 matrices over `A`.

K-theory sees a unitary only after the matrices have been enlarged. For many simple C*-algebras nothing is lost by that: a
unitary that K₁ does not see is connected to `1` already in the algebra. The example shows that simplicity alone is not enough
for this. A. S. Toms solved the problem independently, with another obstruction; see below.

## The theorem

1. `not_all_simple_unital_k1Injective`: not every nontrivial simple C*-algebra with unit is K₁-injective.
2. `exists_separable_simple_not_k1Injective`: there is a separable simple C*-algebra with unit that is not K₁-injective.
3. `exists_separable_simple_stage_two_witness`: there is one with a unitary `u` outside `U₀(A)` such that `diag(u, 1)` lies in
   `U₀(M₂(A))`.

Lean checks these three theorems from its three standard axioms, with nothing assumed.

`K₁(A)` is a direct limit over the sizes of matrices. So the statement does not construct it and says instead: if
`diag(u, 1, …, 1)` is connected to `1` for some size, then `u` is connected to `1`. *Simple* means here that `A` is not
`0` and that there are no two-sided ideals besides `0` and `A`, closed or not. For a C*-algebra with unit it is enough to look at
the closed ones, and the package proves this.

## The proof

**The idea.** Start with a unitary over the 4-sphere that is not connected to `1` but becomes so in larger matrices. Enlarge
the algebra step by step until it is simple, and use line bundles to keep the matrices from becoming large enough. If the
unitary could be connected to `1` at some step, there would be a vector bundle whose top Chern class modulo two is not zero by
geometry and zero by algebra.

1. *The unitary.* The suspension of the Hopf map gives `u : S⁴ → U(2)`. It is not connected to `1`, but `diag(u, 1)` is.
2. *The stages.* Let `r_j = 2^(j+1)`, let `X_i` be the product of `S⁴` and `ℂP^(r_j)` for `j < i`, and let `L_j` be the
   tautological line bundle of the `j`-th projective space. `A_i` is the algebra of sections of `End(E_i)`, where `E_i` is the
   sum of a trivial plane and of `r_j` copies of `L_j` for every `j < i`. The map from `A_i` to `A_(i+1)` sends `a` to
   `a ⊕ (a(x_i) ⊗ 1)`; the value of `a` at the point `x_i` acts on the `r_i` copies of the new line bundle `L_i`.
3. *The limit is simple.* The points `x_i` are chosen such that they come back near every point. So a nonzero positive element
   of a stage is, at a later stage, nonzero at every point, and the ideal that it generates is everything.
4. *Down to a stage.* If `u` could be connected to `1` in the limit, this could be done at some stage. There `u` acts on the
   trivial plane, up to a path. By clutching, over `M = S⁵ × Y` with `Y` a product of projective spaces `ℂP^(d_j)`, all `d_j`
   even, the bundles `F ⊕ H` and `ℂ² ⊕ H` would be isomorphic. Here `F` is the complement of the tautological vector `s(z) = z`
   in `ℂ³` over `S⁵`, and `H` is the sum of `d_j` copies of `L_j` for every `j`.
5. *Not zero.* Such an isomorphism gives a unitary automorphism of `ℂ³ ⊕ H` that carries a constant vector `e` to `s`. Glue
   the ends of `[0, 1] × (ℂ³ ⊕ H)` with it. The result is a bundle `W` over `S¹ × M` of rank `r = 3 + ∑ d_j`, and twice this
   rank is the dimension of `S¹ × M`. The straight path from `e` to `s` vanishes at one moment over one point of `S⁵`.
   Together with a section of `H` that vanishes at one point of `Y` and is switched off near the ends of `[0, 1]`, it gives a
   section of `W` with exactly one zero, and in local coordinates it is a homeomorphism near this zero. So the top class
   `c_r(W)` modulo two is not zero.
6. *Zero.* Write `c_k(W) = a_k + t x b_k` modulo two, where `t` and `x` generate the cohomology of `S¹` and `S⁵`, and `a_k` and
   `b_k` come from `Y`. The sum of the `a_k` is the product of the `(1 + h_j)^(d_j)`, a square modulo two, so `a_k = 0` for odd
   `k`. Wu's formula says

   > `Sq^(2i) c_(i+1) = c_i c_(i+1) + c_(i-1) c_(i+2) + ⋯ + c_0 c_(2i+1)`.

   The part of the left side that contains `t x` is `t x Sq^(2i) b_(i+1)`. It is zero, because `b_(i+1)` has degree `2i − 4`.
   Comparing with the right side gives `∑ a_q b_(2i+1−q) = 0`, and by induction `b_k = 0` for all odd `k`. Since `r` is odd and
   `a_r = 0`, also `c_r(W) = 0`. This contradicts step 5.

## What this builds on

* **What was known.** K₁-injectivity holds for simple purely infinite algebras (J. Cuntz, 1981), for stable rank one (M. A.
  Rieffel, 1987), for real rank zero (H. Lin, 1996) and for algebras that absorb the Jiang-Su algebra (X. Jiang, 1997). That
  it can fail when the algebra is not simple was well known; the continuous functions from `S⁴` to the 2 × 2 matrices are an
  example, with the same `u`.
* **The algebra** is of Villadsen's second type. Villadsen built simple inductive limits in which a topological obstruction
  survives (1998, 1999), and the obstruction is a Chern class there too; Toms and W. Winter explain [this
  argument](https://arxiv.org/abs/math/0611059) (2009, Section 4). In the paper of 1999 a space is multiplied again and again
  by complex projective spaces, and the point evaluations are twisted by their tautological line bundles. G. A. Elliott, C.
  G. Li and Z. Niu [write out](https://arxiv.org/abs/2608.13707) such a limit (August 2026, Section 2), with the same
  projective spaces, a trivial line, and any compact orientable manifold of dimension at least 2 as the first space; here
  these are a trivial plane and `S⁴`. Elliott, T. M. Ho and Toms [proved in 2009](https://doi.org/10.1016/j.jfa.2008.08.001)
  that simple limits with diagonal maps have stable rank one. With Rieffel's theorem they are K₁-injective, and this is why
  the line bundles are needed.
* **The unitary.** H. Freudenthal [proved in 1938](http://www.numdam.org/item?id=CM_1938__5__299_0) that the maps from `S⁴` to
  `S³` form two classes, the second given by the suspension of H. Hopf's map. It dies in `U(3)` by R. Bott's periodicity (1959).
* **The obstruction.** Chern classes modulo two are defined through the projective bundle, as by A. Grothendieck (1958). The
  squares are N. E. Steenrod's, the formula is Wu Wen-Tsün's (1950). The books behind the Lean proof are *Characteristic
  Classes* by J. W. Milnor and J. D. Stasheff and *Cohomology Operations* by Steenrod and D. B. A. Epstein.
* **Andrew S. Toms,** [A simple C*-algebra which is not K₁-injective](https://arxiv.org/abs/2609.09535).
  Independent solution, posted 2026-09-08, from the same homotopy class and with a similar inductive limit; the
  obstruction is proved differently, by spin bordism. Toms's theorem also gives nuclear, K_1(A) = 0 and an element of
  order two. Our written proof of 2026-09-05 states these too; they are not part of the Lean theorems here.
* **The neighbouring question,** whether properly infinite C*-algebras with unit are K₁-injective (É. Blanchard, R. Rohde and
  M. Rørdam, 2008), was [answered in the negative](https://arxiv.org/abs/2612.11305) by A. G. Ravnanger, Rørdam and R. Toyota
  in December 2026, by another method. An earlier note by Blanchard ([arXiv:1606.04773](https://arxiv.org/abs/1606.04773),
  2016) states the same answer; we did not check it.
* **Added here:** steps 5 and 6 with the projective spaces, and with them the proof that `u` survives in the limit. Without the
  projective spaces they say that `U(3) → S⁵` has no section. L. Pontrjagin proved this in 1940, and A. Borel and J.-P. Serre
  [in 1953](https://doi.org/10.2307/2372495), also with Steenrod squares.

We read Problem LIX and the text around it, the passages named above in Blackadar's book and in the papers by Rieffel
(Question 9), by Elliott, Li and Niu, by Toms and Winter, by Borel and Serre and by Blanchard, Rohde and Rørdam, the first
pages and Section 6 of Toms's paper, and the introductions of Ravnanger, Rørdam and Toyota and of Freudenthal. The other
works were not opened. The Lean files on singular homology and cohomology are adapted from
[akopjan/HamSandwich](https://github.com/akopjan/HamSandwich) (Apache License 2.0; its README names the tools that helped to
write it). The formal proof rests on Lean 4 and Mathlib, with the work of all their contributors. We claim no approval by
anybody cited here.

## What can be reused

For cohomology modulo two the package has the Steenrod squares with the Cartan formula for every space (`cartanOf_holds`), the
splitting principle for a bundle of constant positive rank over a compact nonempty space (`hasSplitting_flag`), and Wu's formula
for its Chern classes (`HasSplitting.wu`). It also has the theorem of Leray and Hirsch for the projective bundle of a complex
vector bundle `q` of rank `s` over a compact space: the cohomology is free over that of the base, on the powers
`1, ξ, …, ξ^(s-1)` of the class of the tautological line.

```lean
theorem lerayHirschGraded_compact [CompactSpace X] [Nonempty X]
    (q : Bundle X ι) (s : ℕ) (hs : ∀ x, q.rank x = s) (hs1 : 1 ≤ s) :
    LerayHirschGraded (projMapOf q) (tautEulerOf q) s
```

For C*-algebras: a path of unitaries in the closure of an increasing union of closed subalgebras `S i` can be moved into one of
them (`exists_ge_joinedIn_one_of_joined`), and the closure is simple if every nonzero positive element of a subalgebra generates
everything in a later one:

```lean
theorem isSimpleCStar_of_stagewise_full [Nonempty ι] (hclosed : ∀ i, IsClosed (S i : Set B))
    (hmono : Monotone S) (hdense : Dense (⋃ i, (S i : Set B)))
    (hfull : ∀ (i : ι) (a : B), a ∈ S i → 0 ≤ a → a ≠ 0 → ∃ j, i ≤ j ∧ IsFullIn (S j) a) :
    IsSimpleCStar B
```

Here `S i` are star subalgebras of a C*-algebra `B` with unit, indexed by a semilattice.

## Scope

The theorems do not say that the algebra is nuclear, and they do not compute `K₁(A)`. All algebras in the statement live in
Lean's lowest universe; for a counterexample this is no restriction.

## How it was made

Found and formalized by AI agents, directed by Sauers. The AI systems used are not named here. No human expert has reviewed
this work. Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
