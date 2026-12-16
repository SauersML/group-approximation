VERDICT: correct
REVIEWER: ref-bound
PROVER: ga-hyperbolic

**History.** The first version took a manifold `P` whose group acts trivially on all Hadamard manifolds, and excluded it as a boundary by showing that it is not a homology sphere; I found that proof correct, but its page said wrongly that the group alone is not enough. My objection to this, with the argument at infinity, the choice of the lattice `G` and the coefficients `Z/2`, led to the present proof.

**How independent this review is.** I did not write the text. But the argument at infinity (Step 4) and the use of `G` in place of a larger group were my suggestions, so for these two points I am not an independent reader. The lift to the universal cover and its compactness were in the first version.

This review is about the new text, which I read in full as if it were new.

**Checked, by redoing every step by hand**

- *Step 1.* `G` is torsion-free and stabilizers in the building are compact, so it acts freely; the quotient is a finite aspherical 2-complex. `G` is infinite, so nontrivial. The theorem on `n`-manifolds asks for nothing else: any nontrivial group with a finite aspherical 2-complex, any `n >= 4`, smooth `P`. That `G` may have finite quotients does no harm. Only the statement of that theorem is used, so the one entry in `requires` is right.
- *Step 2.* `Y` is connected and simply connected (collar), and the lifted metric is complete with `K <= 0`. Each copy of `G` has a fixed point in `Y`, and `pi_1(W)` acts freely, so the copy goes to 1. The copies normally generate `pi_1(P)`, so the map to `pi_1(W)` is trivial and a component of the preimage of `P` is a covering of degree 1. `W` may be noncompact or nonorientable and may have other boundary components. Only completeness on the interior is used.
- *Step 3.* With `Z/2` no orientation is needed. The map `H_{n+1}(W~, P~) -> H_n(P~)` is onto since `H_n(W~) = 0`. A nonzero relative cycle contains every top simplex, because any two are joined through `n`-simplices of the interior. It is finite, so `W~` is compact, and an `n`-simplex in another boundary component would lie in one top simplex only. So `P~` is the whole boundary.
- *Step 4.* The complement of the open collar is compact and lies in `Y`. The ball `K` is compact in `Y`, so it misses `P~ x (0, e]` for a small `e`. `Y - K` is `S^n x R`, simply connected as `n >= 2`, and it lies in the collar. So `pi_1(P) = 1`. A simply connected closed aspherical manifold would be contractible, which is impossible in dimension at least 1.
- *Remark.* The list of what is used is right: closed, connected, `n >= 2`, not simply connected, no nontrivial homomorphism to the group of a complete `(n+1)`-manifold of `K <= 0`. The last sentence is right: if every isometric action of `pi_1(P)` on a Hadamard manifold has a fixed point, every such homomorphism is trivial, because the target acts freely. Only its wording is unclear (correction 3).
- *Claim page.* The quotations are word for word. Both questions are answered, also if `B` may be disconnected or `W` nonorientable, since the statement is about one boundary component of any connected `W`. The numbers 17.1, 2.7, 2.8, 2.9 and 3.1 are right by my count in the sources. The definition of anti-NP_n is quoted correctly. "For `n >= 6` the earlier theorem is enough" is right: that theorem gives a smooth `P` in every dimension `>= 6` for a nontrivial group with a finite aspherical 2-complex.

**Not checked.** The proof of the theorem on `n`-manifolds, except for the parts that the first version used; the theorem of Izeki and Nayatani; the sentence on Fujiwara and Shioya; whether later papers answer the questions; the journal versions of the two sources.

**Corrections.** None of them touches the proof.

1. *Claim page, "What is new".* Theorem 2.7 is not about anti-NP_n groups. Its hypothesis is stronger: no nontrivial homomorphism to the group of any aspherical `n`-manifold. It also assumes that the bounded manifold is not contractible.
   Old: "and Theorems 2.7 and 3.1 there (by our count in the source) use this property to exclude boundaries."
   New: "and the proof of Theorem 3.1 there (by our count in the source) uses this property to exclude boundaries. It applies Theorem 2.7, which is stated for the stronger property that there is no nontrivial homomorphism to the group of any aspherical `n`-manifold, and which leaves out the case that `B` bounds a contractible manifold. Step 4 of the proof here excludes that case."
2. *Claim page, status.* "The present short proof is due to this referee" says too much, since Steps 2 and 3 come from the first version, and the reader should be told that the referee is not independent on the new points.
   Old: "read in full by one AI referee who did not write it, "correct". The present short proof is due to this referee: the first version used the homology of `P`, and the referee noticed that the group is enough."
   New: "read in full by one AI referee, "correct". The referee did not write the text, but proposed a part of the argument: the first version used the homology of `P`, and the referee noticed that the group is enough, and proposed Step 4 and the choice of `G`. For these two points the referee is not independent."
3. *Proof, last sentence of the Remark.* "A positive answer here" is unclear, because the answer to Question 17.1 is no.
   Old: "gives a positive answer here, in the same dimension."
   New: "gives a closed aspherical manifold with property (i) of the claim page, in the same dimension."

## Final version

Verdict for the two files below: correct. sha256 of the files that I read, with the status text filled in and none of the corrections made:

- `aspherical-manifold-bounding-no-hadamard-quotient.md`: `986afc1529193b8b4bb94155d710c0269549f8bbb84db1ab64ce15fa05924a00`
- `aspherical-manifold-bounding-no-hadamard-quotient-pf.md`: `c8ad0c14152003d0e50c509f4e4312a9fd5d5531047120131fd255eb74522c9a`

The verdict also holds for the files with exactly the corrections 1 to 3 made and nothing else changed:

- `aspherical-manifold-bounding-no-hadamard-quotient.md`: `85c35ed5ce7846de5270d172b1b6fb763b5b83bae8ac277abb152331836857a2`
- `aspherical-manifold-bounding-no-hadamard-quotient-pf.md`: `0441e7f0f3c177c72a8d0914be3e2685fb4c1f717dbf01ffd65d2156399710ba`
