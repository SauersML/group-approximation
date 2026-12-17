VERDICT: correct
580d78b7b8d2e6bc6ad9c2d690c9f7b6f38fc1d591c4ba1aee587ab1ba69edfc

# Review of "even-rank-one-lattices-are-measure-equivalence-rigid-proof"

## Summary

I read this version from the start as a new text and rederived every step. I found no error. The degree `d` of the natural map cannot be 0, because `F^*` hits all of the middle L² cohomology and multiplies a nondegenerate pairing by `d`. The new Step 5 gets `m(X) = m(Y)` from the Euler characteristic, so one natural map is enough.

An earlier version had one false sentence and several omissions; I list below how they were repaired. Two remarks on wording remain (end of the next section). Neither is an error, and neither changes a step.

The proof rests on [R], Sections 1 to 4. I checked that the statements used stand there and need no integrability. I went through their proofs once, quickly, and found nothing wrong, but this is not a full review of [R].

## Step by step

**Setting: correct.** `L²(Ω) = ⊕ L²(M)1_(Y_j)`, with the pair `(hx, h)` corresponding to `hx`, has dimension `m(X)/m(Y)`. No freeness of `Γ_2` on `Y` is needed. `K^j` has dimension `n_j m(X)/m(Y)` and `K'^j` has dimension `n_j`, since a torsion-free `Γ` acts freely on simplices. (1) holds with one constant, as `H` is homogeneous.

**Functions as elements of `𝒰(K^j)`: correct (new).** `(1 - e_i)K^j` has dimension at most `n_j m(X \ X_i)/m(Y)`, where `X_i` is the part of `X` in the i-th set. This tends to 0 because `m(X)` is finite. So the limit exists, and products of cut-offs show that it does not depend on the choice. For `δ`: the value of `e_iu` at `(ω, g_lσ_l)` is `e_i(g_l^(-1)ω) u(g_l^(-1)ω, σ_l)`, so `e'_iδ(e_iu) = e'_iδu` holds point by point. `e'_i` is `Γ_2`-invariant because the two actions commute, and it increases to 1 because only finitely many `g_l` occur. The rest `(1 - e'_i)δ(e_iu)` lies in a submodule whose dimension tends to 0, so `δ[u] = [δu]`.

**Step 1: correct.** Fibrewise this is the statement on one complete manifold. With `<α,γ> = ∫ α ∧ *γ̄` one gets `∫ α ∧ β = ± <α, *β̄>`. `*` acts only on the `H` variable, and `Γ_1` preserves the orientation, so `*` is `M`-linear.

**Step 2: correct, constants uniform.** The number of `h` with `d(hz,w) < 1` is bounded uniformly in `z` and `w` for a cocompact lattice. `k >= 3` is used for the bound of `Λ^k dF`, and it is essential.

**Step 3: correct.** Lemma 4 of [R] gives by Fubini the constant signed count `d` for almost every `ω`. The absolute integrability from (2) justifies the area formula, although `F_ω` need not be proper. `W` is closed and invariant under `L^∞(Y)` and `Γ_2`, hence under `M`. As `W` is invariant under conjugation, vanishing of the bilinear pairing gives (3) for the hermitian product.

**Step 4 (i): correct.** The kernel bounds are uniform by homogeneity. `du = α - P_tα` and `d^*u = 0` give `Δu = d^*(α - P_tα)`, which is smooth, so `u` is smooth. The bound `‖P_1β‖_♯ <= C‖β‖` follows from the inequality of Cauchy and Schwarz for the kernel and the bounded sums over `Γ`. The complexes are `L²(D) ⊗ C^*_(2)(H)` and `L²(Y) ⊗ C^*_(2)(H)` with `δ` acting on the second factor, so Dodziuk's theorem applies in each fibre and in every degree. The passage to `𝒰` is legitimate: the inverse of an injective bounded `M`-linear map with dense image between modules of finite dimension is affiliated with a finite von Neumann algebra.

**Step 4 (ii), `ψ^*`: correct.** `e_iψ^*` is bounded by `C_i i^4 ‖c‖²` for each `σ`: `i^3` from Cauchy and Schwarz, `C_i` elements `h`, and `i` points of `X_i` over each point of `Y`. `e_i` commutes with `M`. If the range of a map lies in a submodule of dimension less than `ε`, each value is killed by a projection of `M` of trace more than `1 - ε`; so the `e_iψ^*` converge in the measure topology, uniformly in `c`. `ψ^*` commutes with `δ` by the paragraph on functions.

**Step 4 (ii), `φ^*`: correct (new).** At the point `(hy, hτ)` with `y = [ω]`, `ω ∈ D_i`, the value is `c(hω, φ_ω(τ))`, a sum of terms `c(g^(-1)hω, σ)`. Given `w = g^(-1)hω`, the point `ω` lies in `D_i` over the class of `gw` in `X`, which leaves at most `i` choices, and then `h` is determined. So the map `(ω,h) -> g^(-1)hω` is at most `i`-to-one, as claimed. The cut-off is a `Γ_2`-invariant function on `Y x {simplices}`, so it commutes with `M`. `φ^*` is `M`-linear by the equivariance of `φ`. For homotopies no condition on multiplicity is needed, since both arguments of `c` lie on the same side.

**Compositions: correct.** Outside a set whose measure tends to 0 the finitely many simplices of `φ_ω(τ)` meet only points where the other cut-off is 1. There both sides are the same function.

**Step 4 (iii): correct.** The action is free with fundamental domain `X x` list (`D x` list for `φ`). There are countably many integral chains, so the choices are measurable. The augmentation is preserved, so the homotopies exist.

**Step 4 (iv): correct (new filling).** `z = F_ω(σ) - ψ_ω(σ) - c_ω(∂σ)` is a cycle, by the formula one dimension lower. For the geodesic cone from a point `p` we have `∂(cone z) = z - cone(∂z) = z`, and in dimension 0 the augmentation of `z` is 0. `F_((g,h)ω)(gv) = hF_ω(v)` and the invariant order give the equivariance. The cone depends measurably on `ω`, and it is a Lipschitz chain of finite mass, so Stokes applies. The estimate of `e_ib` holds because the balls `hB(o,i+1)` cover each point at most `C_i` times. The equation holds between functions, hence in `𝒰(K^k)`.

**Step 4 (v): correct (new).** `J` is a composition of bounded maps, inverses over `𝒰`, and `ψ^*`; so it is continuous in the measure topology. `J(f ⊗ a) = PT(f,a)` by (iv) and (i). `qJ` vanishes on a set that is dense in norm, hence in the measure topology, so `qJ = 0`. As `J` is onto, `q = 0` and `W = 𝓗_A`. With (3) and `*𝓗_A = 𝓗_A` the case `d = 0` is impossible.

**Step 5, the two sides: correct (new).** All dimensions are finite, and the dimension is additive over `𝒰`. So the alternating sum over the complex is the alternating sum over the cohomology, and by (iii) the two complexes have the same: `χ m(X)/m(Y) = χ`. By (i) in every degree the cohomology of `𝒰(K'^*)` is `𝒰(L²(Y) ⊗ 𝓗)` in degree `k` and 0 in the others. So `χ = (-1)^k dim_M(L²(Y) ⊗ 𝓗) ≠ 0`, and `m(X) = m(Y)`.

**Step 5, the isometry: correct (new).** `|Jac F| <= 1` gives the first inequality, `E_1(Jac F) = d m(Y) v` the second, and `|d| >= 1` with `m(X) = m(Y)` the third. Equality forces `|Jac F_ω| = 1` almost everywhere, and Lemma 3 of [R] gives a local isometry. Only `F` is used. `F'` is indeed not needed.

**Step 5, from `Γ` to all statements: correct.** I read the statements in arXiv:1006.5193v2. Lemmas 2.4, A.5 and A.8, Proposition 2.9 and Theorem 2.1 all have versions without integrability. Their assumptions hold, also for a group `Isom(H)` that is not connected. The tautening map in that paper is the inverse of `Θ`.

**Two remarks on wording.**
- The paragraph on functions is written only for `K^j`, but it is also used for `K'^j`: for `φ^*`, for its commuting with `δ`, and for the homotopies. It holds there with the same proof, for `Γ_2`-invariant subsets of `Y x {simplices}`. One sentence would say so.
- In the references, "What is used is proved above" says a little too much for the affiliated operators. The text states, without proof, that an injective map with dense image becomes an isomorphism over `𝒰`, and it uses that the dimension is additive. Both are standard. "What is used is standard" would be exact.

## Repairs from the earlier version, all done

- R1: the false sentence that `S'` is an `M`-submodule is gone; (v) now uses the projection `q`.
- R2: the paragraph on functions as elements of `𝒰(K^j)` is added.
- R3: `φ` has its own cut-off, with the condition on multiplicity.
- R4: the smoothness of `u` and the limit at time 0 are explained.
- R5: the chains `c_ω(σ)` are geodesic cones, so the choice is measurable.
- R6: the forms have complex values, and `W` is invariant under conjugation.
- R7: the credit to Gaboriau and Sauer says what they prove and what is proved here.
- R8: the last part of Step 5 covers groups `Isom(H)` that are not connected.

## Attempts to break it

- **Automorphisms of free groups,** seen as lattices in `PSL_2(R)`. The argument does not apply: the lattice is not cocompact, so (2) fails in the cusps, and `k = 1`.
- **Closed surface groups.** Where `F^*` is bounded on L² 1-forms the argument gives `d ≠ 0`, which is true. Without integrability `|dF|` is unbounded, and Step 2 fails, as it must.
- **Products,** for example three hyperbolic planes. The minors of order 3 are unbounded. No false conclusion.
- **Homomorphisms of degree 0.** There is no `φ`, and `ψ^*` need not be onto. Steps 1 to 3 remain true.
- **Twisting along a splitting.** The remark in the text is right.
- **Signature and Euler characteristic.** For even `k` and signature not 0 the argument forces `d > 0`. This agrees with the fact that all isometries of complex hyperbolic space of even complex dimension preserve the orientation. `m(X) = m(Y)` agrees with Gaboriau's proportionality.

I found no coupling and no group that contradicts the theorem.

## Older theorems

- **L² harmonic forms of symmetric spaces.** M. Olbrich, Doc. Math. 7 (2002), 219-237, Theorem 1.1 (a) and Proposition 1.2, read in the arXiv version math/0009039: they exist only for fundamental rank 0 and only in the middle degree, and there they do exist. This is the form used. All four families have fundamental rank 0. I could not open Borel's paper of 1985, to which Olbrich attributes this. Dodziuk's paper of 1979 I know only from quotations.
- **De Rham's theorem for L² cohomology.** J. Dodziuk, Topology 16 (1977), 157-165. I could not open it. Later papers describe the result in the form used here.
- **L² cohomology under measure equivalence.** Gaboriau, Publ. Math. IHES 95 (2002), 93-150, Théorème 6.3, seen only as quoted by later papers. Sauer, arXiv:math/0312411, Theorems 1.1 to 1.3, 5.3 and 5.5, read there. The proof does not depend on either.
- **Dimension and affiliated operators.** W. Lück's book, Theorem 6.7 and Chapter 8, in particular Theorem 8.22. Not opened. It is written for group von Neumann algebras; for finite von Neumann algebras in general see Section 2 of Sauer's paper for the dimension. The facts used are standard.

## Literature

Seven web searches on this question, made for the earlier version, found neither the theorem nor its idea. I made no new search for this version. Bader, Furman and Sauer say on p. 2 that it "remains possible" that the L¹ assumption is superfluous for `n >= 3`, on p. 8 that they do not know whether their Theorem D holds without it, and on p. 10 that the question for complex hyperbolic lattices is open. The nearest known facts are Gaboriau's proportionality, which for real hyperbolic lattices gives only the dimension when it is even (noted in Furman's survey, arXiv:0901.0678), and Savini's work on natural maps for cocycles (arXiv:1909.07712), which compares volumes. This was a limited search and does not settle novelty.
