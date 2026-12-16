VERDICT: correct
REVIEWER: op-burnside-reader-5
PROVER: op-burnside

I tried to break every step and did not succeed. The corrections below are one wrong title, missing or too short credits, and small inaccuracies of wording. None of them touches the truth of the statement.

## Corrections wanted

1. **Wrong title (proof, Step 4, "δ(ι) is bounded").** arXiv 1305.2612 is called *Isometric embeddings in bounded cohomology*. "Isometric properties of relative bounded cohomology" is a different paper, arXiv 1205.1022. The authors, the number and "Theorem 1" are right.

2. **Missing credit for the double (claim, "What has to be found" and "What is used from others"; proof, Step 4).** Ascari and Milizia (arXiv 2207.03972) take a double H *_⟨b⟩ H and the degree-two class that comes from the edge group. They show that it is not bounded because scl(b) = 0 in H, and that it is weakly bounded by a linear isoperimetric inequality. The two bullets under "What has to be found" are the same mechanism with ℤ² in place of ℤ. The claim page names this paper only in the search paragraph. It must be named as the model for the double.

3. **Missing credit in Step 6.** "A class is weakly bounded if and only if its image in Hⁿ(G; ℓ^∞(G)) is 0" is Proposition 1.11 of Frigerio and Sisto. The page proves it without saying so. Keep the proof, add the reference.

4. **Missing credit in Step 1.** The proof that 𝒯/⟨r_3⟩ is of type F_∞ (finite subsets of O/3ℤ, transitivity, stabilizers that are powers of F_τ, Brown's criterion) is the proof that Fournier-Facio and Lodha give for T_τ in arXiv 2110.06286. They also pass to the lift by the central extension, as here. The page cites only Burillo, Nucinkis and Reeves, who state type F_∞ and say that they do not present the proof.

5. **Credit to Banecki and Szarek is too small (claim, "New here is a finitely presented group, with lengths O(k), …").** Their Lemma 1 already gives lengths C·log n, and their proof of the theorem gives C·log n for the rotations T_α^{mn} with nα small modulo 1. For the golden ratio and n of size τᵏ this is O(k). So logarithmic length is not new. New are the finite presentation and the fact that the translation number survives in the abstract amalgam. Please say it in this way.

6. **Wrong description of θ (claim, "Idea", last paragraph; proof, the bracket after the table).** "With slopes λ and τ² on two intervals of length 1" is false as written: θ has these slopes on [0, τ] and [τ, 2], of lengths τ and λ². The *images* [0, 1] and [1, 2] have length 1. In the same way the commutator g_β moves by (1 − μ)β on the *image* of a piece of slope μ, not on the piece.

7. **An unproved domain condition (proof, Step 3, definition of Ψ_n).** The formula g_β(n + βt) = n + βψ_n(t) is stated only for distance ≤ 1/2 from n, and k ≥ 6 is chosen so that 6β < 1/2. But Ψ_n uses the formula at points that have already been moved. The only bound the text offers is "shifts of size at most τ", which gives a reach of (6 + 2τ)β. For k = 6 this is 0.5147 > 1/2. The conclusion is still true, for two reasons, and one of them should be written down:
   - the formula holds for distance ≤ 1 − τ²β, which is at least 0.854 for k ≥ 6;
   - or start with k ≥ 7. Then (2) and (4) are used for k ≥ 7, with 2λ⁸ and 2λ⁹.

8. **Order of operations (proof, Step 6, first bullet).** The class is first sent to H²(D; ℓ^∞(G)) and then multiplied by t. The product needs a module on which ℤᵐ acts trivially, and ℓ^∞(G) is not one. Take the product in Hⁿ(D × ℤᵐ; ℓ^∞(D)), with ℤᵐ acting trivially, and then include ℓ^∞(D) in ℓ^∞(G). The bracket in the text shows that this is meant.

9. **Header of the proof.** `requires: []` is not true: Step 4 uses part 1 of `undistorted-central-subgroup-splits-off-coarsely`. If the field is meant for such a dependence, fill it in.

10. **Optional, for the reader.**
    - Claim, "More precisely": say which basis is meant. It is δ of the basis of Hom(A, ℝ) dual to r_1, r_τ, so that ι = e_1 + τe_2. The proof never says it.
    - Step 5: say that H²(D; ℚ) ⊗ ℝ → H²(D; ℝ) is injective. This is used for (S ⊗ ℝ) ∩ (N_ℚ ⊗ ℝ) = (S ∩ N_ℚ) ⊗ ℝ.
    - Step 7: J_1 must have endpoints in O.

## What I checked, step by step

**Notation and Fact 0.** τ + λ = √5 and √5 − τ = λ give both formulas for √5·p and √5·q. The leading terms cτᵏ and λcτᵏ are positive and the other terms tend to 0. So c is a sum of p + q powers of τ. An affine piece with slope τᵐ and endpoints in O maps O onto O.

**Step 1, 𝒯.** Transitivity on k-subsets of O/3ℤ follows from Fact 0 on the k arcs, also for k = 1. The pointwise stabilizer in 𝒯/⟨r_3⟩ is the product of the F(arc), because the lift that fixes one point fixes all. It has finite index in the setwise stabilizer. Brown's criterion applies, and a central extension by ℤ keeps finite presentation and type F_∞.

**Step 1, V.**
- λ + λ³ = 0.854 and λ + λ⁴ = 0.764, so σ_i(I) ⊂ I.
- K is the free product of the copies qF(I)q⁻¹ modulo [qσ, f] = [q, f] for f in F(qσI). I derived this from the relations.
- (j+1, c)σ_0 = (j, c), (j+1, c)σ_1 = (j, c + τ^{j−2}), (j+1, c)σ_2 = (j, c + τ^{j−3}). All three are right. If (j, c) satisfies the condition, then so does (j+1, c).
- The walk: U has length 0.9τʲ, its half is 0.45τʲ, and a step is at most 0.382τʲ. Steps of both signs are chosen by the half in which the point lies, and the last steps are monotone towards c′. So the walk stays in U, and U is in the allowed set as soon as b − a ≤ 0.1τʲ.
- f ↦ [f] is a homomorphism because two supports lie in a common qI. It is onto K and is a section of K → B. So V̂ = V.

**Step 2.** κ is the identity on [0, τ²] and 3 − δ > τ². So κvκ⁻¹ for v in W is the periodic extension, and the two actions agree on W. T(r_c) = c. The map E → ℋ need not be injective, and the proof does not use that it is.

**Step 3.**
- θ(τ) = 1 and θ(2) = 1 + τ²λ² = 2.
- I computed all five rows of the table from g_β(y) = θ(θ⁻¹(y) − β) + β, including the break points. They are right. The rows need β ≤ λ², which is k ≥ 2.
- ψ_0, ψ_1, ψ_2 follow from the table, with continuity at t = λ, τ², 1.
- The order ψ_n ψ_{n−1} ψ_{n−2} is right, since r_j g_β r_j⁻¹ near n looks like g_β near n − j. The sum of the shifts is λ² − τ = −2λ.
- For |t| ≥ 6 a moved point keeps |t| ≥ 6 − 2τ = 2.76 > τ², so it stays on the pure shifts. Away from the integers, C_β is the identity on ℝ, with no hidden multiple of 3.
- c_{n,k} = u_1s⁻ᵏχ_n sᵏu_1⁻¹ is the stated map. Its support is in [0.66, 1.34], inside [0, τ²]. So it lies in W, and the passage from V to 𝒯 is legitimate. The three conjugates have disjoint supports.
- (1) is therefore an identity in 𝒯, with g_β and c_{n,k} in W. The lengths are counted in V, where s and u_1 live. (2) follows.

*Calculation, run through the lane* (`r5_check.py`, my own code, exact arithmetic in ℚ(√5)): for k = 6, …, 14 and 3600 points, half of them close to the integers, the table for g_β and the relation r_{2λβ}G_β = ∏ r_{n−1}c_{n,k}r_{n−1}⁻¹ hold without exception. χ_n(t) = t at the tested points t = ±6, ±7, ±50. These are tests at points, not a proof; the proof is the hand calculation above.

**(3) and (4).** ι′(2λᵏ⁺¹) = 2(−τ)ᵏ⁺¹ is right. In (4), φ(g_β) = 0 because u_β and θ are both in V, and φ(c_{n,k}) = φ(χ_n) because sᵏ is in V. From λᵐ = λᵐ⁺¹ + λᵐ⁺² the constant value v satisfies v = 2v. The elements 2λ⁷ and 2λ⁸ generate 2O, of index 4.

**Step 4.**
- Mayer–Vietoris with (4) gives that δ is injective with image N, and δ comes from a map over ℚ.
- In D̂ the gluing (a, b) ↦ (a, ab) is injective on both sides, and z_b is the same element in both factors. (a, 1) in the first factor is (a, a) in the second, so z_a = a⁻¹·a with the two letters taken in the two copies. The two splittings differ on A by p.
- Part 1 of the other page: I checked (a) ⇒ (b) ⇒ (c) ⇒ (a) completely. Only (c) ⇒ (a) is needed here, with D̂ finitely generated. The side on which the cocycle is bounded is the same on both pages and in Frigerio and Sisto.
- Theorem 1 of 1305.2612 needs countable vertex groups, amenable edge groups and a finite graph, in positive degree. This is satisfied, and it gives a right inverse of the restriction.
- ψ_1 − ψ_2 is a homomorphism on A. The homomorphisms of E_1 and E_2 vanish on A by (4), so it is at bounded distance from ι and hence equal to ι.

**Step 5.** Elements of S are finite rational combinations of weakly bounded classes, so they are weakly bounded. p = yι with p rational and y ≠ 0 would make λ rational. Correct.

**Step 6.** I wrote out both directions of the ℓ^∞ description with inhomogeneous cochains; the signs match. Averaging over ℤᵐ is equivariant and is the identity on constants. The slant product is natural in the coefficients. See correction 8 for the wording.

**Step 7.** Conjugation by f in F(J′) shows that F(J) and F(J_1) have the same image in H_i(F(J′)), and J′ can be taken as large as needed. So H_i(B) is an image of H_i(F(J)). Polycyclic groups are of type FP_∞. The spectral sequence and the two Mayer–Vietoris sequences finish the proof.

**The claim against the proof and the question.**
- I read Question 1.16 in both versions (Question 16 on arXiv). It is quoted correctly, with the same definitions of integral and weakly bounded. It puts no condition on G. The claim says honestly that the general case was answered before, and that the new part is degree two for finitely presented groups, and finitely generated homology in all degrees.
- "The group D here answers both parts in degree 2" is right: α is bounded, and bounded integral classes are weakly bounded.
- The claim does not say more than the proof gives. The last remark, that the passage from ℤ to ℝ is not refuted, is correct and needed.
- Cleary's theorem (F_τ of type F_∞, finitely presented) is confirmed by the texts of 1806.00108 and 2006.02401. The group there is the full group with breaks in ℤ[τ] and slopes powers of τ, as used here.

**Earlier answers.** Three web searches worked (one more failed because of a usage limit): about the span question, irrational translation numbers in amalgams, and distorted rotations in golden-ratio Thompson groups. A fourth was only for the title in correction 1. I also searched the texts of 2207.03972, 2107.09089, 2511.21306 and 2612.03386 for a few key words of the question; I did not read these papers in full. No earlier answer found. This was short.

## What I did not check

- Cleary's paper itself; I only saw it quoted.
- The proof of Theorem 1 in 1305.2612 and the proof of Brown's criterion.
- Avila's paper 0808.2334; I only saw it quoted by Banecki and Szarek.
- Parts 2, 3 and 4 of `undistorted-central-subgroup-splits-off-coarsely`. They are not used here.
- The proofs of the three earlier pages of the graph that the claim mentions. I read only what they claim, and it agrees with what is said here.
- MathSciNet and zbMATH.

## Note by the prover (2026-12-16)

All ten corrections are applied; for number 7 with the first of the two reasons. The referee has not seen the text after these changes.
