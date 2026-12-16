VERDICT: correct
REVIEWER: ga-cite-exist-ref-21
PROVER: ga-cite-exist

I derived every line of the proof again by hand and attacked the statement separately. I found no gap. There is one inequality that needs `K >= 2`, one wrong link and one incomplete sentence in the statement; none of them touches the argument.

## Corrections

1. **Proof, section 6, "In `H_K(Y,b)` every product has at most `K+1` factors `Y`".** The list `YYY` has three factors, so this is false for `K = 1`, and the required claim only says `K >= 1`. Either say in section 4 "take the explicit `K` of the required claim, so `K >= 2`" (it is at least `504^2`), or write `K+2` for `K+1` in step 1 of the constants and in section 6. Everything else then stands. (The bound `K+2` for the number of factors in Lemma 4 is right for every `K >= 1`.)
2. **Statement, consequence 3.** The link `doubles-over-branching-kazhdan-pairs-not-hyperlinear` does not match the id of the file, which is `doubles-over-branching-kazhdan-pairs-nonhyperlinear`.
3. **Statement, "Exact case".** Equal dimensions give only `π(A)' = π(x) π(D)' π(x)^*` for each `x` in `X`. The triangle is still needed for the end: with `z = x_1^(-1) x_2` one has `x_1.π(D)' = π(A)' = x_2.π(D)' = x_1.(z.π(D)') = x_1.π(A)'`, so `π(D)' = π(A)'`. One sentence should say this, since without the triangle the exact case is false (swap of the two factors of `G x G`).
4. Optional. `X`, `Y`, `D` denote subsets or subgroups of `P` and also lists, sometimes in the same section (section 4, step 3, against section 6). Section 7 should list property (T) of `A` (for the other sign: of `D`) among the things that section 6 used, through (2.3).

## What I checked

**1. Scores.** (a), (b), (c) follow from the formula of the best rule. For (d): `Σ_u <Pu, Ru> = Tr(P^*R C_U)` and `Γ_h C_U = a_h F_h` give the sign of `Σ<F_hΘU, Γ_hU>`; then `|ΘU|^2 <= |ΘU| |U|`, using fullness of `X` and the rule 0. The slope is `2 Re<ΘU, D'-D>`, so the constant 2 is right, and `D, D'` need be neither full nor symmetric. I also tested (b), (c), (d) by computer on 120 random pairs of full symmetric lists of 2x2 and 3x3 matrices: (b) holds to 1e-14, (c) is never violated, and the largest slope seen in (d) is 0.52.

**2. Transfer.** (2.1) depends on the list only through `Σ z z^* <= 1` and `Σ z^* z <= 1`, so its error is the same for all lengths. In (2.3) the contradiction is taken in the ultraproduct of the spaces of lists, with lengths that vary with `k`. The conjugations are unitary there, they preserve the span of the bounded sequences, and on that span they multiply correctly by (2.1). So this is an exact unitary representation of `A`, and the supremum of the error over all bounded lists of all lengths tends to 0. The set of bad `k`, if not negligible, is in the ultrafilter, so the negation is formed correctly. The spectral gap at `-1` comes from 1 being in `S_A`.

**3. Lemma 1.** With `H^g = gHg^(-1)`, `g^(-1)h in X` means `D^g <= A^h` and `D^h <= A^g`. All inclusions are right, in both families. The step for the second family needs `x_1^(-1)x_2` in `X` in both directions, which the definition of `X` gives. Repeated `q_i` do no harm.

**4. Lemma 2.** Both directions are right. It is enough: if the commutants differ, one of them has a unitary outside the other, which gives one pair, and the lemma makes the other pair from it. Both are needed, since one does not know which side has the winner.

**5. Constants.** The order is `κ; K, ε, δ; n, q_i; ε_1, η; C, L_0; ρ, ν, L_ν; α; k; X`. Nothing is circular. `C` and `L_0` are word lengths. `L_ν` may be huge, but `α` comes after it. No constant depends on `k`, on the list or on its length. (`κ` and `h_±` depend on `π`, which is harmless.)

**6. Lemma 3.** Full, symmetric and `E_A <= α` are affine conditions on `C_Z`; the trace is 1; so the sets are compact and convex. Convexity in the first variable uses (b), so it needs the opponent to be full and symmetric, which it is. Separate continuity is enough for Sion's theorem. If `v <= 1/2` the first side has a winner, if `v >= 1/2` the second, by (b).

**7. Section 6 and Lemma 4.** The bound `2 - 2√(1-1/n) <= 2/n`, the telescoping, and the choice `m_(X_i)(H^i) = m_X(q_i^(-1)H^i)` are right. In Lemma 4 the error `ρ` is relative to `α`, so the energy `Cρα` really comes back under `α`. The completion, its distance `<= ε_1` and the factor `1 + 1/√η` are right; the added matrix is self-adjoint, and full on both sides because the list was made symmetric first.

*Room 0.* I looked for a hidden commutation of `b` and found none. Three things are used about it:
- `w = q_0 h_+ q_0^(-1)` lies in `D^(q_0) <= A^(q_i)`, so it nearly fixes each `X_i` with `i >= 1`.
- `w` moves `b` by at least `κ`.
- Seen from room `i`, `b` is `(q_i^(-1)q_0) b_+`. It commutes with `A^(q_i^(-1)q_0)`, which contains `D`. So its `E_D` is `o(1)`, from `b_+ in π(A)'` alone.

Nothing is claimed about `b` and `D^(q_0)`, or about `b` and the lists `X_j`. The required claim assumes nothing about `b` and `Y` together either.

**8. Section 7.** The definition is not symmetric in `A` and `D` (the triangle is asked only in `X`), but after Lemma 1 both families exist, and from there on all is symmetric. I went through the second sign: `h_-` in `A`, `a = q'_i^(-1)q'_0 h_- q'_0^(-1)q'_i` in `D`, smoothing over `D`, winner in `𝒢_D`, opponents in `𝒢_A`. It works.

**9. Consequences 1 and 2.** Right. `D^x <= A` gives `𝒩 ⊆ π(x)𝒩π(x)^*`, and `x^(-1)` gives the other inclusion.

**The required claim.** I was told to take it as given. As everything rests on it, I also derived (0.1) to section 4 of its proof again, with the constants 22, 504 and 264, and found no error.

## Attacks on the statement

- **Finite groups.** `D^x <= A`, `A^y <= D` force equal orders, and the triangle then gives `A = D`. No conflict. In a residually finite `P`, `A` and `D` have the same image in every finite quotient, so if `A` is closed in the profinite topology then `D <= A`. No conflict with residually finite doubles.
- **Amenable `P`** (an independent test, without (T) and without matrices). A branching pair in an amenable group always has `A = D`. Proof: take a `P`-invariant random total order on the set of conjugates of `A` and `D` that extends inclusion. If `A ≠ D`, the events `A^(q_i) < D^(q_i)` exclude each other for different `i`, and all have the same probability, so it is 0. The family `q'_i` does the same for `D^g < A^g`. But one of the two must happen. This is the plan of the proof in miniature. It also rules out the obvious way to a counterexample, a locally residually finite group extended by an amenable group of compressions.
- **Without the triangle** the theorem is false: `A = G x 1`, `D = 1 x G` in `(G x G) ⋊ Z/2` with `G` finite and not abelian.
- **With only one direction for `y`** it is false: `A = SL_3(Z) ⋉ Z^3`, `D = SL_3(Z) ⋉ pZ^3`, `y` the scalar `p`, `x_1 = x_2 = 1`, in `P = Z[1/p]^3 ⋊ (SL_3(Z) x <p>)`. Here `A^y = D`. The HNN extension of `P` by a letter `t` that commutes with `D` is sofic (the kernel of its map to `Z` is locally residually finite), and `t` commutes with `D` but not with `A`. In the proof, Lemma 1 and Lemma 2 fail there, as they should.
- **Other finite von Neumann algebras.** For a commuting pair with `A` not abelian the conclusion is false in `M = L(P)`. So a correct proof must use matrices of finite size somewhere. It does, in Lemma 3 and only there.
- **Sofic `P`.** For a commuting, non-abelian pair the theorem says that `P` is not hyperlinear, so not sofic. I know no sofic group that contains such a Kazhdan pair. In groups that embed locally into amenable groups, the image of a Kazhdan group in an amenable group is finite, and the finite case applies.

## Weakest point

The whole weight is on the interplay of Lemma 3 with the required claim: a gain `δ` that does not depend on the size of the matrices, against a value of exactly `1/2` for a winner that exists only because the size is finite. If the `δ` of the required claim depended on `d`, or on the number of rooms, nothing would remain. Inside this file the most delicate step is Lemma 4, where the energy must return below the same `α`; it does, because `ρ` is chosen before `α` and all errors of (2.2) and (2.3) are proportional to `α` up to `o(1)`.
