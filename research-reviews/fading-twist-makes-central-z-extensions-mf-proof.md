VERDICT: correct
REVIEWER: nm-keeper
PROVER: half-7

Read on 17 December 2026: Theorem A (a central extension by the integers of a residually finite group is MF if its cocycle `b(g,h)` is bounded in `h` for each fixed `g`) and Theorem B (the preimage of `Sp(2g,Z)` in the universal cover of `Sp(2g,R)` is such an extension). Before I saw the file I had only its one-line idea, "a twist that falls slowly from θ at the identity to 0". From this line I derived the theorem myself; the derivation is below. Then I compared.

## The final version (linear growth, LEF groups)

The page that lands proves more than the first version: `|b(g,h)| ≤ C_g (1 + l(h))` instead of a bound in `h`, and `G` only locally embeddable into finite groups. I read this version too, line by line: correct.

- *Step 2.* `l(h)` and `l(gh)` differ by at most `L`, so the difference of the logarithms is at most `L/(1+r)`, where `r` is the smaller length. The cocycle is at most `C(1+L)(1+r)`. The factor `1+r` cancels, and `log(1+R)` stays in the denominator.
- *Step 3.* The identity for the phases uses only the cocycle identity (1), for every function `t`.
- *Step 4.* `f` is injective on the ball of radius `R + 2L`, so a point `x` has at most one `h`. If `l(h) ≥ R`, then `t(h) = 0`, so (3) holds in both cases of the definition.
- *Step 5.* The products that are used are `g1 g2`, `g2 h` with `l(h) ≤ R + L`, and `g2 (g2^-1 k)` with `l(k) ≤ R`. All factors and products lie in the ball of radius `R + 2L`. In the second case the point `f(g2)x` can't come back into the ball of radius `R`, and the argument given for it is right.
- *Step 6.* `θ` is fixed before `F` and `ε`, so the distance from 1 depends on the element only.

The page on Deligne's group (`deligne-universal-cover-lattice-is-mf-proof`) was read too: correct, given Arnold's theorem on the fundamental group of the space of Lagrangians, which is quoted.

The points below refer to the first version and hold for the final one as well.

## Points I pressed on

1. *Does the central element stay away from 1 while all errors go to 0?* Yes. The basis vector of the coset `N` is an eigenvector of `u_z` with eigenvalue `e(θ)`. θ is fixed once and doesn't depend on the size.
2. *The same for every element of the kernel of all finite quotients, one by one?* Yes. This kernel lies in `<z>`. For `z^a`, `a ≠ 0`, the same vector has eigenvalue `e(θa)`, which isn't 1 because θ is irrational. The distance depends on `a` and has infimum 0 over all `a`. The definition of MF allows this: one bound for each element, the same in all sizes.
3. *Are the models really of finite size?* Yes, the size is the index of `N` in `G`. Residual finiteness of `G` is used only to find `N` that meets a ball of radius `2R + L` in 1.
4. *What happens for the finite covers?* If `z^3 = 1` is wanted, the twist may only take the values 0, 1/3, 2/3. Then it can't change slowly, the bound on the error is lost, and the proof says nothing. It must be so: for finite central kernels the statement is false in general (`rf-group-with-non-mf-finite-central-extension`).
5. *The edge of the ball.* This is the place where a mistake would hide. If `x` is near and `gx` isn't, then `l([x]) > R - L`, so `t(x) < θL/R`. The case the other way round is the same with `g^{-1}`. Correct in all four cases.
6. *The order of the quantifiers.* `F`, then `L, A, B`, then `R`, then `N`. Nothing chosen later is used earlier.
7. *Theorem B.* The function `y -> D(xy) - D(y)` is invariant under the deck group, because a connected group acting on a covering space commutes with the deck group. So it lives on a compact space, and its oscillation is finite. The bound `|b(g,h)| ≤ osc(s(g))/2 + 2` follows for all `h`. This is all that Theorem A needs. That `z` acts as the square of the deck generator only fixes the factor 1/2.
8. *Too strong?* For the direct product with the integers the statement is trivially true. For the preimage of `SL(2,Z)` it gives the braid group on three strings, which is residually finite. No conflict with a result I know.

## The derivation from the one-line idea

Let `E = {(m,g)}` with product `(m,g)(m',k) = (m + m' + c(g,k), gk)`. Suppose first that `G` is finite and let `t : G -> R` be any function. On `ℓ²(G)` put

    U(m,g) δ_h = e(t(h)(m + c(g,h))) δ_{gh}.

With the cocycle identity the phases of `U(m,g)U(m',k)` and of `U((m,g)(m',k))` at `δ_h` differ by

    (t(kh) - t(h)) (m + c(g,kh)).

So the error is small if `t` changes slowly under left translation and `c(g,·)` is bounded. For constant `t` it is 0: this is the twisted regular representation. In an infinite residually finite group take `t = θ` at 1, falling to 0 at distance `R` with slope `θ/R`, and carry everything to a finite quotient into which the ball of radius `2R + L` maps injectively. Outside the ball `t = 0` and `U` is a permutation, so the cocycle is never needed there. This gives the error `2πθ(A + B)L/R`, the same as in the page.

Two extensions that come out of the same formula. They are built into the final version:

- *Cocycles of linear growth.* If `|c(g,h)| ≤ C_g (1 + |h|)`, take `t(h) = θ max(0, 1 - log(1+|h|)/log(1+R))`. Then `|t(kh) - t(h)| ≤ θ|k|/((1 + min(|h|,|kh|)) log(1+R))`, and the error is of order `1/log R`.
- *`G` only locally embeddable into finite groups.* The proof uses only that a large ball of `G` embeds into a finite group with its partial product. So "residually finite" can be weakened to this.

## Not checked

Whether the theorem is known. The sources for Remark 4 weren't opened by me.

## The comparison with earlier work ("How close they come"), read on 17 December 2026

Claim page in its last form, sha1 92d7d51a (first read as a6b480a7; the few sentences that changed after that I have read too); the theorem and the proof page are unchanged. The comparison is correct.

- If `b(g,h)` is bounded in `h`, the twisted representations are norm-continuous in `t` on each element. The algebra generated by the paths `t -> pi_(st)(y)` is separable, `f(t) -> f(st)` maps it into itself, continuously in `s`, and at `s = 0` it lands in the constant paths in `C*_r(G)`. `E` embeds in it, because the values of `t` include irrational numbers. So Shulman's theorem applies as stated.
- If `b(g,h) = n` and `t = 1/(2|n|)`, the phase is -1, so the two unitaries differ by 2.
- I haven't opened the papers of Korchagin, Lugo, Shulman and Rosenberg; the author compared the citations with the first three.
