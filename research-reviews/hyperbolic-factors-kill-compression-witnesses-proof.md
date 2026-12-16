VERDICT: correct
REVIEWER: ga-hyperbolic-referee-4
PROVER: ga-hyperbolic

The verdict covers items 1 to 3, their proofs, and the argument in "What is left open". It takes the statements of the two
premises as given. A few sentences in the explanatory sections should be reworded; they are listed at the end. None of them affects
items 1 to 3.

All checks were done by reading and by hand. Nothing was computed. No other review was opened.

## Items 1 to 3

**Premises.** The two definitions of "hereditarily solid" (nonzero projection `p`, diffuse subalgebra of `pNp` with unit `p`) agree.
Theorem A also wants a faithful normal tracial state on `N`; the first premise supplies the normalized restricted trace. Theorem A asks
only for a group, a homomorphism to `U(N)`, a countable (T) subgroup `H`, and `t` with `t H t^-1 <= H`. Item 1 has exactly that, with
`L` in the place of `G`. In item 2 it is applied to `L = G *_H G`, the common copy of `H`, and `t_1`, and `t_1 H t_1^-1 <= H` does hold
in `L`. Item 3 has the hypotheses of Theorem B word for word, with the same roles of `A`, `D`, `x_1`, `x_2`, `y`.

I also tried to refute Theorems A and B, since a false premise would sink the claim. I found no counterexample, and a short sketch of
my own supports both: on the diffuse part of the commutant the image of `H` generates an amenable algebra, so (T) makes it atomic,
and a trace-preserving inclusion of an atomic finite algebra into a copy of itself is onto. This was a sanity check, not a review of
those proofs.

**Item 1.** `rho(c)` lies in `B = rho(H)' cap N`, and `rho(t) B rho(t)* = B`, so `rho(t c t^-1)` lies in `B`. The consequences for
non-injectivity and for simple `L` follow at once.

**Item 2.** Recomputed from scratch.

- For `h in H`, `t_2 h t_2^-1` is the copy of `t h t^-1`, which lies in `H`, so it equals `t_1 h t_1^-1`. Hence `c = t_1^-1 t_2`
  centralizes `H`, and `t_1 c t_1^-1 = t_2 t_1^-1`.
- `t_2 t_1^-1` commutes with `h` exactly when `t_1^-1 h t_1 = t_2^-1 h t_2`, that is `g_1 = g_2` with `g = t^-1 h t`.
- `g` is outside `H` exactly when `h` is outside `t H t^-1`, and such `h` exists because the compression is strict.
- `g_1 = g_2` would lie in `G_1 cap G_2 = H`, and `G -> G_1` is injective, so `g` would be in `H`. Contradiction.
- The element does not depend on `rho`, so "one fixed nontrivial element" is right. Countability of `G` is not needed.
- Second check with Thom's reduced word `(h t_2)(t_1^-1 h^-1 t_1) t_2^-1`: all three letters lie outside `H`, so it is nontrivial. It is the
  inverse of the element used here.

**Reduction from Corollary C.** The compression semigroup generates `G`. If each of its elements normalized `H`, then `H` would be
normal. So some `t` has `t H t^-1 <= H` and `t H t^-1 != H`, which is strict. A discrete Kazhdan group is finitely generated, hence
countable. So item 2 does cover every double in Corollary C. The letter C and the number 1.3 match the two sources.

## "What this means"

- **Hyperlinear if and only if `L(Gamma)` embeds.** True for countable `Gamma`. One direction restricts the embedding to `Gamma`. The other
  amplifies by tensor powers until the trace is the canonical one. Ozawa's paper is not on disk; Alekseev--Liu--Thom cite the same
  Proposition 7.1 for the same fact.
- **Normalization in matrix ultraproducts for Kazhdan `G`, `H` with `H` infranormal.** This is Thom's Theorem 1.2 with its hypothesis supplied by
  Alekseev--Liu--Thom, Theorem B. Correct.
- **A hyperbolic group is not such a witness.** The cited repository claim (its Theorem R) says this for finitely generated subgroups, which
  covers Kazhdan ones.
- **The stronger rule fails in matrix ultraproducts.** I checked the example in the premise file. `t^-1 H t` is not inside `H`, so the lamp moves
  off the fixed coset. All orbits of `K_n` on `G/H` are finite by commensurability, so the kernel of the map to `Z` is a directed union of
  residually finite groups, and the whole group is sofic. Correct.
- **Rank bullet.** The three breaks and Proposition 5.2 are reported as in Douglas--Mghirbi, Section 5. "None is known" is the author's own
  statement; the paper says only that its argument does not decide the question.

## "What is left open"

- **Not solid.** Let `Gamma_1` be non-elementary and `Gamma_2` infinite. Then `1 (x) L(Gamma_2)` is a diffuse unital subalgebra whose
  commutant contains `M_k(L(Gamma_1))`, which is not amenable, and amenability passes to subalgebras of finite algebras. So the algebra is
  not solid. The stated condition is also necessary: if one group is finite the product is hyperbolic, and if both are elementary
  the algebra is amenable.
- **First target.** If all `Gamma_n` are hyperlinear, each `M_(k_n)(L(Gamma_n))` embeds with its trace in a matrix ultraproduct. Unitaries lift to
  unitaries, the double is countable, and the lower bounds depend only on the group element, so the diagonal argument gives an
  injective homomorphism to a matrix ultraproduct. This contradicts Corollary C. Correct.
- **Second target.** The product of two hyperlinear groups is hyperlinear, so the same contradiction shows that one factor is not
  hyperlinear. Correct.

## Weakest point

The mathematics here is a short deduction, so everything rests on Theorems A and B of `solid-algebras-normalize-kazhdan-commutants`,
which I took as given. Within this file the weakest part is the wording of the explanatory sections.

## Issues, all small

1. "Just as the nonsofic hyperbolic groups are built from matrices over the group ring" is not accurate. In Douglas--Mghirbi, Section 2, the
   group is the fundamental group of a triangle complex, given by triangle relators. The matrices over the group ring appear in the
   proof that it is not sofic, and they are not unitary. Suggested wording: "just as the proof for the nonsofic hyperbolic groups
   works with matrices over the group ring".
2. "Their group `G`" credits the wrong people. Douglas--Mghirbi say that the group is OpenAI's.
3. "Let `H < G` be Kazhdan" in "What is left open" should say that both `H` and `G` are Kazhdan. Corollary C needs both.
4. The remark that a proof must use a property that fails in `L(Gamma)` is already in Douglas--Mghirbi, after Proposition 5.2. The credit "this
   part is theirs" now covers only the rank bullet.
5. The normalization theorem in the compression bullet has no citation. It should name Thom, Theorem 1.2, and Alekseev--Liu--Thom, Theorem B.
6. "The compression obstruction cannot be fed with exact relations" is proved for Kazhdan `H` only. The internality theorem of
   Alekseev--Liu--Thom works for any unitary tuple with a spectral gap, and that wider version is not treated here. A few words would fix
   the scope.
7. The element in item 2 is the inverse of Thom's commutator, not literally the same one.
8. `L(Gamma)` is a factor only when `Gamma` has infinite conjugacy classes. The title and two later sentences say "group factor" for all
   hyperbolic groups.
9. "Infranormal" is used in the statement file without a definition.
10. The title names the branching obstruction, but "What this means" never says which non-hyperlinearity result item 3 answers.
11. The web address given for the Douglas--Mghirbi note does not appear in the text on disk, so I could not confirm it. The version number and
    date do match.
