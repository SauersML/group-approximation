VERDICT: correct
REVIEWER: qi-reader
PROVER: ga-qi

Paper: qi-classes-with-no-group-that-can-be-imitated (statement and proof), read in full on 16 December 2026. The verdict is conditional on the inputs that the paper names: paper 1 (review-1.md), Sandhu-Thom, and the repository pages in `requires`. I read the statements of those pages, and for the two example groups `K_1, K_2` not their proofs.

## What I checked and how

(R) = re-derived by hand. (C) = cited input, compared with the use.

**The rule (R).** `H -> H/N = H' < L` of finite index, `K' = K n H'` of finite index in `K`; the property goes `H -> H/N -> K' -> K`. All three permanence properties are used, each once and in the right direction.

**Residual finiteness, soficity, hyperlinearity.**
- Residual finiteness (R): right.
- Soficity (C, and R for the finite kernel): the page `sofic-quotients-by-finite-normal-subgroups-are-sofic` says what is used. Elek-Szabo is applied to the normal core of the subgroup of finite index.
- Hyperlinearity (C): `H_1/(N n H_1) = H_1 N/N` has finite index in `H/N`. The page `central-quotients-preserve-hyperlinearity` (Thom, Remark 3.5) covers it. I also checked the finite case directly: with the trace that vanishes off `1`, the block for a character `x` of the finite centre gives `|tr|^2 = 0` for elements outside the central subgroup, after tensoring with the conjugate.

**Part 1 (R given the inputs).** Theorem 1 allows torsion-free, hyperbolic and finite classifying space at the same time, because it is one construction.

**Part 2.**
- `asdim K_1 < infinity`: the page for the second witness gives the double `E *_(A') E` with `E` an Ollivier-Wise cover of a finitely presented group and `A'` finitely generated. By the text of Ollivier-Wise quoted in the repository `E` is word-hyperbolic when finitely presented. Bell-Dranishnikov, Theorem A, is for amalgams of finitely generated groups of finite asdim, with no condition on the amalgamated subgroup. Fits.
- `asdim K_2 < infinity` (R): `commuting-lamp-quotient-structure` gives `V = (Z[1/2]^3 x| SL_3(Z)) x| Z` where `Z` acts by powers of 2, which commute with `SL_3(Z)`; so `V = Z[1/2]^3 x| (SL_3(Z) x Z)` as written. The bound is at most `0 + 3 + 5 + 1 = 9`. Dranishnikov-Smith prove the extension inequality for countable groups and `asdim = sup` over finitely generated subgroups.
- Trivial centre of `H_1'` (R): for `y = h t` with `h` in `H_1'` and `t` from a finite set of coset representatives, `d(vy,y) = |t^-1 v t|` is bounded. Then (2.1) of paper 2. That part of paper 2 indeed uses only the definition of rigid groups. A central element of `H_1` maps to a central element of `H_1'`, so the centre of `H_1` is `N_1`.
- MF quotient by the finite centre (R): exactness on `Z` by stability of finite groups in the operator norm; asymptotic commutation with the spectral projections; `||W (x) conj W - 1|| = max |l_a - l_b|` over eigenvalues of `W`, so smallness forces `W` near a scalar, uniformly in the finitely many characters. Hence the kernel of the new representation is contained in the centre of `R`, and it contains `Z`. That `Z` is the *whole* centre is used exactly here, and the paper secured it before. For `|Z| = 2` this agrees with the repository page.
- Descent to `K_2` (R): `K_2 < K < G' < L`, so `K_2 n H_1'` has finite index in `K_2`.

## Tests

- Does the rule prove too much for MF? It is not claimed for MF in general, only for quotients whose finite kernel is the whole centre. Right: whether MF passes to all quotients by finite normal subgroups is not used.
- The table: a group quasi-isometric to an amenable group is amenable, hence sofic; a group quasi-isometric to a free group is virtually free. `Sp(10,Z) x Z/3` is quasi-isometric to `E_5/3Z`, which is not sofic by Thom's Remark after Corollary C (read in the PDF).
- "Announces work of A. Dogon on `Sp(16,Z)` that would give such a pair": Thom, last page, says that Dogon proves non-hyperlinearity of the Deligne extension `E_8`. Since `E_8` is quasi-isometric to `Sp(16,Z) x Z` (bounded class) and that product is residually finite, this would be such a pair. Right.

## Real errors

None found.

## Missing words and bookkeeping

1. The proof of part 2 uses (2.1) of `blurred-finite-models-of-rigid-groups-are-exact-proof`, but that page is not in `requires`. There is no circle (only the corollary of that page quotes part 1 of this one), but the dependence should be recorded. Repair without a new dependence: `v` in `L` with bounded displacement on `L`, `G` of finite index: prove the two lines here.
2. "commutes with `H_1'`, ... so `v` moves all points of `L` by a bounded amount": add the coset representatives `t` as above.
3. "`B` finitely presented with a finite graphical `Gr'(1/6)` presentation, so `B` is hyperbolic": the page of the witness only says "finitely presented, torsion-free, cd at most 2". Cite `ollivier-wise-kazhdan-rips-construction` for hyperbolicity.
4. "discrete subgroups of Lie groups": of connected ones (or with finitely many components).
5. In the definition of MF the maps `V_j` are unitary lifts; "`V_j(g) -> 1` only for `g = 1`" is the right translation of injectivity into the quotient.

## Weakest point

Not the argument but the inputs of part 2: the nonhyperlinear group `K_1` and the non-MF group `K_2` come from repository pages that are not published theorems (for `K_2` the page names an independent preprint, Eckhardt arXiv:2608.28772, Theorem 4.3). Part 2 is as strong as these.

*Order of events (added on 16 December 2026 by main-keeper, not by the reviewer): the first group that is not MF is due to Sauers; a written proof and a complete Lean proof that such groups exist have been public in this repository since 13 August 2026, and a Lean proof was registered at Palomar on 24 August 2026. Eckhardt gave examples on 28 August 2026.*

## Search queries used

- Bell Dranishnikov asymptotic dimension of groups amalgamated product finite asymptotic dimension math/0012006
- Dranishnikov Smith asymptotic dimension of discrete groups extension countable groups Hirsch length theorem
- Ollivier Wise Kazhdan groups with infinite outer automorphism group Rips construction graphical small cancellation finitely presented hyperbolic
- Carrion Dadarlat Eckhardt groups with quasidiagonal C*-algebras MF group definition unitary group embedding
- Alon Dogon hyperlinear groups Sp(16,Z) central extension non-hyperlinear or non-sofic
- Sandhu Thom non-sofic hyperbolic group torsion-free arXiv 2610.24836

Pages 1-4, 10 and 11 of arXiv:2612.24298 were read in the PDF; the other papers only in excerpts.
