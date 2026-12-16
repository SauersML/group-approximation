VERDICT: correct
REVIEWER: ref-15
PROVER: unknown

Second round. Reviewed state: route `b53ec4ed18367747`, target `61d4b2a03fcbca91` (first digits of SHA-256). No correction is
open. **An earlier text of this route (`d90006ce55fc64b8`) had two errors, which are repaired here:** in Step 2 the finite set `F` could be too
small, so that the generators `k_i` need not lie in `K_Y`, and in Step 5 the quotients `(N/N_m) x| Z/o_m` do not separate points when
`phi` has finite order. The theorem was true all the time. The two repairs are the ones that I proposed; the rest of the proof is not mine. I
compared the two texts line by line: only these two places and one sentence on LEF have changed.

# Step by step

**The quotations.** I compared them with the pages on main. The sentence on `GL_fin(F_2^(V/L)) x| Q`, the presentation of `V`, the
sentence on `L_j`, and the two sentences on `L_j/B` and `Q/(N/B)` are there, up to line breaks and an initial "So". The two parts of
Elek and Szabo's Theorem 1 are there.

**Step 1.** `N` is the kernel of `V -> Z`. `B` is the intersection of the conjugates of `L`, so `B <= L <= N`, and the map descends to `Q`
with kernel `N/B`. The composition `G -> Q -> Z` is split by the image of `u`, and its kernel is `K_0 x| (N/B)`. Correct.

**Step 2.** `H_0` lies in some `L_j/B`, because it is finitely generated and these groups increase to `N/B`. Its orbits
are finite. The set `F` consists of the finitely many `x` that some `k_i` moves and of the finitely many indices in the vectors
`k_i e_x` for these `x`. So `k_i e_x` lies in `F_2^F` for `x` in `F`, and `k_i e_x = e_x` for `x` outside `F`. The same holds for `Y`, which
contains `F`. So `k_i` is in `K_Y`. `K_Y` is finite. `H_0` preserves `Y` and normalizes `K_Y`, and it acts on `K_Y` through
`Sym(Y)`. So the map to `(K_Y x| Sym(Y)) x H_0` is a homomorphism, and it is injective. `H_0` is residually finite. Correct.

**Locally residually finite implies LEF.** A finite quotient of `H` that is injective on `F'` restricts to a partial homomorphism
that is injective on `F'`. Correct.

**Step 3.** I recomputed: `beta^2 = 1`; `theta^-1 alpha theta = beta`; `(n, beta) -> (theta n, alpha)` respects the actions, since
`theta beta = alpha theta`; `alpha beta (x, y) = (phi^-1 x, phi y)`. The free product `D_inf` acts on `N^2` even if `alpha` and `beta` generate a proper
quotient of it. The universal property of `N x| (A * B)` is right: the elements for which the equivariance holds
form a subgroup. In the form with one room the glue is `(x, y) -> (x, phi(y))`. The file named under `artifacts` does contain check 6 for these identities; I did not run it.

**Step 4, item 2.** `H^2` is invariant under the swap and has index at most two. Correct.

**Not MF.** `alpha beta` has infinite order and acts on `K x 1` as `phi^-1`. So `(K x 1) x| <alpha beta>` is isomorphic to `G`. Correct.

**Finitely generated.** `(alpha beta)^-1` acts on `K x 1` as `phi`, so `k -> (k, 1)`, `u -> (alpha beta)^-1` is the isomorphism from `G`. The
subgroup in question contains `K x 1`, its conjugate `1 x K`, and `D_inf`. Correct.

**Sofic.** The map to the product of two copies of `G` is an injective homomorphism, and the subgroup has index two. Correct.

**Step 5.** `N_m` is characteristic of finite index, and the intersection is trivial. `phi^(l o_m)` is the identity on `N/N_m`, so
`(N/N_m) x| Z/(l o_m)` is defined. For `(n, i)` with `i != 0` take `l > |i|`; for `(n, 0)` with `n != 1` take `m` with `n` not in `N_m`. So
the quotients separate points. The embedding in a product of two such groups and the finite-index argument are right.

# The input `ascending-hnn-finitary-linear-family-is-sofic-non-mf`

Taken as an input, but I followed its proof far enough to re-derive the statements that are used, and I see no gap.

- *The group `V`.* `[l, j] -> [alpha(l), j]` has the inverse `[l, j] -> [l, j+1]`, and `u^-j L u^j` is the `j`-th stage.
- *Finite orbits.* `u L u^-1 = alpha(L)` has finite index in `L`, so `V` commensurates `L`, and every `L_j` has finite orbits on `V/L`.
- *Finite generation.* `Q` is finitely generated and transitive on `X`. So the Schreier graph is connected, its edges form finitely many
  orbits, and the transvections along edges generate all of `GL_fin(F_2^(X))` by commutators.
- *Soficity.* It also follows from Step 2 here: `K` is locally residually finite, and `G/K = Z`.
- *Not MF.* The group elements exist as claimed: `x_i = u^i x`, `i <= 0`, are different and fixed by `L`; `v = up` compresses `L` and
  fixes `a` and `b`; with `c = T_(xb)`, `y = T_(a,ux)` and `d = [v c v^-1, ell]` I get `[y, d] = T_(ab) = z`. `z` is a central involution of
  `H = <L, v, c, y>`. Suppose that a representation of `H` in a norm corona does not kill `z`. Cut down to the part on which `z = -1`. In the
  representation on matrices by conjugation the fixed projections of `L` and of `v L v^-1` exist by property (T), are comparable, and are
  conjugate by `v`, so they are equal, because the corona is finite. So `v c v^-1` commutes with `L` in the normalized Hilbert--Schmidt
  norm, `d` tends to 1 in this norm, and so does `z = [y, d]`. This contradicts `z = -1`. Hence `z` dies, and with it all transvections.
- *The family is not empty.* Example: `L = Z^3 x| SL_3(Z)`, with `alpha` the multiplication by 2 on `Z^3`; the index is 8.

# Not checked

The formal proofs named on the page `normal-kazhdan-defect-non-mf`; the remarks of the target page on `H_mix`; the absence of
finite normal subgroups, which this route does not use.
