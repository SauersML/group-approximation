# What finite actions cannot see: proposed proofs

> **Status.** Not independently reviewed. The review was stopped by a safety filter on 2026-12-16 before it reached a verdict, and this work is not continued. It is kept here as it stood. Do not cite it as established.

These are six pages that were written as claims and routes. They are not entries of the graph.


## Statement: hidden-conjugacy-obstructs-permutation-stability

*Finite actions cannot separate elements that are conjugate in every finite quotient, so an amenable group with a normal subgroup that separates two such elements is not permutation stable.*

Let `G` be a finitely generated group. Call `x, y` in `G` *finitely conjugate* if their images are conjugate in every finite quotient of `G`, that is, if they are conjugate in the profinite completion. They are *hidden conjugates* if they are
finitely conjugate but not conjugate in `G`. More generally let `g` be a *bounded finite consequence* of a finite set `X` if there is an `m` such that in every finite quotient the image of `g` is a product of at most `m` conjugates of images of elements of `X` and their inverses.

**Statement.**

1. In every finite `G`-set, finitely conjugate elements move the same number of points, and `mov(g) <= m max_(x in X) mov(x)` for `g`, `X`, `m` as above, where `mov` is the proportion of moved points. So the same holds for every invariant random subgroup that is a
   limit of invariant random subgroups supported on subgroups of finite index: `nu(x not in H) = nu(y not in H)`, and `nu(g not in H) <= m max nu(x not in H)`.
2. Let `G` be amenable and flexibly permutation stable. If a normal subgroup contains `X`, then it contains every bounded finite consequence of `X`. In particular it contains with `x` every element finitely conjugate to `x`.
3. Finitely conjugate elements have the same trace in every finite-dimensional complex representation of `G`. So if `G` is amenable and Hilbert--Schmidt stable, then every normalized trace on `G` takes the same value at finitely conjugate elements.
4. Let `G` be amenable and permutation stable, let `K` be a normal subgroup of finite index, and let `mu` be an ergodic invariant random subgroup of `K`. Then some convex combination of the conjugates of `mu` under `G/K` is a limit of invariant random subgroups of `K` supported on
   subgroups of finite index. In particular `K` is permutation stable if every ergodic invariant random subgroup of `K` that is not such a limit is invariant under `G`.

**What it explains.** An amenable group that is not residually finite has a nontrivial element finitely conjugate to 1. In `amenable-lerf-group-not-permutation-stable` the element `g` is a product of two conjugates of `e` and its inverse in every finite quotient. In the subgroup `Gamma_2` of
`permutation-stability-not-inherited-by-finite-index` the elements `x^(0)` and `x^(1)` are hidden conjugates. Both proofs now use no theorem on stability. Part 4 with `neumann-groups-finite-index-permutation-stable` shows the other side: there the missing conjugation is locally inner, and stability survives.

**Search.** We found no such statement on 2026-12-16 in web searches and in the papers on this subject that we have read. MathSciNet, zbMATH and Google Scholar were not searched. The parts are easy; we do not claim that experts did not know them.

**Limits.** Part 2 is only necessary. Abels' group is not permutation stable because of a finitely generated normal subgroup that is not closed in the profinite topology; this is an unbounded consequence and not covered. The groups `F_2 x Z` and `SL_3(Z)` fail for other reasons and are not amenable.


## Proposed proof: hidden-conjugacy-obstructs-permutation-stability

*A finite action is a finite quotient; Folner sets in G/N separate what no finite action separates; and an extreme invariant measure of G splits into conjugate phases over a normal subgroup of finite index.*

**1.** Let `Y` be a finite `G`-set. The image of `G` in `Sym(Y)` is a finite quotient of `G`. Conjugate permutations move the same number of points, and a product of at most `m` conjugates of permutations and their inverses moves at most the sum of the numbers of points that these move. An invariant
random subgroup supported on subgroups of finite index is a convex combination of the stabilizer distributions of finite transitive `G`-sets, for which `nu(x not in H) = mov(x)`. The sets `{H : x in H}` are open and closed, so the relations pass to weak-* limits.

**2.** Let `N` be a normal subgroup that contains `X`, let `g` be a bounded finite consequence of `X` with constant `m`, and suppose that `g` is not in `N`. `G/N` is amenable. Let `F_n` be finite subsets of `G/N` with `|xF_n \ F_n|/|F_n| -> 0` for every `x` in `G`. Let `psi_n(x)` be a permutation of `F_n` with `psi_n(x)y = xy` whenever `y` and `xy`
are in `F_n`. This is an almost homomorphism. For `x` in `X` we have `psi_n(x) = 1`, since `N` is normal and acts trivially on `G/N`. As `g` is not in `N`, it has no fixed point on `G/N`, so `psi_n(g)` moves a proportion of points that tends to 1. If `G` is flexibly permutation stable, there are finite `G`-sets `Y_n` containing `F_n`, with
`|Y_n|/|F_n| -> 1`, on which every element acts like `psi_n` on a proportion of points of `F_n` that tends to 1. There `mov(x) -> 0` for `x` in `X` and `mov(g) -> 1`. This contradicts part 1. An element finitely conjugate to `x` is a bounded finite consequence of `{x}` with `m = 1`.

**3.** Let `pi : G -> GL_d(C)` be a representation. The entries of the matrices of a finite set of generators and of their inverses generate a finitely generated subring `R` of `C`, and `pi(G)` is in `GL_d(R)`. Let `M` be a maximal ideal of `R`. The field `R/M` is finite, so the image of `G` in `GL_d(R/M)` is a finite quotient. If `x, y` are finitely conjugate, then
`tr pi(x) - tr pi(y)` is in `M`. The intersection of all maximal ideals of the finitely generated domain `R` is 0 (Nullstellensatz for finitely generated rings). So the traces are equal. By Hadwin and Shulman (*Stability of group relations under small Hilbert--Schmidt perturbations*, J. Funct. Anal. 275 (2018)), an amenable group is Hilbert--Schmidt stable if and only if every
normalized trace is a pointwise limit of normalized traces of finite-dimensional unitary representations.

**4.** Let `Q = G/K`. Conjugation by `G` acts on the invariant random subgroups of `K` through `Q`; write `q mu`. Let `bar mu` be the average of all `q mu`. It is invariant under `G`, and it is ergodic for `G`: a `G`-invariant event has the same measure, 0 or 1, for all `q mu`. By the theorem of Becker, Lubotzky and Thom (arXiv:1801.08381, Theorem 7.10(ii)), `bar mu` is a limit of invariant random subgroups
`nu_n` of `G` supported on subgroups of finite index.

*The `nu_n` can be chosen as uniform measures on single finite `G`-orbits of subgroups of `K`.* The map `H -> H n K` is continuous and commutes with conjugation, and it fixes `bar mu`; so we may assume that `nu_n` is supported on subgroups of `K`. Write `nu_n` as a barycenter of uniform measures on finite orbits. This is a probability measure `Theta_n` on the compact set of invariant measures. Any limit of the `Theta_n` has barycenter `bar mu`,
which is an extreme point, so the limit is the point mass at `bar mu`. So there are uniform measures on finite orbits, in the supports of the `Theta_n`, that converge to `bar mu`.

A finite `G`-orbit is a union of `K`-orbits that `Q` permutes transitively. So `nu_n` is the average of the `q nu_n'`, `q` in `Q`, with `nu_n'` the uniform measure on one `K`-orbit. Pass to a subsequence with `nu_n' -> nu'`. Then `nu'` is an invariant random subgroup of `K`, it is a limit of such measures supported on subgroups of finite index, and the average of the `q nu'` is `bar mu`. So `nu'` is absolutely continuous with respect to `bar mu`, hence with respect to
the sum of the ergodic measures `q mu`. As it is invariant under `K`, it is a convex combination of the `q mu`. This proves the first part.

If `mu` is invariant under `G`, then `nu' = mu`. So if every ergodic `mu` is invariant under `G` or already such a limit, then all ergodic invariant random subgroups of `K` are such limits. The set of limits is closed and convex, so by the Krein--Milman theorem it contains all invariant random subgroups of `K`. `K` is finitely generated and amenable, so it is permutation stable by the same theorem. QED


## Statement: locally-finite-by-virtually-free-is-locally-stable

*Every finitely generated extension of a locally finite group by a virtually free group is locally stable in permutations and in the normalized Hilbert-Schmidt norm.*

A group is *locally stable in permutations* (Bradford) if every almost homomorphism `phi_n : G -> Sym(k_n)`, with the normalized Hamming metric, is close to a sequence
`psi_n : G -> Sym(k_n)` of partial homomorphisms: for all `g, h` one has `psi_n(gh) = psi_n(g) psi_n(h)` for all large `n`. *Locally Hilbert--Schmidt stable* is the same with `U(k_n)`
and the normalized Hilbert--Schmidt metric.

**Statement.** Let `G` be a finitely generated group with a locally finite normal subgroup `E` such that `G/E` is virtually free. Then `G` is a limit of finitely generated virtually free marked groups
`G_n` that map onto `G` as marked groups. Hence `G` is locally stable in permutations and locally Hilbert--Schmidt stable.

**Consequences.** All groups are finitely generated.

1. `Delta wr Q` is locally stable for every finite group `Delta` and every `Q` that is locally finite by virtually free, for example `Q = Z` or a free group. The case `Q = Z` is Conjecture 6.2 of
   H. Bradford, *Local permutation stability*, Groups Geom. Dyn. 20 (2026), 627--661, arXiv:2211.15249. The case of amenable `Q` is a part of Question 6.1 there (wreath products of two amenable locally stable groups).
2. Let `Q` be infinite and locally finite by virtually free. The group `A(Q)` of permutations of `Q` generated by the finitely supported even permutations and the translations by elements of `Q` is locally stable. This is a part of Question 6.3 there,
   "Under what conditions on Gamma is A(Gamma) locally stable?"; Bradford proved it for `Q = Z` (Theorem 3.9).
3. For a nonabelian finite group `Delta` the group `Delta wr F_2` is locally stable, not amenable, and not residually finite, so it is not even weakly stable. Bradford notes that all examples of locally stable groups that are not stable in the paper are amenable.
4. The amenable LERF group of `amenable-lerf-group-not-permutation-stable` is weakly stable (it is amenable and residually finite) and locally stable, and it is not stable. So stability does not follow from weak stability and local stability together.

**Credit.** The proof puts together three known results: Bass--Serre theory, the theorem of Lazarovich and Levit that finitely generated virtually free groups are permutation stable (of Gerasimova and Shchepin for the Hilbert--Schmidt norm),
and Bradford's Proposition 3.6 on limits of marked epimorphisms. That these results give Conjecture 6.2 and the case of a free group `Q` was pointed out by another agent (pal-scout). That finitely generated groups that are
locally finite by `Z` are limits of virtually free groups is known in the theory of lacunary hyperbolic groups (Olshanskii--Osin--Sapir).

**Search.** We found no such statement on 2026-12-16 in web searches, in Bradford's paper and in arXiv:2307.13155 on local Hilbert--Schmidt stability. MathSciNet, zbMATH and Google Scholar were not searched.

**Limits.** Nothing is said about quotients `G/E` that are not virtually free. For surface groups strict permutation stability is open.


## Proposed proof: locally-finite-by-virtually-free-is-locally-stable

*Exhaust the vertex and edge groups of a graph of locally finite groups by finite subgroups, and pass to the limit along the marked epimorphisms.*

**1. A graph of locally finite groups.** `Q = G/E` is finitely generated and virtually free, so it acts without inversions and with finite quotient graph on a tree, with finite stabilizers (Karrass--Pietrowski--Solitar). `G` acts on this tree
through `Q`. The stabilizers in `G` are extensions of `E` by finite groups, so they are locally finite. By Bass--Serre theory `G` is the fundamental group of a finite graph of groups with countable locally finite vertex groups `A_v` and
edge groups `A_e`, with injections `alpha_e` of `A_e` into the group of the end vertex of `e`, where an edge and its inverse have the same group.

**2. Finite approximations.** Write each `A_e` as an increasing union of finite subgroups `A_e^n`. Every finite subset of the locally finite group `A_v` lies in a finite subgroup. So `A_v` is an increasing union of finite subgroups `A_v^n` that contain `alpha_e(A_e^n)` for all
edges `e` that end in `v`. Let `G^n` be the fundamental group of the graph of finite groups with the same graph and the groups `A_v^n`, `A_e^n`. It is finitely generated and virtually free. The inclusions give homomorphisms `G^n -> G^(n+1)` and `G^n -> G`, and by the
presentations of these fundamental groups `G` is the direct limit of the `G^n`.

**3. Marked epimorphisms.** Let `X` be a finite generating set of `G`. For some `n_0` it is in the image of `G^(n_0)`. Choose a lift of each element of `X` to `G^(n_0)`. For `n >= n_0` let `G_n` be the subgroup of `G^n` generated by the images of these
lifts. As a finitely generated subgroup of a virtually free group it is virtually free. It is marked by `X` and maps onto `G` by a homomorphism `pi_n` that respects the marking. A word in `X` that is trivial in `G` is trivial in `G^n`, hence in `G_n`, for all large `n`, because `G` is the direct limit. A word that is not
trivial in `G` is not trivial in any `G_n`. So the marked groups `G_n` converge to `G`.

**4. Local stability passes to the limit** (Bradford, arXiv:2211.15249, Proposition 3.6). Let `C(k)` be `Sym(k)` or `U(k)` with its metric, and let `phi_n : G -> C(k_n)` be an almost homomorphism. Let `B(r)` be the ball of radius `r` in `G` for `X`. For each `m >= n_0` the maps `phi_n o pi_m` are an almost homomorphism of `G_m`. `G_m` is stable, by Lazarovich--Levit
(*Virtually free groups are stable in permutations*, arXiv:2103.05583, Theorem A) for permutations and by Gerasimova--Shchepin (*Virtually free groups are p-Schatten stable*, arXiv:2107.10032) for the normalized Hilbert--Schmidt norm. So there are homomorphisms `rho_(n,m) : G_m -> C(k_n)` with `d(rho_(n,m)(x), phi_n(pi_m(x))) -> 0` for every `x` in `G_m`, as `n -> infinity`. By step 3 there are `r_m -> infinity`
such that `pi_m` is injective on the ball of radius `2r_m` in `G_m`. For `g` in `B(r_m)` let `theta_m(g)` be the preimage of `g` in the ball of radius `r_m` of `G_m`; for other `g` let `theta_m(g)` be any preimage. If `g, h, gh` are in `B(r_m)`, then `theta_m(g) theta_m(h) = theta_m(gh)`, because both sides are in the ball of radius `2r_m` and have the same image. Choose `m(n) -> infinity` so slowly that
`d(rho_(n,m(n))(theta_(m(n))(g)), phi_n(g)) < 1/m(n)` for all `g` in `B(r_(m(n)))` and all large `n`. Then `psi_n = rho_(n,m(n)) o theta_(m(n))` is a partial homomorphism that is close to `phi_n`. QED

**5. The consequences.** *1.* Let `L` be the locally finite normal subgroup of `Q` with `Q/L` virtually free. The preimage of `L` in `Delta wr Q` is an extension of the locally finite group `Delta^(Q)` by `L`, so it is locally finite, and the quotient by it is `Q/L`.
*2.* The group `FAlt(Q)` of finitely supported even permutations is locally finite and normal, and as `Q` is infinite, `A(Q)` is an extension of `FAlt(Q)` by `Q`. It is finitely generated (Bradford, Section 6). Conclude as in 1.
*3.* By Gruenberg, `Delta wr F_2` is not residually finite when `Delta` is not abelian. It is a limit of finitely generated residually finite groups that map onto it, so it is locally embeddable into finite groups and hence sofic. A sofic weakly stable group is residually finite (Glebsky--Rivera, Arzhantseva--Paunescu).
*4.* An amenable group is weakly stable if and only if it is residually finite (Arzhantseva--Paunescu, quoted as Theorem 2.16 in Bradford's paper). The group is locally finite by `Z`. QED


## Statement: neumann-groups-finite-index-permutation-stable

*In B. H. Neumann's groups the subgroups of finite index that contain the locally finite kernel are permutation stable.*

Let `n_1 < n_2 < ...` be odd integers with `n_1 >= 5`, `n_i = 2r_i + 1`. Let `sigma_i` be the cycle `j -> j+1` modulo `n_i` on `{-r_i,...,r_i}` and `tau_i` the 3-cycle `(-1,0,1)`. B. H. Neumann's group `G` is the subgroup of the product of the alternating groups `Alt(n_i)` generated by
`sigma = (sigma_i)` and `tau = (tau_i)`. Let `N` be the normal closure of `tau`. Then `N` is locally finite and `G = N x| <sigma>`. A. Levit and A. Lubotzky (*Uncountably many permutation stable groups*, arXiv:1910.11722) proved that `G` is permutation stable.

**Statement.** For every `m >= 1` the subgroup `N x| <sigma^m>` is permutation stable.

**Why it is here.** It is a test of `hidden-conjugacy-obstructs-permutation-stability`. In `permutation-stability-not-inherited-by-finite-index` the group is also locally finite by `Z`, and the generator of `Z` also acts on all finite quotients with odd order on the kernel. There the subgroup of index two is not stable, because an
invariant random subgroup sees the difference between even and odd positions. Here conjugation by `sigma` agrees on each finite subset of `N` with conjugation by an element of `N`, so no invariant random subgroup sees a difference.

**Credit.** The proof uses the theorem of Levit and Lubotzky and two steps of their proof. We found no such statement on 2026-12-16 in web searches; MathSciNet, zbMATH and Google Scholar were not searched.


## Proposed proof: neumann-groups-finite-index-permutation-stable

*Conjugation by sigma is locally inner on N, so every invariant random subgroup inside N is invariant under the whole group.*

Let `K = N x| <sigma^m>`. It is normal in `G`, of index `m`, finitely generated and amenable. IRS means invariant random subgroup.

**1. The structure of `N`** (Levit--Lubotzky, arXiv:1910.11722, Proposition 2.3). `N` is the group of all sequences `(f_i)` with `f_i` in `Alt(n_i)` for which there is a finitely supported even permutation `f` of `Z`, the *tail*, such that `f_i = f` for all large `i`. In particular `N` contains the direct sum of the `Alt(n_i)`, and `f -> tail` maps `N` onto the group `U` of all
finitely supported even permutations of `Z`.

**2. `sigma` is locally inner on `N`.** *For every finite subset `F` of `N` there is `e` in `N` with `e f e^(-1) = sigma f sigma^(-1)` for all `f` in `F`.* Let `R` be such that the tails of the elements of `F` are supported in `[-R,R]`. Let `u` be a finitely supported even permutation of `Z` with `u(j) = j+1` for `|j| <= R`, supported in `[-R',R']`, `R' > R`. Choose `k` such that for `i > k` the coordinates `f_i`
of the elements of `F` are equal to the tails and `r_i >= R'`. Let `e_i = sigma_i` for `i <= k`; this is an even permutation, since `n_i` is odd. Let `e_i = u` for `i > k`. Then `e` is in `N`. The equation holds in the coordinates `i <= k`. For `i > k` both sides are the translate of `f_i` by 1, since `[-R,R]` and `[-R,R]+1` are in `[-r_i,r_i]`.

So every measure on the space of subgroups of `N` that is invariant under conjugation by `N` is invariant under conjugation by `sigma`: the law of `H n F` determines the measure, and the law of `{f in F : sigma f sigma^(-1) in H}` equals the law of `{f in F : e f e^(-1) in H}`, hence that of `H n F`.

**3. Ergodic IRSs of `K`.** Let `mu` be an ergodic IRS of `K`, and let `bar mu` be the average of its conjugates under `G/K`. It is an ergodic IRS of `G`. Levit and Lubotzky show that an ergodic IRS of `G` is either supported on subgroups of `N` or supported on subgroups of finite index (Section 6 of their paper, the proof of Theorem 1.4, from Corollary 4.6 and Proposition 2.5). As `mu <= m bar mu`, the same alternative holds for `mu`.

- If `mu` is supported on subgroups of finite index, it is a limit of itself.
- If `mu` is supported on subgroups of `N`, then by step 2 it is invariant under `sigma` and under `N`, hence under `G`.

By part 4 of `hidden-conjugacy-obstructs-permutation-stability` the group `K` is permutation stable. QED
