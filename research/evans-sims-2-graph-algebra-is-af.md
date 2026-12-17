---
rg: 2
id: evans-sims-2-graph-algebra-is-af
kind: claim
title: "The C*-algebra of the second 2-graph of Evans and Sims, and of every 2-graph with the same skeleton, is AF and isomorphic to the stabilized CAR algebra"
distinct_from:
  k-graph-algebras-with-null-periodic-paths: "that is about all simple k-graph algebras with null periodic paths and rests on preprints; this is one skeleton, with a proof that does not need them."
---
**Status.** Proved by hand on 2026-12-16, with the whole proof below. Two AI referees read the proof separately and found no gap. The paragraph "K-theory" was rewritten after the first reading; the first referee had computed the same groups independently, and the second checked the new paragraph. No human has reviewed it, and there is no Lean proof. The proof uses theorems of Hirshberg and Orovitz and of Matui and Sato, quoted below.

**Distance to print.** The result is about half a page away from printed theorems of 2026. The K-theory, the trace and the simplicity are in the paper of Evans and Sims. What was missing is that the algebra absorbs the Jiang-Su algebra. For groupoids that are principal this follows from preprints of October 2026 (Elek and Timár; Liu, Ma and Wu). The half page is Step 1 below, which replaces "principal" by "almost every point has trivial isotropy".

## Statement

Let `S` be this 2-coloured graph. The vertices are `v(i,j)` for `i, j ∈ Z`. Each vertex `v(i,j)` is the range of four edges:

    e_1 from v(i,j+1),   e_2 from v(i+1,j+1)      (degree (1,0)),
    f_1 from v(i-1,j+1), f_2 from v(i,j+1)        (degree (0,1)).

A 2-graph with skeleton `S` is given by a choice at each vertex. The paths `e_1 f_1` and `e_2 f_2` can be rewritten in only one way. For the other two there are two rules, `e_1 f_2 = f_1 e_2, e_2 f_1 = f_2 e_1` (rule I) and `e_1 f_2 = f_2 e_1, e_2 f_1 = f_1 e_2` (rule II).

D. G. Evans and A. Sims ([arXiv:1112.4549](https://arxiv.org/abs/1112.4549), J. Funct. Anal. 263, 2012, Section 6) study two of them, `Λ_I` with rule I everywhere and `Λ_II` with rule II everywhere. They show that `C*(Λ_I)` is Morita equivalent to the UHF algebra `M_(2^∞)`. About the other one they write in Remark 6.13: "We have been unable to determine whether C*(Λ_II) is indeed an AF algebra, and leave this interesting question open."

**Theorem 1.** Let `Λ` be any 2-graph with skeleton `S`. Then `C*(Λ)` is AF, and `C*(Λ) ≅ M_(2^∞) ⊗ K`. For each vertex projection `p` we have `p C*(Λ) p ≅ M_(2^∞)`. In particular `C*(Λ_II) ≅ C*(Λ_I)`.

It follows from a general statement.

**Theorem 2.** Let `G` be a Hausdorff ample second countable groupoid with compact infinite unit space `X`, such that
1. `G` is minimal and `C*_r(G)` is nuclear;
2. there is exactly one invariant probability measure `μ` on `X`, and `μ`-almost every point has trivial isotropy;
3. the orbit relation of `G` is hyperfinite up to a `μ`-null set (this follows from condition 1: for étale groupoids nuclearity of `C*_r(G)` implies that `G` is amenable, and then the theorem of Connes, Feldman and Weiss applies);
4. if `U, V ⊂ X` are clopen and `μ(U) < μ(V)`, there is a compact open bisection `S` with `s(S) = U` and `r(S) ⊂ V`.

Then `C*_r(G)` is simple and absorbs the Jiang-Su algebra `Z`.

Points with isotropy may be dense. This is the case for `Λ_II`. Below, `≾` is Cuntz comparison.

## What was known

- Evans and Sims proved that `C*(Λ_II)` is simple, has one trace up to scaling, embeds into an AF algebra, and has the ordered K-theory of `M_(2^∞)`. The periodic paths of `Λ_II` are dense, so the path groupoid is not principal.
- L. O. Clark, A. an Huef and A. Sims ([arXiv:1508.02746](https://arxiv.org/abs/1508.02746), Section 7.2) proved that `C*(Λ)` embeds into an AF algebra for every 2-graph `Λ` with skeleton `S`.
- A. an Huef and D. P. Williams ([arXiv:2412.10241](https://arxiv.org/abs/2412.10241), page 2) note that `C*(Λ_I)` and `C*(Λ_II)` are isomorphic if both have finite nuclear dimension.
- I. Mitscher and J. Spielberg ([arXiv:2106.14032](https://arxiv.org/abs/2106.14032)) found other groupoids that are not principal and have AF algebras. They also use classification.
- G. Kopsacheilis and W. Winter ([arXiv:2508.04837](https://arxiv.org/abs/2508.04837), 2025, page 5) write that the question whether the algebra of Evans and Sims is `M_(2^∞)` "was left unanswered", and that the problem disappears if one tensors with `M_(2^∞)`. D. Pask ([arXiv:2607.27691](https://arxiv.org/abs/2607.27691), 2026, Remark 3.10) calls it open.
- X. Ma and J. Wu ([arXiv:2011.01182](https://arxiv.org/abs/2011.01182), Corollary 13.14) proved that the algebra of a minimal almost finite ample groupoid is tracially `Z`-stable, also if the groupoid is not principal. Step 1 below together with condition 4 is close to almost finiteness. We give a direct proof.
- C. Liu, X. Ma and J. Wu ([arXiv:2610.08511](https://arxiv.org/abs/2610.08511), October 2026, Theorem B) proved that condition 4 holds for every minimal topologically amenable ample groupoid with compact unit space. For the skeleton `S` it is elementary, and we do not need their theorem.
- Towers up to small measure, as in Step 1 below, are known in two cases. E. Gardella and others ([arXiv:2405.04343](https://arxiv.org/abs/2405.04343), Theorem A) have them for essentially free actions of amenable groups on zero-dimensional spaces. G. Elek and Á. Timár ([arXiv:2610.06713](https://arxiv.org/abs/2610.06713), October 2026, Theorem 1) prove almost finiteness for principal minimal amenable ample groupoids with an invariant probability measure. The groupoid of `Λ_II` is not principal.
- K. Li and J. Zhang ([arXiv:2401.15546](https://arxiv.org/abs/2401.15546), Corollary 3.17) proved for amenable étale groupoids that every tracial state over `μ` is the canonical one if and only if almost every point has trivial isotropy. The paragraph "One trace" below is a short direct proof of what we need.
- Three related results that we know only from excerpts or abstracts: P. Ara, C. Bönicke, J. Bosa and K. Li ([arXiv:2002.12221](https://arxiv.org/abs/2002.12221), Corollary B) on `Z`-stability for almost finite groupoids; K. Li and X. Ma ([arXiv:2311.00649](https://arxiv.org/abs/2311.00649)) on almost finiteness in measure and essential freeness for actions of certain groups; and O. Bratteli, D. E. Evans and A. Kishimoto (1993), who found AF algebras from an action of the infinite dihedral group that is not free.
- On 2026-12-16 we made about forty web searches, looked at the papers named here, and went through the titles of the 43 papers that cite Evans and Sims, as listed by Semantic Scholar. We found no earlier answer. MathSciNet, zbMATH, Google Scholar and MathOverflow were not searched.

## The groupoid of Λ

Let `Λ` have skeleton `S`, fix a vertex `v(i_0,j_0)`, and let `p` be its projection. Let `G` be the path groupoid restricted to the compact open set `X = Z(v(i_0,j_0))` of the infinite paths with this range. Then `C*(G) = p C*(Λ) p`. The path groupoid of a row-finite `k`-graph without sources is Hausdorff, ample, second countable and amenable, and its algebra is nuclear and satisfies the UCT (A. Kumjian and D. Pask, *Higher rank graph C\*-algebras*, New York J. Math. 6, 2000). This gives condition 3 and a part of condition 1. We say that `v(i,j)` is in row `j`. Each edge goes from one row to the next, and along it `i` changes by at most 1.

*`G` is minimal.* We show that `Λ` is cofinal. Let `z` be an infinite path with range `v(k,l)` and let `w = v(k',l')`. Then `z(n,n)` is a vertex `v(i, l+2n)` with `|i - k| <= n`, because `n` of its edges move only to one side and the other `n` only to the other side. There is a path from `v(i,j)` to `w` if `j >= l'` and `|i - k'| <= j - l'`. For large `n` this holds.

*Condition 4, and the measure.* The sources of `e_1, e_2` at `v(i,j)` are `v(i,j+1), v(i+1,j+1)`. The sources of `f_1, f_2` at `v(i+1,j)` are the same two vertices, in this order. So

    Z(e_1, f_1) ∪ Z(e_2, f_2),   with e_1, e_2 at v(i,j) and f_1, f_2 at v(i+1,j),

is a compact open bisection from `Z(v(i+1,j))` onto `Z(v(i,j))`. (Evans and Sims use this partial isometry for the K-theory.) So for fixed `j` all sets `Z(v(i,j))` are equivalent by compact open bisections. If `λ` is a path with source in row `j`, then `Z(λ)` is equivalent to them too. And `Z(λ)` is the disjoint union of the two sets `Z(λ e_1)` and `Z(λ e_2)`, which belong to row `j+1`.

Every compact open set is a finite disjoint union of sets `Z(λ)`. By splitting along `e`-edges we can take all sources in one row `J`, for every large `J`. So an invariant probability measure `μ` on `X` must have

    μ(Z(λ)) = 2^(j_0 - j)   if the source of λ is in row j.

These values are consistent, because for each degree `(m,n)` there are `2^(m+n)` paths with a given range. So they define a measure. It is invariant, because the bisections `Z(λ,ν)` with `s(λ) = s(ν)` are a base of the topology, and they map cylinder sets to cylinder sets of the same measure. So there is exactly one `μ`. If `μ(U) <= μ(V)`, write both sets with sources in one row `J`. All pieces are equivalent, and `V` has at least as many as `U`. An injection of the pieces gives the bisection `S`.

*Condition 2.* Take an isotropy arrow at the path `z`. Its degree is of the form `(d,-d)`, because each edge changes the row by 1. If `d = 0` the arrow is a unit. Let `d > 0` (otherwise take the inverse). Then there are `a, b` such that `z(a+m+d, b+n) = z(a+m, b+n+d)` for all `m, n >= 0`. From `z(a+m, b+n)` the first vertex is reached by `d` edges `e`, which change `i` by 0 or `+1` each. The second is reached by `d` edges `f`, which change `i` by 0 or `-1` each. So all these changes are 0, and after `(a,b)` the path `z` has only the edges `e_1` and `f_2`. Then `z` is determined by its beginning up to `(a,b)`. There are countably many such `z`. A single path has measure 0, so they are a null set.

## Proof of Theorem 2

`μ` has full support, because `G` is minimal. It has no atoms: a point of positive measure would have a finite orbit, and `X` is infinite. By condition 2 the points with trivial isotropy are dense. So `A = C*_r(G)` is simple.

We show that `A` is tracially `Z`-absorbing in the sense of Hirshberg and Orovitz: for `n`, a finite set `F ⊂ A`, `ε > 0` and a nonzero `a ∈ A_+` there is a completely positive contractive order zero map `φ: M_n -> A` with `1 - φ(1) ≾ a` and `‖[φ(x), y]‖ < ε` for `‖x‖ <= 1`, `y ∈ F`. By their theorem a simple separable unital nuclear algebra with this property absorbs `Z`.

The elements `1_B`, for compact open bisections `B`, span a dense subspace of `A`. So we may take `F = {1_B : B ∈ 𝔅}` with `𝔅` finite and closed under inverses. Because `G` is topologically free, there is a nonzero `f ∈ C(X)_+` with `f ≾ a` (Brown, Clark and Sierakowski, *Purely infinite C\*-algebras associated to étale groupoids*, [arXiv:1403.4959](https://arxiv.org/abs/1403.4959), Lemma 3.2). Take a nonempty clopen `V` inside `{f > ‖f‖/2}`. Then `1_V <= (2/‖f‖) f`, so `1_V ≾ a`. Fix `δ` with `0 < 3δ < μ(V)`, and `m > n^2/ε`.

**Step 1. Towers.** *There are finitely many clopen sets `V_a`, for each `a` compact open bisections `B_(a,1), ..., B_(a,l_a)` with source `V_a`, and numbers `h(a,i) ∈ {0, 1/m, ..., 1}`, such that*
- *the sets `r(B_(a,i))` are pairwise disjoint, for all `a` and `i`;*
- *if `h(a,i) > 0` and `B ∈ 𝔅`, then either `r(B_(a,i))` does not meet `s(B)`, or `B B_(a,i) = B_(a,i')` for some `i'`, and then `|h(a,i) - h(a,i')| <= 1/m`;*
- *the union of the `r(B_(a,i))` with `h(a,i) = 1` has measure more than `1 - δ`.*

Proof. Leave out an invariant null set, so that isotropy is trivial and the orbit relation is the union of finite Borel relations `E_1 ⊂ E_2 ⊂ ...`. Call `x, y` neighbours if an arrow of some `B ∈ 𝔅` joins them. Each point has at most `|𝔅|` neighbours. Let `D_N` be the set of the points with a neighbour outside their `E_N`-class. The sets `D_N` decrease to the empty set, so `μ(D_N) -> 0`. Let `h(x)` be the minimum of 1 and `1/m` times the distance from `x` to `D_N` in the neighbour graph. The set `{h < 1}` consists of the points at distance less than `m` from `D_N`. Its measure is at most `(1 + |𝔅|)^m μ(D_N)`, since `μ` is invariant. Choose `N` such that this is less than `δ/3`. If `h(x) > 0`, all neighbours of `x` are in the class of `x`, and `h` changes by at most `1/m` there.

Choose a Borel set `T` that meets each `E_N`-class in one point. For `x ∈ T` write the class of `x` as `r(B_1 x), ..., r(B_l x)`, with `B_i` from a countable base of compact open bisections. The type of `x` is the list of the `B_i`, of the values `h_i = h(r(B_i x))`, and of the following table: for `h_i > 0` and `B ∈ 𝔅`, whether `r(B_i x) ∈ s(B)`, and if so, the index `i'` with `B B_i x = B_(i') x`. This index exists, because the range is in the class and isotropy is trivial. There are countably many types, and we can choose them in a Borel way. Take finitely many types `a` such that the classes of all other types have total measure less than `δ/3`. Let `T_a` be the set of the points of type `a`, and choose compact sets `K_a ⊂ T_a` such that the sum of `l_a μ(T_a \ K_a)` is less than `δ/3`.

The compact sets `r(B_i K_a)` are pairwise disjoint. The sets `s(B)` are clopen, and `B B_i ∩ B_(i')` is open. So all the properties in the type, and the disjointness, hold on a clopen neighbourhood `V_a` of `K_a`. Restrict the `B_i` to `V_a`. The number `h(a,i)` is the constant `h_i` of the type `a`. It is not compared with the function `h` at points outside `K_a`. ∎

The set `V_a` may contain points with isotropy. This does no harm.

**Step 2. The matrices.** By condition 4, and because `μ` has no atoms, there are disjoint clopen sets `V_(a,1), ..., V_(a,n) ⊂ V_a` and compact open bisections `S_(a,j)` from `V_(a,1)` onto `V_(a,j)`, such that the rest of `V_a` has measure at most `δ μ(V_a)`. (Take `V_(a,1)` of measure `t` slightly less than `μ(V_a)/n`. If `j-1 < n` sets are chosen, the rest has measure more than `t`, so condition 4 gives the next one.) Put

    φ(e_jk) = sum over a and i of  h(a,i) 1_[B_(a,i) S_(a,j) S_(a,k)^(-1) B_(a,i)^(-1)].

Without the factors `h(a,i)` these are matrix units, because the `r(B_(a,i))` are disjoint. The function `h`, with value `h(a,i)` on `r(B_(a,i))` and 0 elsewhere, is in `C(X)` and commutes with them. So `φ` is completely positive, contractive and of order zero.

**Step 3. The rest is small.** `1 - φ(1)` is a function with values in `[0,1]`. It is 0 on the part of `{h = 1}` that lies in some `r(B_(a,i) V_(a,j))`. So it is at most `1_W` for a clopen `W` with `μ(W) <= δ + δ < μ(V)`. By condition 4, `1_W ≾ 1_V ≾ a`.

**Step 4. The matrices almost commute with F.** Let `B ∈ 𝔅` and `b = 1_B`. By Step 1, for `h(a,i) > 0` the product `B B_(a,i)` is empty or equal to `B_(a,i')`. The map `i -> i'` is injective, and `B^(-1)` gives the inverse map. So

    b φ(e_jk) - φ(e_jk) b = sum of (h(a,i) - h(a,i')) 1_[B_(a,i') S_(a,j) S_(a,k)^(-1) B_(a,i)^(-1)],

over the pairs `(i,i')` for which at least one of the two values is not 0. The terms have pairwise disjoint sources and pairwise disjoint ranges, and all coefficients have absolute value at most `1/m`. So the norm is at most `1/m`. For `‖x‖ <= 1` we get `‖[φ(x), b]‖ <= n^2/m < ε`. ∎

## Proof of Theorem 1

Let `A = p C*(Λ) p = C*(G)`. By Theorem 2 it is simple and absorbs `Z`. It is unital, separable and nuclear and satisfies the UCT.

*One trace.* The measure `μ` gives a tracial state. Let `τ` be any tracial state. On `C(X)` it is given by an invariant measure, so by `μ`. Let `B` be a compact open bisection without units. We show `τ(1_B) = 0`. For almost every `x ∈ s(B)` the arrow of `B` at `x` does not end at `x`. So `x` has a clopen neighbourhood `U` such that `BU` maps `U` to a set disjoint from `U`, and then `τ(1_(BU)) = τ(1_(BU) 1_U) = τ(1_U 1_(BU)) = 0`. Finitely many disjoint sets of this kind cover `s(B)` up to a clopen set `R` of small measure, and `|τ(1_(BR))| <= μ(R)^(1/2)`. So `τ(1_B) = 0`, and `τ` is unique. It is faithful, because `A` is simple.

*K-theory.* We do it by hand. It uses only the skeleton, so it is the same for every choice of rules.

Let `Λ'` be the skew product of `Λ` with `Z` by the first coordinate of the degree. Its vertices are `(v(i,j), n)`. The edges `e` go from `n+1` to `n`, the edges `f` from `n` to `n`. So a path of degree `(s,t)` from `(v(i',j'), n')` to `(v(i,j), n)` has `s = n' - n` and `s + t = j' - j`. So the degree is given by the ends: with `N(v(i,j),n) = (n, j-n) ∈ Z^2` it is the difference of the values of `N`. By Kumjian and Pask (Lemma 5.4 of their paper) `D = C*(Λ')` is then AF. It is the limit over `N ∈ Z^2` of the algebras `D_N`, the direct sums of one algebra of compact operators for each vertex in level `N`. The vertices in level `N` are numbered by `i ∈ Z`. So `K_0(D_N)` is the ring `Z[x, 1/x]`, where the vertex number `i` is `x^i`. The maps to the next levels are given by the edges: the multiplication with `1 + x` for `e`, and with `1 + 1/x` for `f`. So

    K_0(D) = Q = Z[x, 1/x, 1/(1+x)],   K_1(D) = 0,
    class of (v(i,j), n)  =  x^i (1+x)^(-n) (1+1/x)^(-(j-n)).

The shift `n -> n+1` is an automorphism `β` of `D`, and `C*(Λ) ⊗ K` is isomorphic to `(D ⋊ Z) ⊗ K` (duality for skew products). On `K_0(D)` it is the multiplication with `(1+1/x)/(1+x) = 1/x`. The sequence of Pimsner and Voiculescu gives

    K_1(C*(Λ)) = kernel of 1 - 1/x on Q = 0,    K_0(C*(Λ)) = Q/(1 - 1/x) = Z[1/2],

because `Q` has no zero divisors, and `x = 1` turns `1/(1+x)` into `1/2`. The class of `v(i,j)` is `2^(-j)`. (The formula of D. G. Evans, [arXiv:math/0406458](https://arxiv.org/abs/math/0406458), Proposition 3.16, gives the same groups.)

The trace of `A`, multiplied by a constant, is this isomorphism, because it has the same values on the vertices, and these generate the group. With the factor for which `[p] -> 1` we have `K_0(A) = K_0(C*(Λ)) = Z[1/2]`. The multiples `m [v]` with `m > 0` are positive, and nonzero positive elements have positive trace. Each positive number in `Z[1/2]` is the class of such a multiple. So this is an isomorphism of ordered groups. `M_(2^∞)` has the same invariant.

*Classification.* `A` is quasidiagonal, because it embeds into an AF algebra (Clark, an Huef and Sims). It has strict comparison, because it absorbs `Z` (M. Rørdam). H. Matui and Y. Sato ([arXiv:1303.4371](https://arxiv.org/abs/1303.4371), Corollary 6.2) proved that unital separable simple nuclear quasidiagonal algebras with one trace, strict comparison and the UCT are classified by the Elliott invariant. So `A ≅ M_(2^∞)`.

*All of `C*(Λ)`.* `C*(Λ)` is simple, because `Λ` is cofinal and almost every path has trivial isotropy. So `p` is full, and `C*(Λ)` is Morita equivalent to `M_(2^∞)`. `C*(Λ)` is a hereditary subalgebra of `C*(Λ) ⊗ K ≅ M_(2^∞) ⊗ K`, and hereditary subalgebras of AF algebras are AF. So it is AF. The projections of the vertices `v(i,j_0)`, `i ∈ Z`, are orthogonal and have the same positive trace. So the scale of `C*(Λ)` is the whole positive cone of `Z[1/2]`, as for `M_(2^∞) ⊗ K`. By Elliott's theorem the two algebras are isomorphic. ∎

## What it shows

- The algebra does not see the factorisation rules. There are uncountably many choices of rules, and all give `M_(2^∞) ⊗ K`.
- For `Λ_II` the usual diagonal subalgebra is a Cartan subalgebra, but not a C\*-diagonal (Evans and Sims, Remark 6.13). So it is not conjugate to the diagonal of the AF algebra.
- The points with isotropy are dense for `Λ_II`, but they have measure 0. Towers that miss a set of small measure are enough, because clopen sets can be compared by their measure.

## Where it stops

- Condition 4 is easy here, because all vertices in a row are equivalent. By the theorem of Liu, Ma and Wu it holds for the corners of every simple 2-graph algebra. Condition 2, that the paths with isotropy are a null set, does not hold in general. The page `nuclear-dimension-of-simple-k-graph-algebras` shows what can be done without it.
- Where Theorem 2 applies, the nuclear dimension is at most 1 (Castillejos, Evington, Tikuisis, White and Winter, Invent. Math. 224, 2021).
- Theorem 2 is for one invariant measure. For infinitely many extreme ones Step 1 would have to be uniform.
