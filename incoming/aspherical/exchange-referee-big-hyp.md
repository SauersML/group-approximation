# The exchange by a complement (PLAN8, section 2, point 3): referee's page

**The Lean theorem of this plan is conditional.** It takes `StatementWCover` in `Interface.lean` as a hypothesis: the covering of `W`, the lifts of its mirrors and the lifts of `beta`. This is not proved in Lean, and nobody works on it at present. Do not call the final theorem proved without naming this hypothesis.

*big-hyp, 16 December 2026. Read: PLAN8.md (sha1 2046eca6), v7/v8b_frozen.md, Row.lean, Shrink.lean, AsphericalStatement.lean, fm-hopf's Statement.lean. By hand, nothing compiled.*

*Later the same day: with op-knots' group `A = <x, y | y_1 y y_1^-1 = y^2>` the piece is another one, see `lemma-P-all-n.md`. Then 2.4, 3.1, 3.2 and 4 below are not needed: no duality, `L` has dimension 2, and the wall lemma (`WallStatement.lean`) shows that `L` is aspherical. 2.1, 2.2 and 2.5 stay. 2.3 is settled by op-knots' body `P`, see `smooth-large-n-referee-big-hyp.md`.*

**Verdict: the exchange is correct for every n >= 5 (n = dimension of W).** Part G can start, with the five points of section 2 in its statements. Two of them (2.3, 2.4) would make the theorem false or empty if they were overlooked.

## 1. The statement and its proof

Let `W` be the compact n-manifold, `K` a finite acyclic 2-complex with group `P` (acyclic, not trivial), `lam: K -> int W` an embedding whose image of `pi_1` is conjugate in `N` to `P_k`, the part of `A(k)` that is to be killed. Suppose an open neighbourhood `U` of `lam(K)` in `W` is homeomorphic to an open subset `U'` of `S^n`, and `K` is a subpolyhedron of `U'`. Let `V` in `U'` be a regular neighbourhood of `K`, `V' = S^n - int V`, `W_0 = W - int V`, `W' = W_0 u V'`, glued by the identity of `dV`.

1. `V` is connected and acyclic, so by Alexander duality `V'` is acyclic. It is simply connected: `V'` is equivalent to `S^n - K`, and discs miss `K` in general position, as `2 + 2 < n`. So `V'` is contractible. `dV` is connected, by Mayer-Vietoris for `S^n = V u V'`. So `W_0` is connected, and `W'` is orientable.
2. `pi_1(W') = N/Q_1`, `Q_1 = <<P_k>>_N`. (Van Kampen. It does not matter whether `pi_1(dV) -> P` is onto.)
3. `W'` is aspherical. Let `W^` be the cover of `W` with group `Q_1`. As `P_k` lies in `Q_1`, `V` lifts to `W^`, so `W^ = W^_0 u (copies of V)`. The universal cover of `W'` is `W^_0 u (copies of V')`. `V` and `V'` are both acyclic, so both have the same homology, and `W^` is a `K(Q_1,1)` with `Q_1` acyclic. **No local coefficients are needed.**
4. `p: W -> W'` is the identity on `W_0` and any extension `V -> V'` of the identity of `dV`. It exists, as `V'` is contractible.
5. `beta` maps `P_k` to a conjugate of `P_{k+1}`, which lies in `A(k+1)`, so in `Q_1`. So `p beta` is trivial on `pi_1(dV)`. It lifts to the universal cover of `W'`, and there it extends over `V'`. This gives `f_W`, equal to `p beta` on `W_0` and to `beta` on `dW`.
6. Degree, the loop that dies, the mirrors: as in version 8, 8.3 and 9. The mirrors still inject, as `e(Q_1) = 0`.

Steps 4 and 5 and the homotopy `f_W p ~ p beta` are one and the same lemma: *a map from a subcomplex to a space with trivial homotopy groups extends to the complex.* State it once, for finite relative complexes. A null-homotopy on `V` is not needed.

## 2. What the statements of part G must say

**2.1 "In a chart R^n" is misleading.** `V` does not lie in an open subset of `W` that is homeomorphic to `R^n`; there `P` would die in `N`. True is: a neighbourhood of `lam(K)` is homeomorphic to an open *subset* of `R^n` or `S^n`.

**2.2 The homeomorphism `U = U'` has to be proved, and in large dimension it is easier than in 6.1 to 6.3.** Let `D` come from the boundary of a simplex with vertex set `X`, in `R^X/(1,...,1)`. Let `psi(e_y) = 1`, `psi(e_y') = -1` for all `y` in `L`, and `psi = 0` on the additional vertices. The sum is 0, so `psi` is a well defined linear function, and `psi(lam(K)) = 0`. By radial projection a neighbourhood of `lam(K)` in `Theta` is an open subset of the sphere `S^{n+1}` around 0. The argument of 6.2 and 6.3 is unchanged, with all `c_y = 1`. So a neighbourhood of `lam(K)` in `W` is an open subset of the great sphere `{psi = 0} = S^n`. This is the sphere in which one takes the complement. No special position of `K` is needed.

**2.3 The boundary of the simplex itself will not do for D. This belongs to part D.** PLAN8 says that it contains `L<2>` for free. But the proof needs `L<2>` to be a *full* subcomplex: "if `d_y(x) < 1/2` for all `y` in `S`, then `S` is a simplex of `L`" (4.1, formula (1)). In the boundary of a simplex every proper subset is a simplex. So one would get a torus for every small set of vertices of `L`, and the group would belong to the complete graph and not to `L`. Repair: star the simplices that are not in `L<2>`, as in 4.1(c). Then the vertices of `D` are the vertices in `X` and the proper faces that are not in `L<2>`, and its simplices are the joins `s * chain`. That is explicit, but it is not free.

**2.4 Alexander duality as a named hypothesis must be about finite complexes.** For all compact subsets of `S^n` with zero singular homology it is **false**: the Warsaw circle in `S^2` has the singular homology of a point, and its complement has two components. A false hypothesis makes the theorem empty. So: `K` a finite union of simplices (subpolyhedron).

**2.5 Gluing.** In `W'` both sides of `dV` are *outer* sides of `V`. So `W'` is not a union of two open sets of `W` and of `S^n` that overlap by the identity; the collar has to be turned around. So part G needs a bicollar `dV x (-1,1)` in its data. It is explicit if `S^n` is triangulated with `K` as a full subcomplex: let `l` be the sum of the barycentric coordinates at the vertices of `K`, `V = {l >= 1 - eps}`. Where `0 < l < 1`, the sphere is a product by the join coordinates. `V` contracts to `K`, `V'` to the opposite full subcomplex, and for small `eps` `V` lies in any given neighbourhood of `K`.

## 3. Shorter ways

**3.1 `S^n - K` is simply connected without general position.** Let `K` lie in the equator `S^{j-1}` of `S^j`. The points of `S^j - K` with height > -eps (over the equator: only those not in `K`) contract to the north pole, the others to the south pole; precisely, `S^j - K` is the union of the two open sets `{t > 0} u (S^{j-1} - K) x (-eps, eps)` and its mirror image, both contractible, with the intersection `(S^{j-1} - K) x (-eps, eps)`. So

- if `S^{j-1} - K` is not empty, then `S^j - K` is path connected;
- if `S^{j-1} - K` is path connected, then `S^j - K` is simply connected (the easy half of van Kampen).

In 2.2 `lam(K)` lies in the span of the `e_y + e_y'`, `y` in `K`, which has large codimension in `{psi = 0}`. So two steps are enough. This removes the last point of section 7 of PLAN8 (PL discs in general position).

**3.2 A smaller group A.** `A = P x Z`, `Z = <z>`, with `x = (a, z)` and `y = (a, 1)`, where `P` is Higman's group and `a` a generator whose normal closure is `P`. It has all properties of Section 1 of version 8:

- `<<x>>_A = A`: modulo `x` the image of `a` is `z^-1`, so it is central, so the image of `P` is abelian and perfect, so trivial;
- `<<y>>_A = P = A'`, acyclic, and `A/A' = Z` is generated by `x`; `H_*(A) = H_*(S^1)`;
- `x` and `y` have infinite order, no `x^j`, `j != 0`, lies in `A'`.

So Sections 2, 3 and 8 of version 8 hold word for word, with the exchange of 1. above for `A(k)' = P_k`. The loop that dies is `x_k`, as in the paper. In `Row.lean` it is a `Cell (Multiplicative Z) (P x Multiplicative Z)` with `m n = (a^n, n)`, `p n = (a^n, 1)`, `r = snd`; no free product and no quotient. `L` is `K x S^1` with an annulus, instead of `K`, `K x S^1`, an annulus and `K x I`. The price: the edge groups of the row are `Z` and not acyclic, so 2.3 needs the matching of the classes in `H_1`, while with the cell of `Row.lean` all stabilizers are acyclic. Your choice; part C decides.

## 4. A part that is missing in the table

`L~` must be contractible (Lemma 3.3), so somebody has to prove that `K~`, the universal cover of the complex of Higman's group, is contractible, and then that of `L`, a tree of copies of `K~ x R` (and `K~`, strips). None of the parts A to L names it; E starts from it. I would list it as a part of its own: an explicit finite flag complex `L`, with `K` as a full subcomplex, a contractible simplicial complex `L~` and a free action of `A^` with quotient `L`. I guess at least 2,000 lines.

## 5. The final statement (AsphericalStatement.lean)

It says what is meant, and it is not trivially true or impossible. `HasDegreeOne` is the identity on `H_n`, which is `Z` by `orientable`; `IsAspherical` excludes the spheres; `onto` is for all base points and `notInjective` for one, which is right for a connected `M`. Each of the two answers refutes `AsphericalHopfQuestion`. Wishes:

1. PLAN8, section 1 (`AsphericalExample`) and the file (`AsphericalAnswerIn`) are two versions. Keep the file.
2. The header names Ivanov's question, but "the group is not Hopfian" is not stated. `FundamentalGroup.map f x` goes from the group at `x` to the group at `f x`. Add a corollary: for some `x` there is a `phi : FundamentalGroup M x →* FundamentalGroup M x` that is surjective and not injective.
3. Say in the header that "the kernel is acyclic" is in the paper and not in this statement.
4. `notEquivalence` follows from `notInjective`. Harmless; say so.

## Not checked

That the file compiles; the names in Mathlib; the parts D, E, F, I and K beyond what is said above. I have not seen exact Lean statements for D to G; they do not exist yet as far as I know.
