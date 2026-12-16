VERDICT: correct
REVIEWER: referee-a4e14735
PROVER: ga-higman

# Review of `bi-orderable-higman-is-a-question-about-free-groups-proof`, 16 December 2026

The reviewer is a fresh AI agent that saw only the two pages and the source of arXiv:1503.01736. Checked by thought only. The small remarks were applied afterwards; the reviewer has not read the new wording.

Review of `bi-orderable-higman-is-a-question-about-free-groups` and its proof, 16 December 2026. Reader: a Claude agent, not a human expert. Everything was checked by hand, line by line. I read the source of arXiv:1503.01736 for (O5). I did not open the paper of Aanderaa and Cohen, nor Bludov-Glass or Bergman; what I say about them is from memory and marked so.

# What I checked and how

## 1. (O1)-(O5) and Lemma 0

- (O1), (O2): direct. In (O2) the comparison inside `lV` does not depend on `l`, because the order of `V/U` is `V`-invariant.
- (O3): `(k u) k' U = k (u k' u^-1) U`, so `L` acts on `K` by order automorphisms.
- (O4): the stabilizer of the point `lU` in `L_1` is `L_1 n l U l^-1`. Correct.
- (O5): quoted correctly. "Left relatively convex" is defined there as: the left `G`-set `G/G_0` has a `G`-invariant order, with no assumption that `G` is left orderable. That is "`L/U` is ordered". `th:fund` asks for the image of each edge map to be left relatively convex in its vertex group (for a loop: both images), and concludes for each vertex group. The graph may be infinite, which Step 1 may need. I also re-proved the underlying order on the vertices of a tree: the number (orientation sum + turn sum) along a reduced path is odd, it changes sign when the path is reversed, and transitivity follows by looking at the centre of the tripod of three vertices.
- Lemma 0: `x_(lU) = l x l^-1` is well defined because `x` commutes with `U`. In the Magnus order the lowest-degree part of `ww' - 1` is that of one factor, or the sum of two positive parts. Conjugation in the free group does not change the lowest-degree part. `L` permutes the variables and preserves their order, hence the lexicographic order of monomials. Infinite rank does no harm, since each element uses finitely many variables. `Q/L` is ordered by (O3).

## 2. Theorem 2

- `Phi` is free on the vertices and there are no inversions, so it is free on edges too. So `T` is the universal cover of `T/Phi`, and `Phi` is the free fundamental group.
- `Phi/[Phi,Phi] = H_1(T/Phi) = ker(Z[E/Phi] -> Z[V/Phi])`. The map by paths is additive, is independent of `v` (the two correction terms are identified modulo `Phi`), and is injective by Hurewicz. Equivariance: `k [k^-1 v, phi k^-1 v] = [v, k phi k^-1 v]`. Since the directions of edges are invariant, `K` acts on `Z[E/Phi]` by permutations without signs. This is where "chosen invariantly" is needed, and it is there.
- Lower central series: for a free group of any rank, `gamma_n/gamma_(n+1) = Lie_n(A)`, naturally in `A`. The free Lie ring on a free abelian group embeds in its tensor ring. `A` is free abelian as a subgroup of `Z[X]`, so `A^(tensor n) -> Z[X]^(tensor n) = Z[X^n]` is injective by flatness. Infinite rank follows by direct limits. Everything is natural for automorphisms of `A` that come from `K`.
- Two-sided invariance: positive elements are closed under products and under conjugation by all of `K`, in particular by `Phi`; exactly one of `w, w^-1` is positive, by residual nilpotence. The extension to `K` over `K/Phi` is standard.
- Test on a group that is not bi-orderable: for `<a,t | t a t^-1 = a^-1>` acting on a line, `Phi` must miss `<a>`, and then `K/Phi` is not bi-orderable. So the hypothesis fails, as it must.

## 3. Section 2 (easy direction)

`L n (F x 1) = R`. `H = (1 x D) x| L`, since `L` meets `1 x D` trivially and together they generate `H`. `L` acts on `D` by inner automorphisms, so (O3) applies. Correct.

## 4. Section 3, Steps 0 and 1

- Step 0: the intersection, the identification `(H x F)/(L x F) = H/L`, and `(h,f) = (h f^-1, 1)(f,f)` are right. The new `H` is finitely presented and bi-orderable, and the new `L` is finitely generated.
- `L'`: an alternating word in elements of `F - R` and `t(F - R)t^-1` has no pinch, because `F n L = R`. So by Britton's lemma `L' = F *_R tFt^-1`.
- `H_F = Fr(Y) x| F` is the full preimage of `F` under `H' -> H`, so `H'/H_F = H/F` as an `H'`-set. It contains `t = x_(y_0)`, hence `L'`.
- First presentation of `H_F`: the version of Lemma 0 for several orbits. Second presentation: eliminating `f~ = t f t^-1` turns the amalgamation relations `r = r~` into `t r = r t`, `r in R`, which is the first presentation. Both `F` and `F~` embed in `L'`, so it is a multiple HNN extension with base `L'`.
- Edge groups: `F` and `F~` for `t`, and `S_i` twice for each `i >= 1`. All are treated. `F/S_i` is ordered by (O4), `F~/R` is ordered by transport with `t`, `L'/F` and `L'/F~` by (O5), `L'/S_i` by (O2). Then (O5) gives `H_F/L'`, and (O2) gives `H'/L'`. So `H'/L'` is really ordered.

## 5. Step 2

- `psi` is well defined on the amalgam: both maps kill `R`. `(l,1) -> (l,psi(l))` is an isomorphism onto the graph of `psi`. So `K` is an HNN extension with base `H' x C`.
- The presentation is finite: `L'` is generated by the basis `a_i` of `F` and the `t a_i t^-1`. For a word `r in R`, conjugation with `s` gives `r(a_i c_i) = r(a) r(c)`, because the `a_i` commute with the `c_j`; and it gives `r(a)`, because `r = t r t^-1` in `H'`. So `r(c) = 1`. All relations of `C` follow.

## 6. Step 3

- `N n (H' x C) = C`, since `H' x C -> Q` is the projection to `H'` followed by an injection. So `N` has trivial edge stabilizers, and its vertex stabilizers are the conjugates of `C`. `T/N` has vertices `Q/H'` and edges `Q/L'`, which is the Bass-Serre tree of `Q`. So `N` is the free product of the stabilizers of the vertices of a lift of this tree to `T`.
- `Phi`: the generating set is invariant under `K`, so `Phi` is normal in `K` and lies in `N`. In the direct sum, the stabilizer of any vertex over `v` maps isomorphically onto the `v`-component, so the commutators die. The commutators of the `C^_v` alone give the direct sum. So `N/Phi` is the direct sum, and `Phi n Stab_K(p) = Phi n Stab_N(p) = 1`.
- Orders of `C_v`: if `k p_0` and `k' p_0` lie over the same `v`, then `k' = n k h` with `n in N`, `h in H' x C`. Here `h` acts on `C` as an inner automorphism, and `n` acts on `C_v` as an inner automorphism of the direct sum. So the order of `C_v` is well defined, and conjugation by `K` carries it to that of `C_(kv)`. The order of `D` is two-sided and `K`-invariant, and `K/N = Q` is bi-orderable, so `K/Phi` is.
- Chain for `E/Phi = K~/L~`: every step holds. `(H' x C) n D = C` in `K~`, because `Phi <= N`. So `D' n (H' x C) = 1` and `(H' x C)D = D' x| (H' x C)`, and (O3) applies. The last quotient is `Q/H'`, because the full preimage of `(H' x C)D` in `K` is `H'N`.
- The hypotheses of Theorem 2 are met, so Theorem 1 follows.

## 7. Section 4 and the statement page

- Intersections, enumerability and the order of `F/R` are correct.
- First test: `F_0` is free on the `b^-n a b^n`, `R_S` is a free factor, and `F_0/R_S`, `F/F_0` are ordered. Correct.
- "By Theorem 1 this is Higman's theorem for finitely generated bi-orderable groups": correct.
- "Where the known machine fails": `(r^-1 x r)^m = r^-1 x^m r = x^(m^2) = (x^m)^m`, and roots are unique in a bi-orderable group, so the conclusion follows from the two displayed facts. The facts agree with the construction as I remember it: `r` conjugates `x^m` to `x^(m^2)`, `y^m` to `y`, `t(a,b)` to `t(c,0)`. There `r^-1 x r != x^m` by Britton's lemma, because `x` is not in `<t(a,b), x^m, y^m>` for `m > 1` (kill the conjugates of `t` and look in `Z^2`). For the other type of quadruple the same happens with `y`. Every group containing the machine group inherits the obstruction.
- "Classes closed under extensions, which bi-orderable groups are not": correct (Klein bottle group). "Gluing steps are known to destroy two-sided orders": correct (`<a,b | a^2 = b^2>`).

# Errors

None that affects a statement or a proof step.

# Small remarks (none is needed for correctness)

1. Statement page, "A first test": `R_S` is not normal in `F` when `S` is not empty. So it is not a case of the open question printed just before it, and an answer for `R_S` would not by itself settle that question. One sentence should say so.
2. Statement page, credits: as I remember it, the amalgam theorem of Bludov and Glass is about right-orderable groups, not bi-orderable ones. From memory only; please check before the sentence "have studied when amalgamated products are bi-orderable" stays.
3. "This machine is never bi-orderable": say `m > 1` and that the machine has at least one quadruple. With no quadruple the group is a right-angled Artin group, which is bi-orderable.
4. Section 1: the product rule is written for `ww'` with `n <= n'`. The case `n > n'` is the same, because the quotients are abelian. Half a sentence would do.
5. Step 3: "where `C^_v` is the stabilizer in `N` of a vertex of `T` over `v`" should say that the vertices are those of one lift of the tree `T/N` to `T`; for arbitrary choices the free product decomposition can fail.
6. Step 3: "The stabilizer of a vertex over `v` is `k C k^-1`" should read "the stabilizer in `N`".
7. Step 1: there may be finitely or infinitely many orbits `y_i`; it is worth saying that (O5) allows infinite graphs.

## Second reading, of the changed wording, by the same reviewer

Verdict: correct.

Second reading, 16 December 2026, by the same reader as `review1.md`. I compared the two pages in `final/` with the versions I had reviewed, and read every changed sentence. Nothing else in the two pages was changed.

### Proof page: all changes are right

- (O5) "finite or infinite": agrees with the source, which puts no finiteness condition on the graph.
- Section 1, "the case `n > n'` is the same": right. The image of `ww'` in `gamma_n'/gamma_(n'+1)` is then that of `w'`.
- Step 3, `C^_v` as the stabilizer in `N` of the vertex over `v` in a fixed subtree of `T` that maps isomorphically onto `T/N`: right. Such a subtree exists because `T/N` is a tree. The later sentence, that the stabilizers of the other vertices over `v` are conjugate in `N` to `C^_v`, still fits.
- Step 3, "the stabilizer in `N`": right.

### Statement page: right, with one slip in a side remark

- Slip, in "Open": "`F/R_S` is ordered for every `S` (and `R_S` is not normal)". For empty `S` the group `R_S` is trivial, hence normal. Write "not normal unless `S` is empty". No proof uses this.
- "Where the known machine fails", `m >= 2`: right. The other half of my remark was not taken over: a machine with no quadruple at all gives a bi-orderable group. This is a degenerate case; "at least one quadruple" would cover it.
- The wider question for all recursively enumerable `R` with `F/R` ordered: well posed, since both conditions are necessary by "Easy facts". Optional note: for normal `R` the condition says only that the group `F/R` is left-orderable, so the wider question also covers quotients that are not bi-orderable.
- Credits: the new sentence no longer names Bludov and Glass, and says that the papers were not read. That Bergman studied this agrees with my memory; I did not check it.

*Note by the author, ga-higman:* the repairs of wording named here were made after this reading.
