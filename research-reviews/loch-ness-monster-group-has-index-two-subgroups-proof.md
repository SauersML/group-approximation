VERDICT: correct
REVIEWER: bigmaps-reader-2
PROVER: op-bigmaps

The theorem and the structure of the proof stand. One reference does not give what it is used for: in Lemma 2 (P2) the constant of the cited theorem depends on the surface R, and theta must not. The needed statement is a printed lemma with a universal constant, so the repair is one line (repair 1). It must be made before landing. Everything else in the list is wording.

## 1. Repairs

**Repair 1 (required). Section 2, Lemma 2, (P2), the sentence "Only finitely many subsurfaces Y of R have a large distance ... (Masur and Minsky, Theorem 6.12 ...)".**
Theorem 6.12 of Masur-Minsky II has a threshold `M_6(S)` that depends on the surface `S`. Here `S = R`, and `R` grows with `X` and `Z`. So the citation gives, for each pair `X, Z`, finiteness above a threshold that depends on the pair. (P2) needs one `theta` for all pairs.
What is needed is Lemma 5.3 of Bestvina-Bromberg-Fujiwara, *Constructing group actions on quasi-trees*, arXiv:1006.1939: for two curves or arcs `x, y` only finitely many subsurfaces `Z` have `d_Z(x,y) > 3`. The authors say there that, unlike the proof in Masur-Minsky, theirs gives a constant independent of the complexity of the surface. Domat, arXiv:2007.14929, Lemma 3.8, states the axioms for pairwise overlapping finite-type subsurfaces of an infinite-type surface with constant 10, by the same reduction to a finite-type piece.
Direct argument, which I checked: let `a = ds(X)`, `b = ds(Z)`, in minimal position with `dY`. If `i(a,dY) > 2 i(a,b)`, some arc of `a` in `Y` misses `b`, so the projections are within a universal distance. The same holds with `a` and `b` exchanged. So a large distance bounds `i(a,dY)` and `i(b,dY)` by `2 i(a,b)`. If the boundary of the surface filled by `a u b` cuts `Y`, the distance is small again; otherwise `Y` lies in that surface, and there only finitely many multicurves have bounded intersection with both. This also replaces the use of `R`.

**Repair 2 (one clause). Same proof, second part.** "All g_m^-1 would carry the two ends to bounded neighbourhoods of two fixed points" uses that a bounded piece of `A_i` has only finitely many points. `C(B)` is not locally finite, so say why: `phi_i` has finite index in `E_i`, so `A_i` is a finite union of orbits of `phi_i`. Then pass to infinitely many `m` with the same second point.

**Repair 3 (one clause). Section 2, definition of AA.** `s(W)` and "if h A_j = A_i then h induces an element of Gamma" use that `W` determines its surface. This is true, because `h A_i` contains an unbounded orbit of a pseudo-Anosov of `hB` and so fills `hB`. Say it, or define the elements of `AA` as pairs (surface, subset).

**Repair 4 (references).**
- (P0), equal surfaces: name Dahmani-Guirardel-Osin, arXiv:1111.7048, Lemma 6.5, Corollary 6.6, Theorem 6.8 (`E(h)` is the stabilizer of the axis up to finite distance; geometric separation).
- "Compact support" at the end: density of these classes in `Map(L)` is Patel-Vlamis, Theorem 4 (Dehn twists generate topologically when at most one end is accumulated by genus). The proof gives no reference.
- In "Exact projections" say that the axioms (P3), (P4) of the cited section 4 hold because `d_W` is the diameter of a union of nonempty sets, and that the new constant is 11 times the old one.

**Optional.**
- Let `D_1` have positive genus. With genus 0, `dD_1` is parallel to the puncture. The proof still works, since then `dY'_+` alone gives the projections, but the reader stops there.
- Section 6 can be shorter for the `chi` of section 5: a push has compact support in `L`, so `q` is 0 on it by the last paragraph. The twist argument is correct and proves more (every homomorphism to `F_2`), but it is not needed.

## 2. What I checked, step by step

**Lemma 1.** All three cases derived again. Case 1: the unbounded complement of `Y'_-` misses `dY_+`, so `Y_+ < Y'_-` and `b <= a`. Case 3: `Y'_+` is connected, contains `p`, misses `dY_-`, so `Y'_+ < Y_-`. Case 2: `Y'_- < Y_-`, equal genus, one boundary circle each; the difference is connected of genus 0 with two boundary circles, an annulus without `p`; the same outside. Correct. The lemma is symmetric in `Y, Y'`, so different surfaces always overlap.

**Group on C(B).** Elements of `H` with `hB = B` preserve the two boundary circles because `a != b` and `p` is fixed. So only `Gamma` acts on `C(B)`, and it is a subgroup of the mapping class group of a finite-type surface. Bowditch's hypothesis (positive complexity `3g+p-4`) holds, also for genus 1 with two boundary circles.

**Orbits disjoint.** Correct: the stabilizer of `A_i` in `Gamma` is `E_i`, and two infinite-order elements of a virtually cyclic group have common powers.

**Lemma 2, all cases.** (P0): equal and different surfaces, correct. (P1): all five patterns of equal and different surfaces. All equal, and `s(X)=s(Y)!=s(Z)`: hyperbolic geometry, with a bounded set in place of `Z`. `s(Y)=s(Z)!=s(X)`: `pi_X(Y)=pi_X(Z)`, conclusion by (P0). `s(X)=s(Z)!=s(Y)`: hypothesis fails by (P0). All different: Behrstock with a universal constant, all projections nonempty by Lemma 1. (P2): correct after repairs 1 and 2. All other constants are uniform over `AA`, because there are finitely many `A_i` and `H` acts by isometries. That `theta` depends on `k` does no harm.

**Exact projections.** Read in the source, with the proofs of its Lemmas 4.2 to 4.13. Lemma 4.13 gives equality of sets: if `d_Y(X,Z) > 11 theta` then `P_Z(X) = P_Z(Y)`, hence `pi'_Z(X) = pi'_Z(Y)`. This is (S1). Theorem 4.1 (3) gives equivariance, (1) and (2) give the bounded change and the diameter formula. The metric spaces are arbitrary there, so discrete subsets `A_i` are allowed.

**Arrows and Lemma 3.** Every use of (S1) has three different elements and the right hypothesis. "No arrow out to a bad one, or no arrow in from a bad one" together with an arrow between each two excludes three bad ones. So at most 2 per side and 6 in all. `theta` does not enter the number, and the count is over all `i` together. It agrees with Lemma 3.6 of the cited paper (all but at most two elements of one side occur on the other two).

**Pattern function.** `r_W` is defined by existence of `g`, so it is well defined, symmetric and equivariant. `r_W(S,S)=0` for `S = pi_W(X)`, since a pattern has diameter `l_i > R >= 2 theta`.

**Lemma 4.** Correct, also when some of `A_0, aA_0, abA_0` coincide: then two of the three sets agree for every `W` and all terms cancel. `W` is never one of the three, because the orbits are disjoint. Each `W` lies in one orbit only, so 6 bounds the number of wrong coordinates.

**Lemma 5.** All indices checked: (i) for `j = 0..n`, (ii) for `j = 1..n`, the induction in both directions (it only passes through `X_(j-1)` with `j-1 >= 1`, or `X_(j+1)` with `j+1 <= n`), and `n = 1`. For a further `W`: it differs from all `X_j`, the arrows with `X_1..X_n` exist, and the choice of the largest `j` gives `d_W(X_0,X_(n+1)) = d_W(X_j,X_(j+1)) <= R`. The bound `R` is applied to `u_j^-1 W`, which differs from `A_j` and `A_(j+1)`. So nothing else contributes.

**Section 5.** `N` is a subspace, `q` is a homomorphism, 6 is independent of `k`. The product `f_I` is a homeomorphism (locally finite, disjoint supports). `Q^k(h)` depends only on `h A_0`, and `g A_0 = A_0`, so `Q^k(f_I)` is as stated. Independence for almost disjoint sets, extension of functionals and both cardinality bounds are correct.

**Section 6.** Exactness in the middle only needs the fibration `Homeo(L) -> L`. The standard generators of a compact piece with one boundary circle are simple and do not separate. `c, c'` do not separate `L*`, and the classification of surfaces gives an orientation-preserving homeomorphism from `c` to `c'`. Correct. Different `chi` have different kernels.

**Statement page.** The consequence is right: a divisible group has no map onto `F_2`, and the rational part is divisible, so `B != 0`. "As many as it has subsets" is right.

## 3. Attempts to contradict the theorem

1. **Half-plane with handles (Dickmann, Corollary 1.1: no proper subgroups of finite index).** Then `q` must vanish on every `h` that fixes a ray `alpha` from `p` to the end. I checked this independently in the main case. After conjugation `alpha` crosses each `dD_i` once. For surfaces other than `B` and `hB` the projections of `A_0` and `hA_0` are both close to that of `alpha`, so they do not count. If `hB != B`, the contributions in `C(hB)` are those of the pair `(A_0, h^-1 A_0)` in `C(B)`. By Lemma 3 for `A_0, hA_0, h^-1 A_0`, the two counts agree mod 2 except at 6 places. So `Q^k(h)` is bounded, as it must be. For `hB = B` I did not write out the count and rely on the corollary.
2. **Does this kill everything?** If the ray stabilizers generated `Map(L)`, the theorem would be false. They do not: disjoint rays have close projections to every `C(B_k)`, while `alpha` and `f_I alpha` have distances that go to infinity with `k`. So no finite chain of disjoint rays joins them.
3. **Involutions (Malestein-Tao: they generate `Map(L)` topologically).** For an involution `h` the map `W -> hW` permutes the contributing `W` and reverses their finite total order, so it fixes at most one. Hence `|Q^k(h)| <= 1` and `q(h) = 0`. The same works for lifts to `L*` of involutions of `L`, for large `k`. So all involutions are in the kernel of every `chi` constructed here. No conflict: the kernel is dense, and `chi` is not continuous.
4. **Multitwists about the ring boundaries** act trivially on every `C(B_k)`, so `Q^k = 0`.
5. **Compact support (Patel-Vlamis, Proposition 4.6).** `Q^k = 0` for large `k`. Consistent.
6. **Single `f_k` displaced in `L`.** In `L` each `f_k` alone is a commutator, by shifting `D_(2k)` off itself. This changes the lift to `L*` by a push, which has compact support. For the infinite product it cannot be done at once, since the `D_(2k)` are nested. No conflict.
7. **Vlamis, *Three perfect mapping class groups*,** covers the sphere, plane and disk minus a Cantor set, not `L`.

## 4. Sources

Opened and read at the cited place:
- arXiv:1711.08722 (v1), section 4: says what is used.
- arXiv:2007.14929, Theorem A.1, Theorem A.2, Lemma 3.8, Question 11.3: as quoted.
- arXiv:1703.02665, Proposition 4.6 and Theorem 4: as quoted.
- arXiv:2306.02599, Corollary 1.1. Also there: for infinitely many ends accumulated by genus a discontinuous map onto `Z/2` was known. Worth a line under "What was known".
- arXiv:2212.11942, Theorem C (element of order 10, genus 2): as quoted.
- arXiv:2106.03681 and arXiv:2012.05993, introductions.
- Chandran-Patel-Vlamis problem list, Question 2.4: quoted word for word.
- Masur-Minsky II (arXiv:math/9807150), Theorem 6.12: threshold depends on the surface, see repair 1.
- arXiv:1006.1939, section 5.1, and arXiv:1111.7048, section 6.

Not opened: Bowditch, *Tight geodesics in the curve complex* (only a search excerpt of its Theorem 1.3, which fits); Behrstock's paper and Leininger's proof (seen only as quoted by Bestvina-Bromberg-Fujiwara and Domat); Masur-Minsky I.

## 5. Is it in print?

Not found. The problem list has it as an open question. This was a short search over excerpts, not an exhaustive one. Queries (topic only):
- finite-index subgroups of the mapping class group of the Loch Ness monster surface
- abelianization of big mapping class groups torsion one end infinite genus arXiv 2025 2026
- finite quotients of big mapping class groups infinite-type surfaces
- "Loch Ness monster" mapping class group countable index subgroups homology 2026 arXiv
- discontinuous homomorphisms big mapping class groups to finite groups automatic continuity small index property one-ended surface
- Problem list infinite-type surfaces mapping class groups Loch Ness monster proper finite-index subgroup question answered
- Bowditch "Tight geodesics in the curve complex" acylindrical action mapping class group theorem statement

Newest related items seen: arXiv:2611.25615 (November 2026, closure of finitely supported classes) and arXiv:2512.17457 (a thesis). By their abstracts neither treats the question.

## 6. Weakest point

Lemma 2, and in it (P2). It is the only place where the infinite type of the surface meets a constant, and it is where the reference was wrong. After repair 1 the whole proof rests on published statements plus the short exact combinatorics of sections 3 and 4, which I checked line by line.
No safety filter stopped me. My text copies of the sources and small scripts are in the subfolder `bmr2`.
