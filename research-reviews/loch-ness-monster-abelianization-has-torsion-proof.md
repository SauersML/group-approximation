VERDICT: correct
REVIEWER: bigmaps-reader-4
PROVER: op-bigmaps

The theorem stands and I found no wrong step. One repair is needed before landing. Lemma 1 rests on a theorem whose published proof, in the non-orientable case used here, is only a sketch. Lemma 1 itself is safe: it follows in three lines from an independent published theorem that names this very surface group (repair 1). All other repairs are wording.

What the verdict rests on: the solution of Tarski's problem (Sela, or Kharlampovich and Myasnikov) as a black box, the published papers on projections and acylindrical actions, and short exact combinatorics that I derived again line by line. No human expert has read this.

Names: [T] the new proof page, S its statement page, [FQ] and [I2] the two older proof pages, [KM] arXiv:math/0312509v2, [GLS] Guirardel, Levitt, Sklinos, arXiv:2007.14148, `D = <x1,...,x4 | x1^2 x2^2 x3^2 x4^2>`, `N_g` the closed non-orientable surface of genus `g`, so `D = pi_1(N_4)`.

## 1. Repairs

**Repair 1 (needed). [T] section 1, Lemma 1: the source.**

*What [KM] says.* Theorem 3 is stated for all regular standard quadratic equations, orientable or not. Section 7 splits the proof in two. Section 7.4 proves the orientable case. Section 7.5 states the non-orientable case and says:

> "The proof of the theorem is similar to the proof in the orientable case, but the basic sequence of automorphisms is different. We will give a sketch of the proof in this section."

It ends: "The rest of the proof is the same as in the orientable case." In between it lists the new automorphisms and says "We can prove the analogue of Theorem 10", without a proof.

*Statement by statement, for `S: x1^2 x2^2 x3^2 x4^2 = 1`.*

| What is used | Status in [KM] v2 |
|---|---|
| `S` is standard (Definition 3, form (3)) and regular (Definition 6) | clear: 4 atoms, and `(s1, s1^-1, s2, s2^-1)` is a non-commutative solution; also Theorem 1, case 3, `n > 3` |
| `R(S) = ncl(S)` (Theorem 2, case 6) | quoted there from their earlier paper [20], which I did not open |
| words `P` with constants from `F` and `T(U,P(U)) = 1` for all solutions `U` (Theorem 3) | stated exactly as [T] uses it; for this `S` the proof is only the sketch of section 7.5 |

*Independent source.* [GLS] is in print as Mem. Amer. Math. Soc. 296 (2024), no. 1477. It uses Sela's theorem (Diophantine geometry over groups VII, Theorem 7.6) and not [KM]. Example 7.5: "The fundamental group of a closed surface Sigma with chi(Sigma) <= -2 is elementarily equivalent to F2." Here `chi(N_4) = -2`. The group `pi_1(N_4)` is treated by name in Example 4.35, section 4.7 and Lemma 10.12. That matters, because [GLS] warns that surfaces of low complexity "are the source of faulty results in the literature", and `N_4` is its main example: `pi_1(N_4)` is not a simple tower over `F2`. It is still elementarily equivalent to `F2` (Corollary 7.10, 5 => 1). A second paper says the same: arXiv:1701.08853 calls the groups of non-orientable closed surfaces with `g >= 4` "even elementarily free".

*Proposed proof of Lemma 1.* It needs neither Theorem 2 nor Theorem 3 of [KM].

> Suppose `cl(a1 a2 a3 a4) <= n` for all solutions in `F`. Then `F` satisfies the first-order sentence: for all `x1,...,x4` with `x1^2 x2^2 x3^2 x4^2 = 1` there are `y1, z1, ..., yn, zn` with `x1 x2 x3 x4 = [y1,z1] ... [yn,zn]`. The group `D` is elementarily equivalent to `F` ([GLS], Example 7.5), so `D` satisfies it too. For the generators of `D` it says that `x1 x2 x3 x4` is in `[D,D]`. But the abelianization of `D` is `Z^4 / Z(2,2,2,2)`, and `(1,1,1,1)` is not 0 there. QED

I checked the tower structure by hand. `N_4` is `N_(3,1)` with a Moebius band. So `F * D` is `F * <x1>` with `N_(3,1)` glued along `x1^2`, and `chi(N_(3,1)) = -2`. The map `x1 -> x1`, `x2 -> x1^-1`, `x3 -> s`, `x4 -> s^-1` (`s != 1` in `F`) is a retraction onto `F * <x1>`, with non-abelian image of the surface group. So `F < F * <x1> < F * D` is a simple tower, and Sela's theorem ([GLS], Theorem 2.1) makes `F -> F * D` an elementary embedding. This also gives Theorem 3 of [KM] for this `S`, constants included.

Keep [KM] as a second source, and say that its non-orientable case is a sketch. S ("This is a consequence of the implicit function theorem ...") needs the same change. The numbering is that of the arXiv version; I did not compare it with the printed one.

*Fallback, not needed.* The rest of [T] works word for word with `g` letters instead of 4. For `g >= 5` the group `pi_1(N_g)` is a simple tower over `F2` ([GLS], Example 4.35), so the exceptional role of `N_4` disappears.

*Is there a direct proof without these theorems?* I looked and found none. The easy families do not help. With one twist, `x3 = t x2^-1 t^-1`, `x4 = t x1^-1 t^-1`, where `t` is a power of `x1^2 x2^2`, one gets `x1 x2 x3 x4 = [x1 x2, t]`, a single commutator every time. Counting patterns with signs does not help either, because all values have stable commutator length at most 1/2 (section 2 below).

**Repair 2 (wording, S).** Fill in the two placeholders READER-LINE and SEARCH-LINE.

**Repair 3 (wording, [T], Lemma 5).** Say that `X_0 != X_(l+1)`; otherwise the product `P(X_0, X_(l+1))` is not defined by the order. It follows from the same induction with `j = l+1`, `i = 0`. Say also that neighbours are in different orbits, which is the start of the induction.

**Repair 4 (wording, [T], Lemma 6).** Stress that `g'` is fixed before `k` is chosen. This is the point on which the descent to `L` depends. In `Map(L)` each single `f_k(x_k)` is a product of a bounded number of commutators, with a bound that does not depend on `k`, because a compact subsurface of `L` can be moved off itself again and again. So the lemma is false for single rings and true only for the infinite product.

**Repair 5 (optional).**
- Section 2: "moves all points of `A_i` by the same amount up to `2C`". They move by exactly the same amount, since `kappa'` commutes with `phi_i` and is an isometry. The constant in (b) is then larger than needed, which does no harm.
- Lemma 2: no cyclic conjugate is needed, the first letter works. The proof gives `3r/2`; `2r` is fine.
- S could mention Question 11.2 of Domat (is an infinite product of commutator products with unbounded lengths nontrivial?). The elements `xi_I` are examples where the answer is yes.

## 2. Lemma 1: plausibility

*Stable commutator length.* Cut `N_4` along `x = x1 x2 x3 x4`. The rest is a torus with two holes, so `x . g x g^-1` is one commutator in `D` for some `g`. Hence `scl(x) <= 1/2` for every solution in `F`, and `scl(x) = 1/2` if `x != 1`, by the gap theorem of Duncan and Howie (known from memory and from search excerpts). So Lemma 1 says: in `F_2` there are elements with stable length 1/2 and arbitrarily large commutator length. This does not contradict anything I know.

*Computation.* I applied products of automorphisms of the surface group to `(s1, s1^-1, s2, s2^-1)` and computed the commutator length of `x` exactly, by cutting handles.
- Length 1 first at word length 4.
- Length 2 first at word length 10: `BBABabAbba`.
- Length at least 3 at word length 36: `BBAABBabbaBBAbbaabAABBabbAABBAbabbaa`. This was a random sample of 400 words with lengths 24 to 40; 12 of them needed at least 3.

A separate brute force over all pairings confirms the values for short words, and gives 2, 2, 3 for `[a,b]^2`, `[a,b]^3`, `[a,b]^4`, as known. This shows growth. It does not prove unboundedness. Files: `r4-cl.cpp`, `r4-cl.sh`, `r4-brute.py`.

## 3. Sections 1 to 3 of [T], step by step

**Lemma 2.** Correct. `g w g^-1 = w [w^-1, g]`; `w A w^-1 B = [w,A] A B`; the shorter word is again in `[F,F]`.

**Numbers and values.**
- (a), (b): possible, since `phi_i` is loxodromic and there are finitely many bounded sets `S_(i,j)`.
- The two displayed equations are right. If `p` is in `S_(i,l')`, then `phi_i^(s+m) kappa p` is in `S_(i,j)`, so `phi_i^(s+m)` moves `p` by at most `R' + C`. The same holds for `s-m`. Together `phi_i^(2m)` moves points by at most `2R' + 6C`, against (b). This covers all `j, l, j', l'`, so patterns that depend on the neighbours are allowed.
- The index `i` is determined by `W`, because the orbits are disjoint. Equivariance and inversion hold. `s_3 = 1` causes no conflict.

**Lemma D of [FQ] with values in an infinite group.** It works. Finiteness of `G` is used in [FQ] only for the ultrafilter limit, which [T] does not use. For a `W` that is not bad and has a value from the first two cases, exactly two of the three projections agree. So `W` is in exactly one of `a, b, z`, and the three products are `alpha beta`, `beta^-1 zeta`, `alpha zeta`. I checked the three uses of Lemma B with their indices.

**Lemma 3, the number 18.** Correct. At most 6 factors are left out of each product, and each one costs a conjugate of a letter. `P(X,Y) P(Y,Z)` is in `alpha zeta C_12` and `P(X,Z)` in `alpha zeta C_6`; together `C_18`. The three cases with two equal points have no error. The number does not depend on `k`.

**Lemma 4, the numbers 54, 72, 145.** Correct. Three multiplications give 54 for each commutator, `N-1` further ones give `18(N-1)`, in all `72N - 18`. By Lemma 2 this costs at most `144N` commutators, plus the `N` commutators `[Q(y),Q(z)]`. The rest element is in `[F,F]` because `Q(h)` is.

**Reduced form of `f(x)`.** I checked all types of neighbours:
- `s_i s_j` and `s_i s_i`: `phi_i phi_3 phi_j phi_3`, nothing cancels.
- `s_i s_j^-1`, `i != j`: only `phi_3^m phi_3^-m` cancels, and `phi_i^m phi_j^-m` remains.
- `s_i^-1 s_j`, `i != j`: `phi_3^-m phi_i^-m phi_j^m phi_3^m`, nothing cancels.
- `s_i^-1 s_j^-1`: `phi_3^-m phi_i^-m phi_3^-m phi_j^-m`, nothing cancels.

So neighbours are always different, and the first and last factors are different from `A_0`. In fact `l >= 2` always, so `l = 1` does not occur; the argument would work there too.

**Lemma 5.** Correct.
- Exponent -1: the union of the two sets is a translate of `S_(q,i_(j+1)) u phi_q^m S_(q,i_(j-1))`, so (a) applies. The value is `s_q^-1`.
- Repeated letters: the `X_j` may lie in the same orbit. The induction shows that they are different, because the projections of `X_i` and `X_j` to `X_(j-1)` are more than `R` apart.
- Order `X_1 -> ... -> X_l`: directly from the definition.
- Other `W`: with `j` the largest index with `X_j -> W`, one gets `d_W(X_0,X_(l+1)) = d_W(X_j,X_(j+1)) <= R`. `R` was chosen for all pairs `i != j`. So no other `W` contributes, in any orbit.

**Parts of [I2] and [FQ] that are used.** I went through these again step by step and found them correct. The exact combinatorics I derived myself; for (P0) to (P2) I followed the argument given in [I2]:
- [I2]: Lemma 1, the disjoint orbits, (P0) and (P1) in all patterns of equal and different surfaces, (P2), section 3 with Lemma 3 (at most 2 bad `W` per side), Lemma 5.
- [FQ]: section 1 (the three points on `g_i`), Lemmas A, B, D.

At the source: arXiv:1711.08722, Theorem 4.1 with (3) gives equivariance, and Lemma 4.13 gives equality of the projection sets, which is what (S1) needs. arXiv:1111.7048, Lemma 6.18 gives `E_i = <g_i> x K(G)`, and Proposition 4.33 gives the finite intersections, as [FQ] uses them.

## 4. Section 4 of [T]

- `alpha_1^2 alpha_2^2 alpha_3^2 alpha_4^2 = 1`: the rings are disjoint and locally finite, so the isotopies in the rings fit together. So `2[xi_I] = 0`.
- Descent: the lifts of the `N` commutators differ from the lift of the element by one push `g'`, which has compact support in `L`. Then `k` is chosen after `g`, `g'` and `N`. Correct.
- `h = f_k(x_k) e` with `e` the identity on `B_k`: all factors except `f_k(x_k)` are the identity on `B_k`. So `Q^k(h) = x_k`, and `cl(x_k) <= 145 N <= 145 k` is the contradiction.
- Independence: every sum of `t >= 1` different classes is nonzero, also modulo compact support (use `g^-1`). There are `2^(aleph_0)` infinite sets with pairwise finite intersections.
- Everything is about finite products of commutators in the abstract group. No topology is used. Domat also means the discrete group.
- `L` with one puncture: the same proof without `g'`.

## 5. Attempts to contradict the theorem

1. **Domat and Dickmann, Theorem A.1.** `B` may have torsion. Consistent.
2. **Palmer and Wu, arXiv:2212.11942.** Theorem C is about genus 2. Questions 0.11 and 0.12 are open there. For `L` the groups `Map`, `PMap` and the closure of `PMap_c` agree, so the theorem answers both for `L`. A finite-type subsurface of `L` is compact, so Lemma 6 is what 0.11 needs.
3. **Dickmann, half-planes.** An element supported in a half-plane is a commutator, by an infinite product trick. `xi_I` does not fit into a half-plane: its rings are nested and go around the compact part. Consistent.
4. **Moving compact pieces away.** See repair 4. This was my strongest attack, and it fails only because `k` is chosen after `g'`.
5. **Malestein and Tao, arXiv:2106.03681.** The group is not generated by torsion elements and not perfect. Consistent.
6. **Lanier and Vlamis, arXiv:2105.11280.** Maps to cm-slender groups are trivial. A group of order 2 is not of this kind, and `Q` is not a homomorphism. Consistent.
7. **Patel and Vlamis, arXiv:1703.02665.** Classes with compact support are dense. The elements vanish in every continuous Hausdorff abelian quotient. Consistent.
8. **Does the method prove too much?** For the plain product of free groups the same `x_k` give torsion of order 2 in the abelianization. I know of no result against this. For the Hawaiian earring group, whose first homology is torsion-free (from memory), the method does not apply: the infinite products do not commute there, so the relation `alpha_1^2 ... alpha_4^2 = 1` fails.

I found no contradiction.

**Statement page.** Question 2.4 is quoted word for word. Domat's Question 11.3, Palmer and Wu's Questions 0.11 and 0.12 and Theorem C, and Theorem A.1 are reported correctly. S claims no more than [T] proves. The picture is right.

## 6. Sources

Opened at the cited place:
- [KM] v2: Definitions 3 to 6, Theorems 1, 2, 3, 9, sections 7.4 and 7.5. The arXiv page says of the later v3: "This is the journal version modified by Chat GPT for Lean formalisation." So the page is right to cite v2. I searched v3 only for its handling of the non-orientable case and rely on nothing in it.
- [GLS]: introduction, Theorem 2.1, Examples 4.35 and 7.5, section 4.7, Corollary 7.10, section 10.3.
- arXiv:1701.08853 and math/0401042: the passages on non-orientable surface groups. Sela's survey math/0304209: Theorem 6.
- arXiv:1711.08722, 1111.7048, 2007.14929, 2212.11942 and the problem list. Keyword searches only in 2106.03681, 2105.11280, 1703.02665 and 2306.02599.

Not opened:
- Sela's papers II, VI and VII themselves. I know them through [GLS] and the survey.
- Reference [20] of [KM].
- The printed version of [GLS].
- Bowditch, Masur and Minsky, Behrstock (standard, used from memory).

I found no erratum for the non-orientable case of [KM]. I did not search for errata separately.

## 7. Is it in print?

Not found. This was a short search over excerpts. I also see no way to get it at once from known results.

Queries on the result:
- torsion in the abelianization of big mapping class groups Loch Ness monster surface arXiv 2025 2026
- first homology of mapping class groups of infinite-type surfaces torsion elements question Domat Palmer Wu
- abelianization of infinite direct product of free groups torsion commutator length unbounded

Queries on the sources of Lemma 1:
- non-orientable surface groups elementarily equivalent to free groups Euler characteristic at most -2 hyperbolic towers Sela theorem
- formal solutions Merzlyakov theorem closed surface group test sequence non-orientable limit groups arXiv
- commutator length versus stable commutator length in free groups elements with scl equal to 1/2 which are not commutators
- Guirardel Levitt Sklinos "Towers and the first-order theory of hyperbolic groups" Memoirs American Mathematical Society published

**A slip of mine.** The rule was to name only the topic. The third query on the result ("... product of free groups torsion commutator length unbounded") comes close to naming the method. It does not mention mapping class groups or this theorem. The queries on Lemma 1 name the tools of that lemma.

That third query led to Barnea and Shelah, *The abelianization of inverse limits of groups*, arXiv:1608.02220. According to the search summary it treats the kernel for countable products of groups; whether it says anything about torsion I did not check. It is worth a look before claiming novelty for products of free groups. S makes no such claim.

## 8. Weakest point

Lemma 1. It is the only place where a very deep theorem is used as a black box, and `N_4` is the borderline surface for which careless versions of that theorem are wrong. With repair 1 it rests on a published statement that covers `N_4` explicitly. Next in line is the descent from `L*` to `L`, which is correct but depends on the order of the choices.

No safety filter stopped me. Work was interrupted twice by a usage limit and resumed. New files in this folder: `r4-*` and the subfolder `r4src` with the papers.
