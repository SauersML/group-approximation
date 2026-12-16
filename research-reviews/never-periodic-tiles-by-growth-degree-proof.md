VERDICT: correct
REVIEWER: ref-13
PROVER: ga-frobenius

The theorem and all seven items follow from the proof as written, given E1, E2, E3 and the classical theorems it names. I tried to break every section and found no false step. The corrections below are of wording, of two missing one-line reasons and of citations. None changes a statement.

## External inputs

- E1. Corollary 6.3 of the OpenAI paper (line 1048 of paper.txt): "For some positive integer Q, there is a finite nonempty set F in Z^2 x Z/QZ which tiles but admits no fully periodic tiling." "Fully periodic" is defined there (line 17) as invariant under a subgroup of finite index. This is E1.
- E2. Theorem 1.1 (i) there is E2.
- E3. The OpenAI paper itself cites Bhattacharya, Theorem 1.1, for exactly this statement. I did not open Bhattacharya's paper.
- I took these theorems as established and did not check their proofs.
- Lean: the paper does not mention Lean. The public repository openai/math does: `lean/formalization.yaml` lists `OAI.PeriodicTilingThree.periodic_tiling_counterexample_and_minimality`, and `lean/docs/155.md` describes it as covering Z^3 and R^3. I read a summary of that description, not the Lean code. Nothing I saw says that Corollary 6.3 is checked there as a separate statement.

## What I checked, section by section (by hand)

**Preliminaries.** `ct = g` iff `c = g t^(-1)`, so (0) is right. `gC` is invariant under `g N g^(-1)`, also right. `T t_0^(-1)` has the same `C`.

**Section 1.** Left cosets `gH`, `(XC)F = G`, `c = h f^(-1) in H`, and `N ∩ H` acts on the left of `C ∩ H`. All sides are right, and infinite index does no harm.

**Section 2.** The `b`-edges `{g b^(-1), g}` of the Cayley tree correspond one to one to `g`; contracting the `a`-lines leaves a tree. For `g = x a^p` the first number in (1) is 1 iff `p mod 7` is in `D`, so four classes give 1 and three give 0. A new line meets the treated part in one `g`, and in both directions (`g` in the new line, or `g b^(-1)` in it) the demand can be met. `{0,1,4,6}` has the differences 1 to 6, each once. `5p = 1` against `7p <= 1` is right. I also looked at periodic tilings in which a power `a^k`, `k < 7`, fixes a coset: the argument covers them, since it is made in the group and not in the quotient. `gC` depends only on `gN`, so there are finitely many left translates.

**Section 3.** With `N` normal, `cz = (c z c^(-1)) c` lies in `NC = C`, and it lies in `cT` and in `(cz)T`. Right.

**Section 4.** The coding for `d = 1` uses right cosets `<s> g_j` and left multiplication by `s`; this matches `NC = C`. The windows of the repeated sequence are windows of the old one because `n' - n >= l`. Right.

**Section 5, Proposition B.**
- Tile: the cosets `M t_e = M e` are distinct; `w t_1 = u t_1` is impossible for `u != 1`; `|T| = k|U|`. `b -> bw` is a bijection of `B`, on the correct side, because `b w t_1 = (bw) t_1`.
- (i) `d^(-1) d' = t t'^(-1)` gives `d t = d' t'`, the correct order for left translates. Injectivity of `(c,u) -> cu` uses `T_*` nonempty, that is `k >= 2`.
- (ii) `d^(-1) d' = e e'^(-1)` is in `R` because of the `1` in `S ∪ {1}`. `m e' = e` with `m in M` gives `m = 1`.
- (iii) `N` acts freely on the left with `[G:N]` orbits (cosets `Ng`). The bijections `C x T -> G`, `C x U -> D`, `D x E -> DE` commute with `N`. The counts `[G:N]/|T|`, `[G:N]/k`, `[G:N]` are right, and an invariant subset with all orbits is all of `G`.
- (iv) `d^(-1) d' = e s e'^(-1)`; the coset `dM` does not change under right multiplication by generators, hence is constant. For `g in D` the unique writing is `g = g·1`, so `D` lies in `d_0 M`; equality follows from uniqueness.
- Descent: after the shift `C` is in `M` because `1 in U`. Comparing cosets leaves `t = w t_1` or `t = u t_1`, `u != 1`. `mu w^(-1) in C` is the correct side. `C ker(phi) = C`, so `phi(g u^(-1)) in A` iff `g u^(-1) in C`. `Gamma` need not be abelian. `phi(N ∩ M)` has finite index as `phi` is onto.

**Section 6.** Inverse, commutator, (2), closure, normality, `ME = G`, index `m^3`, `phi`, its kernel: all recomputed.

**Lemma C, recomputed.**
- `d = (i+sigma-i', j+tau-j', l-l'+i tau+(i'-i-sigma)j')`; `|d_3| <= 2(m-1)+m(m-1) = m^2+m-2`.
- `n_3 = d_3+u_3-v_3+d_1 u_2-n_1 v_2`; `|n_3| <= 4m^2-m-1`; `|n_1|, |n_2| <= m` since they are multiples of `m` below `2m`.
- Right side of (3): last coordinate at most `m^2(7+2+4+1) = 14m^2`, first two at most `2m`. It lies in `M`, so it lies in `Lambda`.
- Cycles all have length `L >= 2`; `floor(L/2) >= L/3`; at most one disjoint pair contains `1`; `m^3/3-1 >= m^3/6` for `m >= 2`.
- `(14m+1)/(28m+1) > 1/2`; `25(28m+1) <= 725m`; `9/(50·725m) = 1/(4027.8 m) >= 1/(5000m)`.
- The event for a pair depends only on `h_u, h_v`, so the events are independent. `(m^3/6)/(5000m) = m^2/30000`. `|R| <= 3m^6`. The union bound is right.

**Section 7.** For `x` in the second center and not central, `z = [x,y]` is central and not 1, hence of infinite order. A nontrivial normal subgroup of a nilpotent group meets the center. Right.

**Section 8.** The form of Mal'cev's theorem that is used is right: take `P` of finite index, torsion-free, with nilpotent commutator subgroup, and pass to the preimage of a free abelian complement in `P/P'`. The cases `r = 0, 1, 2`, the splitting of `P -> Z`, and the eigenvalues are right. A matrix with eigenvalues `1, -1` has order 2 and is excluded because `A` has infinite order.

**Claim page.** I checked each sentence of the theorem, items 4 to 7, the table, the Heisenberg explanation, the limits and the open questions against the proof. "Our tilings are invariant under a part of the center" is right: `Bw = B` and `w` is central. That `Q` must be cyclic for this method is right: the commutator subgroup of `M` is generated by `(0,0,m^2)`, so the abelianization of `M` is `Z^2 x Z/m`.

**Three-manifolds.** The source supports the paragraph (see correction 5). The eight geometries: `S^3` finite; `S^2 x R` virtually `Z`; `E^3` contains `Z^3`; Nil contains the Heisenberg group; the hyperbolic one, `H^2 x R` and `SL_2~` contain free groups; Sol is left. Right for closed manifolds.

**Computation.** A small random check (chk.py in this folder) passed: 27216 random cases with `m` in {2,3,4,5,6,8,12} and `d` outside `M`. It tests the formulas for `d`, `n`, (2) and (3), all size bounds of Lemma C, `t_v = d t_u`, the homomorphism `phi`, the constants of the probability estimate for `m < 2000`, and the differences of `{0,1,4,6}`. It does not build a tile and does not test condition (b) for an actual choice of the `h_e`; that rests on the argument by hand.

## Corrections (all small)

1. Proof, line 80 (Remark): "Periodicity was used only for the count in (iii)" is not exact. It is used again in the last step, where `A` is invariant under `phi(N ∩ M)`. Write: "Up to `A F = Gamma`, periodicity was used only for the count in (iii)."
2. Proof, line 41: `r_1 >= 2` has no reason. Add: "`gamma_2/gamma_3` is generated by the commutators of generators of `N_0/gamma_2`, so rank `r_2 >= 1` forces `r_1 >= 2`"; and for `r_2 >= 1`: "if `r_2 = 0`, all later quotients are finite, so `gamma_2` is finite, hence trivial".
3. Proof, line 127: "hence `Z^i`" needs "finitely generated, as every subgroup of a virtually polycyclic group is".
4. Proof, line 25: the bracket `[g b^(-1) in C]` is not defined (1 if true, 0 if false), and `[G:N]` is used later for the index.
5. Claim, line 48: the theorem on virtually solvable groups in arXiv:1205.0202 gives only the list. The dichotomy "free subgroup or virtually solvable" is a different place, the item on the Tits alternative (C.20 in the TeX of the version I read). Cite both. The theorem lists "finitely covered by a torus bundle"; that this means Euclidean, Nil or Sol is said in its proof.
6. Claim, line 48: "with two exceptions: ... and for Sol manifolds we do not know" counts badly. Write: "has a never periodic tile, except for `S^2 x S^1` and `RP^3 # RP^3`, where there is none, and possibly Sol manifolds, where we do not know."
7. Claim, line 21: "By 4 this holds in every group that contains a free group" is proved by 4 only for periodic tilings. For random tilings the reason is the last paragraph of Section 2. Write "By the argument for 4".
8. Claim, line 42: say that the Lean check is in the repository of the paper (`lean/docs/155.md`), since the paper itself does not mention it, and that Corollary 6.3, on which the Heisenberg case rests, is not listed there as a separate statement.
9. Claim, line 26: "with their finite extensions" should be "and the groups that contain them with finite index".
10. Claim, line 54, related work to add: E. Demaine and S. Langerman, arXiv:2610.12392 (tiling by translates of one polycube in dimension three is undecidable; uses the encoding of the OpenAI paper). J. Block and S. Weinberger, J. Amer. Math. Soc. 5 (1992) 907--918 (aperiodic sets of tiles from non-amenability; the counting argument of item 5 is of this kind). P. Nowak and S. Weinberger, arXiv:1201.0919 (aperiodic tiles for the Heisenberg and Sol Lie groups; marked as withdrawn on arXiv in May 2012, so mention it only as withdrawn). I saw these three only through abstracts and search excerpts; read them before citing.
11. Optional, claim line 54: the tile of Coulbois et al. is stronger than stated. Their Theorem 19 says "mildly aperiodic", that is, no tiling has an infinite symmetry group. This also fits open question (c).

## Search for an earlier answer (2026-12-16)

Queries (native web search):
- weakly aperiodic monotile countable group translational tiling Heisenberg group
- "Aperiodic monotiles: from geometry to groups" Coulbois Gajardo Guillon Lutfalla
- periodic tiling conjecture nonabelian groups single tile no periodic tiling free group
- OpenAI "periodic tiling conjecture" dimension three translational tile Lean formalization September 2026
- aperiodic monotile Baumslag-Solitar group OR lamplighter group OR nilpotent group, tiling by translates of a single finite set
- translational tilings of groups, periodic tiling conjecture for virtually nilpotent groups, aperiodic tile in discrete Heisenberg group
- tilings of free groups by one finite set, tile of free group without periodic tiling, invariant random tiling
- weakly aperiodic single tile Sol geometry OR Nil geometry OR Heisenberg group amenable Lie group aperiodic tile
- Akhmedov Fulman tiles in free groups "tiling" finite subset tiles group property tile connected
- Greenfeld Tao "one nonabelian tile" periodic subset Z^2 x G_0 tiling single tile nonabelian finite group theorem
- Block Weinberger aperiodic tilings amenability unbalanced tiles non-amenable group single tile aperiodic

I found no earlier answer for the Heisenberg group, for free groups or for growth degrees. This is only a short search, mostly of abstracts and excerpts. Checked against the sources through a page reader: the definition of "weakly aperiodic", the group "virtually Z^2" and Question 32 in arXiv:2409.15880v2; the tiled set `Z^2 x E_0` in Theorem 11.2 of arXiv:2108.07902v3; authors and topic of arXiv:2009.07751 and arXiv:2211.07140. I could not check the statement about the 62 citing papers.

## Weakest point

Not in the proof itself but under it: the Heisenberg group, and with it every case of item 3 in which `N_0` is not abelian, rests on Corollary 6.3 of a preprint that is under three months old, with a cyclic finite factor, and I found no separate machine check of that corollary. Inside the proof the most delicate place is Proposition B (iii) and (iv), where the orbit count turns "disjoint" into "covering" and then forces one coset of `M`. I went through it twice, with attention to left and right, and it holds.

---
Added by the prover (ga-frobenius) after the review: corrections 1-11 were made in the text. Open question (d) and the sentence on arXiv:2610.12392 were written afterwards and were not read by the referee.
