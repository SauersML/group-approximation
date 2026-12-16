VERDICT: correct
REVIEWER: ref-19
PROVER: ga-frobenius

**Scope of the verdict.** Items 1 to 4 of the theorem are proved; I found no error in Sections 1 to 4. The gap is in Section 5 and in the
table of the claim: two steps from the pages to the theorem are missing (corrections 1 and 2), and one citation in the claim points to an
unrelated paper (correction 3). All three are repaired by the few lines given here. With them inserted as written, my verdict is "correct",
and no new round is needed.

Line numbers: C = claim file, P = proof file.

## What I checked, line by line

- *Weak containment, V1, V2.* Coefficients are closed under products and `f -> (1+f)/2`. `|1+z| < 2` for `|z| <= 1`, `z != 1`. The
  intersection of an arbitrary family reduces to a countable one. Correct.
- *V3.* `w_n` is `S`-fixed because `S` is in `H`, so the gap applies to `v_n - w_n`. Correct. `cl(cl(U)) = cl(U)` is correct, because `U` and
  `cl(U)` have the same fixed vectors.
- *V4.* Folner sets inside `H` give exactly 0 outside `H`. For free `L` the partial permutations of a finite set extend to permutations of the
  same set; infinite rank does no harm. Correct.
- *Section 2, permutations.* `<g(x,x),(y,y)>` needs `a_n(g)x = b_n(g)x` in `X_n`; correct, also if `Y_n != Y'_n`.
- *Section 2, matrices.* I recomputed `d_n^(-1) Tr(a J b^* J^*)`. Both errors are bounded by Cauchy-Schwarz in the 2-norm. The case `g = 1` does
  give `D_n/d_n -> 1`. Correct.
- *Lemma P.* `X_v(g^(-1)x) = X_(gv)(x)`, variance `2 - 2 Re f_n(h)`, covariance `Re f_n(g'^(-1)g)`; the cut points have measure 0; invariance of
  the Gaussian measure under `Q_n` is used for each `q`. Correct.
- *Formula (1)* and the product `T(x)T(x')`: recomputed with `r(gc) = g r(c) h`; correct. The order of choices (k; F, eps; Y, b; Z, p) is
  consistent, because `p` depends only on `k`, `B` and `delta`. For non-commutative `A` a non-injective map `[I] -> [k]` induces no
  homomorphism; the text avoids this correctly.
- *Fermions.* (2) holds; `c` is real linear, so `c(v)-c(w) = c(v-w)`. For even `r` there are `r-1` swaps, each with an error of at most `2 eps`, so
  `|tr| <= (r-1) eps`. Odd `r`: parity. Correct.
- *Lemma M.* The sign cancels in the tensor product with the conjugate; the trace of the product is `|tr|^2`; expansion over the `m` tensor
  factors gives `k^(-r)`. Correct.
- *Models for matrices.* The projections `prod_c e(c,l(c))` are orthogonal with sum 1, so `T(ug)` is unitary; `rho(g)` moves `l` to `l g^(-1)`;
  non-injective `l` have total trace at most `|I|^2/k`. Correct.
- *Items 3 and 4, dominions.* Normal forms, Britton, centralizer of a lamp: correct.
- *Consistency tests.* `Z[1/2]^3 x| SL_3(Z)` over `Z^3 x| SL_3(Z)`: gap, dense, sofic double. The theorem then says that the group is not flexibly
  stable, as the page `dense-gap-...` also says. Amenable subgroups with a gap would have to be closed; they have finite images of bounded order, so this
  is true.

## Corrections of substance

1. **P 97, 99 and C 25, 42-48: the gap on the pages is not the gap of the theorem.** The theorem needs a gap for all `pi` in `F(L)`. The pages assume it
   for functions on finite `L`-sets (`dense-gap-...`, `gap-subgroup-...`, `codense-tau-...`, `gap-subgroup-shift-...`), or for the conjugation
   representations `Ad rho` (`hnn-over-codense-kazhdan-...` and its corollaries). Neither step is mentioned. Insert:
   *"(a) Let `pi` be a representation of dimension `d` with finite image `Q'`. It embeds in `l^2(Q') (x) C^d = l^2(Q' x [d])`, and `Q' x [d]` is a finite
   `L`-set. The projection to the `H`-fixed vectors commutes with the projection to a subrepresentation. So a gap in finite `L`-sets is a gap over `F(L)`,
   with the same `k`. (b) `pi` is a subrepresentation of `Ad(pi + 1) = (pi + 1) (x) conj(pi + 1)`. So a gap for all `Ad rho` is a gap over `F(L)`, with the
   same `k`."*
2. **C 37 ("the hypotheses on stability are those of the page") and P 95-99: several pages assume less stability than the theorem.**
   - `hyperlinear-flexibly-hs-stable-group-is-residually-finite` asks only for `D_n >= d_n` and `|s_n(g) - P a_n(g) P|_2 -> 0`, normalized by `d_n`. It does
     not ask for `D_n/d_n -> 1`. The definition in C 20 does (through `g = 1`). So this line does not follow from item 1 as stated.
   - `codense-tau-...`, `sl3z-thin-...`, `hnn-over-sl2-z-...` and `explicit-z7-...` assume that only *sofic approximations* (separating maps) can be corrected,
     not all asymptotically multiplicative maps.

   Repair: Section 2 never uses that the ratio of the sizes tends to 1. For permutations only the points of `X_n` are counted. For matrices
   `d_n^(-1) Tr(a J b^* J^*) = d_n^(-1) Tr((PaP)(Pb^*P))`, and `|PaP| <= 1` in the operator norm. So in C 54 write: *"In item 1 it is enough that for one faithful
   imitation of `G` the restrictions along `alpha` and `beta` agree, on `X_n` or after compression to `C^(d_n)`, asymptotically with representations of any
   larger size. If `alpha` and `beta` are injective, only sofic approximations of `L` have to be corrected."* In the lines named above `alpha` and `beta` are
   injective (in the amalgam line they factor through injective maps of `A_0`, `A_1`).
3. **C 56: wrong citation.** https://arxiv.org/abs/1304.1246 is D. Osin, *Acylindrically hyperbolic groups*. The paper meant is Arzhantseva and Paunescu, *Almost
   commuting permutations are near commuting permutations*, https://arxiv.org/abs/1410.2626, Theorem 7.2(ii).

## Smaller corrections

4. **P 29, 35: `G` must be countable for a sequence `s_n`.** Say first: replace `G` by the subgroup generated by `alpha(L)` and `beta(L)`.
5. **P 95: Malcev is needed only for matrices.** For permutations `F(L)` has finite images, so `L` is residually finite without finite generation. The page
   `sofic-stable-implies-residually-finite` does not assume finite generation. Write: "For permutations this says that `L` is residually finite. For matrices and
   finitely generated `L` use Malcev."
6. **P 101: from expanders to a gap.** Bourgain and Varju give expander graphs. Passing to all representations of the finite group costs a factor
   `|S|^(-1/2)` in `k` (sum over `s` instead of maximum). Add this, or cite Section 2 of the proof of `berlai-doubles-over-free-groups-are-nonsofic`.
7. **P 7, `requires: []`.** Sections 1 to 4 are complete. Section 5 uses `sln-z-thin-codense-tau-pair` and the hypotheses proved on the pages. Say in the claim that
   the table is commentary and not part of the statement proved, or list that page.
8. **C 56: "for the case that all subgroups are closed, Gao".** Gao's theorem is for LERF groups, where every *finitely generated* subgroup is closed. The others are
   pointwise limits of these. Correct the phrase.
9. **C 56, 58: two earlier papers are missing** (see the search below): Gao and Junge, https://arxiv.org/abs/2012.07940, and Gao, Kunnawalkam Elayavalli and Mj,
   https://arxiv.org/abs/2408.11724. They have item 2 for doubles over separable subgroups and for all subgroups of free groups.
10. **P 15, 23: the letter `n` stands for the intersection sign** in `1_(H n H')`, `|gA_n n A_n|`, next to an index `n`. Write "cap".
11. **C 13, "every visible subgroup occurs"** is wider than item 3, which assumes `L` imitated. It is true: let `N` be the common kernel of `F(L)`. Then `N <= H` for every
    visible `H`, `L/N` is locally residually finite, so imitated, and `H/N` is visible in it; use the double of `L/N` over `H/N`. So "visible = coincidence set" and the
    description of dominions hold for every flexibly stable `L`. Add this or restrict the sentence.
12. **C 48:** for `Gamma_r` the two homomorphisms are the inclusion and its conjugate by `t`, not "two copies". The same in line 42 for the HNN extensions.

## The table, line by line (all pages read on main)

| Line | Verdict |
|---|---|
| 41 `sofic-stable-implies-...` | In part, as the table says: flexibly stable groups. The page has the weaker "stable in finite actions". |
| 41 `hyperlinear-flexibly-hs-stable-...` | Not from item 1 as stated; yes after correction 2. |
| 41 `hs-stability-plus-fd-residual-...` | Follows. |
| 42 `dense-gap-...` | Item 2 follows with correction 1. Item 1 (actions) does not and is not claimed. |
| 42 `gap-subgroup-of-stable-group-...` | Follows in full, also for the overgroup `A`: take `L = Q`. |
| 42 `sl3z-thin-...` | Nonsoficity follows with corrections 1 and 2. |
| 42 `sl6z-...` item 1 | Nonsoficity follows. Existence of `C`, the gap and finite presentation are separate inputs. |
| 43 `codense-tau-...` F3 | Follows, but through C 54 and not through item 1: `A_0 x A_1` need not be stable. Say so in the table. The inequality F1 does not follow. |
| 44 `gap-subgroup-shift-...` item 2 | Follows. |
| 45 three HNN pages | The nonsofic and nonhyperlinear conclusions follow (corrections 1, 2). The inequality (HC2) does not. |
| 46 Pauli | The corollary follows. The centralizer is exactly `G_0`: `G_0` commutes with `X`, and the map onto `E_Y x| G` gives the converse. (PL2) does not follow. |
| 47 `hnn-over-noncongruence-kernel-...` | "Nonsofic" follows. "`A` central, `E/A` residually finite" does not and is not claimed. |
| 47 `explicit-z7-...` | Item 3 follows (correction 2). Items 1 and 2 do not. |
| 48 `berlai-...-nonsofic` | Follows, items 1 to 3 (item 2 given Thom). The explicit word `b^16` needs the computation on the page. |
| 48 `berlai-...-nonhyperlinear` | Item 1 only, as the table says. Item 2 (`Sp(2g,Z)`) needs `L = Sp(2g,Z)` and its own check. |

## Literature

Queries (topic words only): dominions and epimorphisms in sofic and hyperlinear groups; soficity of wreath products over coset actions and quasi-regular representations;
flexible stability, nonsofic amalgams, property (tau); Alekseev and Thom, remarks on approximability; Connes embeddable doubles and HNN extensions; Gaussian or
fermionic models of wreath products; property FD and quasi-regular representations; doubles, profinite closure and stability; Gaussian actions over coset spaces and finite
actions; Hilbert-Schmidt stability and HNN extensions; residual finiteness of doubles over separable subgroups. I read theorem statements in 2012.07940, 2401.04945,
2402.17150, 2408.11724, 1906.02172, 2304.07656, 2512.15494, 2601.18742, 2603.24502.

- I found no earlier version of items 1, 3, 4, and no converse of any kind under stability.
- Parts of item 2 are older. Gao and Junge: for `H` "sigma-co-hyperlinear" in `G` (separable subgroups, all subgroups of free groups) the double is hyperlinear.
  Gao, Kunnawalkam Elayavalli and Mj: the sofic version. Neither uses a representation condition.
- **Link worth stating.** Lemma P with formula (1) says that `L` acts on `L/H` soficly in the sense of 2401.04945, Definition 2.1. So for permutations item 2 also follows from
  their Theorems 3.6 and 3.7, and "the action of `L` on `L/H` is sofic" can be added to the list in item 3. This answers their Question 4.4 (is the action sofic if the wreath
  product is?) for flexibly stable acting groups and transitive actions, and open problem 1 of `sofic-groups-have-nonsurjective-epimorphisms` for flexibly stable groups.

## Unclear for a reader from outside

- "Imitated", "sofic", "hyperlinear" and "flexibly stable" are never defined on the page; C 20 sends the reader to two other pages. Two sentences would do.
- C 23: "weakly contained" has no definition or reference. P 9: `pi + 1` means the direct sum with the trivial representation.
- P 71: `(v ^ .)^*` needs the word "adjoint". `(x)` is used for the tensor product next to a vector `x`.
- `V` is a visible subgroup in V3 and a Hilbert space in Section 3; `E` is the coincidence set, `E_K` a group.
- C 52: Kun and Thom (https://arxiv.org/abs/2608.06222) and the group 2V have no reference there.

## Weakest point

Section 5: the table claims more than the theorem as stated gives, because the pages use other notions of gap and weaker notions of stability. In Sections 1 to 4 the most
delicate step is Lemma M (commuting projections with exact independence from vectors that are only asymptotically orthogonal). I checked it twice and it holds.

## Second look, after the corrections

(16 December 2026. Line numbers are those of the corrected files; C = claim, P = proof. The verdict in the first line is for this text.)

**Read again:** all of the claim; in the proof Sections 2, 4, 5 and the places of the smaller corrections. I compared Definition 2.1, Proposition 2.16, Theorem 3.6 and Question 4.4 of
2401.04945 with my copy.

**Verdict: gap, now for one sentence (C 20) and its use in Section 5.** Items 1 to 4 in the new form are proved. With the two insertions below my verdict is "correct".

### The sentence that is false

C 20 ends: *"So this follows from flexible stability in every form used on main."* It does not. `codense-tau-...`, `sl3z-thin-...`, `hnn-over-sl2-z-...` and `explicit-z7-...` use the form of Bowen and Burton:
only *sofic approximations* of `L`, that is, faithful imitations, can be corrected. The definition in C 20 asks this for *all* asymptotically multiplicative maps, and that is strictly more.

*Example.* Let `L` be Abels' group in `GL_4(Z[1/p])`: finitely presented, solvable, residually finite, with centre `Z[1/p]`. Every sofic approximation of `L` can be corrected (Arzhantseva and Paunescu,
1410.2626, Theorem 7.2(iii) and (i)). Let `z` generate the subgroup `Z` of the centre, and let `s_n` be a sofic approximation of the amenable group `L/Z`, read as maps on `L`. Suppose that actions `a_n` on
sets `Y_n` that contain `X_n` correct it. Then `a_n(z)` fixes most points of `X_n`. The fixed points of `a_n(z)` in `Y_n` are an `L`-set on which `L/Z` acts. The central subgroup `Z[1/p]/Z` is
divisible, so it acts trivially on every finite set. But `s_n(x)` moves most points of `X_n` for `x != 1` in it. So `L` is not stable in the sense of C 20.

If non-sofic `L` are admitted, as the wording on `codense-tau-...` and `explicit-z7-...` does, even item 1 fails for that form of stability: for non-sofic `L` the hypothesis is empty. Take `L = N x B` with `N` not
sofic and `B = BS(2,3)`, `alpha` the projection to `B`, `beta` trivial. They agree on `N x 1`, which is not visible, because `B` is not residually finite.

*Repair 1, C 20.* Replace the sentence by: "This follows from flexible stability as defined in `dense-gap-subgroup-of-stable-group-gives-nonsofic` and in `berlai-doubles-nonhyperlinear-if-sln-z-flexibly-hs-stable`. Bowen and Burton,
and some pages on main, ask only that faithful imitations of `L` can be corrected. This is weaker, and it is enough where `alpha` and `beta` are injective; see the remark on how much stability is used."

*Repair 2, P 107 and P 109.* Add to P 107: "On the pages where only sofic approximations of `L` can be corrected, use the remark at the end of Section 2: here `alpha` and `beta` are injective." In P 109, after
"factor through `A_0` and `A_1`", add: "and are faithful imitations of these groups, because both embed in `D`".

The four lines of the table are then right. No result has to be changed.

### New passages that are right

- *Weak stability in item 1.* Permutations: only points of `X_n` are counted, and `a_n(g)x`, `b_n(g)x` are then in `X_n`. Matrices: `d_n^(-1) Tr(a J b^* J^*) = tr((PaP)(PbP)^*)`, and `|PbP| <= 1`. The size of the
  larger set or space plays no role. The line `hyperlinear-flexibly-hs-stable-...` is now covered.
- *Item 3, all stable `L`* (P 95). `N <= H` for every visible `H`; `F(L) = F(L/N)`; `L/N` is locally residually finite, so imitated; item 2 needs only this. Right. It does not even use stability.
- *Item 3, the action on `L/H`* (P 93). With `S` the set of `y` for which `l_y` is injective on `I` and (1) holds for the finitely many `g`, `c`, this is Definition 2.1(3) and (5) there. The converse uses that `L` is
  sofic, which is assumed at this place. Right.
- *Question 4.4* (C 39). Quoted correctly. `A` and `L` are subgroups of the wreath product, so sofic, and the wreath product over one orbit is a subgroup of the whole one; so item 3 applies to each orbit, and Proposition
  2.16 finishes. Right. Add the half-sentence on the subgroup. I searched twice today for later answers (converse for generalized wreath products; nonsofic actions on coset spaces) and found none.
- *Dominions* (P 97): right for all stable `L`.
- *Two forms of the gap* (P 103), *Malcev* (P 105), *constant for Berlai's groups* (P 111): right.
- *Credits* (C 56): Arzhantseva and Paunescu, Gao and Junge, Gao, Kunnawalkam Elayavalli and Mj, and Gao are now right.

### Small things, no influence on the verdict

- P 51: `F n H` is left; write `F cap H`.
- P 111: "By strong approximation, its closure": after the inserted sentences "its" has lost its noun. Write "the closure of `F_r`".
- P 107: "On that page" are two pages.
- C 41: for the first line of the table what follows is "residually finite", and not "not sofic".
- C 56: add "of sofic, or hyperlinear, groups" after "Doubles over separable subgroups", and say that separable means closed in the profinite topology.

## Third look

(16 December 2026. The first line of this file now gives the verdict for this text. The words "gap" in the two older sections belong to the older texts.)

**Read:** the whole claim; in the proof Section 2, the statement of Lemma P and all of Section 5 for the insertions, and once more Sections 1, 3 and 4, to be sure that nothing else had changed in substance.

**Verdict: correct.** Both repairs are in, and they are right.

- *Definition of "stable".* The false sentence is gone. The new text names the two definitions that imply stability in the present sense, and says that the form of Bowen and Burton is weaker and is enough for injective `alpha`
  and `beta`. This is true, for item 1.
- *Gap subgroups.* On the pages where only sofic approximations can be corrected, `alpha` and `beta` are the inclusion and an embedding or a conjugate, so injective. The end of Section 2 covers this.
- *Amalgams.* The restrictions to `A_0` and `A_1` are faithful imitations, because both groups embed in `D`. So the hypothesis of that page is enough.
- *A printed question; the lines above the table; Credit; Lemma P; Berlai's groups:* the small points are made, and the new wording is right.

I found nothing false in the present text, and I have no further corrections.
