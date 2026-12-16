VERDICT: correct
REVIEWER: qi-reader-6
PROVER: ga-qi
DATE: 16 December 2026

Files read: fk.st.md (statement), fk.pf.md (proof), both complete.

Short form: both parts of the theorem are proved. I found no wrong step in the four sections. Two sentences of the statement page need a change: "What was known" misses a sentence in print about central quotients of MF groups (E1), and "Both are sofic" is used but not proved (E2). The rest are small wording points.

## A. Section 1, the group G

- `chi` is a homomorphism. The first row of `g` is `(1,0,0)` mod 2, so `(gv)_1 = v_1` mod 2 for `v` in `Z^3`. `Gamma` is the stabilizer of a row vector mod 2, so it is a group of finite index. `chi` is trivial on `T` and `chi(z) = 1`. Correct.
- `p -> p c^(chi(p))`, `c -> c` is an automorphism of `P x <c>`, its square is the identity, and it is not trivial. So `D` exists and contains `P x <c>` with index 2.
- The presentation of the amalgam `(V x <c>) *_(P x <c>) D` is the given presentation of `G`. So `V` and `D` embed, `c` has order 2, and it is central because it is central in both factors.
- Finite presentation: `P` is of finite index in `Z^3 x| SL_3(Z)`, `V` is the ascending HNN extension of `P` (`Z[1/2]^3` is the union of the `2^(-k) Z^3`), and `G` is an amalgam of finitely presented groups over a finitely generated one. The relations "for all p in P" follow from those for finitely many generators.
- `G/<c> = V *_P (P x <b>)`: `c` lies in the amalgamated subgroup and is normal, so one may divide in all three groups. Correct.
- The map to `V x <b>` is onto and is injective on both vertex groups. So its kernel meets every conjugate of a vertex group trivially, that is, it acts freely on the tree. `V x <b>` is finitely generated and linear over `Q`, so residually finite.
- Use of the corollary: its hypotheses are a countable group on a tree, a normal subgroup that acts freely without inversions, and a residually finite quotient. All hold. Legitimate.
- I also checked the corollary itself, since the proof depends on it. (a) A free-kernel action embeds in `Z wr* Q`: send `g` to the word in the edges of the path from the base vertex to its image, read in the quotient graph, together with the image of `g` in `Q`. This is a homomorphism, and an element of its kernel lies in the free part and fixes the base vertex. (b) `Z wr*_X Q` is MF for residually finite `Q`: on `l^2(Q/Q') tensor C^k` let the lamp at `x` act at the point `s` by `exp(i h(s) A_(s^(-1) x))`, with a slowly falling bump `h`, `h(1) = 1`, whose support embeds in `Q/Q'`. Then `q U_x q^(-1)` and `U_(qx)` differ by at most `pi |h(q^(-1)s) - h(s)|`, and at `s = 1` one sees any chosen finite model of the free group. Add finite quotients of `Q`. So the corollary is true, independently of the repository page.

## B. Section 2, G is not MF

- Corner: `f` is a nonzero projection that commutes with the image. Projections lift. Coordinates with `f_n = 0` contribute nothing. Correct.
- `||Ad u Ad v - Ad w|| <= 2 ||uv - w||` on the Hilbert-Schmidt space. So `pi` exists by the universal property of `C^*(G)`.
- `P` has (T) as a subgroup of finite index, `T` is isomorphic to `P`. `p_P <= p_T` and `p_T = t p_P t^(-1)` hold in every unitary representation of `G`, hence in `C^*(G)`.
- I multiplied out `y`: `y^* y = q_T + (1 - q_T) = 1`, and `y y^* = q_P + (1 - q_T)`; the cross terms vanish because `q_P pi(t)^* (1 - q_T) = pi(t)^* q_T (1 - q_T) = 0`. A norm corona of matrix algebras is finite, by the argument given (`y_n^* y_n` and `y_n y_n^*` have the same eigenvalues). So `q_P = q_T`. This does not need any lifting of the Kazhdan projections, which is the usual trap.
- `xi_n` is a unit vector. `g b g^(-1) = b` for `g` in `T`. From `b z b^(-1) = zc` one gets `z b z^(-1) = bc`. The passage from operator norm to normalized Hilbert-Schmidt norm goes in the right direction.
- `phi` is well defined on the corona, since the ultrafilter is non-principal. `phi(pi(g)) = 1` gives `g eta = eta`. Then `eta` is fixed by `T`, so `phi(q_T) = 1 = phi(q_P)`, so `eta` is fixed by `P`, against `phi(pi(z)) = -1`. Correct.
- The proof gives what the theorem says: every homomorphism to the unitary group of a norm corona kills `c`.

## C. Section 3, soficity

- `G -> Z` respects all relations. `K` acts on the tree of `G` with one orbit of vertices `G/(V x <c>)`, because `t` maps onto `Z`; with orbits `t^n D`, `n` in `Z`, since `D` lies in `K`; and with edge orbits `t^n (P x <c>)`. The quotient is a star, the stabilizers are `(Z[1/2]^3 x| Gamma) x <c>`, `D_n` and `P_n x <c>`. So the description of `K` is right.
- `K_k`: the smaller center group `P_(-k) x <c>` contains the full edge groups `P_n x <c>`, `|n| <= k`, so normal forms stay normal forms and `K_k` is the stated amalgam. The union of the `K_k` is `K`.
- `L` is the kernel of the stated map: `SL_3(Z/2^(2k+1))` acts on `2^(-k) Z^3 / 2^(k+1) Z^3`, which is `(Z/2^(2k+1))^3`. `G(2^(2k+1))` lies in `Gamma`. For `|n| <= k` the number `2^(-n) v_1` is divisible by `2^(k+1-n)`, so it is even. So `L` lies in `P_n`, commutes with `b_n` and `c`, is normal in `P_(-k)` and in each `D_n`, hence in `K_k`. It meets `<c>` trivially.
- `K_k/L` is an amalgam of finitely many finite groups over a finite star, so virtually free. The inverse image of a free subgroup of finite index splits over `L`. `L` is finitely generated (finite index in `P_(-k)`) and residually finite, so the semidirect product is residually finite, and so is `K_k`.
- Unions and extensions by amenable quotients: Theorem 1, items 1 and 3, of the cited paper of Elek and Szabo. I opened it, and it says this.

## D. Section 4, finite kernels

- (4.1) The diagonal argument is right. The lower bound `delta_i` holds in every block sum with `m >= i`, and multiplicativity on a fixed pair holds with error `1/m` for all large `m`.
- (4.2) Spectral projections, the sets `I_chi` and the lifts are right. Tensor products along different index sequences: the error of a tensor product of unitaries is at most the sum of the errors, and entrywise conjugation is multiplicative. So each `w_j` defines a homomorphism, and on `N` it is the stated scalar.
- `H/K` is MF: a good product kills `K`, so it factors through `H/K`, and (4.1) applies there.
- `K` is central: `||u tensor conj(u) - 1|| -> 0` says that all eigenvalues of `u` are close to each other, so `u` is close to a scalar. This holds in every corner `e_chi` with `chi` in `X`, and these corners sum to 1. Injectivity of `theta` gives that `g` is central.
- Counting: limits `lambda` are characters because `K` is abelian and the `u` are asymptotically multiplicative; the restriction to `N` is `chi` because `N` lies in `K`. Separation: first choose a subsequence on which `lambda_(chi,n)(g)` stays away from 1, then a subsequence that converges on the countable group `K`. Restriction from `Lambda` to the characters of `N` is injective because a combination that is trivial on `N` is a good product. So `|K| <= |Lambda| <= |N|` and `K = N`. Correct, and I like this step.
- (4.3) The centralizer of a finite normal subgroup has finite index. `H_0` intersected with `N` is central in `H_0`. `H_0/N_0` has finite index in `H/N`. The commensurability page says exactly what is needed.

## E. Errors, with place and repair

**E1. Statement page, "What was known", last sentence ("gave no earlier statement for MF").** This is not right as it stands. The paper by Eckhardt that the page already cites says in its introduction (page 1 to 2 of arXiv 2608.28772v1), with reference to Theorem 2.13 of J. R. Carrion, M. Dadarlat and C. Eckhardt, *On groups with quasidiagonal C\*-algebras*, J. Funct. Anal. 265 (2013), "that MF is closed under taking central quotients". For central finite `N` this is part 2. I opened the arXiv version of the 2013 paper (1210.4050). There the result is Theorem 2.17 (its 2.13 is "LEF implies MF"), and it assumes more: `Gamma` is *residually finite* and `N` is any central subgroup. So what I could see proved in print covers only residually finite `H`, and the sentence of 2026 claims more than that. I did not see the journal version.
Repair: replace the end of the paragraph by something like: "For residually finite `H` and any central `N`, that `H/N` is MF is Theorem 2.17 of the arXiv version of Carrion, Dadarlat and Eckhardt, https://arxiv.org/abs/1210.4050. The introduction of Eckhardt's paper above quotes this as closure of MF under central quotients. We found no proof in print for MF groups `H` in general, and no earlier statement of part 1. No priority is claimed."

**E2. Statement page, second consequence, "Both are sofic".** Section 3 proves that `G` is sofic. For `G/<c> x Z/2` nothing is said. The claim is true.
Repair, one line at the end of Section 3: "A quotient of a residually finite group by a finite normal subgroup is residually finite. So the `K_k/<c>` are residually finite, `K/<c>` is sofic, and `G/<c>` is sofic for the same reason as `G`."

Neither point touches the theorem.

## F. Unclear or small places

1. (4.1): the list `g_1, g_2, ...` leaves out `1`, but "the first `m` elements" should be elements of `H` with `1` among them. Otherwise nothing is said about products that involve `1`. Say "enumerate `H`", or take `u_n(1) = 1`. If `H` is finite, repeat elements.
2. (4.2), Products: say that the `chi_i` need not be distinct, and that a repeated `chi_i` may come with different sequences. The counting step needs this, since two different `lambda` in `S` can have the same `chi`.
3. Section 1: add the reason for "acts freely": the map is injective on both vertex groups.
4. Section 3: say that `L` is finitely generated, since the quoted theorem of Malcev needs it.
5. Letters used twice: `chi` (map on `P`, characters of `N`), `K` (Sections 3 and 4), `lambda` (numbers and characters). Harmless, but `K` could be renamed in Section 4.
6. "Open": the argument that `G/<c>` is not residually finite stops one step early. Add: "but in the amalgam `b` commutes with no element of `t^(-1) P t` outside `P`." "In a finite group" should be "in a finite quotient".
7. Eckhardt, page 4, says that the plain vector (the lamp itself, in the normalized Hilbert-Schmidt norm) does not work for his groups, because nothing keeps it from being fixed. Here it works, because the sign `-1` moves it by the full distance 2. One sentence on this would explain why Section 2 is so short.

## G. The other sentences of the statement

- Three of the four steps: right, by the commensurability page and part 2. The fourth fails by part 1.
- Same unlabelled Cayley graph: right. Both graphs come from the Cayley graph of `G/<c>` by replacing each vertex by two points and joining all points over adjacent vertices (and the two points of a fibre exactly if `1` is among the generators). The full preimage of a generating set generates `G`, since it contains `s` and `sc`.
- Quasi-isometric: follows. Measure equivalent: right, both are finite-kernel extensions of `G/<c>`.
- `G/<c> x Z/2` is MF: right, it is a finite-index overgroup of `G/<c>`.
- "Why": right as an explanation. For exact finite-dimensional representations the dimension count is a proof.
- `G/<c>` is not residually finite: right, with the added step in F6. In a finite quotient the image of `P` lies in the image of `t^(-1) P t` and has the same order.
- Eckhardt, Theorem 3.1: opened. It says that in a unital finite C*-algebra the images of the two Kazhdan projections agree, for an ascending HNN extension of a (T) group. The attribution is right.
- Thom, hyperlinear groups, way down: confirmed second hand. Remark 2.19 of the 2013 paper says that Thom, Section 3.2, shows it for every central subgroup.

## H. In print?

Three short web searches with topic words. I found no paper with part 1 (a finite central extension of an MF group that is not MF), and none with part 2 for a general finite normal subgroup. Nearest:
- Carrion, Dadarlat, Eckhardt, and the sentence in Eckhardt's introduction: see E1.
- A. Korchagin, *MF-property for countable discrete groups*, https://arxiv.org/abs/1704.06906: by a machine summary of Section 2, permanence for residually MF groups, direct sums, `G x| F` with `F` finite, direct limits and free products; no quotients by finite normal subgroups and no finite kernels.
- Bachner, Dogon, Lubotzky, https://arxiv.org/abs/2508.17392: search excerpt only. A conjecture there would make some Deligne-type central extensions non-MF. This may belong in the paragraph "Open". Please open it before citing.

## I. Sources really opened

- The three repository pages named in the task (statement pages only, not their proof pages).
- arXiv 2608.28772v1, all 7 pages.
- arXiv 1210.4050, pages 5 to 12.
- arXiv math/0305352v1, pages 1 to 4.
- arXiv 1704.06906 through a machine summary, not read by me line by line.

## J. Not checked

- The other repository pages named in the statement (`kun-thom-clifford-extension-not-weak-mf`, `commuting-lamp-quotient-not-mf`, `hnn-over-noncongruence-kernel-is-nonsofic`, `mf-not-visible-in-unlabelled-cayley-graphs`, the Deligne page, and the pages in `distinct_from`), and so what the statement says about them.
- Question 4.1 of Arzhantseva, Berlai, Finn-Sell and Glebsky.
- The journal version of the 2013 paper.
- The standard facts quoted from the book of Bekka, de la Harpe and Valette and from Malcev: I know them and they are used correctly, but I did not open the sources.
- The proof pages behind the repository results. For the corollary I gave my own argument in A. For finite index I rely on the known induction argument.
- Whether the question under "Open" is really open.
