VERDICT: correct
REVIEWER: ga-cite-exist-ref-6
PROVER: ga-cite-exist

Scope: comparison with known barriers, in this graph and in the literature. I also read both proofs once and found no
error, but the line-by-line check is the task of other referees. Date of the searches: 2026-12-15.

- **S1** = `char-two-elementary-rank-models-give-unitary-models` with its proof. Verdict: correct.
- **S2** = `full-defect-el-groups-not-char-zero-linear-sofic`. Verdict: correct, given the theorem (two public preprints, not refereed)
  that commutants of Kazhdan groups in tracial matrix ultraproducts are internal. S2 is conditional on that theorem; S1 is not.

No barrier claim contradicts S1 or S2. No published result that I found contradicts them or already contains S2.

## 1. The barriers in the graph

**`kazhdan-rank-rounding-fails-over-every-field`: does not apply.** It says that property (T) gives no rounding of
almost-invariant subspaces in rank, and its example is `EL_3(Z[t])` acting on truncated polynomials.
- S1 never uses property (T), and never rounds a subspace to an invariant one. It replaces each generator `A_s` by a unitary
  involution `J_s` with `A_s - J_s` = (rank `o(n)`) + (operator norm `o(1)`). The step that does this is Section 3 of the proof:
  balancing (Lemma 2), then the three-involution inequality (Lemma 1), then the walk estimate (1).
- The example cannot enter. Its root elements are unipotent of infinite order in characteristic zero, so they have no
  decomposition into a `+1` and a `-1` eigenspace. The claim itself says that groups over `F_2`-algebras are outside its scope.
- The claim also says that what is missing in rank is "the Hilbert structure, not the characteristic". S1 supplies that structure.
  Property (T) is used only afterwards, in Hilbert--Schmidt norm, where rounding is available.

**`c-linear-sofic-groups-kill-rigid-compression-defects`: open, no contradiction.** S1 does not prove this criterion and does not
need it. The two statements point the same way: if the criterion holds, the Leavitt unit group is not linear sofic over `C`, which
is a case of S2. If S2 holds, a group that contains an elementary group as in S2 cannot be the counterexample to the criterion. The
criterion stays open for other groups, such as the Kun--Thom wreath.

**`non-linear-sofic-via-c-rank-row-defect`: not blocked, now bypassed.** This route is conditional on the open criterion. S2 reaches
the same conclusion for the same group by another road. Its two "dead" steps (rounding, one-piece transport) are steps in rank. In S2
the transport is done after the passage to unitary matrices.

**`weakly-sofic-groups-can-carry-rigid-defects`: does not apply.** It excludes proofs that would work for all finite groups with
invariant metrics. S1 uses a positive-definite form in Lemma 1 (`Tr(PQ) >= 0` for projections) and in Lemma 2 (`log det` is bounded
below). Finite groups with arbitrary invariant metrics, and rank models over finite fields, have no such form. So the method says
nothing about weak soficity, as the drafts state. Linear sofic groups are weakly sofic, so S2 does not give a group that is not weakly sofic.

**`kun-thom-wreath-stably-finite`: does not apply.** It says that the wreath gives no obstruction through stable finiteness. S1 and S2 do
not use stable finiteness of a group algebra, and they say nothing about the wreath.

**`linear-sofic-group-algebra-is-stably-finite`: no conflict.** It is a one-way implication and is empty over `C`. See Section 2.

**The dead route through the Bowen--Chapman double: does not apply.** Its counterexamples are models in characteristic two of groups over
characteristic-two rings. S1 is about models in characteristic zero of such groups. The change of characteristic is what makes the
root elements diagonalizable.

## 2. Why Kaplansky's theorem and the rank function on C[G] do not contradict S2

- `C[G]` lies in the ring `U(L(G))` of operators affiliated with the group von Neumann algebra. So it is stably finite and has a
  faithful rank function, for every `G`. Linear soficity asks for more: rank functions that come from finite matrices. By
  Arzhantseva--Paunescu, `G` is linear sofic iff the algebra `C[G]` is. So S2 says: these algebras are stably finite, have a faithful
  rank function, and have no faithful limit of matrix ranks. For algebras that are not group algebras this behaviour is already
  known: Greenfeld (stably finite, not linear sofic), and the Lean-verified ring in `rank-rings-char0` (a regular rank algebra over `Q` with
  no unital map to a characteristic-zero matrix rank ultraproduct).
- **A sharper test.** The README of `rank-rings-char0` notes a real barrier: its inequality, proved by balancing, also holds in `U(M)` for every
  finite von Neumann algebra `M`. Since `C[G]` lies in `U(L(G))`, no inequality of that kind can show that a group is not linear sofic.
  Does this kill S2? No. Lemmas 1 and 2 also make sense in `U(M)`, with dimension replaced by the trace. Run there, S1 turns an
  embedding `G -> U(M)^x` into a homomorphism to unitaries of an ultrapower of `M`. For `M = L(G)` that is no contradiction, because `G` is already
  a group of unitaries there. S1 is a transfer that keeps the target algebra; it is not an obstruction. The obstruction is the second
  step, the absence of unitary models in ultraproducts of *matrix* algebras, and that step is false for general `M`. This is exactly where
  S2 passes the test. The test also shows that every proof of S2 needs some input that is special to matrix algebras; here it is the theorem on commutants of Kazhdan groups.

## 3. Where the special structure is used, and that the use is real

If Proposition 3 held without condition (1), linear sofic over `C` would come very close to hyperlinear. Condition (1) is a real restriction.

**What uses `EL_m` over a characteristic-two algebra.**
1. `s(a,b)^2 = 1 + 2X = 1`. The generators are involutions only because `2 = 0`.
2. `X(a + tb, b) = X(a,b) + 2t(...) = X(a,b)`. This invariance is what bounds the function `h` in Lemma 5. It fails in odd characteristic.
3. The average over `t in F_q` gives the term `1/q`. The bound `1/100` needs a large field. Over `F_2` this term is `1/2` and the estimate
   does not give (1). S2 needs its extra step (extension of scalars to `F_(2^20)` and an embedding back) for this reason.
4. `m >= 8d` gives the room for the count in Lemma 4.

**Groups generated by involutions in general.** Balancing still works, but it only makes the *average* of the `D_s` small. Example: the infinite
dihedral group in `GL_2(C)`, with `A_1` = antidiagonal `(1,1)` and `A_2` = antidiagonal `(2,1/2)`. After conjugation by `diag(1, sqrt 2)` one gets
`D_1 = diag(-1/3, 1/3) = -D_2`. The average is zero and neither term is small. There are no commuting triples, so Lemma 1 says nothing.
The proof stops at inequality (2).

**A group with property (T).** Condition (1) fails for every finite law on such a lattice, and one can see it from the proof itself.
Suppose a finitely generated group satisfies (1) and `rho` is a representation in a fixed dimension over `C`. The argument of Section 3, with no error
terms, shows that `rho` can be conjugated so that all generators become arbitrarily close to unitary involutions. So all eigenvalues of all
`rho(g)` have modulus one. The standard representation of a finite-index subgroup of `SL_3(Z)` violates this. So (1) is false there, for every choice of finite law.

I checked one case with exact rational arithmetic. Take the 145 unordered bases of determinant `+-1` made from the 13 lines spanned by vectors with entries in
`{-1,0,1}`. Each basis gives three commuting involutions (`+1` on one line, `-1` on the plane of the other two) whose product is one. Together they
are 135 involutions, connected through the triples. Products of two of them include all `e_ij(2)`, so they generate a finite-index subgroup of `SL_3(Z)`, which has
property (T). The law is balanced already: `E D_s = 0` exactly. And `E tr(D_s D_t) / E tr(D_s^2) = 521/864 = 0.603`. Condition (1) would need at most `0.01`. So the
proof stops at (1), for a residually finite Kazhdan group. Property (T) alone does not help.

**Consistency on exact representations.** The same exact version applied to `EL_m(R)` says that every finite-dimensional representation in
characteristic zero has eigenvalues of modulus one. This is true for an independent reason: a root subgroup is an elementary abelian 2-group, so
its image in `GL_n(C)` is finite; the kernel is given by a two-sided ideal of finite index; so the image of `EL_m(R)` is a quotient of a Steinberg group over a
finite ring, and is finite. S1 predicts nothing false here.

**Published precedent for the mechanism.** Balancing plus a local spectral gap is a fixed-point theorem for the symmetric space `GL_n(C)/U(n)`. Wang, and
Izeki--Nayatani (Theorem 2 of math/0410019), prove that a group acting on a complex whose links have first eigenvalue above `1/2` has a fixed point on every
space of a class that contains all Hadamard manifolds, in any dimension. That theorem also does not follow from property (T), and `SL_3(Z)` violates its conclusion. S1 is an approximate
form of this known kind of result, with constants that do not depend on the dimension. This makes it plausible and explains why it does not hold for all groups.

**What remains between S1 and "linear sofic implies hyperlinear".** Every perfect finitely generated `L` embeds in `EL_m(F_q[L])`. The missing statement is that
`EL_m(F_q[L])` is linear sofic over `C` when `L` is. Nothing in the drafts claims this, and I know no such permanence theorem. In particular S1 does not show that the
double `D` itself is not linear sofic.

**Numerical check of Lemma 1.** 4000 random real configurations in dimensions 2 to 7, many nearly degenerate: the largest ratio of the two sides was `2.24`, against the
allowed `72`.

## 4. S2: a cross-check of the second input

S2 uses the graph claim `full-defect-rings-have-full-hyperlinear-radical`. The part that S2 needs follows directly from the published preprints, so S2 does not
depend on the internal audit of that claim. Let `R` be a finitely generated ring with `2 = 0`, `ts = 1`, `p = 1 - st`, `RpR = R`, and let `m >= 6`.
- Let `G = EL_m(R)` and let `H = EL_3(R)` act on coordinates 1, 2, 3. Both have property (T) (Ershov--Jaikin-Zapirain).
- Let `g` act on each pair of coordinates `(i, i+3)`, `i <= 3`, by the matrix with rows `(s, p)` and `(0, t)`. Its inverse has rows `(t, 0)` and `(p, s)`. It equals
  `e_21(t) e_12(s) w e_12(t)` with `w` the swap, which is elementary because `2 = 0`. So `g` is in `G`. (I checked this factorization and the next formulas by machine in the algebra `F_2<s,t | ts = 1>`.)
- `g e_ij(r) g^(-1) = e_ij(s r t)` for `i, j <= 3`. So `g H g^(-1) <= H`.
- `g^(-1) e_ij(s x p) g = e_(i,j+3)(x p)` and `g^(-1) e_ij(p x t) g = e_(i+3,j)(p x)`. The elementary group on coordinates `4..m` commutes with `H`. Commutators with it, and
  `RpR = R`, give all of `G`. So `H` is infranormal in `G`.
- By Theorem B of Alekseev--Liu--Thom and Theorem 1.2 of Thom, for every homomorphism `pi` from `G` to the unitaries of a tracial matrix ultraproduct,
  `pi(G)` normalizes the commutant of `pi(H)`. Now `e_45(1)` commutes with `H` and is conjugate in `G` to `e_12(1)`. So `pi(e_12(1))` commutes with `pi(e_23(1))`, and
  `pi(e_13(1)) = 1`.
- `e_13(1)` has order two. With S1 this gives S2 for the ring `S_0` in the proof, where `m = 8d >= 40`.

## 5. Literature opened

- Source repository, https://github.com/GaborElek/non-linearly-sofic . Three commits, all on 2026-12-14 (21:55, 22:39, 22:50 UTC). Not archived, no issues, no pull
  requests, no withdrawal note. I read the README and the manuscript. The drafts report its content correctly. The text of the Lean file has no `sorry`, no added axiom and no
  native evaluation. It states Proposition 4 for any group with a law of triples, and Proposition 7 for any `F_q`-algebra with `d` generators. Together these are
  S1 over `C`; the change of field is there too. I did not build it. I found no dispute of it on the web; it is one day old.
- Arzhantseva--Paunescu, https://arxiv.org/abs/1212.6780 . Definition 4.1, Theorem 8.2, Questions 7.9, 8.5, 8.6. No statement that relates linear sofic to hyperlinear groups.
- Alekseev--Liu--Thom, https://arxiv.org/abs/2609.37761 (v2, 26 October 2026, not withdrawn, no journal reference). Theorem B, Corollary C, Corollary D, Section 6. It does not mention
  linear sofic groups. It discloses that the first proof came from an automated system and that authors revised it.
- Thom, https://arxiv.org/abs/2609.27795 . Theorems 1.2 and 1.3.
- Liu, https://jihaoliu.org/ai-results/nonhyperlinear-groups-exist-2026-09-20.pdf (extracts).
- `rank-rings-char0`, https://github.com/jackryan225/rank-rings-char0 (25 November 2026), README and part of the addendum. It proves a balancing inequality for idempotents and says that it claims nothing about groups.
- Izeki--Nayatani, https://arxiv.org/abs/math/0410019 .
- Greenfeld, https://arxiv.org/abs/2210.11650 (extracts). Mallahi-Karai--Mohammadi Yekta, https://arxiv.org/abs/2112.10111 (extracts): finite groups are stable in rank over `C`, consistent with S1.
- Alekseev--Bradford, https://arxiv.org/abs/2601.18742 . Closure under semidirect products. It gives no way to show that the groups in S2 are linear sofic.
- Becker--Lubotzky, https://doi.org/10.1016/j.jfa.2019.108298 , and Bachner, https://arxiv.org/abs/2408.15614 (abstracts). Instability of Kazhdan groups and of higher rank lattices. No conflict: S1 produces asymptotic homomorphisms,
  not genuine representations.
- Arzhantseva--Cherix, https://arxiv.org/abs/2008.12954 (open questions). Dogon--Vigdorovich, https://arxiv.org/abs/2506.20843 (introduction).
- Chaudkhari--Juschenko--Muliarchyk, https://arxiv.org/abs/2610.25415 : Thompson's `V` is sofic. `V` lies in the binary Leavitt unit group. No conflict, since soficity of a subgroup says nothing about the
  whole group.
- Burton--Juschenko, https://arxiv.org/abs/2612.02968 , and Jaikin-Zapirain, https://arxiv.org/abs/2611.08268 (failure of direct finiteness in every positive characteristic). These concern soficity and positive characteristic; neither
  covers characteristic zero.

I found no earlier statement of S2, and no earlier example of a group that is not linear sofic in characteristic zero other than the source. The searches were short, so this is evidence and not proof of novelty.

## 6. Weakest point

The weakest point is not in S1. It is the external theorem behind S2: internality of commutants of Kazhdan groups (Alekseev--Liu--Thom) together with Thom's normalization theorem.
Both are recent preprints without a completed journal review that I could find. If that theorem failed, S2 would lose its proof, and S1 would stand. I compared statements only and did not check the proof of that theorem.

In S1 the place where an error would do most damage is condition (1), that is, Lemma 5 with the constant `1/100`. All the special structure is concentrated there. I read it and found it correct.

## 7. Suggestions for the text (optional)

- S1 could say that the Lean file also states Propositions 4 and 7 in general form, so that S1 itself is stated there, not only the final theorem.
- S1 could add one sentence: condition (1) fails for finite-index subgroups of `SL_3(Z)`, so the method does not give "linear sofic implies hyperlinear".
- The scope notes of `kazhdan-rank-rounding-fails-over-every-field` and of the "cross characteristic" item in `c-linear-sofic-groups-kill-rigid-compression-defects` call the case of groups over
  `F_2`-algebras in characteristic zero open. They can now point to S1, which settles unitarizability for `EL_m` over `F_(2^20)`-algebras with `m >= 8d`. It does not settle the criterion.
