VERDICT: correct
REVIEWER: ga-cite-exist-ref-5
PROVER: ga-cite-exist

S1 (`char-two-elementary-rank-models-give-unitary-models`): correct. The proof is complete and self-contained.
S2 (`full-defect-el-groups-not-char-zero-linear-sofic`): correct as a deduction. It is only as firm as two unrefereed
preprints, Thom arXiv:2609.27795 (Theorem 1.2) and Alekseev--Liu--Thom arXiv:2609.37761v2 (Theorem B). I did not verify the
proof of Theorem B.

I worked from the two statements first, rebuilt (a), (b), (c), and only then opened the proofs, `dl/elek.txt` and the
Thom paper. I did not read the other reviews.

## 1. Attack from outside

**S1, rings where the truth is known.** If `EL_m(R)` is residually finite, amenable or sofic (`R` finite, `F_q[x]`, free
algebras, `F_q[L]` with `L` finite), it is hyperlinear and S1 says nothing new. A contradiction would need a group `EL_m(R)`
that is linear sofic over C and has no hyperlinear image keeping its involutions. I know none. Noncommutative, simple
or zero-divisor `R` make no difference: the proof uses only that `F_q` is central and that products of the `F_q`-matrix parts vanish.

**S1, exact representations.** Applied to one honest representation in a fixed dimension, the method says that every
finite-dimensional complex representation of `EL_m(R)` can be conjugated arbitrarily close to a unitary one. This is
true: in `GL_n(C)` an elementary abelian 2-group has order at most `2^n`, so every root subgroup has finite image. The kernel on
the root subgroups is an ideal `I` of finite index, so the image is a quotient of the Steinberg group `St_m(R/I)` of a finite ring. For
`m >= 8` that is a perfect central extension of a finite group, hence finite.

**S1, property (T).** The same law of triples, used on affine isometric actions on a Hilbert space, gives almost fixed
points as soon as the correlation is below 1/2 (there the analogue of the constant 72 is 2). So the law forces property (T). For
`EL_m(R)`, `R` finitely generated, `m >= 3`, that is the theorem of Ershov--Jaikin-Zapirain, so this agrees.

**Where the hypotheses are used.**
- `2 = 0`: makes the generators involutions and gives `X(a+tb, b) = X(a, b)`. A version of the method valid for `R = Z` would be false:
  it would make the standard representation of `SL_m(Z)` nearly unitary up to conjugation. Odd characteristic looks
  adaptable; I did not try.
- Characteristic zero of `K`: the balancing needs a positive-definite form. In characteristic two the `e_ij(a)` are unipotent and
  the method has nothing to say. I found no false consequence of a version for other `K`, and no support for one.
- `m` large and `R` finitely generated: a proof for `m = 2` would give (T) for `EL_2(F_q[x, 1/x])`, which acts on a tree without
  a fixed point. So some lower bound on `m` is needed. `8d` is what this law needs (room for a triple, and `6d` left in `K/U`), not a sharp bound.
- `q = 2^20`: only for the spectral gap. The constant in Lemma 5 cannot be below `1/q` (take `F(a,b) = sum_t h(a+tb)` with `h` random), so
  with the constant 72 this route needs `q > 72`. `2^20` comes from the crude bound `2 (q-1)^(-1/2)`. It is not a sign of anything delicate.

**Known theorems.** Nothing conflicts with the closure properties in Arzhantseva--Paunescu, or with C versus smaller
fields: S1 is uniform over all `K` of characteristic zero.

**S2, attempted counterexamples.**
- `R` maps to no nonzero finite ring (there `ts = 1` gives `st = 1`, so the defect ideal is 0). So there is no residually finite example.
- Toeplitz--Jacobson algebra `J = F_2<s,t | ts = 1>`: here `ts = 1`, `st != 1`, but the ideal of `1 - st` is `M_infinity(F_2)`, not `J`. By the Fredholm
  index `J^x = 1 + M_infinity(F_2)`, which is locally finite, hence linear sofic. So fullness cannot be dropped in part 2. S2 passes
  this test because it assumes fullness.
- *The attack that came closest.* S2 needs that compression kills things in unitary models. In general it does
  not. Let `L` be a finitely generated perfect residually finite group isomorphic to `L wr A_k` (such groups exist, by memory:
  P. Neumann, Segal; I did not look this up). Then `H = EL_3(F_2[L])` is residually finite and Kazhdan, and the first-coordinate map
  `L -> L` gives an injective endomorphism `f` of `H` whose image commutes with a subgroup that is not central in `H`. The ascending HNN
  extension of `H` by `f` is sofic, so there the commutant of the compressed group is strictly larger. This does not refute S2: in
  Thom's Theorem 1.2 the *ambient* group must be Kazhdan too, and that HNN extension maps onto Z. In S2 the compressing
  element lies in `EL_m(S_0)`, which is Kazhdan. So the hypothesis that saves S2 is property (T) of the big group, and it holds.

## 2. What I rebuilt

**(a) True; 72 is admissible and far from sharp.** My route differs from the text. With joint eigenspaces `W_1..W_4`,
`Tr(D_1 D_2)` is a sum of four squared partial correlations `Tr((P_ik - P_k)(P_jk - P_k))`, and all twelve occur once in the right
side. Small partial correlations force small correlations; in the degenerate case (nearly equal `N`-dimensional
spaces) three difference spaces lie in dimension `2N`, and Cauchy--Schwarz gives a sum of at least `3N/4`. This gives an absolute constant,
which I did not compute; my argument is a sketch at the level of error terms. The text's Lemma 1 is shorter and
complete, and I checked every identity in it, so (a) rests on the text's proof and not on mine.
Numerics (plain Python, hill climbing on the ratio, block sizes `1111`, `1110`, `2111`, `2222`, generic and with vectors equal up to
0.1 and 0.001): the largest ratio was 2.9995, reached near degeneration. The best constant looks like 3. The
partial-correlation formula agreed to about 15 digits on three random examples.

**(b) True.** The function is `sum_s w_s (log-volume of g on ker(A_s - 1) + the same on ker(A_s + 1)) - log det(g*g)`. It is bounded below by
Fischer, its gradient is twice the weighted sum of the `D`, and the gradient is bounded, so the gradient flow exists for all time and the
gradient gets arbitrarily small. No minimum is needed. Numerics: one generic family and three where the infimum is not
attained (triangular `2x2` and `3x3`, a non-split extension in dimension 4). In all four the weighted sum went to 0; in the
non-attained ones all `D_s` went to 0 as well.

**(c) True.** The three dangers named in the task are harmless:
- *Conjugation by an unbounded `g`.* Only ranks are carried across the conjugation, and ranks do not see `g`. `D` has norm at most 1
  whatever `g` is, so a rank error `o(n)` changes `D` by `o(1)` in the 2-norm.
- *Order of limits.* `g` is chosen in each coordinate separately with `eta -> 0`; `S` is finite with fixed weights; words have
  fixed length while `n` goes to the limit.
- *Non-normal matrices.* No 2-norm bound on `A_s` is claimed. One shows `A_s = unitary + small norm + small rank`, a class closed under
  products, and goes back to the 2-norm only for differences of unitaries, which are bounded.
- *Involutions survive.* An element of order two has a `-1`-eigenspace of positive relative dimension, which meets the kernel of the
  low-rank part. The same argument keeps every element of finite order. Unipotent-type elements may die, so
  "kills no involution" is the right strength and "injective" would not follow.

**The law (Sections 4, 5).** Before reading I built another law, `s = 1 + sum_k (u_1k v_1k + u_2k v_2k) r_k`, with the pair determined up to
`GL_2(F_q)`, and estimated its correlation at about `1/(q+1)`. That was an estimate, not a proof.

**Hyperlinear input of S2, rederived.** S2 uses only `EL_m(S_0)` with `m = 8d >= 40` and `S_0` finitely generated. For that case I
derived triviality of all unitary models directly from Thom's Theorem 1.2 and Theorem B. Let `m = 2r`, `G = EL_m(S_0)`, `H` = the upper
`EL_r` block, `H'` = the lower one, `p = 1 - st`. Then
1. `g = [[s, p], [0, t]]` (blocks) is in `G` and `g diag(x, 1) g^(-1) = diag(p + s x t, 1)`, so `g H g^(-1) <= H`;
2. `g diag(1, 1 + c s t E_ij) g^(-1)`, times an element of `H'`, is the elementary matrix with entry `p c s` in an off-diagonal block;
   replacing `c` by `ct` gives `pc` for every `c`, commutators with `H` give `S_0 p S_0 = S_0`, and the other block is similar. So `H` is infranormal in `G`;
3. `G` and `H` are Kazhdan, so the commutant of `H` is normalized by `G`. It contains the image of `H'`, and the block swap in `G`
   takes `H'` to `H`. So the image of `H` is abelian, hence trivial as `H` is perfect, and `G` is the normal closure of `H`.
So S2 does not need the rank-two or universal-Cohn part of the graph's own chain. I did not audit that chain.

## 3. Comparison with the text

1. Lemma 1: different proof, same formula for the right side. The text's is better. Checked in full, no error.
2. Lemma 2: same functional; the text uses one explicit descent step `g -> Q^(-1/2) g` instead of a flow. Checked, including
   `log x <= x - 1 - (x-1)^2/8` on `(0,2]`. No error.
3. Proposition 3: same plan. I cut by the spectrum of `D_s^2` and used the polar part of `A_s`; the text uses `J_s = 2P - 1` and
   `(A_s - J_s)(P + Q) = -2PQ`. Both work.
4. Lemmas 4, 5: different law. I checked the counts of vertices, degree and common neighbours, the lifting from `K/U`, and the change
   of variables `(a, b) -> (a + tb, b)` by hand. The bound `2 (q-1)^(-1/2) < 1/500` is true with about 2 percent to spare (0.001953 against 0.002),
   and Lemma 5 then needs only `0.0041 < 0.01`. Small cases with `d = 1`: the walk has norm 0.500 on mean-zero functions for `q = 2, m = 4` and about 0.273
   for `q = 2, m = 5`, so it decays with `m`, much faster than the text needs. For `F(a,b) = sum_t h(a+tb)` with random `h` and
   `m = 8`, sampling gave the ratio 0.499 for `q = 2` and 0.328 for `q = 3`, which confirms the lower bound `1/q` in Section 1.
5. Proposition 6: checked by hand, and by computer over `F_2` with `d = 2`, `m = 12`, `R = M_2(F_2)` and four choices of `r_2`, 60 random triples: `s^2 = 1`,
   `st = ts = u`, `s(a+b, b) = s(a, b)`, all correct.
6. S2, Step 2: I checked `alpha`, `beta`, `Phi` and the commutator identity by hand, and by computer in the binary Leavitt algebra acting on
   `F_2[N]` (tested on 400 basis vectors). All correct. The compressor `g` above was tested in the same way.
7. S2, Step 3: the text cites the graph claim `full-defect-rings-have-full-hyperlinear-radical`; I replaced it by the derivation above.

Against `dl/elek.txt`: Sections 1 to 5 follow the source, with more detail. I found no change of constants or hypotheses.

## 4. Literature (searched 2026-12-15)

- The Elek repository has three commits, all of 14 December 2026, and no note of an error or withdrawal.
- A blog post of 15 December 2026 (orulunkvincent.hu) announces the result. A commenter there says the Lean check is only conditional on
  the Alekseev--Liu--Thom theorem. That matches the draft, which says so. The post reports no mathematical objection.
- arXiv:2609.27795 (v1, 14 September) and arXiv:2609.37761 (v2, 26 October) show no withdrawal note.
- Burton--Juschenko arXiv:2612.02968 (a hyperlinear nonsofic group; abstract page only) does not bear on S1 or S2.
- I found no other statement of S2, and none of S1 outside Elek's manuscript. This is a few searches, not proof of absence.

## 5. Issues

- *Dependence of S2 on unrefereed work.* Not an error, and the draft names the sources. Severity: the main caveat for S2; none for S1.
- *Optional.* Put the direct derivation above into the S2 route, so that it visibly rests on the two published statements
  and Ershov--Jaikin-Zapirain only. Severity: suggestion.
- *Optional.* Say in S1 that all nontrivial elements of finite order survive. Severity: suggestion.

## 6. Weakest point

For S1 I found no weak step. The only numerically tight place is the 2 percent margin in Lemma 4, and it does not matter: Lemma 5
has more than a factor 2 in hand, and the constant 72 seems to be about 24 times too large.
For S2 the weakest point is Theorem B of arXiv:2609.37761 (commutants of Kazhdan groups are internal), then Thom's no-drift theorem.

## 7. Not done

- I did not read Sections 2 to 5 of arXiv:2609.37761, which prove Theorem B.
- In Thom's paper I followed the no-drift argument (Lemma 4.1, Theorem 4.2, Proposition 5.1), but did not check Proposition 3.1 line by line.
- I used Ershov--Jaikin-Zapirain from memory.
- Lemmas 4 and 5 were checked by hand. My numerics for them are only for tiny `q` (Section 3, item 4), where their stated constants
  say nothing; they test the mechanism and not the constants at `q = 2^20`.
- I did not build the Lean file.
