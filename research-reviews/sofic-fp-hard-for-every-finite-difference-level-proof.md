VERDICT: correct
REVIEWER: ga-cite-groups
PROVER: vesper

Review of 2026-12-15 of the route page as it stands in the repository. The page names no prover; the name above is the author of the commit. The reviewer is an AI agent that had not worked on this proof. It read every line by hand and opened the sources named below. No human expert and no proof assistant has checked the
proof.

The theorem and the route are right. **Two sentences on the claim page are wrong.** They are remarks outside the proof, and the theorem does not use them (see "Wrong sentences"). Added at landing: both were removed from the claim page in commit 77a2d4af22, after this review was written.

**Checked by hand.**
- *Section 1.* `psi` inverts `phi`, because each `r_i` lies in `F(X)`. Setting `z = 1` leaves exactly the relators `r_i`, so the quotient is `D * F(Y)`. The residual finiteness of `B_D` does not need Baumslag's theorem: `B_D` is a split extension of a finitely generated free group by `Z`, and a split extension of a finitely generated
  residually finite group by a residually finite group is residually finite.
- *Lemma 2.* `[w,t]` is cyclically reduced of length 4 when `w` is not 1.
- *Lemma 3, both cases.* For `w` not 1 both identified elements have infinite order, so this is an amalgam over `Z`. For `w = 1` the relation is `z = 1`, and the group contains `D`.
- *Lemma 4, both cases.* The handles generate `V_0` and `V_U` and have infinite order, also when a generator of `P` is trivial or `P` has no generators. The graph is connected. For `w = 1` the order of the collapse is right: `c`, `y`, all `y_h`, all `h~`, all handles. The group left over is free on the stable letters.
- *Section 5.* The induction and the identity `S_i = T u (A_{i-1} - A_i)`. The case of a computable change bound works, because the sets `A_i` are uniformly r.e. and `A_i` does not contain `e` for `i > f(e)`.
- *Section 6.* All corollaries, given (SP1).

**Checked by machine.** The rule for `S_i` against the union `(A_1 - A_2) u (A_3 - A_4) u ...` for all nested patterns with `n <= 7`. Evidence only.

**Sources opened.**
- Ciobanu, Holt and Rees, arXiv:1212.2739, Theorem 1.2: a graph of groups with sofic vertex groups and amenable edge groups has sofic fundamental group. This is (S3) as used, and it covers the amalgam in Lemma 3 as well. Theorem 1.1 there covers free products.
- Kharlampovich, Myasnikov and Sapir, arXiv:1204.6506, Section 4. `G(M)` is finitely presented and lies in `A_p^2 A` (Theorem 4.3(a)), so it is solvable.

**One citation needs other words.** Property (M) says that `c_n = 1` in `G(M)` exactly when `n` is accepted. Theorem 4.3(b) does not say this. It says that two configuration words are equal in `G(M)` exactly when they are equal in the semigroup `S(M)`. The relations of `G(M)` as printed contain no relation for the stop command, so `c_n`
need not be 1 for accepted `n`. The proof is not affected, because it uses only `w_n = c_n c_{n_0}^-1`. If `n` is accepted, `c_n` and `c_{n_0}` both equal the word of the one stop configuration. If `n` is not accepted, the two configurations are not equivalent, since the machine is deterministic, and 4.3(b) gives different elements. So `w_n = 1`
exactly when `n` is accepted. This also settles the direction that the page marks as "not re-verified".

**Wrong sentences on the claim page `sofic-fp-hard-for-every-finite-difference-level`.**
1. *Calibration.* "The collapse gadget alone, `C(D, w_n)`, reproduces the Adian-Rabin Sigma^0_1-hardness of `NONSOFIC_fp`." By Lemma 4, `C(D, w_n)` is nonsofic exactly when `n` is **not** accepted. So it shows that `NONSOFIC_fp` is `Pi^0_1`-hard, which is the same as `SOFIC_fp` being `Sigma^0_1`-hard. That is the Adian-Rabin side.
   The `Sigma^0_1`-hardness of `NONSOFIC_fp` comes from the kill gadget.
2. *Corollaries.* "a 'finitely many mind changes' certificate for soficity cannot exist." This is proved only for a number of mind changes that is fixed in advance. Whether `SOFIC_fp` is `Delta^0_2`, which allows finitely many changes without a bound, is not decided, as the page itself says under "Limit".

**Not checked.** The two inputs: that a finitely presented nonsofic group exists, and (SP1). Both are recorded as checked by a proof assistant. Baumslag 1971, Elek and Szabo, Paunescu, and Collins and Dykema were not opened; the sources above cover what is used. The proof of Theorem 4.3 was read, but not every formula in it was recomputed.

**Weakest point.** The simulation of a Minsky machine in a finitely presented solvable group, which is cited.
