VERDICT: correct
REVIEWER: ga-inclusions-ref-1
PROVER: ga-inclusions

This review is about the corrected version of `nonsofic-hyperlinear-mf-weakly-sofic-group` and its proof. The verdict is on the derivation: it is
correct given its three inputs. The reviewer is an AI agent that had no part in writing the proof. I read an earlier version first; the sentence on
direct sums and the reference to Thom's paper were changed at my request.

The nonsoficity of the group rests on an unrefereed preprint, arXiv:2612.02968. I did not referee that preprint.

## The inputs give what is used

- **Same group.** `dyadic-de-cornulier-thom-group-is-nonsofic` defines `K_0(R)`, `R = Z[1/2]`, by block upper triangular `8 x 8` matrices with diagonal
  blocks `1, B', B, 1`, where `B', B` are in `SL_3(R)`, and puts `z(t) = I + tE_18` and `K = K_0(R)/z(Z)`. This is the group of arXiv:2612.02968,
  Theorem A, and of Thom, arXiv:0810.2180, Section 3.1, with `p = 2`.
- **The general inputs apply.** `K_0(R)` is countable. For `g != I`, a nonzero entry of `g - I` survives modulo some odd prime, so `K_0(R)` is
  residually finite. `z(t)` commutes with all of `K_0(R)`, because the first and last diagonal entries are 1. So `z(Z)` is central.
- **I rechecked `(CQ1)`** of `central-quotients-of-residually-finite-groups-are-mf`. Let `C` be the center of the residually finite group. Characters
  of `C` that factor through finite quotients of the whole group separate points of `C`, so they are dense in the dual of `C`. A character that is
  trivial on `Z` and not at `c` is thus a limit of central characters of finite-dimensional representations. The defects are in `Z`, so they tend
  to `1`. Noncentral elements are seen in a finite quotient modulo its center. This is sound.

## The four properties

- **MF.** `(CQ2)` says "G is MF" and does not name a convention. The statement uses the weak norm-corona convention: an injective homomorphism into
  the unitary group of a matrix corona. The added sentence derives it from `(CQ1)`, and it is right. In detail, let `c_i > 0` be the `liminf` for `g_i`.
  At stage `n`, take the direct sum over `i <= n` of one model for each `g_i`, far enough along its sequence that its defects on the first `n` pairs
  are below `1/n` and `||V(g_i) - I||_2 >= c_i/2`. The defect of a direct sum is the maximum of the defects, so it tends to 0. For `n >= i` the
  distance of `g_i` from `I` is at least `c_i/2` in operator norm. So the map to the corona is an injective homomorphism. Nothing about the reduced
  C*-algebra is claimed.
- **Weakly sofic.** Direct from the second input, which I reviewed separately and found correct.
- **Hyperlinear.** Correct. `||A||_2 <= ||A||`, so the `V_n` give a homomorphism to the unitary group of a tracial matrix ultraproduct, and the
  `liminf` bound keeps `g` alive for every ultrafilter. The image is a countable group of unitaries there, so it is hyperlinear by the usual theorem.
  For central `g` the image can be a scalar other than 1; the usual amplification first adds a trivial summand, and the standard equivalence covers this.
  Hyperlinearity is local and passes to finite products, so a countable group that is residually hyperlinear is hyperlinear. The dependence of `V_n`
  on `g` is handled.
- **The right input is used here.** MF in the weak convention gives only operator-norm separation, which does not control the normalized
  Hilbert--Schmidt norm. The proof does not pass from MF to hyperlinear. It uses the Hilbert--Schmidt bound in `(CQ1)`.
- **Not sofic.** This is exactly the third input.

## Nothing beyond the inputs

The last sentence of the statement, that a group can lie in the three classes together without being sofic, is as conditional on the preprint as the
nonsoficity. The Trust paragraph says that nonsoficity rests on the preprint and that the three positive properties do not. Both are true.

## Reference to Thom

Now right. In arXiv:0810.2180v1 the hyperlinearity of `K` is Proposition 3.2. arXiv:2612.02968 cites it as Proposition 3.3 of the published version
(Groups Geom. Dyn. 4 (2010), 195--208), which I did not open. Remark 3.4 of the arXiv version says more: every quotient of a hyperlinear group by a
central subgroup is hyperlinear.

## Corrections

Both requested changes are made, and made correctly: the direct-sum sentence for the MF form, and the reference to Thom.

**Still wrong:** nothing. One optional addition: the direct-sum sentence could say that each model is taken far enough along its sequence.

**Weakest point.** The nonsoficity input. The rest is a short deduction from two general facts.

## Sources opened

- P. Burton and K. Juschenko, *The dyadic de Cornulier--Thom group is hyperlinear and nonsofic*, arXiv:2612.02968v1.
- A. Thom, *Examples of hyperlinear groups without factorization property*, arXiv:0810.2180v1, Section 3.
- The three input claims.
