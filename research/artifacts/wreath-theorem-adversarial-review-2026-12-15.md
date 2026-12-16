VERDICT: correct
REVIEWER: ga-wreath-referee-2
PROVER: ga-recognize

Reviewed: `claim1.md`, `route1.md`, `claim2.md`, `route2.md`. Both theorems survive. I found no contradiction and no source that proves them. One paper asserts the regular case with a wrong attribution (section 3, Alekseev-Bradford).
The mathematics needs no change. "What is new" needs correcting, mainly because more was already on main than it says (section 3).
Sources were opened as PDFs on 2026-12-15. No computation was run beyond hand checks.

## 1. Attempts to derive something false

| Test | Outcome |
|---|---|
| Kun-Thom pairs, arXiv:2608.06222 Theorems A, E: `Gamma < G` infranormal, not normal, both Kazhdan, both residually finite | `Z/2 wr_(G/Gamma) G` is not hyperlinear, so the claim forces `G *_Gamma (Gamma x Z/2 x Z)` not to be. This is right independently: that group contains `G *_Gamma G`, not hyperlinear by Corollary C of arXiv:2609.37761. Failing hypothesis: hyperlinearity of the amalgam. |
| Which proof line fails there | (1). By Thom's normalization theorem `D = pi(Gamma)' ∩ M` is normalized by `G`, so `p_x` lies in `D` for every `x`. For `k` in `Gamma` with `kx != x` this gives `p_(kx) = p_x`, so `tau(p_x p_(kx)) = t`, while (1) needs `t^2`. |
| Zeng, arXiv:2610.03424, Theorem 1.1 | His group `E` (Proposition 3.4) is `Z wr_(Gamma_0/H_0) Gamma_0` with `H_0` Kazhdan, infranormal, not normal. His action on `R_0` (Theorem 4.1) permutes tensor factors over the same `Gamma_0/H_0`. The acting group is hyperlinear and the base embeddable, so claim 2 would be false without a condition on stabilizers. Failing hypothesis: amenable stabilizers. |
| `K` normal in `H`, `Q = H/K` not hyperlinear | No contradiction. For `H` free, `H *_K H` is sofic for every `K` (`free-group-doubles-over-any-subgroup-are-sofic` on main), and all actions of free groups are sofic (arXiv:2401.04945, Theorem 2.19), so `A wr_Q H` is hyperlinear by known results too. `A wr Q` is a quotient of it by `K`; hyperlinearity does not pass to quotients. |
| `K` normal and amenable, `Q` arbitrary | The claim gives `A wr_Q H` hyperlinear. It says nothing about `Q`. I know no result that contradicts this. |
| Kazhdan acting group, amenable stabilizers | Let `Gamma <= H` be Kazhdan and infranormal. A lamp element fixed by `Gamma` needs a finite `Gamma`-orbit in `X`, so `Gamma` has a finite-index subgroup inside an amenable stabilizer, so `Gamma` is finite, and a finite infranormal subgroup is normal. The Kun-Thom obstruction cannot occur. |
| Unrestricted wreath products | Kaloujnine-Krasner embeds Zeng's `E` in an unrestricted wreath product `Z^(infinity) Wr Gamma_0`, so the unrestricted analogue is false. The proof does not give it: the number `m` of lamp letters in (3) must be finite. |
| Main: `binary-free-and-ordinary-coset-wreaths-share-hyperlinearity` | Agrees. The general statement with `A = Z/2` is its implication from (2)/(5) to (1). |
| Main: `simple-lamp-hyperlinear-recovery-forces-action-sofic` | Looks like a conflict, is not. It is OPEN and only about the Kun-Thom pair. Its analogue for all actions is false by claim 1 together with arXiv:2612.02968: take `A5 wr H` with `H` hyperlinear and not sofic. |

**Permutations in place of unitaries.** The argument then needs `H *_K (K x A x Z)` to have a permutation model in which `p` is a diagonal projection. It would show
`A wr_(H/K) H` sofic for `A`, `H` sofic and `K` amenable, which is known (Hayes-Sale; arXiv:2408.15470, Theorem 1.7, with arXiv:2401.04945, Theorem 3.6). For Kun-Thom
pairs the amalgam is not sofic, as it contains the nonsofic double. For `H` hyperlinear and not sofic there is no permutation model of `H` to start from. Nothing false follows.

**Non-regular traces.** Let `H` act with a character `chi` and `A` with a character `psi`, keeping (1) for translates. The limit in step 4 is `0` if `|chi(h)| < 1`, and for `h = 1` it is
`exp(-lambda sum_x (1 - psi(f(x))))`. So the argument separates exactly the `h` with `|chi(h)| < 1` and the `a` with `Re psi(a) < 1`. For a group `H` that is not hyperlinear no
embeddable `chi` has `|chi| < 1` off `1`, so nothing false is proved.

**Check of (3) on the commutator.** For `a` of order two at two places, `v = b_t(a)` and `v'` are free with trace `1 - t`, so
`tau(v v' v v') = 2(1-t)^2 - (1-t)^4 = 1 - (2t - t^2)^2`. This is `1 + O(t^2)`, as (3) says with `s = 0`, and its `lambda/t`-th power tends to 1.

## 2. Which line uses which hypothesis

- **`K` amenable:** only step 0, through Corollary 4.5 of Brown-Dykema-Jung (`L(K)` hyperfinite). Without it the amalgam may fail to be hyperlinear, and then (1) cannot hold in a matrix ultraproduct (Kun-Thom pairs).
- **`A` hyperlinear:** only step 0 (`L(A)` embeddable). Necessary when `X` is not empty, as `A` is a subgroup.
- **`H` hyperlinear:** only step 0 (`L(H)` embeddable). Necessary, as `H` is a subgroup.
- **Soficity of `H` or of the action:** used nowhere. Earlier proofs use it for a finite model of `X`. Here free independence gives (1), and the tensor power removes overlaps of trace `t^2`.
- **Finite support:** step 3, `m` finite.
- **Regular trace:** `tau(u_h) = 0` in the case `h != 1` (`< 1` in absolute value would do), and `tau(u_a) = 0` in the single-place term.

I read the constants in (4) and the bounds in step 3. They are right. Corollary 4.5 of Brown-Dykema-Jung (separable predual, hyperfinite `B`) and Theorem 8.5 of Pestov say what is used.

**The general statement can be made stronger at no cost.** `H *_K (K x Z)` and `A` hyperlinear suffice. Use `L(H *_K (K x Z)) (x) L(A)` and
`b_t(a) = 1 + p (x) (u_a - 1)`, with the same copy of `A` at every place. For different places `|tau(c_i c_j)| <= 4 tau(p_x p_y) = 4 t^2` and `|c_i c_j|_2 <= 4t`, and one place still
contributes `t (tau(u_(f(x))) - 1)`. The rest is unchanged. By items 1 and 5 of the binary theorem on main, `H *_K (K x Z)` is hyperlinear exactly when `Z/2 wr_(H/K) H` is.
So: **if `A` and `Z/2 wr_(H/K) H` are hyperlinear, so is `A wr_(H/K) H`.**

## 3. Known or new

**In the literature: not found.** Searched, newest first: arXiv listings for "hyperlinear", "Connes embeddable", "sofic wreath", "wreath product Connes", and six web searches. The listings were read as abstracts only. The full texts of the sources below, and of about ten more, were searched for "wreath", "Bernoulli" and "hyperlinear".

| Source | What it has | Described correctly? |
|---|---|---|
| Hayes-Sale, 1608.02610, Theorem 4.3 | `G` hyperlinear, `H` sofic, regular wreath product. No remark or question about hyperlinear acting groups. | Yes, but claim 1 should say "regular" |
| Gao-Kunnawalkam Elayavalli-Patchell, 2401.04945, Theorem 3.8 | `H` hyperlinear, action on `X` sofic, base embeddable. The regular action is sofic only if `H` is (Theorem 2.12). Section 4 asks only about soficity (Questions 4.2-4.4). | Yes |
| Same authors, 2408.15470, Theorems 1.7, 1.12 | Actions of sofic groups with amenable stabilizers are sofic. So `H` sofic with amenable stabilizers was known. | Not cited in claim 1; should be |
| Alekseev-Bradford, 2601.18742 | Theorem 6.12 needs a sofic action. But the paragraph before Theorem 6.11 says Hayes and Sale proved that the regular wreath product of two hyperlinear groups is hyperlinear. That is the regular case of claim 1, asserted in print with a wrong attribution; their Example 1.3 states it correctly. | Not mentioned in claim 1; must be |
| Paunescu, 1002.0605 | Definition 1.3 as quoted. Section 2 treats Bernoulli shifts of sofic groups only. | Yes |
| Capraro-Lupini, 1309.2034 | No wreath products; Bernoulli shifts only for entropy. | Not cited, rightly |
| Burton-Juschenko, 2612.02968 | Hyperlinear nonsofic groups, all of them central quotients of sofic groups. No wreath products. | Yes |
| Popa, 1308.3982, Theorem 0.3 | Generalized Bernoulli actions with amenable stabilizers inside ultraproducts, for groups that normalize an ultraproduct MASA and act freely on it. For matrix algebras these are the sofic groups. Closest in spirit. It gives a hyperlinear `H` only if some free action of `H` with embeddable crossed product is already known. | Not cited; worth a line |
| Zeng, 2610.03424, Theorem 1.3 | Twisted regular wreath products, acting group residually finite. | Not cited; optional |

**On main: much more than claim 1 says.** `binary-free-and-ordinary-coset-wreaths-share-hyperlinearity` is for every subgroup, not only the regular action.
- With Brown-Dykema-Jung it already gives lamps of order two for all amenable stabilizers, and the general statement for `A = Z/2`.
- Its item 3 (the Gaussian crossed product) already gives every abelian lamp group and every abelian base. So the "In particular" paragraph of claim 2 was on main; see also `hyperlinear-nonsofic-free-action-from-hyperlinear-nonsofic-group` and consequence 1 of `hyperlinear-action-distills-to-stabilizer-coset-bernoulli`.

**From item 3 the general case takes a few lines.** Let `P` be the crossed product of `L^infinity([0,1]^X)` by `H`, embeddable by item 3. Cut `[0,1]` into `n` intervals of length `1/n`
and let `q_i^x` be the projection of the `i`-th interval at the place `x`. For an embeddable `M` put `theta_x(m) = sum_i q_i^x (x) m^(i)` in `P (x) M^((x) n)`, where `m^(i)` is `m` in the `i`-th tensor factor. Each `theta_x` is a
trace-preserving homomorphism, and `u_h (x) 1` carries `theta_x` to `theta_(hx)`. On the event that the places of a word have different labels, the word has exactly the trace of the crossed product of `M^(X)` by `H`, and the event fails with probability
at most `r^2/n` for a word with `r` letters. Let `n -> infinity`. This proves claims 1 and 2 together, for any `X` for which `P` is embeddable.
So what is new relative to main is the passage from abelian to arbitrary lamps, and a short self-contained proof.

**Is "What is new" fair?** Towards the literature yes, after the additions below. Towards main no.

## 4. The "Limits" paragraph

Correct. Kun-Thom Theorem E gives residually finite `G` and Kazhdan `Gamma`; non-hyperlinearity of `Z/2 wr_(G/Gamma) G` follows from Thom's normalization theorem (arXiv:2609.27795) and Theorem B of
arXiv:2609.37761, both unrefereed. The last sentence is the contrapositive of the general statement. Zeng's Proposition 3.4 prints the same fact for lamps `Z`. "Cannot be dropped" should read "cannot be dropped in
general": for free `H` every stabilizer is allowed.

## 5. Corrections, with wording

1. **claim1, "What is new" (required).** Replace the paragraph by:
   "For a sofic acting group and the regular action this is due to Hayes and Sale (https://arxiv.org/abs/1608.02610, Theorem 4.3). For a sofic acting group and amenable stabilizers it follows from Gao, Kunnawalkam
   Elayavalli and Patchell (https://arxiv.org/abs/2408.15470, Theorem 1.7, with https://arxiv.org/abs/2401.04945, Theorem 3.8); Theorem 3.8 also covers a hyperlinear group with a sofic action on `X`. Here no
   soficity is assumed. Hyperlinear groups that are not sofic exist, by Burton and Juschenko (https://arxiv.org/abs/2612.02968, preprint). Their examples are central quotients of sofic groups, and for those the
   regular case was already on main (`wreath-over-central-quotient-is-hyperlinear`). Also on main were lamps of order two, for every subgroup `K` with `H *_K (K x Z/2)` hyperlinear, and through the Gaussian crossed product all
   abelian lamps (`binary-free-and-ordinary-coset-wreaths-share-hyperlinearity`). New here are nonabelian lamps. Alekseev and Bradford (https://arxiv.org/abs/2601.18742, paragraph before Theorem 6.11) state the regular
   case for two hyperlinear groups and attribute it to Hayes and Sale, whose theorem needs a sofic acting group. A web search on 2026-12-15 found no proof."
2. **claim1, `distinct_from`, binary node (required).** Replace by: "That is about lamps of order two, for any stabilizer with a hyperlinear amalgam; this allows every hyperlinear lamp group."
3. **claim2 (required).** Add to `distinct_from`: `binary-free-and-ordinary-coset-wreaths-share-hyperlinearity: "Its item 3 gives the case of an abelian algebra M; this allows every Connes-embeddable M."`
   After the last paragraph add: "For abelian `M` this was already on main."
4. **claim1, "Limits" (minor).** "cannot be dropped" -> "cannot be dropped in general".
5. **claim1, general statement (optional, stronger).** "If `A` and `H *_K (K x Z)` are hyperlinear, then so is `A wr_(H/K) H`." Change steps 0 to 3 as in section 2.
6. **On landing.** Two nodes on main call this question open and should be updated: `regular-wreath-over-sofic-group-permanence` ("What it does not cover") and `wreath-over-central-quotient-is-hyperlinear` ("What stays open").

## Second pass, 2026-12-15

CONFIRMED. Reread: the revised `claim1.md`, `route1.md`, `claim2.md`, `route2.md`. New: `claim3.md`, `route3.md`.

**Claims 1 and 2.** "What is new" is now fair to the literature and to main. The rewritten steps 0 to 3 of route1, with `A` in a tensor factor, are right: `|tau(c_i c_j)| <= 4 t^2`, `|c_i c_j|_2 <= 4t`, and
one place contributes `t (tau(u_(f(x))) - 1)`.

**Claim 3: attempts to refute it.**
- *Kun-Thom pairs, any `a != 1` in any `A`.* Choose `t` and `r` in `Gamma` with `t Gamma t^(-1) <= Gamma` and `t^(-1) r t` not in `Gamma`. The normalization theorem kills `[r, t a_o t^(-1)]`, which is not 1. So no nontrivial lamp
  works, as claim 3 says. Zeng's Proposition 3.4 is the case `A = Z`.
- *`H` free, `K` normal, `H/K` not hyperlinear.* All three conditions hold, by known results. No conflict.
- *`K = H`, or `K` of finite index.* All three say that `H` is hyperlinear.
- *`A` not hyperlinear, or `H` not.* Condition 1 fails, as both are subgroups; if `H` is not, 2 and 3 fail too.
- *Properties that do depend on the lamp.* Residual finiteness and MF do (`abelian-lamp-mf-classification`). Neither is a property of `L(G)` with its trace, so there is no conflict.

I checked route3: the choice of `r`, the second-order expansion, both limits, and the passage to the Gaussian crossed product. They are right. The step from there to condition 3 is taken from the binary node. I confirm that its
route has no file in `research-reviews`.

**That dependence can be removed.** Direct proof of 1 => 3, using only Brown-Dykema-Jung:
1. Let `a != 1`, and let `q` be a projection in the algebra generated by `u_(a_o)` with `0 < tau(q) < 1`. Put `s = 1 - 2q` and `c = tau(s)`, so `|c| < 1`. Then `s` commutes with `u_k` for `k` in `K`, and `tau(u_h* s u_h s) = c^2` for `h` not in `K`.
2. Take matrix lifts `U(h)` of `u_h` and self-adjoint unitary lifts `S` of `s`. Let `E(X) = (X + SXS)/2` be the expectation onto the commutant of `S`. Then `|E(U(h))|_2^2 = (1 + tr(U(h)* S U(h) S))/2`, which tends to `(1 + c^2)/2 < 1` for
   `h` not in `K`, and `|U(k) - E(U(k))|_2 = |[S, U(k)]|_2 / 2` tends to `0` for `k` in `K`.
3. Let `V(h)` be the `j`-th tensor power of `U(h)`, and `B_j` the `j`-th tensor power of the commutant of `S`, a finite-dimensional algebra. Let `j -> infinity` slowly compared with the lifts. Then `V` is asymptotically multiplicative with trace `0` off `1`,
   `|E_(B_j)(V(h))|_2 -> 0` for `h` not in `K`, and `dist_2(V(k), B_j) -> 0` for `k` in `K`.
4. Let `P_j` be the amalgamated free product over `B_j` of the matrix algebra and `B_j (x) L(Z)`. It is embeddable by Corollary 4.5 of Brown-Dykema-Jung. Let `z` be the generator of `L(Z)`. In the ultraproduct of the `P_j`, `z` commutes with `V(k)`
   for `k` in `K`, and a reduced word in the `V(h)`, `h` not in `K`, and nonzero powers of `z` is a limit of alternating products with expectation zero. So the classes of `V(h)` and `z` give a homomorphism of `H *_K (K x Z)` with trace `0`
   off `1`, and that group is hyperlinear.

With route1 this also proves "1 if and only if 5" of the binary node again, without its unreviewed route.

**Known?** Not in print, as far as two more searches (titles, abstracts, excerpts) and the texts already downloaded show. Question 4.4 of arXiv:2401.04945 is the nearest: a positive answer would give the same independence for soficity.
On main only lamps of order two are treated for every pair, and with them all lamp groups that contain an involution, in the direction 1 => 3. The general statement is not there.

**Wording for claim 3 (suggested).**
1. If the direct proof is used: drop the second premise of route3, and replace the last two sentences of claim 3 by "For the equivalence with the double `H *_K H` and with relative embeddability of `L(K)` in `L(H)` see
   `binary-free-and-ordinary-coset-wreaths-share-hyperlinearity`, which is not used here."
2. Add: "**What is new.** For lamps of order two this was on main. For lamps `Z` over one Kun-Thom type pair, failure is Proposition 3.4 of Zeng (https://arxiv.org/abs/2610.03424). A web search on 2026-12-15, mostly in abstracts and
   excerpts, did not find the general statement. For soficity it would follow from a positive answer to Question 4.4 of Gao, Kunnawalkam Elayavalli and Patchell (https://arxiv.org/abs/2401.04945)."
