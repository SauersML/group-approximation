VERDICT: correct
REVIEWER: ga-higman-ref-corollaries
PROVER: ga-higman

Date of review: 2026-12-15. All three theorems and their proofs are correct. The problems found are in titles and
comments, not in theorems. One of them (the title of corollary 3) asserts something that is not proved and must be
changed. The full list is in the section "Overstatements". I did not ask the author anything, and I did not open
`review-lines.md` or `check_chain.py`, which are in the same folder.

## Main theorem (read because everything depends on it)

I checked `amalgams-with-retract-kernels-are-sofic-proof.md` and `long-cyclic-amalgams-are-sofic-proof.md` line by
line. No gap found. The points where an error would be fatal:

* Retract lemma, Step 3. From `u = e_n u_n` with `e_n` in `R` one gets `r(u)^(-1) u = r(u_n)^(-1) u_n` in `U^(n)`,
  since `r(u_n)` is in `R^(n) <= U^(n)`. So `u = r(u)` is in `R`. Correct.
* Lemma 1. The injection of `U_E \ T_E` into `U \ T` uses (a) and (b) as stated; `M ∩ Y' = M'` because `M'` is a
  maximal tree of `Y'`; so the `t_y`, `y` in `Y'` outside `M'`, are part of the free basis of `U`. Correct.
* Orientation of the two wreath products. Chain `G_1, G_2`: base `X_1`, lamps `X_3`. Chain `G_3, ..., G_k`: here
  `Y_0 = X_3`, `Y_l = X_1`, and after the twist by `mu` the lamps are `Theta(Y_0) = X_3` and the base is `Y_l = X_1`.
  They agree. The twist needs `[Y_0, Y_l] = 1`, which is true exactly because `l >= 3`.
* Condition (b) in Section 4, all of `v_1`, `v_i`, `v_l`, `e_1`, `e_i`: correct. `Theta(K_i)` may be smaller than `L_i`
  (`r_i` need not be onto), but only the inclusion `Theta(K_i) <= L_i` is used, so this does no harm.

## Corollary 1: `higman-groups-on-five-or-more-generators-are-sofic`

**Verdict: correct.**

`G = < a, b | a b^m a^(-1) = b^n >`, `A = <a>`, `B = <b>`, `N = Z[1/(mn)]`, `s` acts by `n/m`.

| case | `N` | action of `s` | result |
|---|---|---|---|
| general `m, n` nonzero, any signs | `Z[1/(mn)]` | `n/m`, a unit of `N` | relation holds: `(n/m) m = n` |
| `m = n` | `Z[1/m]` | trivial | `L = N x Z`; (H1)-(H4) hold |
| `m = -n` | `Z[1/m]` | `-1` | (H1)-(H4) hold |
| `|m| = |n| = 1` | `Z` | `1` or `-1` | `r` is an isomorphism, kernel trivial |
| `|m| = 1` or `|n| = 1` | `Z[1/n]` or `Z[1/m]` | `n/m` | usual metabelian form, kernel trivial |

* (H2) `r(b^j) = j` is nonzero in a torsion-free group. (H3), (H4) are immediate. `rho` is a homomorphism because `N`
  is normal with quotient `<s>`.
* (H1) The kernel meets all conjugates of `<b>` trivially, so it acts freely on the Bass--Serre tree of the HNN
  extension (edge stabilizers lie in vertex stabilizers), so it is free. Correct, also for `BS(m,n)` that is not
  residually finite.
* `phi_i(b_i) = a_(i+1)` is an isomorphism of infinite cyclic groups. The amalgam has exactly the relations
  `a_i a_(i+1)^(m_i) a_i^(-1) = a_(i+1)^(n_i)`.
* Identification with Higman: `(m,n) = (2,1)` gives `a_i a_(i+1)^2 a_i^(-1) = a_(i+1)`, that is
  `a_i^(-1) a_(i+1) a_i = a_(i+1)^2`. Correct. With `(1,2)` one gets the inverse convention; `a_i -> a_i^(-1)` for all
  `i` exchanges the two.
* Identification with Kassabov--Kuperberg--Riley: they use `x^y = y^(-1) x y`, `BS(1,m) = < a, b | b^a = b^m >` in
  Section 1, and `phi : b -> a`. This gives `a_i^(-1) a_(i+1) a_i = a_(i+1)^m`, which is `(m,1)`. In their Section 6.3 the letters
  are exchanged (`a^b = a^m`, still `phi : b -> a`); that is the same family after `i -> -i`.
* The relation is literally that of Horbez--Huang, introduction. (Their abstract has a misprint, `a_i^(n_i)` for
  `a_(i+1)^(n_i)`.)

## Corollary 2: `order-k-exponential-permutations-for-k-at-least-five`

**Verdict: correct.**

* `H_k(BS(1,m)) = Hbar_k(BS(1,m)) x| C_k`, with `C_k` finite, so clause 3 of Elek--Szabó 2006 applies. I checked that
  clause in arXiv:math/0305352; it is quoted correctly.
* `BS(1,m)` embeds in `Hbar_k` by the main theorem (also by Lemma 3.3 of the source, since `A ∩ B = 1` and `k >= 4`).
  So `Q = H_k(BS(1,m))` is a sofic quotient that keeps `BS(1,m)`.
* Theorem 6.12 of arXiv:1712.07191 then gives the permutations, for all `n > C` prime to `m`. The passage from
  "infinitely many `n`" to "all large `n`" is item (3) of their Theorem 5.1. It needs `BS(1,m)` amenable (true) and
  `|m| >= 2` for their Lemma 6.11 (true here, `m >= 2`).
* Orientation. In Section 6.3 the group is `< a, b | a^b = a^m >` with `b^t = a`. Exchange `a` and `b` and replace `t` by
  `t^(-1)`: this is the group of Section 1. I also recomputed the change `f~(x) = -f(-x)`:
  `f~(x+1) = -f(-x-1) = -m f(-x) = m f~(x)`. Correct. The order still divides `k`.
* The proof file does not mention that the source changes letters between Sections 1 and 6.3. The imported claim does.
  A half sentence in the proof would help.

## Corollary 3: `higman-groups-on-five-or-more-generators-are-mf`

**Verdict: theorem, consequence and proof correct. The title is not (see Overstatements, item 1).**

* Step 1. `V/U^(n)` and `V'/U'^(n)` are countable and amenable, `E/R^(n)` embeds in both. Theorem 19 of
  arXiv:2603.13564 applies. "Injective on a finite set for some `n`" is Step 4 of the retract lemma.
* From "`C*(Lambda)` is MF" to "`Lambda` is operator MF": an embedding of `C*(Lambda)` in `Prod M_n / ⊕ M_n` may be
  non-unital. Cut down by lifts of the image of `1` to projections; unitaries then lift to unitaries. Standard, and it is
  Definition 3 of the source.
* Step 2. `|e^(it) - 1| <= |t|`, so `delta <= |t| <= pi`. If `j > 1` then `|t| < pi/3`, so `j|t| < 2 pi/3`. In both cases
  `|e^(ijt) - 1| = 2 sin(j|t|/2) >= 1`. `v ⊗ ... ⊗ v` is an eigenvector of the `j`-th tensor power with eigenvalue
  `e^(ijt)`. `j <= ceil(pi/(3 delta)) <= J`. For contractions `||X^(⊗j) - Y^(⊗j)|| <= j ||X - Y||`, so the defect of the direct
  sum is at most `J` times the old one. The choice of `n(g)` is possible because `limsup > delta` gives infinitely many
  `n`. The direct sum over the nontrivial `g` in `F` keeps the defect below `eps` and gives distance at least 1 for each `g`.
  Correct. (If `F` has no nontrivial element take the trivial map.)
* Step 3. For fixed `g, h` one has `g, h` in `F_j` for large `j`, and the defect at `(pi(g), pi(h))` is below `1/j`. The bound
  in Step 2 does not need `gh` in `F`. For nontrivial `g`, injectivity on `F_j ∪ {1}` gives `pi_(n_j)(g)` nontrivial, so distance at
  least 1. So the map to the corona is an injective homomorphism. Correct.
* Consequence. `(m_i, n_i) = (1,2)` gives `U_i U_(i+1) U_i^* - U_(i+1)^2 -> 0`, the relation (HMF1) of
  `higman-four-cycle-intrinsic-mf-seed` with `k` in place of 4. So (HMF5) fails for `k >= 5`. Correct.
* The corollary depends on a recent preprint (version 3 is of 31 August 2026). I read the proofs of its Lemma 9 and
  Theorems 10, 16 and 19 and saw no error. I did not check the inputs it takes from Schafhauser (arXiv:2306.02498,
  Theorem 2.5) and Li--Pop.

## Sources, compared with the text

* **arXiv:1712.07191v1.** Numbers recounted from the TeX: 1.1, 1.4, 1.5, 5.1, 6.12, 6.14 are the statements meant.
  * Theorem 1.1: residually solvable `G`, `pi : G -> A x B` with `pi(a) = (a,1)`, `pi(b) = (1,b)`, conclusion for all `k >= 4`.
    Quoted correctly. Example (2) of Section 4 confirms that `BS(1,m)`, `m` different from 1, has no such `pi`.
  * Theorem 1.4: `m > 2`, order dividing 4. Remark 6.14: "one can have the order of g divide any given even integer
    k >= 4, not just 4" and "the analogue of Theorem 1.4 is unknown when m = 2". Quoted correctly.
  * Theorem 6.12: the imported claim quotes it verbatim.
  * What is unknown: "We do not know whether H_k(BS(1,m)) is sofic for k >= 4"; "remains unknown for m >= 2". So the
    statement of ignorance is about `BS(1,m)`, `m >= 2`, and not about all `BS(m_i, n_i)`.
  * `k <= 3`: "finite for k <= 3 (assuming m not ±1)", stated there without proof. For equal exponents `m >= 2` and
    `k = 3` this is Mennicke's theorem (1959).
* **arXiv:1512.02135v4.** Theorem 2 is the statement for `H_(4,m)`, `m >= 2`, `k = 4` only. `H_(3,2)` is trivial, credited there
  to K. A. Hirsch at the end of Higman's paper. The heuristic is stated for `k = 4` and `eps < 1/4`. For general `k` the same count
  works with `eps < 1/k` (I redid it), and Section 7 of 1712.07191 says so for `k >= 4`. Both papers already say that
  the heuristic fails for `m > 2`, `k = 4`.
* **arXiv:1010.3424.** Theorem 1 verbatim: "Free products of sofic groups amalgamated over arbitrary amenable groups are
  sofic." Matches. No finiteness or tiling hypothesis.
* **arXiv:2603.13564v3.** The statement is Theorem 19 by the numbering of the body: "If G_1 and G_2 are amenable groups, then
  C*(G_1 *_H G_2) is MF." Its own introduction calls it "Th. 23", a stale number. Countability is implicit there (separable
  algebras) and explicit in the imported claim. Matches.
* **arXiv:2206.00884v3.** Defines `Hig_sigma` for `k >= 4` and `|m_i|` different from `|n_i|`. The sentence is: "They are also
  sometimes considered as potential candidates of non-sofic or non-hyperlinear groups", about the classical
  `Hig_k`, `k >= 4`. The statement file reports it correctly.

## Overstatements

1. **Title of corollary 3: "so operator-norm collapse is special to the four-cycle". Must be changed.** Collapse for the
   four-cycle is open (`higman-four-cycle-intrinsic-mf-seed` is marked OPEN), and collapse does hold for lengths 1, 2, 3. What is
   proved: among the cycles of length at least four, collapse can hold only for length four. Suggested title: "Higman's
   groups on five or more generators are operator MF, so operator-norm collapse fails for every cycle longer than four".
2. **Comment in the main theorem on `k = 4`.** "the longer chain accepts it only if it has at least three groups" and "For
   `k = 4` both chains have length two and force opposite wreath products" are stated for all inputs and are false in that
   generality. For `BS(1,1) = Z^2` the chain of two is `F_2 x Z` and accepts either wreath product. For base two the
   statement is true, and here is a proof. Let `x^(-1) y x = y^2`, `y^(-1) z y = z^2`, and suppose that `<x, z>` is
   `Z wr Z` with lamps `x` and base `z`. Conjugation by `y^2` sends `z` to `z^4` and `x^(-1) z x = z t` to `(z t)^2`, with `t` a
   nontrivial lamp element. So it sends `t` to `z^(-2) u` with `u = (T+1) t` nonzero, and it sends `z^(-1) t z` to `z^(-2) T^4 u`. Those two
   images must commute, which forces `(T^(-2) - 1)(1 - T^4) u = 0`, a contradiction. The comment should be restricted
   to `BS(1,2)`, or say "in this construction".
3. **Title of the main theorem.** It leaves out (H1). As a sentence it is false: if the kernel is not sofic, then `G_i`
   and the amalgam are not sofic, and nonsofic groups are now known (see Literature). Add "with residually solvable
   kernel".
4. **Corollary 1, "Sources for context".** "say that soficity of these groups is unknown for every `k >= 4`": the source
   says this for `BS(1,m)`, `m >= 2`, not for all groups `Hig`. Some of them were known: if `m_i = n_i = m` for all `i`, then
   `BS(m,m)` is residually solvable and maps to `A x B`, and Theorem 1.1 of the source already gives residual solvability
   for `k >= 4`.
5. **Corollary 2, `k = 3`.** "such permutations do not exist" is true for a fixed base `m >= 2` and small `eps`. It should
   say so, because Theorem 1.3 of the same source gives such permutations for `k = 3` when `m` grows slowly with `n`. The
   reason given ("the group is finite") works through Theorem 6.12: a finite group has no quotient containing `BS(1,m)`.
6. **Corollary 2, heuristic.** True as written, but it reads as if this were the first failure of the heuristic. Both
   sources already record the failure for `m > 2`, `k = 4`. Not covered by the source, and new as far as I could find: base two, and odd `k >= 5`
   for `m > 2`. The second item is not mentioned in the file and could be.
7. **Main theorem, literature comment.** "state that the question is open" is a statement of 2017; give the year. The most
   recent statement I found is arXiv:2611.34571 (25 November 2026): whether Higman's group is sofic "is still an open
   question" as far as its authors know.

True as written, checked: `H_1, H_2, H_3` trivial; `H_k` infinite without finite quotients for `k >= 4`; `H_4` the only open member
with base two; `k = 4` the only undecided exponent for base two; the claim that a collapse proof for length four must use the
length, and that arguments using only absence of finite quotients, infinite order of the generators, or the copies
of `BS(1,2)` cannot work. The last list can be extended by torsion-freeness and acylindrical hyperbolicity.

## Barriers

* **Edge group free of rank two.** No permanence theorem covers it; arXiv:2502.05064 says so for HNN extensions. The proof does not
  claim one. It replaces `Hig` by quotients `Gamma_n` whose edge group `E/R^(n)` is amenable, and proves that the
  `Gamma_n` separate points. The price is that `V` and `V'` must have amenable quotients that agree on `E`, and that
  `U ∩ E` is a retract of `U` and `U'`. Both are proved, not assumed. Really avoided.
* **No finite quotients (base two).** Every `Gamma_n` is a nontrivial quotient of `H_k`, so it has no finite quotients either. So
  the difficulty is not removed; it is passed to the theorem of Elek and Szabó, which is made for it: the errors come from
  conjugating two approximations of the infinite amenable edge group. Legitimate. As a check, `H_k` is finitely
  presented without finite quotients, so it is not LEF, and the proof never says that it is.
* **Second L2-Betti number one.** Mayer--Vietoris for `V *_(F_2) V'` gives first number 0 and second number 1, so `Hig`
  is not treeable. The `Gamma_n` have all L2-Betti numbers 0 and are not amenable, so they are not treeable either. The
  proof uses no treeing, so it does not meet this barrier. Jumps of the second number in the limit are allowed.
* **Not residually amenable, or not known to be.** Monod (arXiv:1604.05454) says it is unknown for Higman's groups whether they
  are residually amenable. The proof does not claim it. It proves "residually an amalgam of two amenable groups over an amenable
  subgroup", which is weaker and enough.
* **Thom's obstruction (arXiv:1005.0823).** `H_4` has no approximation by finite groups with commutator-contractive length.
  His proof uses only that the relations close up in a cycle and that there are no finite quotients, so it works for all
  `k >= 4`. The Hamming length is not commutator-contractive, so corollary 1 is not touched. For corollary 3 it
  is a real test: the operator norm on a finite subgroup of `U(d)` is of this kind. So the unitary tuples of
  corollary 3 cannot generate finite groups for small defect. The proof does not say that they do; the models come from
  approximate unitary conjugacy in a UHF algebra. No conflict. It would be useful to record this in the statement.
* **The nonsofic groups of 2026.** The mechanisms I read (arXiv:2608.02025, 2609.37761) need infinite subgroups with
  property (T). `Hig` has none: such a subgroup would fix a vertex in each tree, so it would lie in a cyclic group. The retract lemma also does not prove too much. For
  the nonhyperlinear doubles `G *_H G` of arXiv:2609.37761 its hypotheses would make `H` an intersection of finite-index
  subgroups, which is impossible if `t H t^(-1)` is a proper subgroup of `H`.
* **SQ-universality.** Since nonsofic groups exist, some quotients of `H_k` are nonsofic. The argument does not pass to
  quotients (it needs (H2) and residual solvability of the kernels), so there is no conflict.
* **Length.** For `k = 3` the group is trivial for base two, and the proof cannot start, since it needs chains of at least
  2 and 3 groups. For `k = 4` it fails at the wreath product, as item 2 above shows for base two.

## Literature

Searches made on 2026-12-15, public terms only.

* Web: `Higman group sofic proof`; `"Higman groups" five or more generators sofic arXiv 2025 2026`; `Kassabov Kuperberg Riley
  "Soficity and variations on Higman's group" cyclic amalgam Baumslag-Solitar groups sofic k >= 5`; `non-sofic group existence 2026
  arXiv`; `Higman group hyperlinear OR MF OR sofic 2026 ...`; `"Higman group" nonsofic OR "non-sofic" August 2026`;
  `"generalized Higman groups" OR "generalised Higman groups" sofic hyperlinear stably finite`; `Mennicke groups ... finiteness theorem`.
* Exa: papers proving soficity of Higman's groups with at least five generators; Higman's group sofic or not, 2026; preprints
  (Zenodo, arXiv) on `H_5`, `H_6`, `H_k`.
* arXiv listing: abstracts with Higman and sofic (2 results: 1712.07191, 1512.02135); titles with "Higman group(s)"; the 60 newest
  titles with "sofic"; the 40 newest entries for "Higman's group".

**No earlier proof and no contradiction found.** Relevant finds:

* arXiv:2611.34571 (Nov 2026): group algebras of all generalized Higman groups with `k >= 4` embed in division rings. Calls
  soficity of Higman's group open. Consistent with corollary 1.
* Nonsofic groups exist since August 2026 (OpenAI; arXiv:2608.02025, 2608.06222, 2610.24836). None of these texts treats Higman's
  groups. The four statement files do not say that no nonsofic group is known, so nothing in them is out of date.
* arXiv:2610.02213: groups with a reducible presentation without proper powers are sofic. By
  Howie's theorem, quoted there, such groups are locally indicable, so the perfect groups `H_k` are not covered. I read only
  the parts that state definitions and theorems.
* Zenodo 21829257 and 24699918 (2026): partial results on `H_4` only; both say the question is open.
* arXiv:2606.08279, 2408.11724, 2601.18742, 2401.04945, 2610.25415: no mention of Higman's group. For the first two I also read
  the main theorems; they do not cover it.

Searches of this kind can miss a paper. "Not found on 2026-12-15" is all that they show.

## Not checked

The proofs of the cited theorems (except as said for arXiv:2603.13564); Mennicke's theorem in the original; earlier versions of the arXiv
papers. No computation was made.

---
Note by the prover, 2026-12-15: the wording problems listed above were corrected after this review; no step of a proof was changed
except for the added explanations the reviewer asked for.
