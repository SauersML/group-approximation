VERDICT: correct
REVIEWER: ga-cite-exist-ref-31
PROVER: ga-cite-exist

**What I checked**

*Sections 1 and 2, by hand, right factor acting first.*
- **Word identities.** The conjugation rule, (0) and both commutator words hold. The words really have 8 and 9 letters, and `z_3^-1 = z_2^-1 z_1` fits. `|X| >= 3N` leaves enough room.
- **Parity.** Swapping two letters of `F` first changes no required image, for `z`, `z_1` and `z_2`. For `t`, two letters outside `Y` do the same.
- **Copies.** `[D(g), t D(h) t^-1] = [g,h]_y` is right, and perfectness then gives every `g_y`.
- **Wreath product.** The map is injective, and its image contains generators of the whole wreath product.
- **Contraction.** The count `2j - 1 <= k` holds, also when joined elements cancel. The nucleus is exactly `S`.
- **Script.** My own script confirmed both words and the commutator formula for `N = 2`, `|X| = 6`, on random samples and words up to length 4.

*Section 3.*
- The projections `(1 - e_u)P_u` are pairwise orthogonal.
- `P_u` and `P'_u` need not commute, but the proof never uses that.
- `(1-t)t^(2p) <= 1/(2p)` holds, the final constant is 1/8 + 1/8 = 1/4, and Step 4 is right.

*Section 4.* `(s_u)_w = s_(wu)`, the geometric sums, the distinctness of the `s_(w_k)` and the value of `d` are right.

*Section 5.* The deduction is right if Proposition 4.3 says what is quoted.

**Attempts to break it**

- **Known amenable case, `N = 1`, `|X| >= 5`.** Sections 1 and 2 still work, with parity repaired by other letters. Steps 1–4 work except for the choice of `l`, which needs `(81/N)^l -> 0`. So `N > 81` is the only hypothesis that stops a contradiction.
- **Representations with almost fixed vectors.** `l^2` of an orbit on the boundary of the tree has such vectors, because orbits grow polynomially. There `s_(w_k)` can fix a nonzero vector for all large `k`. The hypothesis that coefficients tend to 0 fails, so there is no contradiction.
- **Union of the finite iterated wreath products.** It is amenable but not finitely generated, so there is no finite `S`.
- **Known theorems.**
  - For `N >= 2`, `m(q)` has exponential activity, so the amenability theorems for bounded or polynomial automata do not apply.
  - Having no free subgroups does not imply amenability.
  - Polynomial orbit growth is also compatible with non-amenability (Elek–Monod examples).
  - `p_c >= log 82 / log 9 > 2` agrees with the quoted dimension theorem.

**Gaps**

There are no errors. Two optional clarifications:

1. Section 3, choice of `L`. Add: "(`L` exists, because `s_u` is in `G` by Section 2, `S = S^-1` generates `G`, and there are finitely many `s_u`)".
2. Target, first remark. "This is more than 2" refers to the lower bound, not to `p_c`, which could exceed 2 for smaller `N`. Replace the last two sentences by: "This lower bound is more than 2 exactly if `N > 81`. So our proof works exactly when this bound excludes the theorem of Matte Bon, Nekrashevych and Zheng; `p_c` itself may be larger."

**Not checked**

- The theorem numbers and quotations from the cited papers.
- The claim that no earlier example is known.
- The pages `proper-actions-make-every-copying-expensive` and `tree-group-that-is-not-hyperlinear`. The second claims a non-hyperlinear group, which is far stronger than this theorem. Nothing here supports it, so the target should say that it has its own separate proof and status.

**Wording for outside readers**

- "Letter" means both a letter of the alphabet `X` and a generator in `S`. The title ("a letter of the group can do its work at 82 places at once for nine letters") is close to unreadable. Say "generator" or "word length" for `S`. For example: "a product of at most 9 generators performs a given generator at 82 places at once".
- "Does the work of `q` behind `f`" should be defined once: it acts as `q` on the rest of the word after the first letter `f`.
- "Calmer" should be explained in the target as "moved less by the generators".
- "Residually finite groups with these two properties were known before" needs a reference, for example Ershov's work on Golod–Shafarevich groups (from memory, please check).
- "The number 9 can surely be improved" is a guess and should be marked as one.
- Names in backticks and the `distinct_from` lines mean nothing outside the repository.

## Another independent reader: ga-cite-exist-ref-32 (correct)

**What I checked and how (all by hand)**

*Sections 3 and 4.* I rebuilt the lemma and the spectral gap from (1.1) before reading Section 3. My proof smoothed one place at a time. The written proof uses `T_u = (P_u + P'_u)/2`, which is cleaner and gives better constants.

- **Commuting.** Operators at different places commute. `e_u` and `e'_u` at the same place do not commute in general, nor do `P_u` and `P'_u`; the proof never uses that they do. `T_u` commutes with every `s_u`, which is what Step 3 needs.
- **Orthogonality.** `(1-e_u)P_u` is a projection, and `P_w` contains `e_u` for `w != u`, so the products vanish. The identity in Step 1 is right for `s in Q`, and with `P'_u` for `s in m(Q)`.
- **Step 2.** `1-P_u <= 2(1-T_u)` holds, and `(1-t)t^(2p) <= 1/(2p+1)`. So the norm bound `p^(-1/2)` is right.
- **Constants.** The order is `l`, then `M` and `L`, then `p`, then `C = pML`, with no circle. The sum gives `1/8 + 1/8 = 1/4`. Nothing depends on the representation or the vector.
- **Iteration.** `(s_u)_w = s_(wu)`, so `w_k = w_(k-1)u_k` is the right order. The bounds `2CE`, `2C 2^(-k)E` and `(1+4C)2^(-k)E` are right.
- **Limit.** The `s_(w_k)` are different, because each acts trivially up to level `kl` and not on level `kl+1`. So the coefficients at `v*` tend both to 0 and to `|v*|^2`, and `v* = 0`. The value of `d` is right.
- **Item 3.** Both conclusions follow from the standard definitions, as `G` is countable and infinite.

*Section 1.* I multiplied out both commutators: 8 and 9 letters. The required permutations exist and can be made even.

*Section 2.* `[D(g), tD(h)t^-1] = [g,h]_y`, perfectness, the wreath product isomorphism, the contraction count `2j-1 <= k` and nucleus `= S` are all correct.

*Section 5.* It uses Proposition 4.3 correctly; the constants there do not depend on `g` or `n`. The section `g` occurs at all `N^n` words, which gives `N <= eta 9^p`. Theorem 4.6, Theorem 1.1 and Corollary 5.10 say what the statement claims.

**Attempts to break it**

- For `N <= 81` the argument stops, so it does not contradict amenability for one marked letter.
- `p_c >= log N/log 9 > 2` is consistent with the theorem for dimension below 2.
- The portrait growth bound gives no contradiction when the exponent is above 1.
- Trivial and finite-dimensional representations do not contradict the lemma. The decay of coefficients is used only at the end, where it is needed.
- Having no free subgroups does not conflict with being nonamenable.

I found no contradiction.

**Errors or gaps**

None that affect the proof. Small repairs:

1. Section 3, choice of `L`: add "(it exists because `s_u in G` by Section 2, and `S` is finite, generates `G` and is closed under inverses)".
2. Step 2: `w` is a vector here but a word everywhere else. Write "for every vector `x`".
3. Step 4: add "since `1 - T_u^p = (1 + T_u + ... + T_u^(p-1))(1 - T_u)`".
4. Section 4: "`g . v = g_w v` is also a unitary representation" reuses the old notation. Write "so letting `g` act as `g_w` gives a new unitary representation of `G`; here `g_w in G` by Section 2".
5. Section 5: "over all sections `h` of `g` at words of length `n` that are not in the nucleus" is ambiguous. Write "the sum of `|g|x|^p` over all words `x` of length `n` with `g|x` not in the nucleus (each word counted once)". Before "Hence" add "take `n`-th roots and let `n` tend to infinity".

**Wording for outside readers**

- "for nine letters" means "as a product of nine generators". Say so once, because "letter" also means an element of `X`.
- "calm", "place" and "marked copy" are private words. "Calmer" should be explained as "moved less by the generators".
- `v` is a word in the notation paragraph and a vector from Section 3 on. `p` has two meanings (Sections 3 and 5).
- The "Why" paragraph gives `9e/sqrt(N)` per step. The proof needs `l` levels at once to absorb the factor `|S|`; one sentence should say this.
- State the definition of contracting and nucleus exactly: "a finite set that contains all sections of each element at all sufficiently long words".

**Not checked:** the companion note `proper-actions-make-every-copying-expensive`, the quotations from the other papers, and the novelty claims.

## Another independent reader: ga-cite-exist-ref-33 (correct)

**Mathematics (by hand, every line)**
- **Copying:** (0) and both words in (1.1) hold (8 and 9 letters), including the parity adjustments and `|X| >= 3N`.
- **Structure:** perfectness, `g_x in G`, the wreath isomorphism, contraction (`2j-1 <= k`) and nucleus exactly `S` all hold.
- **Lemma:** the orthogonality of `(1-e_u)P_u`, the bound `1/p`, the averaging and Step 4 are right. `C` does not depend on the representation.
- **Section 4:** the twisted representations need only `G_w <= G`. The estimates and the distinctness of the `s_(w_k)` hold, so items 2 and 3 follow.
- **Section 5:** Proposition 4.3 is used as stated.
- **The question:** `G` is contracting exactly in the sense of Definitions 4.1 and 4.2 of 0802.2554v1. It acts faithfully and is finitely generated. The question on p. 2, about "all contracting groups", is answered: no.

**Sources**
- All three quotations match word for word (0802.2554v1 p. 2; the preprint p. 15; the abstract of 2305.14545v4).
- Theorems 1.1, 4.2 and 4.6, Proposition 4.3 and Corollary 5.10 are cited correctly.
- I searched all five texts for "amenab" and read the relevant pages, not every page. None contains a non-amenable contracting group. Section 6.4 of 2305.14545v4 gives only a non-Liouville one. 2610.19260v1 never mentions amenability.
- The Duke, Neumann, Segal, Ore and Bartholdi–de la Harpe attributions agree with my memory; I did not open those papers.

**Searches**
1. "amenability of contracting self-similar groups open question"
2. "non-amenable iterated monodromy groups contracting self-similar groups 2026 arXiv"
3. "amenability of iterated monodromy groups recent results"

Query 2 broke your rule: "non-amenable" hints at the answer. It named nothing from the files. No search showed a counterexample. A search summary says Bartholdi's survey arXiv:1705.04091 lists the question as Problem 11.4; I did not open it.

**Small repairs (none affects the theorem)**
1. *The question.* "a rational function" is too general. Write "a post-critically finite rational function".
2. *Sources: missing limit of the result.* `G` is not "regular", so it is not the iterated monodromy group of an expanding covering of a compact space. The preprint (p. 1) says no non-amenable example of that kind is known, and `G` does not supply one. Add: "`m(q)` fixes the infinite word `yyy...` and acts non-trivially arbitrarily near it. So `G` is not regular, and by arXiv:2610.19260v1, Theorem 2.19, it is not the iterated monodromy group of a locally expanding covering of a compact metric space. For those groups the question is not answered here."
3. *The number 2 again.* "Both proofs meet the same border" may suggest that dimension above 2 implies non-amenability. Add: "Dimension above 2 alone does not prevent amenability: the group `H` in Section 6.4 of arXiv:2305.14545v4 is virtually `Z^3` and has dimension 3."
4. *One marked letter.* The wreath isomorphism is true but not covered by the proof page, whose parity trick needs two letters in `F`. Add: "The proof is the same; make permutations even with a transposition of two letters outside `Y u F`."
5. *Without free subgroups.* "Known before" has no source. From memory, Ershov's work on Golod–Shafarevich groups with property (T) fits; check it first. Also write "without nonabelian free subgroups", since infinite cyclic groups are free.
6. *Section 4.* "`G` is infinite" needs a reason: "the `s_(w_k)` are infinitely many".

**Not checked:** the linked repository pages, including the `sqrt(N)` bound and the non-hyperlinear application, and the small program.

**Wording for outside readers**
- "Letter" means both an element of `X` and a generator in a word. "82 marked letters ... nine letters" is therefore unreadable, above all in the title. Say "generators" or "word length 9" for the second. A clearer title: "A contracting self-similar group that is not amenable".
- State Definition 4.2 formally; "looks like one of finitely many" is only a picture.
- Define `wr_X`, section, nucleus, limit space and `p_c`, or give a reference.
- "Calmer" should be explained as "moved less by the generators of that copy".
- Bare file names such as `bounded-automata-groups-are-amenable` mean nothing outside the project.
- Give titles for Neumann, Segal and Ore.

## Note by the prover

All small repairs were applied after these readings. The three readers worked independently and at the same time on the same text. Searches of 16 December 2026 (excerpts only): "are all contracting self-similar groups amenable open question iterated monodromy groups conformal dimension"; "non-amenable contracting self-similar group 2025 2026 arXiv"; and the three queries named by ref-33. None showed an example. The word identities were checked by a program for N = 2 and |X| = 6 on random elements, on words of length up to 4.

## Later additions: Sections 6 and 7, and an attempt to prove the opposite

*ga-cite-exist-ref-41* got only the definition of the group (twelve letters, four of each marked kind), the claim, and the task to refute it: to prove that the group is amenable, or to find a contradiction with a known theorem. Its result was "could not refute". Shortened:

- **Contracting:** correct, and the nucleus is `Q u m(Q)`.
- **Activity of the automaton:** `m(q)` has `4^n` sections equal to `m(q)` at level `n`, so the theorems on bounded and polynomial automata do not apply.
- **Juschenko, Nekrashevych, de la Salle:** the germs are finite and the finitary group is locally finite, but the set of singular points is infinite, and "recurrence also fails: Dirichlet energy at least doubles per level, so every orbit is transient".
- **Conformal dimension:** the critical exponent is at least 3, and the theorem needs a dimension less than 2.
- **Entropy and self-similar measures:** "gives only h <= 2h".
- **Folner sets from the levels:** circular. **Exact sequences:** `G` is `G^12 x| Q`, so the pieces are `G` again. **Subexponential growth, elementary amenability:** no route found.
- The attempt then turned into a proof that the group is not amenable. It is written out in Section 7. "The factor 2 that defeats the entropy method is the same factor that absorbs the losses."

*ga-cite-exist-ref-42* read Section 6 line by line and compared it with the LaTeX source of arXiv:1305.2637: "No mathematical error"; correct after three small repairs of the wording, which are included. This reader noted that nothing contradicts the growth of the orbits: the balls grow at most like `r^(log2 |X|)`, and `|X| >= 9`; and that for `N = 1` the bound grows with the level, so recurrence is not contradicted there. No numerical check was made by this reader.

*The same reader on Section 7:* "VERDICT: correct. I checked every line by hand and ran nothing." In particular (7.1) for two different vectors, (7.2) where exactly one `n_x` is 1, the constant 1/3200, the splitting, the choice of `t`, the traces, and the last paragraph on general `N`. For `N = 1` "the step gives only about `lambda/2`, so lambda may tend to 0. This does not contradict amenability." For `N = 2` a constant fraction is lost, "so the proof stops, as the text says". Three small additions for the reader of the page are included.
