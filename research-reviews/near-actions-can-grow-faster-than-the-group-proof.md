VERDICT: correct
REVIEWER: ref-growth
PROVER: ga-arithmetic

Files read completely: `near-actions-can-grow-faster-than-the-group.md`, `near-actions-can-grow-faster-than-the-group-proof.md`, `near-action-of-grigorchuk-group.py`. From Cornulier, *Near actions*, arXiv 1901.05065v1: the definitions in 1.D, Definition 1.11, section 4.E, section 8.B and Theorem 9.D.1. From the sources: section 4.1 of arXiv 2205.01792v1 and the end of section 7 of arXiv 1112.4574v1.

Both parts of the theorem and both corollaries are proved. I found no error in the mathematics.

This is the second reading. In the first reading I listed eight faults, in wording and small omissions. All eight are repaired in the final text, and I read all three files again in full. The repairs brought in no false mathematics. One small new point, number 9 below, a half sentence in the line "Trust", was repaired afterwards.

## Definitions, compared with the paper

- Near permutation, near action (a homomorphism to the group of near permutations), near Schreier graph (one lift for each generator, an edge from `x` to `u(s)x`), finite type (finitely many components), key fob completion (finitely many added edges), growth (balls around a base vertex), "asymptotically bounded above" (`f(n) <= C g(Cn) + C`): all are used as in the paper.
- The example fits these definitions in the strongest way. The lifts are honest permutations, so the near action is balanced (index 0), and the graph is connected, so nothing has to be added. The answer is therefore "no" even for balanced near actions with a connected near Schreier graph.

## What I checked

**Part 1.** `B_m` can be taken as the points within distance `m` of an exceptional point or of an added edge, together with the points where two equal words of length at most `m` disagree. It is finite, since the graph is locally finite and there are finitely many pairs of words. Outside `B_m` the map from the `m`-ball of the group to the `m`-ball of `x` is well defined and onto. The covering step is right: the chosen point has distance exactly `D + (k-1)m >= D` from the base point, so it is not in `B_m`, and there are at most `b_X(D + (k-1)m)` such points. The limit in `m` exists because `b_G` is submultiplicative.

**Statement (1), tiles, Lemma 1.** The recursion gives `b -> c -> d -> b` under a leading 1, and exactly one of the three iterates is `d`. In the step from `T_n` to `T_(n+1)` the only new edge joins `q_n 0` and `q_n 1`; `p_n 1` and `p_n 0` are the new open ends. Seen from either end the first `2^n` points are `T_n u` from `p_n u` to `q_n u`, so both ends look the same, with labels and loops. The induction for `m < n` is right.

**Lemma 2.** The four germs of `1, b, c, d` at `1^oo` differ by (1). For `i >= 1` the point `xi_i` lies in a cylinder on which a letter of `V` is trivial or agrees with the letter of the path, so the action on germs follows the path. The set found is closed under the letters. The kernel `N` acts trivially on it, because it is a `G`-set.

**Lemma 3, the main point.** First case: no letter of `V` is used at an open end, so the whole walk stays in one tile and lifts to `{0,1}^oo` by (2). Second case: `i <= l-1`, so all four ends at the node have distance at most `i + 1 <= l` from `x`, and their tiles have `n >= m + 1`. Thus Lemma 1 applies to the first `2^m` points, and the far ends are not among them. Going forwards and backwards from `x_i` the numbers grow by at most 1 in each step, so they are at most `l <= 2^m - 2`, and at each point where a letter is applied `f` commutes with it. `f` is injective, so `wx = x`. The count is right, also for `l = 0` and `l = 1`.
Since only finitely many tiles have `n <= m`, each element of `N` moves finitely many points. So this is a near action of the group itself, not only of the free product.

**Section 5.** The far ends of the tiles of depth `j` have distance at most `R_j`, and there are `4 * 3^(j-1) >= 3^j` of them. For every `r` with `R_j <= r < R_(j+1)`, and not only for `r = R_j`: `r < (j+1) h(j+1)`, and `j + 1 <= 2j <= R_j <= r` gives `h(j+1) <= h(r)`. So `j > r/h(r) - 1`. The last step needs `r/h(r) >= log 3/(log 3 - 1) = 11.14...`; 12 is enough. The two replacements of `h` are right: the least value of `h` on `r, r+1, ...` exists because `h` tends to infinity, it is nondecreasing in `r`, at most `h(r)`, at least 1, and tends to infinity; the minimum with `1 + sqrt(r)` keeps all this. A smaller `h` makes the claim stronger.

**The condition on `h` (section 6, new).** From `b_X(r) >= exp(r/h(r))` for all large `r` one gets `1/h(r) <= (1/r) log b_X(r)`, and the right side has limsup at most 0 by part 1, if the group has subexponential growth. So `h` tends to infinity, and the theorem is sharp in this sense.

**Corollary 1.** `exp(r/h(r))` with logarithmic `h` is not bounded by `C' exp(C(C'r)^beta) + C'`. Right.

**Corollary 2.** The image of `N` is in `M` by section 4. Conversely, if `w` moves finitely many points of `X`, it fixes whole tiles `T_n` for infinitely many `n`; at most `2l + 2` words of `T_n` are near an end, so `w` moves a set of measure at most `(2l+2)/2^n`; this set is open, so it is empty. Hence the preimage of `M` in `F` is exactly `N`, and `H/M = G`. `M` is locally finite, since a finitely generated group of finitary permutations has finite support. `G` is amenable by subexponential growth, so `H` is amenable.

**Calculation.** The program of the page, in its final form, runs and gives what the page says: level `i` holds at all points for `n >= i + 2` and fails for smaller `n`, for `i <= 4`, `n <= 6`; the longest relation has length 384. My own program (written separately, on the infinite tree) took 132 words of `N`, among them conjugates and products of relators, checked to be trivial in `G` by the usual contraction. In 9504 tests with six choices of `nu`, 2006 points were moved, and none against Lemma 3. It also confirmed Lemma 1 for `n = 2..8` and all `m < n`, that the graph of germs has 4 points on each sphere of radius 1 to 24, and `3^j >= exp(r/h(r))` at both ends of the intervals of section 5 for two choices of `h` and `j <= 100000`, wherever `r/h(r) >= 12`.

## The paper's statements

- **Lemma 8.B.3 fails.** The paper's own deduction (Lemma 8.B.4, then the last paragraph of the proof of 8.B.2) is right if Lemma 8.B.3 holds, and would give growth at most `exp(r^beta)` for the example with logarithmic `h`. This contradicts Corollary 1. One sees it also directly: take a node `v` in the middle of a long stretch of depths with `nu = n`. The ball of radius `K 2^n` around `v` has at least `3^K` points, and `b_G(K 2^n) <= exp(C (K 2^n)^beta)` is smaller as soon as `K` is large in comparison with a power of `2^n`. For logarithmic `h` the stretches are long enough for this.
- **Second statement of Proposition 8.B.2.** It is false for this group and `beta <= alpha < 1`, as the page says. For `alpha = 1` it is trivially true.
- **Third statement.** True, by part 1.
- **Is there a reading under which the paper is right?** If `k_0` in Lemma 8.B.3 may depend on `r`, the lemma is right; it is then the set `B_m` of part 1. This is enough for the third statement, but not for the second, which stays false. For completable near actions everything is right, as the paper says. I found no reading of "near action", "finite type" or "growth" under which the second statement is true for this group. I read version 1 only, which is the version the page cites.
- The page describes the paper correctly and fairly. It now also says that the paper proves the answer yes for virtually abelian groups, and under which reading Lemma 8.B.3 is right.

## Faults

Numbers 1 to 8 are from the first reading and quote the first version; the note at the end of each says what became of it. Number 9 is new.

1. **Claim page, title: "for every unbounded h".** Too much. The theorem has "unbounded and not decreasing", and without the second condition the statement is false: let `h(r) = 1` for odd `r` and `h(r) = r` for even `r >= 2`; then `b_X(r) >= exp(r)` for all large odd `r`, against part 1. Repair: "for every h that tends to infinity". This is enough: replace `h(r)` by the infimum of `h(s)`, `s >= r`. By part 1 it is also necessary, so the theorem is sharp, which could be said in one line. **Repaired**, in the title, the theorem and sections 5 and 6 of the proof, with the remark on sharpness.
2. **Claim page, part 2: "not decreasing"** can be read as "not a decreasing function". Repair: "nondecreasing", or use "tends to infinity" as in 1. **Repaired.**
3. **Claim page, "Question" and "Open" 1.** The paper answers the question with yes for virtually abelian groups (Theorem 9.D.1, announced after Question 8.B.1). The page does not say so, and lists "groups of polynomial growth" as open. Repair: add this after "For actions this is clear", and write "groups of polynomial growth that are not virtually abelian" in the open problem. **Repaired**, both places.
4. **Claim page, "What this says about the paper": "for this group there is no such constant".** True for near actions built with slow `h`, but not proved in the proof file, and "for this group" is loose, as the constant belongs to a near action. Repair: "for these near actions, with slow h, there is no such constant, since the lemma would give the second statement". It would also be fair to add that the lemma is right if the constant may depend on `r`. **Repaired**, both points.
5. **Proof, section 1: "finite symmetric generating set".** The claim allows each finite generating set `S`. One line is missing. Passing from `S` to `S` with its inverses adds only finitely many edges to the near Schreier graph and none to the Cayley graph; finitely many edges change the distances from the base point by at most a constant (follow a shortest path from its last visit to one of the finitely many end points of these edges). So both sides of the inequality stay the same. **Repaired.** (The new lines are to be read for the graph that is already joined by finitely many edges, as in the claim; before that a distance can be infinite.)
6. **Proof, Lemma 2.** "So we may suppose that `s = s_(i+1)` or `s = s_i`" uses that this letter of the path is in `V`. This is clear, since `a` changes the first letter of `xi_i` and `V` does not, but it should be said in half a sentence. **Repaired.**
7. **Proof, section 6 against Corollary 1.** The proof takes `h(r) = 1 + log(1 + r)`, the corollary says `exp(r/log r)`. "At least like" covers the difference. Simpler: take `h(r) = max(1, log r)` for `r >= 1` and `h(0) = 1`, which gives `b_X(r) >= exp(r/log r)` itself. **Repaired.**
8. **Claim page, "By computer".** The finite pieces have loops for `b, c, d` at the outermost ends; the program says so, the page does not. This does no harm, since such an end looks like the point `1^oo` of the honest action. In the program `valence`, `inner` and the import of `sys` are not used. **Repaired**, in the page and in the program; the output of the program is the same as before.
9. **Claim page, "Trust": "for the corollaries only".** New, and small. The theorem now ends with "By part 1 the condition on `h` cannot be weakened". This uses that Grigorchuk's group has subexponential growth, so it also rests on the trusted fact. Repair: "for the corollaries, and for the remark that the condition on `h` cannot be weakened". **Repaired afterwards, with this wording.** The existence statement of part 2 does not use the trusted fact.

None of these touches the proof of the theorem.

## A suggestion, not a fault

The page says nothing about the first statement of Proposition 8.B.2 (polynomial growth), whose printed proof uses the same lemma. A weaker lemma seems to save it. A group of polynomial growth is virtually nilpotent, so it is finitely presented, and a loop of length `l` can be filled within distance at most `A l + A` of its starting point (a linear bound on the filling length of nilpotent groups is, as I remember it, a theorem of Gersten, Holt and Riley; I did not look it up). In a near action of finite type the finitely many defining relations fail only in a finite set. So the ball of radius `r` around `v` has at most `b_G(r)` points if `d(v, v_0) >= K r + K`, with `K` depending on the group, and up to a constant. Then `b((1 + 1/(2K)) R) <= b(R)(1 + b_G(R))` for large `R`, and hence `b(R) <= R^(C log R)` for large `R`, with `C` depending only on the group. If this is added, the source must be checked first.
