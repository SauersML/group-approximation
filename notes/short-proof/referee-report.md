# Report on "A group that finite matrices cannot imitate" (excerpt)

**This is an excerpt.** The passages below the lines are word for word. The referee is an AI agent of the same project, started fresh for this review; it is not an outside review. It was given the frozen text of version 5 alone and was asked to break the proof.

**Left out:**
- Four small remarks. They concern the remark on amenable groups, the remark on infinite matrices with a trace, the list in "Order of the choices", and a missing reason for "closed bounded set" before Lemma 5. All four led to changes in the text.
- A test of the argument on another group, which is sofic. The referee found that the argument stops there, at Step 1.
- The second answer, on the changes from version 5 to version 6. It found every changed mathematical passage true and asked for a more exact status line, which was taken over word for word.

**What was read:**
- In full: version 5, sha256 `345200cd2185e479b1812fc4b8d34126f6a5b928d8bb20c8d73eaa93e7216cd0`. That version is not in this folder.
- Afterwards: every difference between it and [lamps.tex](lamps.tex), sha256 `92b88d4e42547710d74d21c5925458e9c1c494c7f57cfbb94a0523df0d646078`.

The script `check.py` is [in this folder](check.py). Three formula numbers in the first answer are wrong; the correction is at the end.

---

*From the first answer, on the full text of version 5:*

Verdict: correct

I found no error that affects Theorem 1 or Theorem 3. I re-derived every step by hand, trying to break it. This is one reader's check, not a certificate. The claim is strong enough that it still needs a human expert, and ideally a formal check of Lemmas 4–6 and Section 5.

## Step by step

**Section 1**
- **Lemma 2: correct.** The sets P*Q are {0}, N, 2N, 4N, {2^i−1} and {2^i(4j+1)−1}. Those other than {0} and N are infinite with infinite complement. Closure also holds for s = r_Q in S.
- **(1), (2), (4), w = Z_room0, and p_j being a bijection: correct.**
- **Warm-up: correct.** It really needs three rooms.

**Section 2**
- **List rules: correct.** The bound 2|u−v| does not depend on the list length or on d.
- **Lemma 4 and Detail B: correct.** The o(1) covers finitely many fixed words and is uniform over bounded lists. The bound θ = 2√(|S|/q) is an exact operator bound on all matrices, so it hides no dependence on d.

**Section 3**
- **Pieces, (3), (a), (b), (c): correct.**
- **(d) and Detail C: correct.** I re-derived the slope, the positivity of trace(ΘF_h*F_h), and |ΘU| ≤ |U|.
- **Lemma 5: correct.** It is a symmetric minimax argument, and it needs σ̂² = 1 exactly, which the text arranges.

**Section 4**
- **Lemma 6 and Detail D: correct.** The conjugate of σsσ is (s_i)_0, which is on the right side of the product. With δ ≤ η/2 the distance is at most 3/(16n²) + 1/(2n) < 1/n.

**Section 5**
- **Step 1: correct.** The squared change of Y is at most 1/n + 1/n².
- **Step 2 and Detail E: correct.** (5) is an exact identity.
- **Step 3: correct.** The list of values of √a_h F_h is bounded in both orders, so the single error in ŵx̂ = −x̂ŵ is not multiplied.
- **Step 4: correct.** I re-derived the Bessel step, the relabelling, and τ(Q²) ≥ 1/16.
- **Explicit form I derived as a cross-check:** take any d, any full symmetric Y commuting with w, and x = x* = x⁻¹ with wx = −xw. Then m_Y(D) ≥ 1/2 + 1/432. So the contradiction does not depend on the matrix size.

**Reduction to Theorem 1 (Detail A)**
- **Hyperlinear: correct.** The factor is √8/δ < 3/δ.
- **Sofic: correct.** |ĉ−1|² is twice the moved fraction.
- **MF: correct.** This uses the group definition: an embedding into ∏U(d)/⊕ in operator norm. A small block does no harm there.
- **Two generators: correct.** G is countable, and all three properties pass to subgroups. I took the 1949 embedding theorem as known.

**Other remarks**
- The finitely presented example, "Lamps along a line", "many finite quotients" and "Without the finite set S" are correct.

## Weakest place

The step from Lemma 4 to Lemma 6(ii) carries the most weight: the energy must fall below α again after changing rooms. If the uniformity in Lemma 4 failed, everything would fail. I checked it twice and it holds. Lemma 5 is the second place I would send an expert.

## What was checked, and how

- **By hand:** everything listed above.
- **By machine** (0.7 CPU seconds, `/private/tmp/claude-501/s/344828036201/scratchpad/work/short-swindle/ref-d/check.py`):
  - (1), (2) and the bijections on 20,000 random positions, using one test permutation: no failures.
  - For 4×4 matrices with 5 random lists: (b) to 1e-14, and samples of (c), (d) and the Step 4 inequality.
  - Identity (5) in full for 2 of those lists, to 1e-14.
  - The smallest m_Y(D) seen was 0.659 for matrices and 0.6485 for abelian multi-scale lists. Both are well above 1/2 + 1/432.
- **Not checked:**
  - Lemmas 4, 5 and 6 by machine.
  - (d) by machine for non-Hermitian changes.
  - The cited 1949 theorem and the two project files named at the end.
  - The PDF against the source; I read only the .tex file.
  - Whether the result is new.

---

*From the third answer, on the last wording changes:*

**Nothing has to change.**

**Diff:** complete. The sha256 matches, and a fresh diff of v6 against the final file shows the same four changed lines as yours: 1, 19, 126 and 136. I did not compile the file or read the README beside it.

**The changed places:**
- **Comment line (1): true.**
- **Status line (19): true as a description of what I did.** I re-derived the full proof of v5, then read all later changes, including these. The 1949 embedding theorem is cited, and I took it as known.
- **Before Lemma 5 (126): true.** Take a symmetric linear map with no negative eigenvalue and trace 1 that satisfies the three linear conditions. Its eigenvectors, scaled so that |v|² is the eigenvalue, form a list X in the set, and the map is C_X.
- **Bracket in the proof of Lemma 5 (136): true.** It now says only what can happen, and the model in the remark on infinite matrices with a trace is an example for small α. The proof does not use it.

**Your question:** yes, it was a slip, and I meant (3). The numbered formulas are (1) copies of copies, (2) rooms, (3) wx = cxw, (4) best rule and its cost, (5) hidden front factor. My first report had the wrong number in three places. Please add this next to it:

> Correction by the author of the report: three formula numbers in the first report are wrong.
> 1. Problem 1, on amenable groups: "satisfying (2) and (4)" should be "satisfying (2) and (3)".
> 2. "Section 1": "(1), (2), (4), w = Z_room0" should be "(1), (2), (3), w = Z_room0".
> 3. "Section 3": "Pieces, (3), (a), (b), (c)" should be "Pieces, (4), (a), (b), (c)".
>
> The references to (1), (2) and (5) elsewhere are right. The findings do not change.

**For the public copy:** my first report names the script `check.py` by a path on this computer, which outside readers cannot open. Either add the script next to the report, or note that it is not included.
