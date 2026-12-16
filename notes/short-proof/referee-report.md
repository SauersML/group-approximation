# Reports on "A group that finite matrices cannot imitate", version 10

Three AI agents of the same project, started fresh for this, read the full text of version 10 (first state, sha256 `636c7eefa2cf0475e412d01b148fd2d6f8194159936b559f346406ced91f2101`), each with another task and without seeing the others or any earlier opinion. After their reports the text was changed, and each checked the changes in its own field (second state, sha256 `70c6c623885f0f5b66ecc788bb36ade2bfc250c6f576737ee27a759e8ad41d8a`). Their remaining points are in the text here, in their wording or close to it. Readers 2 and 3 then read the last changes (third state, sha256 `05c351556749908f0816df67a03c9862c26ea713da4aafd4e898d74941a7d1b3`). **Read by nobody but the author agent:** the two small corrections that reader 3 asked for at the end, the optional points of these two answers, and the present first line of the file.

These are not outside reviews. No human expert has read the text.

The answers below are word for word. Left out at (...): remarks on how an agent worked, names of files on our computer, and three details about groups of other authors. Line numbers are those of the state that was read. Some points in the first answers no longer apply to the present text.

---

# Reader 1: every line derived again

## First answer, on the first state

**1. Verdict.** Correct: I derived Sections 1 to 7 and Details A to D line by line and found no gap. Two one-sentence additions are needed so that the text says what the proof uses. The sha256 matches.

**2. Section by section**

- **Section 1, warm-up and Detail A: holds.**
  - Facts (1) to (5) hold, signs included. If b, b' have permutations π, π' and sets J, J', then bb' has permutation ππ' and set J Δ π(J'). This is compatible with copies, also infinitely many, since only finitely many lamps are lit.
  - All ten programs have square 1. 2^p(2q−1)−1 with p,q≥1 hits every odd number exactly once.
  - ff' is the step to the right, and (s_E)_E = ι·f s_E f·ι. So s_E, s_∞, s_1 lie in A for all ten.
  - ℓ=12, K=1450 and n=3·10^10 (≥2.61·10^10) are right.
- **Section 2 and Detail B: hold.** The blow-up factor is √8/δ ≤ 3/δ. The rounding steps work in both norms. I compared the quoted definitions with Pestov Theorems 3.5 and 3.6 and Carrión–Dadarlat–Eckhardt Definition 2.7; they match.
- **Lemma 4: holds.**
  - Exact on all lists: each r in O_i is an involution, M_i and Λ_i are self-adjoint with spectrum in [0,1], and (forget) holds with κ = ½√(2|O_i|/q).
  - Only up to o(1): s_iΛ_i = Λ_i s_i, and 1−s_∞ = (1−s_i)+s_i(1−r).
  - Hidden constants depend on n but not on q. There are about n² error terms, so choosing q after n is legitimate, with one q for all s in S.
  - ⟨Λ_i u,u⟩ is real, so complex inner products do no harm.
  - K=(ℓ²+1)|S| is independent of n and q.
- **Lemma 5 and Detail C: hold.**
  - (i) gives (1−η)ν²/η ≤ ν²/η, and (ii) gives 2−2√(1−η) ≤ 2η.
  - Lists up to rotation correspond exactly to the maps C_X. The conditions on C_X are linear or closed and the trace is 1, so 𝒞 is a nonempty compact convex set in a finite-dimensional real space.
  - V is well defined, since every step carries rotations to rotations. It is continuous through √C, so Brouwer applies.
- **Lemma 6: holds.** sσp_i = σp_i s_i, and s_i commutes with p_j and x_j for j≠i. The three factors Y_i give the 3, so E(X)² ≤ (9K/ηn)E(X)² + o(1) ≤ ½E(X)² + o(1). The o(1) is uniform because every estimate is for bounded lists, with q and n fixed first.
- **Section 5 and Detail D: hold.** I rederived the minimum formula, (a) to (d), F_h = V_hC_U(C_U+a_h)^{-1}, Γ_hC_U = a_hF_h, the sign of the dropped term, and |ΘU| ≤ |U|.
- **Proposition 7: holds.**
  - Step 1 uses only "≤ or ≥", so equal sizes cause no trouble. It uses only cyclicity of the trace and v_h=v_h*, so non-commuting pieces cause none either.
  - Step 2: the factor 2a_h is right.
  - Step 3: |Ψ^a|² ≤ 2. Five factors give 5ε and then 5√2ε, so |⟨Ψ^a,Ψ^b⟩| ≤ 10ε.
  - Step 4 uses both Σφ*φ=1 and Σφφ*=1, and the last score is exactly ½.
- **Section 7: every line holds.** The repairs cost 6√(2η) ≈ 0.0085 < 1/100. The chain ends at 0.5325 − o(1) > ½. Each use of (c) has the full symmetric lists it needs.
- **Remarks (not asked):** I also checked the finitely presented example and the general statement in "What was used". Both hold.

**Machine tests (all passed, weak evidence)**

| Test | Size | Result |
|---|---|---|
| Relations of Section 1 and Detail A | random finite states | all hold |
| Steps 1, 2, 4, the bound on Ψ, and (b), (c), (d) | 25 random lists for d=2, 2 for d=3, some commuting | the 5/8 event had probability at least 0.80; largest slope in (d) was 0.39 against the allowed 2 |
| Proposition 7 with exact switches (ε=0), Y commuting with the w_a | N=3 and 4 | least score 0.77, against bounds 0.23 and 0.31 |

**3. What must change**

*Wrong:* nothing found.

*Incomplete (one sentence each):*
- **Line 115 (against line 101).** Line 101 says a product acts through the matrices of its factors. Read that way, s_∞s_i is an involution only up to o(1), and "self-adjoint with eigenvalues in [0,1]" and the exact claim (forget) fail as stated. Add: "Each $r\in O_i$ is one element of $G$ and acts through its own matrix $\hat r=\hat r^*=\hat r^{-1}$, not through those of its factors; so $r^2=1$ holds exactly on lists."
- **Line 179.** Lemma 5 needs Λ_iX to be symmetric, and H(Y_i)∈𝒞 needs Y_i symmetric; neither is said. Add: "Moves, averages of moves and mixtures commute with rotations and with $*$, so they keep lists symmetric; hence $X_i,Y_i\in\mathcal C$."

*Wording (optional):*
- **Lines 45–48, 79:** say why a product of programs is a program: "its set is $J\,\triangle\,\pi(J')$".
- **Line 123:** say that the constants may depend on n, and that E(Z) ≤ 2√|S|, so o(1)·E(Z) is o(1).
- **Line 154 (figure):** "≤ ℓ²E(Z)²" lacks "+o(1)".
- **Line 230:** say that B_h is a linear map from the space of all matrices to itself.

**4. Weakest place.** The "Pythagoras" paragraph of Lemma 4 (lines 123–129). It is correct, but it is the most compressed step, and Lemma 6 rests on it. The reader must work out which maps are exact, which constants depend on n, and why q comes last. The final inequality is not delicate: about 0.03 is left over.

**5. Not checked**
- "Earlier work", "Sources", novelty and dates, the Lean remark, and all references except the two named above.
- By machine: Proposition 7 with ε>0 or with Y not commuting with the w_a, the near-orthogonality in Step 3, Lemmas 4 to 6, and the fixed point. These I checked by hand only.
- The LaTeX was not compiled.

(...)

## Second answer, on the changes to the second state

**Verdict.** Correct, and the proof as it now stands is complete: no change breaks a step or alters a constant. What remains in Sections 1 to 7 and Details A to D is wording. The sha256 matches, and my own diff of the two files found no changed line that is missing from `changes.txt`.

**Your four questions**

1. **Renaming.** I found no missed place and no changed meaning. The old x_k, z_k (members), a, b (switches) and `_E` are gone from the proof. Every remaining x_k, z_k is a switch or a check. One new clash was created: m (first item in the list below).
2. **Proof of (8).** Complete, with the right constant.
   - |(1−r)Λ_i v| ≤ κ_q|v| with κ_q = √(2|O_i|/q).
   - The adjoint step |w|² = ⟨v,(1−r)Λ_i w⟩ ≤ |v|κ_q|w| is valid, because Λ_i and r are exactly self-adjoint.
   - Putting ½(1−r)v in the place of v gives |Λ_i(1−r)v| ≤ (κ_q/2)|(1−r)v|. So q ≥ |O_i|/(2κ²) is enough, uniformly in the model and the list.
3. **New sentences.** All those in Sections 1 to 7, the Details and the captions are true. That includes "constants may depend on n but not on q", E(Z) ≤ 2√|S|, s_i r = s_∞, the set J Δ π(J'), the factor 9/η, and the ideas in Steps 3 and 4. One caption phrase is inexact (line 206, below).
4. **Completeness.** Proof: complete. Both sentences I asked for are in, at lines 145 and 181, and say the right thing. Wording: complete except for the points below.

**What should still change (wording only)**

- **Lines 236, 238, 292: m means two things.** The score is m_X(D), and m is now also a matrix, in the same formulas: "the value m=B_h(d_i)" just after m_X(D), "umu^{-1} with m∈X" just after m_{uXu^{-1}}, and m_φ beside m_Y(ΦZ), which is older.
  - Line 236: write $o=B_h(d_i)$. This fits the o_y of Step 2.
  - Line 238: "where $uXu^{-1}$ is the list $X$ with every member conjugated by $u$".
  - Line 292: write $o_\varphi$.
- **Figure 2 (lines 138–142) now stands before y_i and ℓ are defined.** Add to the caption: "In the bar, $y_i=(1-s_i)\Lambda_iZ$, and each $s_\infty$ is a product of at most $\ell$ elements of $S$."
- **Line 206:** "the small repairs $X_i$ of $X$" names the repaired list, not the repair. Write "the small repairs that turn $X$ into $X_i$".
- **Line 90 covers only m=m\*, but Detail B (line 346) diagonalizes unitary matrices.** Add: "A unitary matrix is diagonal in some orthonormal basis too, with entries of absolute value $1$."
- **Line 350 (optional): no reason is given for choosing v=v\*.** Add: "for with $u$ each eigenspace contains $u^*$, so it has an orthonormal basis of matrices with $v=v^*$."

**Outside my part, but noticed in Section 8**

- **Line 315:** energy 0 and "σV(X) scores more than σX against X" are true. "Finer and finer, without end" is more than is shown, since nothing says that "finer" adds up over several steps. Safer: "so no painting in this sequence is equal to its average view."
- **Line 319:** the argument is right, but only along a subsequence with |ĉ−1|_p ≥ δ. Replace "at late terms" by "after passing to a subsequence with $|\hat c-1|_p\ge\delta>0$, at late terms". The norm should read $\operatorname{trace}((m^*m)^{p/2})^{1/p}$.
- **Lines 313 and 327:** the new sentences are correct.

**What I did not check**

- The Lean statements (lines 35 and 366), including "the same K" and the build.
- "Earlier work", "Sources", dates, novelty, and all new references, including those for the Schatten norms.
- How the text and figures look: I did not compile it. By script, braces, environments, references and citations match.
- No new numerical tests: every change in the proof was checked by hand. Unchanged lines rest on my first derivation, which I compared with the new text but did not redo.

---

# Reader 2: order of choices, constants, attempts to break the proof

## First answer, on the first state

**Verdict: sound.** I could not break it. I re-derived every step of Sections 1 to 7 and Details A to D by hand. I found no wrong step, no circle, and no use of a property that is not available. There are only small wording points.

The sha256 matches.

#### 2. Findings

**Constants and choices, in the order they are fixed**

| Object | Depends on | Checked value |
|---|---|---|
| S, ℓ (word length of the s_∞) | group only | \|S\| = 10, ℓ ≤ 12 (5+1+5+1) |
| K = (ℓ²+1)\|S\| | S, ℓ | 145·10 = 1450 |
| η | nothing | 10⁻⁶ |
| n ≥ 18K/η | K, η | 2.61·10¹⁰ ≤ 3·10¹⁰ |
| κ, then q | n, S, word lengths of s_k (k ≤ n) | exists, not made explicit |
| Λ_i | n, q, S | formal averages, independent of the model term |
| 100 switches | n | rooms n+1 to n+100 |
| Model term, d | comes after all of the above | |
| V, X | the term | X may have up to d² pieces |

**A. Order and uniformity: no circle.**
- Every o(1) comes from |uZu⁻¹ − vZv⁻¹| ≤ 2|u−v|, for finitely many fixed products u, v. This bound does not see Z or its length, so choosing X after the term is harmless.
- Line 117 (forgetting) is exact, with no o(1).
- Lemma 4 is applied to Z = X, which is full and hence bounded. That is exactly its hypothesis.
- E(X)² ≤ E(X)²/2 + o(1) gives E(X)² ≤ 2·o(1), because E is finite and the o(1) is uniform. This step is legitimate.
- The numbers hold: 9K/(ηn) ≤ 1/2, 6√(2η) = 0.008485 < 1/100, and 9/16 − 1/100 − 1/50 = 0.5325 > 1/2.

**B. Does it prove too much? No. In every test case a definite line fails.**

| Setting | What fails |
|---|---|
| Exact infinite model with trace | Only line 211 (Brouwer). Everything else holds with o(1) = 0. The iterates of V on (1) have energy 0 and get strictly finer for ever. |
| Lamps on a line with a shift | Lines 67–68: there are no σ, p_k. |
| Finite group D₄ = ⟨x,z⟩, σ = p_k = 1, A = {1,z}, s_∞ = z | Only "A commutes with x" (line 69, used at 213 and 299). |
| Finite group: Pauli group on two qubits with swap, σ = p_k = swap, A = {1, Z on the first qubit}, x = X on the second | Only p_j b_k = b_k p_j (line 68, used at 115, 213, 299). |
| Locally finite, amenable: Pauli group on qubits \*,0,1,2,… with finite permutations, A = {1, Z_\*}, x = X_0, s_∞ = 1 | Only b_k ∈ A (line 79, used at 115, 213, 299). |
| Rooms but no s_∞: a sofic group (below) | Only s_∞ ∈ A (line 77, used at 115 and 129). Lemma 4 must be false there. |

- **The sofic example.**
  - Let A be P. M. Neumann's group on the 6-regular tree, generated by a rooted and a directed copy of Alt(6). It is generated by finitely many involutions, is amenable (bounded automata), and contains A⁶, hence ⊕A_k.
  - Glue (A×A₀)⋊⟨σ⟩ to (⊕_{k≥0}A_k)⋊Sym_fin over ⊕_{k≥0}A_k. Then glue on x and c over A×⟨z₀⟩×⟨c⟩.
  - Amalgams of sofic groups over amenable subgroups are sofic. I cite that, and amenability of A, from memory.
- **Residually finite groups** can never satisfy the first two bullets, by the warm-up.
- **Amenable groups** cannot either. A must be non-abelian, and ping-pong with σ and p₁p₂ on the subgroups of A₀ and A gives a free subgroup.

**C. The fixed point.**
- **X = (1):** E = 0, and V(X) is the mixture of the 100 matrices σx_jσ. Its score against (1) is about 100/101, not 1/2, so (1) is not a fixed point. The contradiction would come from Proposition 7.
- **X = matrix units/√d:** E(X)² = Σ_s(2 − 2|τ(ŝ)|²), which stays away from 0. But E(V(X))² ≤ E(X)²/2 + o(1), so it is not a fixed point at late terms. Here Lemma 6 stops it.
- **V is continuous.** It is computed from the list √C(e), never from the pieces, so a change in the number of pieces does not matter. f is smooth on [0,1] because η > 0.
- Sections 4 to 7 use only X ∈ 𝒞 and V(X) = X. E(X) → 0 is derived from these.

**D. The general statement is true, and the proof proves it.**
- Facts used, all covered by the bullets and the two added facts:
  - σ, x, p_k, s, s_∞ have square 1, and c is central.
  - s_k, s_∞ and z_k lie in A.
  - s_i commutes with p_j and x_j for j ≠ i.
  - Copies in different rooms commute.
  - s_∞s_i has square 1 and commutes with all b_i.
  - The relations between z_j and x_k.
- z² = 1 is not needed.
- The examples under B show that these are needed: "A commutes with x", b_k ∈ A, p_jb_k = b_kp_j, and the third bullet. I do not know whether "A commutes with σAσ" is needed. It is used only to make copies in different rooms commute (line 115).
- The other remarks in Section 8 are correct: two generators, finitely presented, finite size, rooms, and the operator-algebra translation.

**Machine search: no counterexample.**
- I tested Proposition 7 with ε = 0, using Y⊗1 and x_a = u⊗X_a, which reduces exactly to small matrices for any N (d ≤ 4).

| N | Smallest m_Y(H) found | Bound |
|---|---|---|
| 17 | 0.913 | 0.504 |
| 100 | 0.967 | 0.5525 |
| 1000 | 0.993 | 0.5615 |

- The largest chance found for the 3/8 event was 0.257. By hand, nested matrix algebras push it towards 1/3, so 3/8 is not far from the truth.
- (b), (c), (d), line 232, Lemma 5(i) and Step 4 held in 2868 random cases.
- The q → ∞ form of Lemma 4 held for S₃ with n = 3.

#### 3. What must change

**Wrong or incomplete:** nothing.

**Wording:**
1. **Lines 102 and 115.** Line 102 says a product acts through the matrices of its factors. Read that way, r = s_∞s_i is only nearly self-adjoint, while line 115 needs it exactly. Suggested text at line 115: "Each r ∈ O_i is one element of G. It has square 1, since s_∞ and s_i commute, and it acts through its own matrix r̂, so r̂² = 1 exactly."
2. **Line 123.** "constants that do not depend on q": add "(they may depend on n)".
3. **Line 115.** After "n is fixed", it would help to add: "The order is S, K, η, n, q, and only then the term of the model and X."
4. **Line 324, optional.** Add the Pauli and D₄ examples to show that the conditions are not idle.

#### 4. The attack that came closest

If an *amenable* group A had the swindle (all b_k and s_∞ inside A), the gluing above would give a sofic group satisfying all three bullets, and the paper would be false. So I looked for such an A.

None exists, at least when the centre of A is finite. For trivial centre:
- Let λ(v) > 0 be the least energy ratio of a function on A with support at most v.
- Apply Lemma 4 to an optimal function and restrict to a coset of A_i.
- The support does not grow, because Λ_i commutes with A_i.
- For large v this gives λ(v) ≤ (2K/n)λ(v), which is impossible for n > 2K.

A finite centre needs one more line, using λ(v) ≥ const/v². So the attack ends up supporting Lemma 4. I did not settle the case of infinite centre. That is a gap in this cross-check, not in the paper.

#### 5. Not checked

- The literature: priority claims, dates, and the exact wording of the cited theorems of Pestov, CDE and HNN.
- The Lean statements, the earlier versions, and whether the TeX compiles or the figures look right.
- Proposition 7 by machine with ε > 0 or d > 4 (by hand it is fine).
- Any machine test of the whole chain. That is impossible at n ~ 10¹⁰.

Test script: (a file on our computer)

## Second answer, on the changes to the second state

**Verdict: sound.** None of the changes damages the proof, and there is no circle. In the remarks of Section 8 one sentence overstates its source, and two arguments are correct but have a missing link. The sha256 matches, and `changes.txt` agrees with the text I read.

#### What must still change

**1. Line 319, "Brin's groups nV are examples for all p": overstated.** The abstract of [SS] says "for large n", and line 368 of the paper says so too.
- Replacement: "Brin's groups nV, for all large n, are examples for all p at once \cite{SS}."

**2. Line 319, the definition and the subsequence are missing.** The claim is true for every 1 ≤ p < ∞.
- **Definition:** it holds with the weak reading: errors → 0 in |·|_p, and |ĝ−1|_p does not tend to 0 for each g ≠ 1. The definition in [BDL] asks for liminf > 0, which is stronger, so it is covered.
- **Detail B delivers it.** Its MF part needs only errors → 0 in ‖·‖ and ‖ĉ−1‖ ≥ δ. An eigenvalue near −1 gives ‖ĉ−1‖ ≥ 1.
- **The gap:** "at late terms ĉ has an eigenvalue near −1" is false for the whole sequence. It holds only after passing to a subsequence.
- Replacement for the first sentences: "…either, 1 ≤ p < ∞: there are no unitary matrices ĝ with |ĝk̂ − \widehat{gk}|_p → 0 for all g,k and |ĝ−1|_p ↛ 0 for every g ≠ 1. For suppose there were. As ‖m‖ ≤ |m|_p, the errors tend to 0 in the operator norm too. Pass to a subsequence with |ĉ−1|_p ≥ δ > 0. If ĉ had no eigenvalue near −1 at infinitely many terms, then there all its eigenvalues λ would be near 1, so |λ−1| ≤ |λ²−1| and |ĉ−1|_p ≤ |ĉ²−1|_p → 0, a contradiction. So ‖ĉ−1‖ ≥ 1 at late terms, and the MF part of Detail B applies."

**3. Line 315, the last sentence does not follow from the chain alone.** It is true, but two links are missing.
- The chain compares X with σV(X), not with V(X).
- "Finer" is not transitive, so "without end" needs a reason.
- Both are easily repaired. Starting from (1), every list consists of multiples of products of switches in room 0. Different products are perpendicular and are multiples of unitaries, so scores depend only on sizes, and σ changes nothing. The largest number of switches in one product goes 0, 1, 4, 13, …, so no list ever returns.
- Replacement: "All lists X that we get have energy 0 and consist of multiples of products of switches. So scores between them depend only on the sizes of the pieces, and σ does not change them. The chain in Section 7 now shows that V(X) scores more than 1/2 against X: each painting is finer than the one before. This never ends, since the longest product has 0, 1, 4, 13, … switches."
- Do not write that all pieces shrink. The repair √η·1 keeps each piece σx_jσ at size at least η³/100 for ever.

**4. Line 327, the list of reasons is incomplete.** The general statement itself is complete and true. The explanation does not mention (2), (5) and (6), and the second half of (4) also needs the second condition.
- Replacement: "The proof is the same: (1) is now the definition of b_k; (2), (3), (5) and b_k, s_∞ ∈ A are assumed. For (4), p_k carries (σzσ)x = cx(σzσ) to z_kx_k = cx_kz_k; and if j ≠ k, then z_j ∈ A commutes with p_k and x, so with x_k."

**Wording only**
- **Lines 103 and 289.** Line 103 now says a move in front of a list "is not a factor of a product", but x_αYYYY in Section 6 is a product. Add at line 289: "(a product: here x_α is a matrix, not a move)".
- **Line 1.** The comment "read by nobody but its author agent" is out of date.

#### What I attacked without success

- **Infinite model (point 2).**
  - I went through the score, (a) to (d), Lemma 5 and Proposition 7 for finite lists in a von Neumann algebra with a finite trace. All hold.
  - The rules B_h become maps on L² with finite |B_h|. The best rule has finite rank.
  - Detail D works with right multiplication by v_h ∈ N.
  - Every use of |m*| = |m| needs only the trace.
  - "Energy 0" is exact, because Lemma 4 has no o(1) there. After the repair, X_i is still within √(2η) of X, as the chain needs.
- **Order of choices (point 4).**
  - The order is S, ℓ, K, η, n, then q, then the term, then X.
  - The constants for |(1−r)Z| depend on word lengths, hence on n and not on q.
  - E(Z) ≤ 2√|S| is right, since |Z| ≤ 1.
  - The o(1) may depend on n and q but not on the list, as Section 2 now says.
- **Lemma 4.** The new argument for the reversed product is correct, and so are s_i r = s_∞ and the sentence on r̂. This settles my earlier point about lines 102 and 115.
- **Detail A.** The new rule for products of programs, J and π(J′), is correct.
- **All other changes in Sections 2 to 7.** I found nothing wrong.
- **Sources for the norms.** The arXiv pages confirm [DGLT] for the Frobenius norm, [LO] for 1 < p < ∞, and [BDL] for p = 1.

#### What I did not check

- The Lean statements: theorem names, the build log, and "Lemma 4 with the same K".
- The new "Earlier work" sentences: Sandhu–Thom, Ersoy, Lee–Miasnikov, Burton–Juschenko, "Sauers' group is sofic", and the remarks on Eckhardt and [OAIsofic].
- The definitions of approximation in [DGLT], [LO] and [SS]. I could only read the one in [BDL], through an automatic summary. For [SS] I had the abstract and part of the introduction, not the appendix.
- Whether the TeX compiles, and the figures.
- I ran no new machine tests this time. Everything mathematical above is by hand.

## Third answer, on the changes to the third state

**Nothing left.** The sha256 matches, and `changes.txt` shows all 20 changed places. Every change in Sections 2 to 8 and in Detail C is correct.

- **"Where finite size matters":** every sentence is now true and follows. The count 0, 1, 4, 13, … is right: each step gives 3k+1, reached when the three factors come from different rooms, and nothing cancels.
- **"Other norms":** the argument is complete for every 1 ≤ p < ∞.
  - Going by an automatic summary of [BDL], the proof of Theorem 1.3 there does use the same step, with a subsequence, an element of order 2 and the eigenvalue −1.
  - The claim about nV now agrees with the abstract of [SS].
- **"What was used":** the statement and its reasons are complete, and both halves of (4) are now justified.
- **Detail C:** the added reason is correct, since the eigenvalues are real.
- **The letter o:** it is never confused with o(1). As a matrix it occurs only in Sections 5 and 6 (lines 236, 279–283, 292), and o(1) does not occur there at all.

**Optional, not needed for correctness:**
1. **Line 319:** in trace((m\*m)^{p/2})^{1/p} the outer power could be read as inside the trace. Clearer: `\big(\operatorname{trace}\,(m^*m)^{p/2}\big)^{1/p}`.
2. **Line 315:** "Different products are perpendicular" could become "Products of switches are unitary, and different ones are perpendicular". Both facts are used for "depend only on the sizes".
3. **Detail B, MF part:** by the same summary, [BDL, Proposition 1.5] also cuts down to the −1 eigenspace of a central element of order 2. You may want to cite it there.

**Not checked:** the Lean claims (line 366), the new entries and dates in "Earlier work" and the bibliography, the note on line 1 about other readers, and whether the TeX compiles.

---

# Reader 3: definitions, claims, pictures, credits

## First answer, on the first state

**Verdicts**
- **A.** Correct: in all three cases the usual definition implies the paper's, so "fails here" implies "fails there". I found no hidden assumption.
- **B.** The text describes the proof faithfully with four exceptions: one false sentence in the introduction, one wrongly worded caption, one sentence missing a condition, and one missing o(1).
- **C.** Every date, title, version and number I could check is right. The Lean paragraph is out of date, and two credits are missing.

The sha256 matches. My line numbers are for the frozen file. The working copy `v10/lamps10.tex` has been edited since. The PDF agrees with the frozen text as far as I could see by reading it.

#### 2. What I compared with what

**Definitions**
- **Pestov**, arXiv v8 (includes the galley corrections). Theorems 3.5 and 3.6 have exactly the conditions Detail B uses, including the constant 1/4. His proof of Theorem 3.3 gives Hamming distance = ½·(HS distance)², as stated.
- **Carrión–Dadarlat–Eckhardt**, latest arXiv version. Definition 2.7 is "embeds in the unitary group of Q_n", as used.
- I recomputed all of Detail B by hand: rounding of eigenvalues and singular values, the δ²/8, the 3/δ (it is √8/δ), and the MF case with a tiny range of e. It is correct.

**Credits, from the arXiv pages and PDFs**

| Claim | Result |
|---|---|
| OpenAI, 1 August; updated 6 August; Chapter 3, pp. 78–95 | Correct. Others cite the first version as "A counterexample to the soficity conjecture", 77–93. |
| Fournier-Facio 3 August, Kun–Thom 6 August, Alekseev–Thom 5 August, Eckhardt 28 August, Thom 14 September | Correct, with version numbers. |
| Thom, first version in August | Correct, by his own acknowledgment. Liu says 10 August. |
| Centralizer problem posed by Alekseev and Thom | Correct (Open Problem 6.2(a)). The name is Thom's. |
| Liu, 20 September, v4 of 21 September | Correct, by v4's own text. |
| "Building on Liu's proof" | Correct. Version 1 already says "The proofs presented here are based on [19]", and the theorem is more general (...). |
| Eckhardt's Theorem 4.3 applies to Liu's group | Correct. (...) |
| Appendix on nV, 7 October | Correct, already in version 1 (Theorem A.1). |
| Sauers, 24 August | Correct: the [registry record](https://data.palomar-registry.org/entries/PALOMAR-2026-08-24-000006-v1.json) exists. Its group is **sofic** and not MF. |
| "Open until 2026" | Correct. For MF, [Bachner–Dogon–Lubotzky](https://arxiv.org/abs/2508.17392) call it a longstanding open problem in 2025. |
| CDE, Pestov, HNN: volume, pages, doi | Correct (Crossref). |
| "Sources" paragraph | Correct. All three commits and files exist publicly, and the two 2V texts contain what is said. |

**Earlier use of the main ideas: found none.** I looked in:
- arXiv listings since July 2026 for hyperlinear, sofic and MF groups
- the papers above
- MathWorld and the Palomar registry
- about five topic searches (fixed points, completely positive maps, commuting copies)

**Not opened:** the HNN text, the journal versions of Pestov and CDE, Liu's versions 1–3, OpenAI's first version, and Alperin–Berrick.

#### 3. What must change

##### Wrong

**W1, line 37.** "Second, a quiet list does not notice the switches." This is not proved and is not what is used. The switches x_j are not in A, so nothing says that X or Y almost commutes with them. What Y does not feel is the *checks* z_j. The sentence also contradicts the title of Section 6. Replace this sentence and the next with:
> "Second, a quiet list does not feel it when the lamps of one further room are checked. But such a check tells the switch in its room from all the others. So the switches cut the view into a hundred perpendicular parts."

**W2, line 363.** "We know of no finished build of it" is no longer true. The project's [public build log](https://raw.githubusercontent.com/SauersML/group-approximation/24a3f38cb8/log.txt) (16 December, 08:00 UTC) shows exit 0, no errors and no `sorry`. It lists `exists_countable_not_hyperlinear` with only the three standard axioms. The Actions runs I found under the commits named in the messages show "cancelled", so cite the log. Replace the last two sentences with:
> "It has the plan of the earlier version of this paper, so it does not check the present proof. An automatic build finished without errors or gaps on 16 December 2026 (log: commit `24a3f38cb8`). No human expert has read it."

**W3, line 273 (Figure 4).** "What remains is shared equally by the two ends" is false for the event just named. For example, a_j ≤ a_l ≤ a_h < a_i lies in neither end nor in the middle event. Replace with:
> "The two ends are equally likely, and both lie outside these cases."

**W4, line 250.** "So H is really finer than Y" needs N > 16 and small ε. Replace with:
> "So for N = 100 and small ε the list H is really finer than Y."

**W5, line 154 (Figure 2).** The inequality holds only up to o(1). Write "≤ ℓ²E(Z)² + o(1)".

##### Missing credits

**M1, line 35 or 365.** The warm-up rests on a subgroup that a conjugation carries properly into itself (A₁ = rAr⁻¹ ⊂ A). That is the common mechanism of OpenAI (Proposition 2.3), Kun–Thom, Thom, Liu and Eckhardt. Eckhardt's introduction states the same finite-dimensional fact as his starting point. Add:
> "Like the earlier examples, ours rests on a subgroup that a conjugation carries properly into itself; the warm-up is the finite-dimensional fact from which Eckhardt starts as well \cite{OAIsofic,KT,Eck}. New is how small errors are treated."

**M2, line 365.** The list stops on 7 October. Add:
> "Later non-sofic groups are due to Sandhu and Thom (17 October, arXiv:2610.24836), Ersoy (30 October, arXiv:2610.42140), Lee and Miasnikov (1 December, arXiv:2612.02155), and Burton and Juschenko (2 December, arXiv:2612.02968); the last is hyperlinear. The group of Sauers is sofic and not MF. So these properties really differ."

##### Unclear
- **Line 31.** "Give every move a matrix" and then "the error can be made as small as we like" hides that the matrices may be chosen anew. Write: "for any finitely many moves and any allowed error there are such matrices, and …"
- **Lines 179 and 188.** "Room 0, where X lives" clashes with "room 0: empty" in Figure 3. Add to the caption: "X itself lives in room 0; here only its copies are hung."
- **Line 204.** What hangs is the repaired X_i, not X, and the rooms after n+100 are missing. Add: "Small repairs of X, and the rooms after n+100, are not drawn."
- **Line 220.** The step from rooms to views costs a factor 9/η. Add: "(The repairs cost a factor 9/η, which does not depend on n.)"
- **Line 313.** The conclusion is never stated. Add: "So G′ is finitely presented and has none of the three properties."
- **Line 324.** "Only two facts have to be added" skips (1), (3) and (4). Add: "(1) is now the definition, (3) is assumed, and (4) follows by conjugating with p_k." I checked that the general statement then follows.
- **Line 365.** (...)

##### Taste
- **Warm-up.** Compare binate groups, which have no nontrivial finite-dimensional representations: Alperin and Berrick, J. Pure Appl. Algebra 94 (1994), 17–23, quoted in arXiv:1006.4009, Theorem 3.2(b).
- **Figure 3.** The three switch dots inside the small paintings look like "…".
- **Figure 4.** The left box is coloured too, although colour is said to mean "small piece".
- **PDF.** Pages 5 and 8 end with large gaps.
- **[Sauers].** The entry should name the file `non_mf_groups_exist.pdf`.
- **[Atom].** The note has an author line that the entry omits.
- **Possible extra.** Detail B also excludes the unnormalised Schatten p-norms, since ‖·‖ ≤ ‖·‖_p. Fournier-Facio notes this for nV.

#### 4. Reading as a student, worst first
1. **70, 96, 98:** x_k is the switch in room k and also a member of X. z_k is the check of room k and also a member of Z.
2. **107, 179, 188:** X "lives in room 0", but room 0 is "empty".
3. **96, 101, 213, 291:** YZ is a product, but gZ is a conjugation. So σp_i x̂_j looks like a product and is not one, while Yx_a is one.
4. **297, 301, 345:** "at late terms" is never explained.
5. **90–94:** ĝ, d and X all change along the sequence, but nothing in the notation shows it.
6. **230:** why "guess", if u and v_h are known? Say that the rule must be linear and that its size is charged.
7. **125:** 1−s_∞ = (1−s_i)+s_i(1−r) needs s_i s_∞ = s_∞ s_i, which is not said.
8. **31, 90, 228:** "1" is a number, a group element, the identity matrix and the list (1). ĉ = −1 needs a word.
9. **105, 115, 121:** "self-adjoint" and "adjoint" for maps on lists are not explained.
10. **291:** a is the index of a switch and a_h a size, in one formula.
11. **37:** "quiet", "noise" and "finer" come long before their meaning (107, 228).
12. **288:** the fourth Y in x_aYYYY is the output factor v_h; I had to search for it.
13. **83, 85:** "feel" is used without saying that it means "does not commute with the programs there".
14. **31, 41, 101:** "move" is an element, a change of lamps, and a distance.
15. **107, 329:** E is the energy and also the set of even numbers.

#### 5. What I did not check
- The proof itself (Lemmas 4–6, Proposition 7, Details C and D), beyond what the captions and italic sentences needed.
- Whether the cited preprints are correct, or whether the Lean statements mean what they should. I only read the log and one theorem statement.
- Whether other texts from before 2026 contain the main ideas under other names.
- To check the "Sources" paragraph I read the public copy of [Ideal], and parts of [Atom] and of the earlier version, after reading the frozen file. I ran no numerical tests.

## Second answer, on the changes to the second state

**Verdict:** The five parts are nearly right, but three statements must change. Line 366 claims more for Lemma 4 than Lean proves, line 319 drops "for all large n", and line 368 leaves out earlier non-sofic groups. Citing the log is fair.

The hash of `lamps10b.tex` matches. No request was stopped by a filter.

#### Must change

**1. Line 366, wrong: "Lemma 4 is formalized in the present form, with the same K (theorem `copies_free`)".**
- **Not shown for G.** Lean proves the lemma for an abstract structure `Hotel`, which is the list of conditions in your remark "What was used". I compared the two lists and they agree, except that rooms are numbered from 0. The header of `Hotel/Rooms.lean` says: "That the group of the text satisfies them is not proved in Lean yet". The commit on main (da21dcb877) says the same.
- **Wrong theorem name.** `copies_free` is the version for exact isometric actions. The paper's Lemma 4 (bounded lists, models, + o(1) uniform in the list) is `late_copies_free`. Both are in the log, with only the three standard axioms.
- **K.** Both theorems only say that some K exists. The proof uses `(l ^ 2 + 1) * Fintype.card S`, which is your formula. The number 1450 is not in Lean.
- **"With one exception".** This sounds as if Lemma 4 were part of the formal proof of the theorem. It is in separate files that `Lamps/Main.lean` does not import.

Replacement, from "An automatic build" up to "We know of no human expert":

> An automatic build of commit \texttt{8a2cfb5d90} finished without errors or gaps on 16 December 2026 (its log is commit \texttt{24a3f38cb8} of the repository). This formal proof has the plan of the earlier version of this paper, so it does not check the proof given here. Of the present proof only Lemma \ref{smooth} is formalized, in separate files of the same build (theorem \nolinkurl{late_copies_free}), for every group with the properties listed in "What was used", and with the same formula for $K$. That $G$ has these properties is not formalized yet.

The rest of the paragraph agrees with the log and the files:
- Both theorem names and statements are right.
- The log says exit 0, errors 0, sorries 0.
- Line 35 can stay once line 366 is corrected.

**2. Line 319, wrong: "Brin's groups $nV$ are examples for all $p$".** The source says "for sufficiently large n (independent of p)". Replacement:

> for all large $n$, Brin's group $nV$ is an example for all these $p$ at once \cite[Appendix]{SS}

**3. Line 368, unfair by omission: "Later non-sofic groups are due to …".** This reads as a complete list, but these are missing:
- **OpenAI again.** Two texts, dated 23 September and 4 October in their folder names, are described as giving nonsofic groups in the contents list of github.com/openai/math. They come before Sandhu and Thom.
- **Mghirbi and Douglas**, arXiv:2611.04599, 3 November, first released on Zenodo on 14 October. The abstract says "neither sofic nor surjunctive".
- **Burton alone**, "A countable group that is hyperlinear and not sofic", Palomar registry PALOMAR-2026-11-26-000010, 26 November. A note is at hexagonmath.org/2611.01103. This is earlier than Burton and Juschenko (2 December), and their paper lists the note.

Replacement:

> Later non-sofic groups are due, among others, to OpenAI again (4~October), Sandhu and Thom (17~October) \cite{SaTh}, Ersoy (30~October) \cite{Ersoy}, Mghirbi and Douglas (3~November; first released on 14~October), Lee and Miasnikov (1~December) \cite{LM}, and Burton and Juschenko (2~December) \cite{BJ}. The three properties really differ: the group of Sauers is sofic and not MF, and those of Burton (26~November) and of Burton and Juschenko are hyperlinear and not sofic.

This needs three new entries in the bibliography.

#### Should change

**4. The log commit may disappear.** The build script force-pushes each log as a commit without a parent. The next build on `main-ready` therefore leaves 24a3f38cb8 on no branch. Put a tag on it, or copy the log to main. The `Hotel` and `Lamps` folders of 8a2cfb5d90 are identical to those in da21dcb877 on main, so the source is safe.

**5. Bibliography: three of the new entries have appeared in journals.** The older entries give journal and DOI, so these should too. "Preprint" is out of date for BDL.
- BDL: J. Algebra 702 (2026), 235–243, doi:10.1016/j.jalgebra.2026.04.041
- DGLT: Forum Math. Sigma 8 (2020), e18, doi:10.1017/fms.2020.5
- LO: J. Anal. Math. 141 (2020), 305–321, doi:10.1007/s11854-020-0119-2

**6. Line 370, slightly loose: "the warm-up is the finite-dimensional fact".** Eckhardt's fact is about fixed vectors in any finite-dimensional representation. The warm-up is the case where G acts on matrices by conjugation. Write "the warm-up is a case of the finite-dimensional fact". Also write "carried into a proper part of itself", since being proper is the point.

#### Taste
- LM: the title is cut. It goes on ": Kaplansky's conjectures, non-soficity and non-residual finiteness".
- Order: Sauer and Schesler [SS] should come before Sauers. The rest is alphabetical.
- Figure 4: "both lie outside this quarter" could be "neither overlaps the middle case".

#### Right as it stands
- **Citing the cancelled run.** The workflow is a loop that serves many builds and can wait for hours. The log is written only after the build has returned, and it records the exit code. It was committed at 08:00:11Z, and GitHub last updated the run at 08:04:00Z. A later cancellation cannot change the result.
- **Other norms.** The credits for p = 2, 1 < p < ∞ and p = 1 are right. All four papers use the unnormalized norm. The short argument for G is correct.
- **Earlier work.** The dates of the four papers named are right, and so is "sofic and not MF" for the group of Sauers. A subgroup is carried into itself in OpenAI's first example and in Eckhardt's. The reference to his Section 2 is right.
- **New entries.** Authors, first-version dates and arXiv numbers of all seven are right.
- **Figures 2, 3, 4 and "The idea".** True, and they agree with the proof and the pictures.

#### Not checked
- I did not rebuild anything in Lean. I read statements, definitions and the proof of Lemma 4, not the other proofs.
- GitHub no longer lists the steps of the cancelled run, so I could not see which step was stopped, or by whom.
- I did not open the OpenAI texts of 23 September and 4 October, only their entries in the contents list.
- I did not check the proofs in the cited papers, or Eckhardt's Theorem 4.3 again.
- I did not check changes outside your five parts, or PDF pages after 14. I ran no numerical tests.

## Third answer, on the changes to the third state

**Not quite "nothing left": two small things must change. The rest you asked about is right.** The hash matches.

#### Must change

**1. Line 366, typo.** The closing quotation marks are missing in "listed under ``What was used, and with". Replacement:

> listed under ``What was used'', and with the same formula for $K$

**2. Line 368, dates of the OpenAI texts.** This was my mistake: I gave you 4 October. The two dates appear only in the folder names. The repository was created on 6 October 2026, and its first commit that day already has entry 197 and the 4 October folder. By your own rule (first public version), the date is 6 October. Replacement:

> Further non-sofic groups are due, among others, to OpenAI again (6~October; the texts are dated 23~September and 4~October) \cite[Entry 197]{OAImath}, Sandhu and Thom …

I put "Further" instead of "Later" because 6 October is before the 7 October of the sentence in front of it.

#### Your four questions
1. **Log:** yes, it is the same file, byte for byte (sha256 40d1e9e3…). The path in the paper becomes true only when the file lands.
2. **Bachner, Dogon and Lubotzky:** fair. Their proof also uses c² = 1 to get an eigenvalue −1, and passes from the p-norm to a larger one. After that they use stability, which you do not need. More exact would be: "This step is essentially the first half of the proof of [BDL, Theorem 1.3]". Your new argument is correct.
3. **Entry 197:** it says "nonsofic" both in its summary and for the text of 23 September. The dates are only in the link paths.
4. **New entries and journal data:** right, and the order is fine.

The changed captions of Figures 2 and 3 are right.

#### Taste
- **OAImath:** the list calls itself "Mathematics manuscript collection". Use that as the title and add "commit \texttt{b114a055ef}", since the list keeps growing.
- **BDL:** add doi:10.1016/j.jalgebra.2026.04.041, as the other two have theirs. With only "(2026)" there, "known for longer" looks odd, so add "first version August 2025".

**Not checked:** the OpenAI PDFs themselves, the compiled PDF of this version, and the changes in Sections 2, 5, 6 and "What was used". I only read through the new text in "Where finite size matters" and saw no error.
