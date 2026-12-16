VERDICT: correct
REVIEWER: ref-2v-hyperlinear
PROVER: two-tapes authors

*Note on landing (ga-editor, 2026-12-15).* The reviewer is an AI agent, not an outside expert. Its text follows unchanged. The verdict covers this route,
with sections 1 to 8 of the note. It does **not** cover the two other routes to the same claim, `two-tapes-localized-race` and `two-tapes-hs-via-thresholds` (section 7 below). Both are now marked as superseded.

*Note on later changes to the note (ga-editor, 2026-12-15).* The five repairs of section 5 below have been made, and the status line at the top of the note now mentions this review. Letters and references changed, and a few short remarks were added; no step, equation number or section number changed. The reviewer compared the new text with the version refereed (commit eb396ee98) and confirmed that the verdict carries over to the file with SHA-256 `85ae4178879913d75f5193b02a256b5b8d816fb744872ec653f97537f6feab05`. The reviewer is an AI agent of the same program.

*Correction by the reviewer.* Section 1 says finite presentability is used only to state the linear bound. That is too strong: the proof also uses it to let one delta control all word comparisons. Non-hyperlinearity still needs only finite generation.

*Letters.* This review uses the old letters, and companion files in `research/artifacts/two-tapes-branches/` may use them too.

| Old | New | Where in the note |
|---|---|---|
| C (Cantor space) | Ω | section 1 |
| R, L (the two halves) | Ω₀, Ω₁ | section 1 |
| X, Y (auxiliary maps) | μ, ν | section 1 |
| D (bound on word lengths) | ℓ̄ | sections 1 and 2 |
| C_Z, D_Z (marginals) | col(Z), row(Z) | sections 2 and 3 |
| L_i (Laplacian) | Δ_i | section 2 |
| L_A, L_D (smoothing maps) | Λ_A, Λ_A′ | sections 2 and 3 |
| D (the opposite half group) | A′ | sections 2, 3 and 7 |
| C (operator) | Ψ | section 5 |
| D (Choi state of Y³) | Θ | section 6 |
| K (cut-off) | λ | section 6 |
| D(W) | Γ(W) | section 8 |

# Review: Brin's group 2V is not hyperlinear

**Version refereed.** `research/artifacts/two-tapes-choi-game.md` ("the note"), sections 1 to 8, together with the route `brin-2v-tracial-collapse-proof` that points to it. It is the most detailed version. I also read the short manuscript version line by line as a second argument. It has a different smoothing proof, a one-scale payoff and a different ending. I found no gap there either, but the verdict above is about the note.

**Independence.** I was not told anyone's opinion. One file cited by an alternate route (`two-tapes-branches/localized-audit.md`) contains an internal audit with its own verdict. I saw it after my first full pass through the note and did not use it for the verdict.

## 1. Exact statement

**Theorem.** Fix a finite presentation of 2V with generators S0 and relators R0. There is a constant C such that for every d and every tuple of unitaries (U_s), s in S0, in M_d,

  max_s ||U_s - I||_2 <= C max_{w in R0} ||w(U) - I||_2, where ||M||_2^2 = Tr(M*M)/d.

C does not depend on d. The proof goes by contradiction along sequences, so C is not explicit.

### From the theorem to "not hyperlinear" (checked separately)

- Let f be a homomorphism from 2V to the unitary group of a tracial ultraproduct of matrix algebras M_{d_i}. Lift f(s) to unitaries U_s(i). Each of the finitely many relators satisfies ||w(U(i)) - I||_2 -> 0 along the ultrafilter, so by the theorem ||U_s(i) - I||_2 -> 0 and f is trivial. An injective f is impossible because 2V is nontrivial.
- This covers every usual definition. If the definition asks for trace tending to 0 on non-identity elements, then ||g - I||_2 tends to sqrt 2, which is a special case of separation. No amplification to trace zero is needed, and the note rightly warns that plain tensor powers can fail because of scalar phases.
- Only qualitative collapse is needed for this step, and finite generation is enough for it. Finite presentability is used only to state the linear bound with a fixed finite list of relators.

### The linear upgrade (section 8), recomputed

For W unitary, t = tau(W), s = ||W - I||_2 and z = |(1+t)/2|^2:
- 1 - z = (1 + s^2 - |t|^2)/4. |t| <= 1 gives 1 - z >= s^2/4, and |1 - t|^2 >= 0 gives |t|^2 >= 1 - s^2, hence 1 - z <= s^2/2. Correct.
- W -> (W+I) tensor conj(W+I) (direct sum with I_d) is a homomorphism with real trace z in [0,1]. After the j-th tensor power a relator has error^2 = 2 - 2z^j <= 2j(1-z) <= j delta^2.
- With m = ||B - I||_2 <= 2 and j = ceil(m^-2) <= 5/m^2, the relator error is at most sqrt5 delta/m -> 0, while the mark has trace at most (1 - m^2/4)^(1/m^2) <= e^(-1/4). The mark stays separated, which contradicts the qualitative result. If no C worked for the mark there would be such a sequence, so C exists. Correct, including delta = 0.
- By simplicity each generator is a fixed product of conjugates of the mark and its inverse. This passes the bound to all generators.

## 2. Line-by-line check

### Section 1, group theory
All identities were checked by hand and by exact computation with prefix tables (composition and equality of tables, no sampling of points):
- B_s = F^-m X^m H^-m s Y^m equals the product of all copies a_i(s), for 60 random elements s with up to 6 rows and m = 1, 2, 3. The refinement to constant |q| and constant |a| is what makes Y and X well defined. H uses the full output rectangle, so variable |b_1| does no harm.
- T s T^-1 = a_{0^m}(s); the mirrored identity; complementing tape one sends t to t^-1; h b h^-1 = b^-1; b^3 = 1; the zero copy commutes with b for m >= 2; complementing three bits conjugates the mark to the mirrored mark.
- Address swaps intertwine copies generator by generator, and different copies commute.
- U_A D U_A^-1 lies in D, U_A^-1 A U_A lies in A, q_j^-1 q_i D q_i^-1 q_j lies in A, and p_j^-1 p_0 D p_0^-1 p_j lies in A, in both orientations with four charts.

The word length of B_s is 1 + O(m) because F, X, H, Y are fixed before m.

### Section 2, smoothing
- |XY|^2 = tau(C_X D_Y) and |MZ| <= ||M||_2 for sub-bistochastic Z. Hence replacing a fixed word by an equal one costs O(delta) on a whole list, whatever its number of entries. This is where dimension and number of Kraus entries drop out.
- R_i = (I - L_i/M)^p is a convex average of conjugations by words of copy i (weights 1/2 + 2|S|/M = 1), so it preserves the class.
- ||d_i R_i|| <= eps_p and ||(I-R_i)Z||^2 <= ||Z||^2 - ||R_i Z||^2 <= (2p/M)||d_i Z||^2 follow from 0 <= L_i <= M.
- xi = C_{m,p} delta + C_m eps_p e: moving W through d_i R_i is done on Z first (fixed words), then WZ is replaced by Z under the operator d_j R_j of norm eps_p. The order matters and is right.
- The parity inequality 2|<v,w>| <= ||(A+I)v|| ||w|| + ||v|| ||(A-I)w|| is exact for unitary A.
- The displacement telescopes with i rightmost. Terms with r < N are killed by parity after moving other copies across at cost (r-1)xi. The last term gives <y_i, z_i>.
- 2P <= 2Re<Y*,Z*> + errors <= P + D^2 e^2 + errors gives N||y_0||^2 <= (D^2 + C_m eps_p)e^2 + C_{m,p} delta e. All error terms carry a factor e, as claimed.
- With D^2 = O(m^2) and N = 2^m, choosing m, then p, then Young's inequality gives E_A(L_A Z) <= kappa E_A(Z) + C delta. Iterating k times gives the three displayed estimates. Powers of U_A are isometries, so no growing word is ever replaced.

### Section 3, completion and leave-one-out
- Squared distance to the completed list: 1 + |Z|^2(1-2r) <= 1 - |Z|^2 + 2 eta, since 1 - r <= eta. Correct.
- Lipschitz constant of completion: sqrt(r^2 + r^4/eta) <= eta^(-1/2), using I - r^2 M >= eta I. Correct.
- 1 - |XY|^2 <= 2 - |X|^2 - |Y|^2 from tau((I-C_X)(I-D_Y)) >= 0. Correct.
- The pulled-back product is U_D^k applied to the product of (q_i^-1 q_j)U_A^k F_t, because U_D = U_A^-1 literally. The approximant has E_D <= C_n(kappa^{2k} alpha + delta) before completion.
- Total distance is at most C_n(alpha + k delta) + sqrt(C_n(alpha^2 + k delta^2) + 1/(64 n^2)) <= 1/n for late models.
- |[H,Q]|^2 = ||B-I||_2^2 + O(delta) and |[H,p_j X]| <= 1/n. Correct.

### Section 4, the payoff
- U_k(A,D) + U_{1/k}(D,A) = 1, the trace formula, inequality (1) and defect formula (2) are correct. I recomputed (2) by expanding with f_c(t)(t+c) = t.
- Left multipliers commute with W_a = R_{E_a}. This is what makes (1) work.

### Section 5, continuity
- ||1_{S<=x} C v|| <= 2: the constant term has norm at most 1, and the integrand has norm at most 1/x on (0,x), since h_a(x) ka/(ka+t)^2 <= 1/x. Correct.
- The triangle argument gives ||CB||^2 <= 8 Tr S. Correct, not sharp. The manuscript version proves ||CB|| <= ||B||, which improves the constant in (3) to 2.
- No lower bound on eigenvalues is used.

### Section 6, rigidity
- (6) is formula (2) with multipliers L_{v_l v_j}, dropping a nonnegative part.
- The truncated frame bound (x_l <= a gives at most aI) uses that right composition with Y^2 is unital.
- a f_{ka}(D)^2 <= D/(4k), so the sum is at most 1/(4k). With f >= 1/2 this gives (7).
- The path weight is reversal invariant because the v_i are Hermitian. The event {x_i >= k x_h, x_j >= k x_l} has weight tau(P^2) >= tau(P)^2, and at least half of it has x_l <= x_h. So p^2/2 <= 1/k + o(1), which is (5).
- (8) to (10) and the reconstruction of sqrt t by a finite positive combination of f_k are correct. The order of limits is K and epsilon first, then the finite set of k, then the sequence.
- ||V(B) - R(B)||^2 <= 1 - ||R(B)||^2 uses 0 <= r(t) <= sqrt t. Only Y needs (5); nothing is assumed about Z.

### Section 7, minimax and the contradiction
- The good sets are nonempty, convex and compact because d is finite. The energy bound is linear in the Choi state. Sion's theorem applies with U continuous, concave in the first and convex in the second variable.
- If the value is below 1/2 the orientation is reversed by antisymmetry. All parameters were chosen for both orientations, so the winning side may change with the model.
- Omitting X_i changes the mixture by squared distance 2 - 2sqrt(1-1/n) <= 2/n, and there are at most three factors. The omitted index is at least 1 and the probe sits at index 0, so they never collide.
- U(X_i, target) >= 1/2 - o(1) uniformly in i, then concavity gives the same for Y.
- The chain 1/2 - o(1) <= U(Y,(Y^2+YQY)/2) <= U(Y,(Y+QY)/2) <= [U(Y,Y)+U(Y,QY)]/2 <= 1/2 is correct and gives (8) with Z = QY. QY need not be self-adjoint, and section 6 does not ask for it.
- |[H,QY]| >= |[H,Q]| - |[H,Y]| because Y and Q are bistochastic. The left side tends to 0 by trace distance and the right side stays near beta. Contradiction.

### Order of parameters

| Step | Chosen | Depends on |
|---|---|---|
| 1 | S, F, X, H, Y, h, b | the group only |
| 2 | m | S and the four auxiliary words |
| 3 | p, then kappa and C | m |
| 4 | n, charts q_0..q_n, C_n | S |
| 5 | eta = 1/(128 n^2) | n |
| 6 | k | n, C_n, eta, kappa |
| 7 | the model (delta small, alpha = sqrt delta) | all of the above |
| 8 | the winning side and X | the model |

Nothing depends on d or on the number of list entries. The words in |[H,p_j X]| <= 1/n have length depending on n and k, both fixed before the model.

### Numerical sanity checks
Small checks in dimensions 2 and 3 with random channels, not used as proof. Largest deviations over the final runs:
- reciprocity 1e-15, trace formula 4e-16, formula (2) 1e-15; inequality (1) never violated; ||CB||^2/Tr S at most 0.90 (bound 8); the inequality behind (7) never violated.
- For the manuscript ending: its square identity holds to 3e-15, and tau(P)^2 <= tau(P^2) up to rounding.
- A first run showed a reciprocity error of 5.6e-4. That was my program using D A in place of D A* for a channel that is not self-adjoint. It vanished after the fix.

## 3. Trying to prove something false

- **Residually finite groups.** The line that fails is "choose n+1 fixed prefix maps q_0,...,q_n". In a finite quotient the two families of inclusions give |D| <= |A| <= |D|, so each inclusion is an equality. Then q_1 D q_1^-1 and q_2 D q_2^-1 commute and are both conjugate, by q_0, onto A, so A is abelian. Hence h and b commute, b = b^-1 and b^3 = 1, so b = 1. No residually finite group with b nontrivial has such charts.
- **Amenable groups acting on the Cantor square.** The same line fails. There is an invariant probability measure. Disjoint images of the D half give it measure at most 1/(n+1) for every n, hence 0; the same holds for the A half; but the halves have total measure 1.
- **Thompson's group V.** The charts and T exist. The line that fails is "D^2 = O(m^2) versus N = 2^m". In one dimension the common refinement of partitions with r and r' pieces has fewer than r + r' pieces, so a word of length l has a table with O(l) rows. A nontrivial B_s needs a row inside each of the 2^m addresses. So D^2 is at least c 4^m and the smoothing estimate says nothing. The proof makes no claim about V.
- **Infinite-dimensional unitaries without a trace.** The first failure is |XY|^2 = tau(C_X D_Y) in section 2, which needs a finite trace.
- **Infinite dimension with a trace.** This is the sharpest test. 2V embeds in the unitaries of its group von Neumann algebra with delta = 0 and ||b - 1||_2 = sqrt 2, so some line must use matrices and not just a trace. It is "the good channel sets are nonempty compact convex sets" in section 7. For finite symmetric F' in A, the uniform channel on F' is good for D and has Choi eigenvalue 1/|F'|. For every fixed X, U_1(X, that channel) -> 0 as |F'| grows. So every player loses to a more spread-out opponent, the sup-inf is 0, the inf-sup is 1, and no winning channel exists. In M_d the sets are compact and this cannot happen.

## 4. Facts taken from the literature

| Fact used | Source | Match |
|---|---|---|
| 2V is simple | Brin, Geom. Dedicata 108 (2004); Brin, Publ. Mat. 54 (2010), arXiv:0904.2624 (all nV) | Yes. Abstract and introduction opened. |
| 2V is finitely generated and finitely presented | Brin, J. Algebra 284 (2005), arXiv:math/0501082; also Fluch, Marschler, Witzel, Zaremsky, Pacific J. Math. 266 (2013), arXiv:1207.4832 (type F_infinity for all sV) | Yes. Introduction and Main Theorem opened. |
| Sion's minimax theorem | standard | Yes: compact convex sets, continuous concave-convex function. From memory, source not opened. |
| A channel and its Choi operator determine each other; finite spectral Kraus lists | standard linear algebra | Yes. |
| Context (manuscript only): nV is not sofic, hyperlinear or MF for all large n | Sauer and Schesler, appendix by Fournier-Facio, arXiv:2610.09524v2, Theorem 1.4 | Yes, statement opened. Not used in the proof. |

Property (T), stability theorems and results on centralizers are not used.

## 5. Problems found (none affects correctness)

1. **Overloaded letters.** C is Cantor space, a constant, a marginal and an operator. D is a word-length bound, a marginal, a half group and a target. L is a half, a Laplacian, a smoothing map and a left multiplication. X and Y are auxiliary maps in section 1 and channels later. K is a group and a cut-off. Repair: rename before publication.
2. "Fix a finite presentation": the note cites two papers by title only. Repair: add theorem numbers and links, and say that finite presentability is not needed for non-hyperlinearity.
3. "for one fixed kappa < 1/32": the value plays no role; any kappa < 1 works because k is chosen later. Repair: say so.
4. "This is good for A by disjoint support" (the probe V): true only once C delta <= sqrt delta, that is, in late models. Repair: add "in late models".
5. The constant C is not effective. Repair: say so next to the theorem.

## 6. Weakest points

1. Compactness in section 7 is the only place where matrices are needed rather than a finite trace. The whole theorem rests on that line. I checked it against the group von Neumann algebra.
2. The smoothing estimate in section 2 must give errors of size e^2 and delta e, not merely small errors. I recomputed each error term for this.
3. The rigidity step gives no rate, so nothing quantitative can be read off.

## 7. Not checked (outside the verdict)

- The alternate routes `two-tapes-localized-race` (with its one-scale notes) and `two-tapes-hs-via-thresholds` (with `unify-rank.md`), except where the manuscript repeats their ideas.
- The proofs inside the cited papers; only the statements were compared.
- The figures of the manuscript.
