# Reading of the proof of Theorem B of arXiv:2609.37761v2 (2026-12-15)

V. Alekseev, J. Liu, A. Thom, *Spectral gap, internality of relative commutants, and non-hyperlinear groups*, version 2 of 26 October 2026. A preprint, not refereed by a journal as far as we know.

The TeX source of version 2 was split into three consecutive parts. Three AI agents, new to the text and asked to break it, read one part each and took the statements of the other parts as given. Line numbers are those of the TeX source (2631 lines).

| Part | Lines | Sections | Result |
|---|---|---|---|
| 1 | 294--1508 | 2 and 3 | no gap; six points of presentation |
| 2 | 1509--1904 | 4 (Theorem A) | no gap; small repairs |
| 3 | 1905--2452 | 5, and the deduction of Theorem B in 6 | no gap; small repairs |

**Limits.** No one read the whole proof as one. Each part was read once. The corollaries in section 6 rest on other preprints and were not refereed. Numerical tests are sanity checks only. Nothing was machine-checked. The three reports follow as they were written, without the lines that name local files.

## Report on part 1

### Referee report: arXiv 2609.37761v2, lines 294 to 1508

**Verdict:** I could not break this part. I found no false step, no gap in the mathematics, and no constant that depends on d_n, ranks, h, or the number of projections where it must not. There are six points of presentation or bookkeeping. One of them (P1) matters for how Section 5 quotes this part.

I re-derived every displayed estimate by hand. "Numerics" means small random tests with real orthogonal unitaries, matrix size at most about 9. They support the inequalities and prove nothing.

#### Verdict per result

| Line | Result | Verdict | How checked |
|---|---|---|---|
| 335 | Energy identity | correct | Expanded the commutators. |
| 347 | Spectral bounds | correct | T has spectrum in [0, 1-κ] off L²(C). A vector fixed by T commutes with every u_j, so its spectral projections lie in C. |
| 356 | Lemma `pre:transfer` | correct | Contractions lift to contractions by clipping. The maximum is attained by compactness. |
| 372 | Proposition `pre:expectation` | correct | Redid the diagonal choice of W_m and ℓ_n, the case k_n ≤ ℓ_n, and both directions of the equivalence. |
| 417, 424 | Lipschitz and Araki–Yamagami inequalities | correct | The second follows from the first applied to self-adjoint dilations, also for rectangular matrices, so the citation is not needed. |
| 428 | Clipping is 1-Lipschitz | correct | Dilation argument. |
| 432 | Lemma `pre:coarea`, both forms | correct | Re-derived the weights (total 1/4) and the bound τ(x_i)/(2a). Numerics: largest ratios to the bound 0.97 and 0.30. |
| 563 | Theorem `pre:repair` | correct | See below. |
| 813 | Definition `pov:defect` and its two claims | correct | Direct. |
| 830 | Lemma `phy:resolvents` | correct, C = 148 | See below. |
| 998 | Lemma `phy:covariance` | correct | See below. |
| 1145 | Lemma `pov:selection` | correct after repair P2 (trace convention) | See below. |
| 1228 | Proposition `pov:rounding` | correct | See below. |
| 1472 | Proposition `phy:summary` | correct | Substituted γ and s. The threshold on η is absolute. |

**Theorem `pre:repair` (563)**
- The contradiction argument for β_n is sound, because one of the two alternatives holds on an ω-large set.
- The random-sign sums are contractions, so the β_n estimates apply to them. This gives Στ(p_i) ≤ κβ²/α and Στ(q_i) ≤ 36β²/α², independent of the number of projections.
- Maximality rules out bad projections under r_n.
- The cut gives energy at most 3(3/2)^{1/2}(α/6)τ(p) ≤ ατ(p).
- The factor 9 and the trace window [7/16, 25/16] are right. Numerics on the factor 9: worst case 0.92 of the bound.

**Lemma `phy:resolvents` (830)**
- I re-derived H(A) ≥ 0, H(λ1) = 0, the derivative formula, the off-diagonal factor √2, the absorption step for t ≤ λ/2, and the passage to general u in M_{2d}.
- The sum over i telescopes through H, so the number of projections never enters.
- Numerics: 13,361 trials with up to 20 projections. The largest value of λ³·LHS/RHS was 0.36, against the claimed 148.

**Lemma `phy:covariance` (998)**
- Exponents: λ⁻⁴γ¹⁶ = γ⁸, then γ^{-3/2}λ⁻²γ⁸ = γ^{5/2} ≤ γ².
- The coverage bound uses 1 - λR_0 ≤ 1 - e and gives 7γ.
- Numerics: no violation of the coverage or moment bound in 120 trials, three thresholds each. The energy bound was checked by hand only.

**Lemma `pov:selection` (1145)**
- The energy bound e^{4t} holds for every choice of the signs s_i, and the expectation is used only for D. The order of choices is therefore legitimate.
- I re-derived the derivative of p_A, the integration by parts, D ≤ 4t^{-1/2}, the rank correction (room always exists inside the blocks), and the final 32t^{-1/2}.
- Hand case d = 1, K = C³, Y = (1,1,1)/√3: here e_0 = 0, D = 2/3, and the distance is 4/3 ≤ 4D.
- Quadrature confirmed the integration-by-parts identity.

**Proposition `pov:rounding` (1228)**
- I checked the case s = 0 separately, then both estimates in `eq:source-p3`.
- The dimension factor is ½·√4·√(2I) = √(2I).
- The order of choices is b, then t, and a and t depend only on s.
- e^{4t}√s/a = s^{1/8}, and s ≤ e^{-16} makes both parameters admissible.

#### Problems found

**P1. Lines 564–574 against line 1939 (bookkeeping, should be fixed).**
- Corollary `phy:lifts` uses ℓ_n⁻¹ ≤ α_n. This is not in the statement of Theorem `pre:repair`; it appears only inside its proof (lines 614–618).
- Repair: add "and α_n ≥ ℓ_n⁻¹, with ℓ_n from Proposition `pre:expectation`" to the theorem.

**P2. Lines 299–300 against lines 1145–1224 (convention).**
- The text says τ is the normalized trace of the algebra under consideration. In Lemma `pov:selection` the trace on B(K) must be d⁻¹Tr with d = dim H.
- Read literally, the equality at line 1219 is off by the factor dim K/d ≤ 3.
- Repair: state the convention. Even the literal reading only changes 32 to 96.

**P3. Lines 617–620 and 708 (trivial).**
- "α_n dominates β_n" needs β_n ≤ 64, and the strict "< α_n" can fail if β_n is chosen absurdly large on a negligible set of n.
- Repair: take β_n ≤ 3, which is always possible. The theorem itself is unaffected, since τ(1-r_n) ≤ 1.

**P4. Lines 1235–1360 (notation).** C is both the absolute constant and the clipped contraction in one proof, and it is the relative commutant elsewhere.

**P5. Lines 1236–1245 (statement).** The bounds hold only for s below an absolute threshold. This is said at lines 809–811 but not in the proposition. Its uses are inside that range.

**P6. Line 611 (typography).** `\ref` is used where `\eqref` is meant.

#### Statements used later

- **`pre:repair`:** line 1674, as stated. Line 1939 also needs the extra property in P1.
- **`pre:expectation`:** line 1943, only the part about k_n ≤ ℓ_n. I found no later citation of the final equivalence.
- **`pre:transfer`:** line 2002.
- **`pre:coarea`, first form:** line 1726.
- **Araki–Yamagami with `eq:source-p3`:** around line 1720.
- **`phy:summary`:** line 1743. Its hypotheses hold there: total trace ≤ α + 8/3 ≤ 3, and energy ≤ 9α ≤ e^{-η⁻⁴}.
- **Singular-value estimate from the proof of `pov:rounding`:** line 1778.
- **`phy:resolvents`, `phy:covariance`, `pov:selection`:** only inside this part.

#### Not verified

- **Sections 4 to 6:** I read them only to see how they use this part. I did not referee them, including the quantum Cheeger citation.
- **Citations to Kun, Alekseev–Drigalla and de la Salle:** not opened. They are used only as comparisons, so nothing here rests on them.
- **Araki–Yamagami, Theorem 1:** I confirmed the constant √2 from search summaries of later papers, not from the original text ([original](https://projecteuclid.org/journals/communications-in-mathematical-physics/volume-81/issue-1/An-inequality-for-Hilbert-Schmidt-norm/cmp/1103920160.pdf), [Kittaneh](https://projecteuclid.org/journals/communications-in-mathematical-physics/volume-104/issue-2/Inequalities-for-the-Schatten-p-norm-III/cmp/1104115006.pdf), [Zamani](https://arxiv.org/pdf/2209.05875)).
- **Numerics:** the ultraproduct arguments cannot be tested this way. Properly complex unitaries were not sampled, and Proposition `pov:rounding` was tested in pieces, not end to end.
- **Formal proof:** nothing was machine-checked.

#### Weakest point

The most delicate step is Lemma `pov:selection` together with its use in Proposition `pov:rounding`. The energy loss e^{4t} is exponential, while the gain t^{-1/2} is slow, so the output is only (log 1/s)^{-1/2}. The later argument therefore needs input energy as small as e^{-η⁻⁴}. Theorem `pre:repair` supplies this only because α_n → 0 with no loss in the number of projections. I checked that chain and it holds, but it is where any later change of constants or hypotheses would do damage first.

## Report on part 2

### Referee report: lines 1509–1904 (Lemma phy:pruning and Theorem phy:decomposition = Theorem A)

#### Verdict

**Correct after small listed repairs, none of them mathematical.** I tried to break the section and could not. Given the earlier statements exactly as stated, Theorem A follows with the constant κ²/2²⁸, uniformly in n and over blocks. The repairs are one interval convention, one omitted convexity line, one citation pointer and some notation clashes.

"Re-derived" below means I redid the computation. "Numerics" means I also tested the inequality on random and small-angle matrices, sizes 4 to 15, 250–300 trials, with no violations. That checks formulas only; it is not a proof.

#### Steps checked

**Lemma phy:pruning (1531–1634), all re-derived**

| Line | Step | How |
|---|---|---|
| 1557–1564 | Removal process | Each p has at most half the trace of Q, so Q is never exhausted. It ends at e ≠ 0 because ranks drop. |
| 1565–1570 | E_w(F) ≤ Σ E_{w,Q_k}(p_k) ≤ (κ'/16)τ(F) | P−F ≤ Q_k−p_k for each k, and the pieces (P−F)w p_k are orthogonal. Numerics. |
| 1571–1575 | No crossing of τ(P)/4 | F has trace in [1/4, 5/8)τ(P), so the smaller of F, P−F lies in [1/4, 1/2]τ(P). Lower bound 24/128 against upper bound 5/128, times κ'τ(P). |
| 1576–1589 | Trace and energy of the removed part | Actual constants are (16/15)ξ_i/κ' and ξ_i/15, better than claimed. Discarded blocks: τ(P_i) < 16ξ_i/κ'. |
| 1591–1593 | v^± unitary with average b | \|b\| commutes with (e−\|b\|²)^{1/2}. Numerics. |
| 1594–1604 | τ((e−q)H_e(q)) identity and bound (κ'/8)τ(q) | Direct expansion; the bound needs convexity (repair 2). Numerics. |
| 1605–1608 | Cheeger, then gap (κ')²/256 | h²/2 with h = κ'/8 gives (κ')²/128. The energy form is exactly half of ⟨(I−H_e)x,x⟩. Numerics. |
| 1611–1633 | Distance estimate | Block and off-block parts are orthogonal. ‖v^±−b‖² = ‖(1−e)we‖². E_w(e₀) = ΣE_w(e_i) because w reduces each P_i. Constants 16h and 8h are right. Numerics. |

**Theorem, setup and Step 1, all re-derived**

| Line | Step | How |
|---|---|---|
| 1651–1656 | Choice of η | With α = e^{−L}, η^{−4} = √L. Both α ≤ η⁴ and 9α ≤ e^{−√L} hold for large L. No rate for α_n is needed. |
| 1659–1668 | Corner transfer | b(1−r)b ≤ bS_{i−1}b ≤ (κ/512)b, then ‖p(brb)^{1/2}p‖² ≥ (1−κ/512)τ(p). Numerics at small angles, where b(1−r)b ≠ 0. |
| 1670–1679 | Choice of p_i, repair to f_i | p_i ≤ w_iw_i* ≤ r and E(p_i) < κτ(p_i)/64 are exactly the hypotheses. 36/64 = 9/16. |
| 1680–1693 | τ(b_if_i) ≥ ½τ(f_i) | (13/16)² = 0.660 < 3/4. |
| 1694–1704 | Growth of ψ | Woodbury identity. The final constant is at least 0.393, above the claimed 3/8. Numerics. |
| 1707–1713 | Termination and accounting | Each step gains at least τ(p_i)/8 and ψ ≤ 1. So Στ(p_i) ≤ 8, Στ(f_i) ≤ 8/3, total energy ≤ 9α, independent of the number of steps. |

**Step 2, all re-derived**

| Line | Step | How |
|---|---|---|
| 1717–1725 | E(S_m^{1/2}) ≤ 18η⁴ | Column operator F with \|F\| = S_m^{1/2}, unitary v_j on ⊕q_iH, then Araki–Yamagami. Numerics. |
| 1726–1735 | τ(q) = O(η²), coverage ≤ η | Coarea on S_m^{1/2} (repair 1). At the stopping index every q ≤ b_{m+1} has E(q) ≥ κτ(q)/256. |
| 1736–1755 | Use of Prop. phy:summary | All three hypotheses hold with e = r. The bound 1−b_i ≤ (512/κ)²S_{i−1}² is correct, with the same S_{i−1} and ordering as in the proposition. |

**Step 3, all re-derived**

| Line | Step | How |
|---|---|---|
| 1759–1800 | Energy of P₀, distance w_j to u_j | Block orthogonality; Σ_j‖w_j−u_j‖² ≤ 32hΣE(V_i). Numerics. |
| 1801–1839 | Σξ_i = O(η) | Constants 8, 2/h and 2 are right. The sum over i uses only ΣV_i*V_i ≤ 1. |
| 1841–1851 | ŷ against y | rank ŷ ≤ (5/6)rank p_i < rank p_i. The scalar inequality was checked at t = 0, t < ½ and t ≥ ½. Numerics. |
| 1852–1859 | Minimality gives the energy lower bound | w_iŷw_i* is a projection under w_iw_i* of rank below rank p_i. Actual loss is 2+κ/256 ≤ 3. ŷ = 0 is harmless. |
| 1860–1869 | Commutator identity, almost expansion | Loss is (3/2)τ((1−b_i)Q_i) + (1/2h)Σ‖Δ‖², which is ≤ ξ_i. Numerics. |
| 1870–1900 | Final assembly | κ' = κ/2¹⁰ gives κ²/2²⁸. The edit bound 4hξ+16hτ(e₀)+4Σ‖w−u‖² is right. |

#### Your specific concerns

- **Many steps:** no error is multiplied by the number of steps. Every bound is a sum against Στ(p_i) ≤ 8 or ΣV_i*V_i ≤ 1.
- **Maximality:** "minimum rank" is a choice over finitely many integers, so it is legitimate.
- **Leftover trace:** the remainder e₀ has trace O(η) → 0. The corrected tuple is the identity on it, so cutting it into rank-one corners is legitimate.
- **Very small blocks:** a P_i too small to expand is absorbed by ξ_i and discarded. Rank-one blocks satisfy the gap trivially.
- **Quantifiers:** the order is κ, then α_n, then η_n, then the ω-large set. Constants depend only on κ and h.
- **Circularity:** none. Nothing before line 1509 uses this section.

#### Examples (by hand)

- **Scalar unitaries:** all energies vanish, so f_i = p_i has rank one and all blocks have rank one.
- **Many small irreducible blocks:** p_i can have rank k−1 inside a k-dimensional block while f_i has rank k. The needed relation is ½rank f_i < rank p_i, which the 5/3 bound gives.
- **Two nearly equivalent blocks at distance ε_n → 0:** the selection may pick a diagonal copy, then a near-complement. This is consistent, since Theorem A claims nothing about off-diagonal corners.
- **Sizes over many scales:** smaller pieces go first. The accounting uses only ψ and never the scales.

#### Problems found (all minor)

1. **1726–1729.** The coarea lemma must be applied to S_m^{1/2} on [√(κ/1024), √(κ/512)], which the text does not say. It then yields the half-open cut 1_{[0,θ)}(S_m), not 1_{[0,θ]}. These differ if θ is an eigenvalue. *Repair:* write [0,θ); since η < κ/1024, everything after is unchanged.
2. **1603.** The bound (κ'/8)τ(q) is asserted without its reason. *Repair:* Σ_±‖[v^±,q]‖² ≥ 2‖[b,q]‖², since b is the average of v^+ and v^−.
3. **1605.** The cited Theorem 1.9(2) has the right statement and normalization (I checked the published text), but that paper does not prove it and refers to Hastings and Temme et al. *Repair:* cite those, or argue directly. In an eigenbasis of self-adjoint x, the form is that of a symmetric doubly stochastic matrix, so classical Cheeger applies.
4. **1659 against 1773, 1801 and 1852.** w_i is a partial isometry in Step 1 and w_j a unitary in Step 3, and both occur within a few lines. *Repair:* rename one.
5. **1720, 1766, 1777.** These use estimates from inside the proof of Prop. pov:rounding, not its statement. They are correct, but should be a separate lemma.
6. **1938–1948 (just outside my part).** Corollary phy:lifts uses ℓ_n^{−1} ≤ α_n and the O(η_n) edit bound, which appear only in proofs. This is harmless: choosing N_n → ∞ slowly enough needs only the statements.

#### Earlier statements used

- **Theorem pre:repair (563–574):** line 1674, and r_n, α_n at 1651.
- **Lemma pre:coarea, first case (432–449):** line 1726.
- **Araki–Yamagami, eq. pre:absolute-value (424):** line 1719.
- **Eq. source-p3 and the singular-value estimate (1272–1292):** lines 1720 and 1777.
- **Prop. phy:summary (1472–1496):** line 1743.
- **E(P_i) ≤ 4E(V_i) (1460–1466):** line 1766.
- **External:** quantum Cheeger inequality, line 1605.

Spectral gap in the ultraproduct enters only through Theorem pre:repair.

#### Not verified

- The earlier results are taken as stated. I did go through their proofs. I re-derived the main steps of pre:repair, phy:resolvents and phy:covariance. I checked only key lines of pov:selection and pov:rounding. I found no error, but this does not replace the other referee.
- I did not run the whole construction numerically; the logarithmic scales make that meaningless at small size.
- I did not check Theorem B's proof beyond the interface in item 6.

#### Weakest point

- **Inside the section:** the transfer of minimality from p_i to subprojections of P_i (1841–1869). It needs three things at once: rank f_i < 2 rank p_i, the weighted bound Στ(S_{i−1}²Q_i) = O(η), and ΣE(V_i) = O(η²) with no dependence on the number of blocks. All three hold as used.
- **For the whole theorem:** the load is on two earlier results. Theorem pre:repair needs one α_n for all projections, however small. Prop. phy:summary needs bounds free of the number of projections. An error in Theorem A would most likely be there.

## Report on part 3

**I could not break this part. Both sections are correct as written, taking the statements before line 1905 as given.** The defects are small and all in the presentation; repairs are below. Theorem B does follow from Theorem A, and it covers every homomorphism of a discrete property (T) group.

#### Verdicts
- **"Scalar diagonal estimates and reconstruction" (1905–2420): correct.** One optional repair, item 1 under Problems.
- **"Deducing the main results" (2422–2452): correct for Theorem B.** The two corollaries also rest on Theorems 1.2 and 1.3 of arXiv 2609.27795. I read those and their hypotheses match, but I did not fully referee that paper.

#### Corollary `phy:lifts` (1922–1976)
- **1939–1942, N_n ≤ ℓ_n:** holds, since ℓ_n^{-1} ≤ α_n ≤ η_n^4 (lines 1615, 1656).
- **1944–1949:** ‖Q−T‖_{∞→2} ≤ (2h)^{-1} Σ‖u^±−u‖_2 = O(η^{1/2}). Telescoping then gives O(η^{1/4}).
- **1950–1953:** Q_n commutes with left and right multiplication by D_n because the edited unitaries commute exactly with the e_i. Laziness gives Q_n ≥ 0, so the corner error is at most (1−κ²/2^28)^{N_n}, uniformly over blocks.
- **1960–1971:** the sign identity is exact. The maximizing signs form one element of D, so D'∩M = [B_n].
- **1972–1975:** errors in different corners are orthogonal, so the total is at most σ‖x‖_2 for any number of blocks. This gives E_C = E_D on D'∩M, D ⊂ C and D'∩C = D.

#### Theorem `cp:rounding` (1983–2420)
- **2002–2015:** δ_n → 0 by Lemma `pre:transfer`. ρ_n is chosen after F_n, δ_n and σ_n, so the order is right.
- **2032–2051, fourth moment:** re-derived, including the case m_i = M (apply the argument to v*) and the case λ² ≤ σ (trivial).
- **2053–2089:** the clipping bound, ⟨v,v_R⟩ ≥ M/2 and the constant Mρ^6/32 are all correct. Negative λ, including λ near −1, is covered.
- **2091–2118, matching:**
  - Matched pairs use disjoint blocks, so the summed matrix is a contraction and its defects are orthogonal.
  - Removed trace is at most 64δ²/ρ^6 ≤ 64ρ².
  - Maximality leaves no bad edge between retained blocks.
- **2122–2144:** t ≥ (1−O(ρ))M and ‖v−u‖² ≤ Tr|v|⁴ − 2M + t = O(ρ)M.
- **2146–2183:** the Kraus identity, seminorm property, product rule and (I−F)² ≤ 2(I−F) all check.
- **2185–2224, uniqueness of the high direction:** correct. The omitted term Tr(v*w) is 0.
- **2240–2268, transitivity:** correct, and errors do not build up along chains. The product has error O(√ρ), but the dichotomy pushes the eigenvalue back into [1−ρ,1] with the same ρ.
- **2272–2293, cocycle problem:** absent. All units are W_ij = U_iU_j* through one least-rank block o, so they are exact matrix units. Every block is directly related to o, so t_K/m_i = 1−O(ρ) for any class size.
- **2295–2341, error addition:** F and G both preserve every rectangle e_iMe_j, so the 2→2 norm of F−G is a maximum over rectangles, not a sum. It is O(√ρ) for any number of blocks.
- **2343–2388:**
  - A_n is an honest unital *-subalgebra containing D_n.
  - The formula for E_{A_n} is right.
  - The final bound O(√ρ_n) + √(2τ(1−p_n)) + √τ(1−q_n) is right.
- **2391–2393:** equality of the two expectations gives both inclusions at once.
- **2395–2419, centers:** correct.

#### Your test examples
| Example | Result |
|---|---|
| Trivial tuple, rank-one blocks | One class, A_n = M_d |
| Irreducible tuple | A_n = scalars, up to the small corner |
| Inequivalent blocks, sizes 2–7 | All separate, error equal to the spectral tail |
| Multiplicities 5+2+1 | Three classes, error 0.020 at N=20, not growing with multiplicity |
| Ranks 300, 301, 302 | High eigenvalue 0.95–0.98; polar bound and transitivity hold |
| Two nearly equivalent blocks | N=20 gives one class; N=60 and 200 give a bad edge; N=1000 gives two classes |

- The last row shows why N_n ≤ ℓ_n matters. The proof respects it, and A_n need not be the exact commutant of the lifted matrices.
- A chain of related blocks with ranks drifting from m to 2m is impossible, by transitivity plus the rank comparison.

#### Problems found (none fatal)
1. **1937–1948:** the corollary uses η_n, α_n and the O(η_n) edit bound from inside earlier proofs, not from the statements.
   - *Repair:* put ε_n = ‖Q_n−T_n‖_{∞→2}, which tends to 0 by (`phy:vanishing-corner`). Take N_n = max(1, min(ℓ_n, ⌊ε_n^{-1/2}⌋)), or ℓ_n if ε_n = 0.
   - Then N_n → ∞ and N_nε_n → 0, so Theorem B needs only the statement of Theorem A, with any uniform gap.
2. **189–191 and 2424–2428:** the step from property (T) to spectral gap is only cited. A proof is below.
3. **323–324:** the text starts from unitary matrices without saying that unitaries of M lift to them. This is standard, by completing polar parts.
4. **2192:** should say that Tr(v*w) = 0 was used.
5. **186 and 2426:** Theorem B says "subalgebras". The proof gives unital *-subalgebras, which is what you need.

#### Earlier results used
- **Theorem `phy:decomposition`:** exact commutation, vanishing edit, uniform gap on every nonzero block. Used at 1923 and 1952.
- **Proposition `pre:expectation`:** powers k_n ≤ ℓ_n tending to infinity induce E_C. Used at 1943. Coordinate expectations are used at 2391.
- **Lemma `pre:transfer`:** used at 2002, with both uniform bounds satisfied.
- **From inside proofs:** lines 1615, 1653–1656 and 1892–1894, all removable by repair 1.
- **External, for the corollaries only:** Theorems 1.2 and 1.3 of 2609.27795. Both assume H and G Kazhdan, H infranormal and a positive centralizer answer; 1.3 also assumes H is not normal. Theorem 1.2 allows any homomorphism. There is no circularity.

#### Does Theorem B cover every homomorphism of a property (T) group?
**Yes.** Let Γ be discrete with (T), and π: Γ → U(M) any homomorphism.
- Γ is finitely generated. A finite generating set S with h elements has a constant ε > 0 such that max_S‖σ(s)ξ−ξ‖ ≥ ε‖ξ‖ for every unitary representation σ without invariant vectors.
- Apply this to conjugation by π(g) on L²(M), which is a genuine representation.
- For x in M, the projection onto invariant vectors is the least-norm point of the closed convex hull of the orbit. It is bounded in operator norm, so it lies in C = π(Γ)'∩M. By density the invariant vectors are exactly L²(C).
- Hence (1/4h)Σ‖[π(s),x]‖² ≥ (ε²/4h)‖x−E_C(x)‖². Take κ = min(ε²/4h, 1/2).

Trace values, injectivity, an ambient group and d_n → ∞ are never used. The paper takes ω on ℕ, and Proposition `pre:expectation` uses that. Another index set would need a countably incomplete ultrafilter.

#### Not verified
- The proofs in lines 413–1904, including Theorem A. I read them only for the constants above.
- The correction proposition in 2609.27795 (its section 3) and the full no-drift proof.
- Theorem E of Kun–Thom. I checked infranormality of the example by hand; property (T) for EL_3 over finitely generated rings is from memory.

#### Weakest point
The reconstruction depends on two exact inputs from Theorem A: the edited unitaries commute exactly with the block projections, and the gap is uniform over all blocks. Exact commutation is what turns the error into a maximum over rectangles, and the uniform gap is what makes σ_n → 0. If either held only approximately or on average, this argument would fail as the number of blocks grows. The risk for Theorem B therefore lies in Theorem A, not in lines 1905 to the end.
