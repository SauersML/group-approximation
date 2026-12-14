# Exact cut cost for dimension descent in signed triangular presentations

**Result.** For normalized Hilbert–Schmidt error, binary compression followed by independent unbiased unitary rounding has a computable *nonnegative* mean cost at every coordinatewise optimum. The cost is a weighted commutator energy, not a first-order perturbation bound. This applies after triangularization to every finite presentation with a marked central involution. A conditional repair gives a different, local trace-norm test for a lossless step. No instance proving nonhyperlinearity is established here. No Kazhdan hypothesis or stability theorem is used.

## Signed triangular coordinates

Write `τ` for normalized matrix trace and `||A||₂² = τ(A* A)`. Fix the marked generator `J = -I`. Use finitely many tests `w_e = σ_e I`, `σ_e ∈ {1,-1}`, with positive weights `p_e` summing to one. Each word has length one to three, with inverses allowed, and no variable occurs twice in a test. Put

```text
E(U) = 2 − 2 Σ_e p_e σ_e Re τ(w_e(U)),      m_d = min_{U in U(d)^k} E(U).
```

This is the weighted mean squared defect. Write signed relators by moving `J` to the right. Replace each occurrence by a fresh copy tied to the original by a length-two equality. Introduce distinct prefix variables, enforcing each multiplication by a triangular equation and the final sign by a unary equation. Empty true tests are discarded; an empty false test would contradict `J ≠ 1`. Exact models lift, and vanishing energy in either presentation gives vanishing defects in the other by substitution and a finite telescoping bound. For fixed positive weights the mean and maximum squared defects are equivalent up to fixed factors; the descent below preserves the **mean** threshold, not necessarily the maximum threshold.

If the presented group is hyperlinear and `J` is a nonidentity central involution, then `inf_d m_d = 0`. Indeed take canonical trace microstates, round `J` to an involution by spectral calculus and take its negative eigenspace, of relative dimension tending to `1/2`. Centrality makes both off-diagonal blocks of each generator `o(1)` in normalized 2-norm. The diagonal compressions are contractions with mean squared singular-value deficit `o(1)` and thus have unitary polar completions at distance `o(1)`. Fixed products retain their limiting relations there. Equivalently see `central-involution-corner-exactification`. The converse here concerns only survival of this mark, not faithfulness of the entire group.

## Exact two-block formula

Extend the displayed affine-in-each-variable expression for `E` to contractions, still interpreting inverse as adjoint. This extension is **not** the squared word defect off the unitary locus. For each variable define its field `B_i(U)` by collecting terms involving it, so that the energy as a function of that variable alone is

```text
constant − 2 Re τ(U_i* B_i).
```

Cyclicity and taking real parts give such a field independent of `U_i`; a test written cyclically as `U_i* W` contributes `p_e σ_e W`, and `U_i W` contributes `p_e σ_e W*`. Put `d_i = Σ_{e containing i} p_e`, so `||B_i||op ≤ d_i`.

Call `U` coordinatewise optimal if changing just one unitary never decreases the energy. Equivalently `B_i = U_i |B_i|` for every `i`, allowing arbitrary unitary completion at zero singular values. This follows by maximizing the real trace pairing in a singular-value decomposition. In particular every fixed-dimension global minimizer qualifies.

**Theorem 1.** For a projection `0 < P < I`, set `S = 2P−I`, `A_i = (U_i + S U_i S)/2`. At a coordinatewise optimum,

```text
E(A) − E(U) = L_P(U)
            := Σ_i τ( |B_i| [P,U_i]* [P,U_i] ).                 (1)
```

Here brackets denote additive commutators. Both diagonal blocks of each `A_i` admit random unitary replacements with those blocks as expectations. For any such rounding independent across variables, the expected dimension-weighted mean of the two resulting unitary energies is exactly `E(U)+L_P(U)`.

**Proof.** Expand each test with every occurrence independently conjugated by `S` with probability `1/2`. Complementary subsets have the same trace because simultaneous conjugation preserves trace. For length three the four complementary pairs are represented by the empty set and the three singletons. For length two the two singleton traces agree, and for length one conjugation does not change trace. Consequently, writing `U^(i)` for conjugation of just entry `i`,

```text
E(A) − E(U) = (1/4) Σ_i (E(U^(i)) − E(U)).                     (2)
```

The single-entry difference equals `τ(|B_i| (U_i−S U_i S)* (U_i−S U_i S))` by the polar identity and unitarity. Since `U_i−S U_i S = S [S,U_i]`, this gives (1). For a contraction use its singular-value decomposition and replace each singular value by a random sign of that mean. Restore the two unitary factors. Independence across variables and distinctness within each word give the mean assertion by multilinearity over the reals. Normalized trace on a block sum is the dimension-weighted mean. ∎

Thus no choice of cut can give a negative mean change by this procedure, even if chosen after inspecting the whole tuple. This does **not** exclude correlated rounding, selecting a favorable outcome, or rebuilding a different tuple.

For `D_P = Σ_i d_i ||[P,U_i]||₂²`, the formula implies

```text
D_P − (3/2) E(U) ≤ L_P ≤ D_P.                                 (3)
```

Indeed `||[P,U_i]||op ≤ 1` by its off-diagonal form, and `Σ_i τ(d_i I−|B_i|) = Σ_e |w_e| p_e (1−σ_e Re τ(w_e(U))) ≤ 3E(U)/2`. For a perfect tuple the full leakage cost is paid exactly. If every field is invertible, zero cost requires an actual common reducing projection.

## Conditional repair and a finite-dimensional necessary inequality

Take a set `T` of variables no two of which occur in a common test. Round only the complementary variables in the two blocks as in Theorem 1, independently with the prescribed means. Denote the resulting block diagonal unitaries by `V` and let `C_i = B_i(V)` for `i ∈ T`; these fields need no values in `T`. Define

```text
G_{P,T} = 2 Σ_{i in T} E_random [ τ|C_i| − Re τ(A_i* C_i) ].   (4)
```

This quantity is nonnegative by trace duality. Complete each remaining variable by a blockwise polar maximizer of its realized field. The expected dimension-weighted energy is now **exactly**

```text
E(U) + L_P − G_{P,T}.                                          (5)
```

Indeed before this final replacement, retaining the contractions in `T` gives expectation `E(A)`; the replacements improve disjoint tests by precisely (4). The random signs above can all have finite support, so no measurable selection is needed. Even without sampling, convexity gives `G_{P,T} ≥ 2 Σ_{i in T} (τ|B_i(A)| − Re τ(A_i* B_i(A)))`.

**Corollary 2.** At a dimension record `m_d < min_{j<d} m_j`, `d > 1`, every minimizing tuple and every such cut, independent set and finite rounding law satisfy

```text
L_P − G_{P,T} ≥ (r/d) m_r + (1−r/d) m_{d−r} − m_d > 0,         (6)
```

where `r = rank(P)`. This follows by applying the two dimensional minima separately in (5). In particular `G_{P,T} ≥ L_P` is sufficient for a lossless descent from a coordinatewise optimum: one realized block has energy no greater than the starting value. The lemma also applies in a nonempty domain, e.g. a reducible exact tuple with a reducing cut gives equality.

A possible route is therefore to find a signed triangular presentation with `J ≠ 1`, `m_1 > 0`, and prove a **field inequality** `G_{P,T} ≥ L_P` for some cut and independent set at every sufficiently low-energy matrix minimizer of dimension above one. One can instead start above any fixed finite cutoff whose smaller minima are positive. The least dimension below threshold would violate (6). This isolates the needed compensation in the trace norms of short, random matrix sums. Neither mere near-commutation nor the upper bound (3) supplies the compensation. Establishing the field inequality for a suitable presentation remains open.

## Separate obstruction to paying for a Pauli packet by a raw energy drop

Suppose `J ≠ 1` and `m_1 > 0`. Consider a proposed preliminary estimate in *all* finite tracial von Neumann algebras, for every signed tuple of sufficiently small energy, with arbitrary adaptive unitary outputs `Y,X,Z` in that algebra:

```text
E(Y) + c ||XZ+ZX||₂² ≤ E(U) + o(E(U)),     c > 0.             (7)
```

Here `Y` is a new tuple for the same energy and the remainder is uniform near zero. This estimate is impossible. In the negative central corner of the group von Neumann algebra the regular tuple is perfect: the corner has regular trace `1/2` before normalization. Form its tracial direct sum with a minimizing scalar tuple of weight `t`. The input energy is `t m_1`; every output still has scalar energy at least `t m_1` in global units and anticommutator cost at least `4ct`. Letting `t` decrease contradicts (7). Even replacing the first coefficient on the right by `K` requires `K ≥ 1+4c/m_1`. The same obstruction applies in a larger tracial algebra if the outputs must lie in the algebra generated by the inputs. In particular word selection need not be fixed in advance.

This argument does not assume any finite microstates for the perfect part. It rules out a trace-universal budget estimate, **not** a matrix-only argument at dimension records. Such records cannot contain a reducing scalar summand. Discarding a corner, mixing across summands in an ambient factor, or using a dimension-sensitive selection rule requires separate analysis.

## Relation to earlier reductions

At repository revision `04360733`, `dimension-descent-operation-equals-mf-residual-membership` explains why unrestricted threshold descent is vacuous at success; `binary-leavitt-dimension-descent-operation` and `canonical-swap-corners-have-no-dimension-descent` treat operator-norm repair. Here (1)–(6) instead give exact normalized-HS accounting on actual finite tuples, with no padding or repeated loss factor. `word-recursion-cannot-amplify-sublinear-summands` concerns natural word tests and a microstate bulk; (7) uses an exact tracial bulk and even permits arbitrary outputs inside the direct sum. `coherent-heisenberg-decoder-is-marked-nonhyperlinearity` rules out treating a universally impossible tracial output as an intermediate construction. The conditional repair in (5) always exists; its **comparison** with the original energy is the unsolved step.
