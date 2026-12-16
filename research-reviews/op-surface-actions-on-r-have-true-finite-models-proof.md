VERDICT: correct
REVIEWER: raction-referee-1
PROVER: op-dynamics

SHA-256 as read: statement `81ae6df502d9d2b26a3cfeb5ca946df8e5daaf0079d36fe48aea722f5086d393`, proof `f471843daec2193d7290a3c0d46d6aa18fe78549bbcef3bd53ac09ceaba1fa86`. All by hand, no script. The two stability theorems were taken as given.

## Derived independently

**Item 1.** On `K_1 ∩ K_m ∩ {k >= m}`, which is in `ω`, `e_k <= 1/m`; so `e_k -> 0`. The stability theorem normalises by the small dimension, as used. `||x ⊕ 0||_2` in `M_(d_k)` is at most `||x||_2` in `M_(n_k)`, so `j` is well defined; since `n_k/d_k -> 1`, it is trace-preserving and unital. The bound `e_k + 2||1-p_k||_2` is right.

**Item 2.** If `a_n -> a` boundedly and `E(a) = 0`, then `a_n - E(a_n)` is a finite sum over `H_i \ C`, has norm at most `2||a||`, and tends to `a`. Trace 0 suffices for freeness over `B = M ⋊ C`, because `b a_1` is again centred for `b` in `B`. The step over `M` is the case `C = 1`. Non-factors cause no trouble: `M ⋊ Z` is injective with separable predual, hence hyperfinite, embeddable and finitely generated, as the cited proof needs.

**Item 3.** The entries `E(u_(t_i)^* a u_(t_j))` give a trace-preserving homomorphism. Correct for general `G`; the examples need a line (below).

**Small cases.** `M = C` says that finite-dimensional characters tend to the regular one. `Z/2` swapping `C^2` and `Z` acting by an irrational rotation agree with the statement. No counterexample found.

**Text.** "In words" is right. The MD sentence is right: multiplying a finite model by a large finite quotient of `G` gives `x u_g` trace 0 for `g ≠ 1`, so MD implies item 1 for abelian `M`. The comparison with the third claim is fair: its item 1 excludes covariant models too.

## Sources opened

- Brown–Dykema–Jung: Corollary 4.5 is as quoted, but Section 4 assumes `B` *unitally* embedded. All uses here are unital.
- Gao: Example 4.3 says that `N ⋊ F` is QWEP for `N` hyperfinite, `F` free. Remark 3.1 is the finite-index embedding; Remark 3.2 is its version for co-amenable subgroups.
- Chakraborty–Flores, arXiv 2609.40246, Proposition 3.3: crossed products of hyperfinite algebras by treeable relations are embeddable.
- Goldbring–Seward–Tucker-Drob, arXiv 2507.03195: limit groups have MD (Theorem 4.4); surface groups are treeable.
- Bowen–Tucker-Drob, arXiv 1105.0648, says that surface groups have MD. I could not confirm condition 1 of its Theorem 1.4 for a free kernel of infinite rank.
- Zeng, arXiv 2610.03424: searched for surface groups, none found. The MathOverflow answer it cites (question 31278) could not be opened.

None has the main statement.

## (a) Errors in statement or proof

No false step. One omission: nothing shows that the orbifold groups satisfy the hypotheses of item 3. Add before ∎:

> *The orbifold groups.* A group `G` in `two-orbifold-groups-are-flexibly-hs-stable` acts properly and cocompactly on the hyperbolic plane, so it is finitely presented. It is linear, so by Selberg's lemma it has a torsion-free subgroup of finite index, whose orientation-preserving part is the group of a closed orientable surface of genus at least 2. That theorem is stated for sequences of maps on `G`. It implies the form with `e` and `D`: otherwise, for some `e`, there are tuples `A_k` with relator defects tending to 0 and no representation as required. Choose a word `w_x` for each `x` in `G`, with `w_(s_i) = s_i`, and apply the theorem to `f_k(x) = w_x(A_k)`.

Add `two-orbifold-groups-are-flexibly-hs-stable` to `requires`.

## (b) Sentences to change

1. "The stability theorem used in item 2 has a written proof that was" →
   > The stability theorems used in item 2 and for the examples in item 3 have written proofs that were
2. Proof, "`B` is a hyperfinite subalgebra of both" →
   > `B` is a hyperfinite unital subalgebra of both
3. After "surface groups have property MD" insert
   > (they are limit groups; https://arxiv.org/abs/2507.03195, Theorem 4.4)
4. Credit is incomplete. Add:
   > The embeddability in item 2 is implicit in earlier work: `G` has a free normal subgroup with quotient `Z`, so Gao's Example 4.3 and Remark 3.2 give it; so does Proposition 3.3 of Chakraborty and Flores, https://arxiv.org/abs/2609.40246, since surface groups are treeable. The finite-index step is Gao's Remark 3.1.

## Weakest point

The new content rests on the unrefereed stability theorem.

## Queries (shortened)

Crossed product of R by surface group, embeddable, QWEP; matricially approximable actions on R, flexible stability; property MD surface groups; Bowen Tucker-Drob co-induction; surface group actions on R, covariant matrix models; groups with every R ⋊ G QWEP (stopped by a usage limit, not repeated); 2026 flexible Hilbert-Schmidt stability, actions on R; embeddable R ⋊ G, surface, limit or treeable groups.
