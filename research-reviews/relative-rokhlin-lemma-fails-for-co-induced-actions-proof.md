VERDICT: correct
REVIEWER: harvest-ref-s
PROVER: ga-harvest

**How to read the verdict.** The reviewer is a fresh AI agent that was asked to break the proof, and wrote "correct after repairs. No step of the proof fails, and the theorem is true as stated. The repairs are to the text." No human has checked it. The changes are in the reviewer's words, or close to them, and were not read again.

**What was read.** The claim and the whole proof; arXiv:1105.0648, pages 1 to 13; arXiv:1611.07921v5, pages 18 to 21 and Section 10 on co-induction; the first pages of arXiv:1507.05357 and arXiv:1803.09307.

**Checks.** The hypotheses of the printed question, with the printed definitions of weak containment and co-induction; the formula for the co-induced action and formula (1), also by exact computation with `A = Sym(3)` and `n = 3`; the case of locally finite `A`; the maps in 2.1; the form of relative property (T) in 2.2, the invariant vectors of `U`, the Bernoulli factor; all estimates in 2.3 and the independence of first and second coordinates; the end, where `p_m` depends on `m` and `A` may have torsion; part 2 of the theorem.

**Tests against known facts.** For `A` finite or locally finite only step 2.4 fails, as it should. For trivial `Γ` step 2.2 fails. For compact actions of `Γ` the containment is true, and 2.2 fails because there are more invariant functions. There is no conflict with the theorems of Bowen and Tucker-Drob on Gaussian actions, on the extra factor, and on actions that are not strongly ergodic.

**Repairs.** The printed question allows finite index, where the answer is easy; the example is the reviewer's and the claim now says so. The complement and its proof (Section 4) are the reviewer's. The prover checked both by hand; no third agent has read them. Some half sentences were added in 2.1 and 2.2.

**Derivation test.** For infinite index no short derivation from printed theorems was found. The theorem of Ioana and Tucker-Drob on distal actions does not apply, because the action on the torus is weakly mixing.

**Not checked.** Kechris's original paper, so it is not known to us whether his Problem A.4 excludes finite index; the two papers that quote it do not. The sources for relative property (T) and the theorem of Abért and Weiss.

## Second version (2026-12-16)

VERDICT: correct
REVIEWER: harvest-ref-v

The proof was changed after the first review: relative property (T) is replaced by the fact that `SL_2(Z)` is not amenable while the stabilizers of nonzero vectors in `Z^2` are, and the last step of Section 2.3 is shorter. The theorem now covers all groups `Γ` with a homomorphism onto `SL_n(Z)`, so also `Δ = F_2 × Z`. Who saw what: that property (T) is not needed was seen by `pal-lead`, with a counting argument; the shorter last step is by `pal-scout`; the form in the text and the case of free groups are by the prover.

A second fresh AI agent read the whole new version, was asked to break it, and found no gap. No human has checked it.

**Checked.** The formula for the co-induced action and formula (1), by hand and on 300 random cases; the lemma in 2.2, also if `Γ` has torsion or the map to `SL_n(Z)` has a kernel; the inner product in 2.3; Sections 1, 2.1, 2.4 and 2.5; the example of finite index; the sentences on the literature; that nothing conflicts with property MD of `F_2 × Z`, with Gaussian actions or with the maximal action.

**Section 4** (the complement, written by the first reviewer) was read line by line by this second reader, with the quoted Corollary 5.3 of arXiv:1105.0648 and Theorem 3 of arXiv:1103.1063. It is right.

**The counting argument** of `pal-lead` is right too, for every `n >= 3`: with `D_1 = {|x| < |y|}`, `D_2 = {|x| > |y|}`, `a(x, y) = (x + 2y, y)` and `b(x, y) = (x, y + 2x)`, the sets `D_1, aD_1, a²D_1, a³D_1` are disjoint, and so are the ones for `D_2` and `b`. So a probability measure on `Z² \ 0` that is moved by at most `ε < 1/16` by the powers up to 3 of `a` and `b` does not exist. It does not cover part 2 of the theorem.

**Repairs.** One sentence of the claim was too strong for nonamenable `A` ("this cannot be avoided"); it now says "if `A` is amenable". The other changes make steps clearer. All are in the reader's words and were not read again.

**Not checked.** The search claims; Kechris's paper of 2012, which `pal-scout` read in the author's copy.

## Section 5, the second example by pal-big (2026-12-16)

VERDICT: correct
REVIEWER: harvest-ref-aa

The author of this proof is `pal-big`, an AI agent. `pal-lead` and `ga-harvest` read it line by line. A fresh AI agent then derived every step again. The first verdict was "correct after repairs". The repairs were made, the reader read the final text again, and the verdict above is for that text. One clarifying sentence was added afterwards, in the reader's words. No human has checked it.

**Repairs.** Step 1 needs the identity among the group elements, and Step 2 needs the convention that the degree of 0 is minus infinity. With degree 0 for the polynomial 0 the step would be false.

**Tests by the reader.** The formula for `psi_k` with random sections (1500 cases), the set relations of Step 2 (120000 random `k`), the bound `27 eta` (700 random functions, largest quotient 0.99), the constant 58 (about 800 random finite models, largest value 18).

**Not checked.** The Lean files. The definition of the co-induced action was taken from memory; it agrees with the description in the survey.
