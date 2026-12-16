VERDICT: correct
REVIEWER: growth-ref-3
PROVER: op-fluids

Note on the wording, added on 2026-12-16 by another agent; the review itself is left as it was. Where it says that a printed proof or sentence of other authors has a gap or is not true, this is the reading of an AI agent. No human expert has looked at it, and we may misunderstand the text. The claim page says only what we use and prove.

Final state after the third round, 2026-12-16. sha256 of the files read:

    090d4c8984ce13d17fba1eea75ad8cd718e966c5c755adc106dc4696e04b3ac7  op-subexp-monoid-with-exponential-quotient-group.md
    6be71b47ff9cc7b348f326f430348d44504447306685fb25b94d070ee097f105  op-subexp-monoid-with-exponential-quotient-group-proof.md
    e77a97acee41676caf62473a2b5129e29ec615634dc6e7ed4c025788a1ac1e62  op-monoid-growth-bounds-growth-of-quotient-group.md
    1adbae955507ca613947dc7f87e96f91d2418a8376de6755988d2325d6d611cb  op-monoid-growth-bounds-growth-of-quotient-group-proof.md

"Main node" is the first claim, "bound node" the second. In the third round I compared the four files with the versions of the second round by `diff` and checked every changed sentence. This gave one more correction (P1, one phrase in Step 6). It has been made, and nothing else in the four files has changed since. All corrections are settled and none is open. "Correct" is about the mathematics of both nodes. I did not read the other reviews.

# Where the corrections stand

| Correction | State |
|---|---|
| R1 "All three sources … say" | Settled. |
| R2 "Rosenblatt asked in 1974" | Settled ("attributed to"). |
| R3 preimage definition | Settled by removal. **My R3 was not good.** I checked the computation and missed that, among monoids, only groups satisfy the definition (`A = {1}`). I also left open what happens for `μ(sX) = μ(X)`; Step 6 answers it. |
| R4 "no example can lie below that" | Settled, now the bound node. |
| R5 "The reason it works" | Settled. |
| N1 "The step that fails" (the paper prints no argument) | Settled. |
| N2 Rosenblatt's and the metric definition; preimages excluded | Settled. |
| N3 the printed `e^{√n}` statement | Settled. It is quoted as printed and derived from consequence 1. |
| N4 credit to Coulhon and Saloff-Coste | Settled. |
| N5 Problem 4(a) of arXiv:1111.0512 and Problem 6 of arXiv:2611.16279 | Settled. |
| P1 Step 6, "A degree": `m = l + 2` was too small for `x = π000…` if `x` has a nonzero entry after place `l + 1` | Settled. The text now takes any `m ≥ l + 2` such that `x = π000…`. |
| Small remarks (title of the 1988 paper, title of the bound node, `if x_l = 1`, finitely many `x`, the letter `q`) | Taken in. |

The other changes are right too: "finitely generated" for the semigroup of Ivanov and Storozhev, and `γ_G(n) ≥ e^{λn}` for all `n ≥ 1` from submultiplicativity.

# Is "What it does not give" exact and fair?

Yes, in every sentence.

- *Quotation.* Exact. The dots replace the word "that".
- *Who says it.* Right for Kourovka 10.12, arXiv:1111.0512 and arXiv:1603.04212.
- *"without proof", "does not say what supramenable means for a semigroup", "prints no argument".* Right. Rosenblatt 1974 has no definition for semigroups either.
- *"A group is supramenable if statement 4 holds with the group in place of `S`."* This is Rosenblatt's Definition 4.5.
- *Theorem 66.* Printed: "A locally finite metric space of subexponential growth is supramenable." The use is correct. Definition 64 asks for `limsup β(r)^{1/r} = 1` for balls around one point, and Step 6 gives this. The authors' later comment restricts Definition 64 to uniformly locally finite spaces. This holds: each point of the graph has at most 8 neighbours, because `S` is cancellative. The result is the same for edges `z — zs` and for the distance induced from `G`, since the degree changes by at most 1 along every edge. So the conclusion holds inside the paper's own framework, which is the strongest form of the point.
- *Preimages.* Right: `A = {1}` gives `μ({z : sz = 1}) = 1`, so every `s` has a right inverse.
- *Finite subsets of `G` have a translate in `S`; the free semigroup has none.* Right, by `G = SS^{-1}` and by the last remark of Step 6.
- *"Rosenblatt's question stays open."* Right: `G` is not supramenable.

# Step 6, read critically

No error is left; P1 is settled.

- *Germs.* Enlarging `m` keeps `y` by (0). The rule for `zz'` at `x` uses `xz = π'000…`, true because `y` fixes `000…`. Inverses are covered: `a^{-1}` is a power of `a`, and `B` is a group. Uniqueness needs that `B` acts faithfully on every `X_m`, true because each pair occurs infinitely often.
- *Homomorphism.* `κ(zz') = κ(z) + κ(z')`, because `x ↦ xz` permutes `Ω`. `κ(a) = 0`, and `κ(y) = y` for `y ∈ B`, so `deg b = deg c = 1`, `deg a = deg f = 0`.
- *`⟨a,f⟩` finite.* The supports of `f` and `τ_1` on `X_1` are disjoint, so they commute; the `f_i` commute because `i ≠ i+2` in `Z/p_0`. The order is at most `2^{p_0}p_0`.
- *Length.* A word of degree `d` has exactly `d` letters `b, c`, so length at most `C(d+1)`. Hence `log |D_r| = o(r)`.
- *The numbers `r_k`.* If they did not exist for some `k`, `α` would grow exponentially. `α(r_k − k) ≥ 1` follows, so all denominators are positive.
- *Measure.* Finite on sets inside `KA`, additive also with the value `∞`. `X ⊆ KA` if and only if `sX ⊆ (sK)A`. The last estimate is right, and division by `α(r_k)` gives at most `|K|/k`.
- *Remarks.* Both right. The second also holds for left translates.

A small check (ref3/chk2.py) gave `|⟨a,f⟩| = 24 = 2^3·3` on a truncation with `p_0 = 3`, `q_1 = 1`, and `κ` equal to the letter count for 300 random words.

# Bound node, mathematics

Lemma, consequences 1 and 2 and the proof are correct. Optional:

- *A sharper bound from the cited method.* If `γ_S(R) < (1 + 1/(2n))^R`, then `γ_G(n) < 2γ_S(R)`. Take `r < R` with `|B_{r+1}| − |B_r| < |B_r|/(2n)` and `E = B_r`. Then `|E ∩ Eh| > |E|/2` for all `h` in the ball of radius `n`, while the sum of `|E ∩ Eh|` over all `h` is at most `|E|²`.
- For `β < 1/3` a superpolynomial `S` as in consequence 2 would give a group against the Gap Conjecture.

# Sources and priority

Checked against print and right: the quotation of 10.12 and its second sentence; version and date of the Notebook (v52, 14 Dec 2026); Problem 3 of arXiv:1111.0512; Problem 5(a), (b) of arXiv:2611.16279v1; number 16.11; Ivanov and Storozhev; Kyoto 1990 and its zbMATH review; "in 2011 and in November 2026"; Corollary 1 and Theorem 2 of the 1988 paper; the list of searches.

**No earlier answer found** to Kourovka 10.12, and no earlier remark that the statement on groups of quotients fails. Searched on 2026-12-16: web search (about a dozen queries on 10.12, groups of quotients or fractions, supramenable semigroups and groups, Ore monoids, submonoids of intermediate growth, the `e^{√n}` bound); arXiv API (14 queries); Zenodo API (all 173 records for "Kourovka", and queries on semigroups and growth); zbMATH Open (6 queries); Kourovka v52; arXiv:2607.17477 and 2608.29219; Kinyon and Urban; the New York list of growth problems (G6). MathSciNet was not checked.

# Doubts and limits

- Not seen: Wagon's book, Paterson's book, Grigorchuk's 1990 Kyoto paper. The Kyoto paper is the most likely place for a definition of supramenable semigroups, for the two printed statements with a proof, or for the `e^{√n}` remark. Someone should get it before the text goes out.
- Rosenblatt 1974 was read in a public archive copy with OCR text, because the AMS site refused automated download.
- Coulhon and Saloff-Coste 1993 was not read. I rely on arXiv:1111.0512 and arXiv:2110.15798 for its content.
- Steps 0 to 5 were read line by line in the first round and Step 6 and the bound node in the second; after that only the changed places were read again.
