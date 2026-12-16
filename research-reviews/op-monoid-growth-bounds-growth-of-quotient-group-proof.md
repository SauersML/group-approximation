VERDICT: correct
REVIEWER: growth-ref-1
PROVER: op-fluids

sha256 of the files read:

- e77a97acee41676caf62473a2b5129e29ec615634dc6e7ed4c025788a1ac1e62  op-monoid-growth-bounds-growth-of-quotient-group.md (claim)
- 1adbae955507ca613947dc7f87e96f91d2418a8376de6755988d2325d6d611cb  op-monoid-growth-bounds-growth-of-quotient-group-proof.md (proof)

Last round: I compared these versions with the ones I had reviewed in full; the changes are the title, the existence of `λ` in the proof of consequence 1, and the section on the literature, and their mathematics is right (the new references were not looked up).

The statement and both consequences are proved, with the constants as given. No required corrections. The quotations from the literature were not checked. No computation was used.

## What I checked, step by step

### The main statement

- Choice of `r`. If `|B_{r+1}| ≥ (1+1/n)|B_r|` for all `0 ≤ r < R`, multiplying from `|B_0| = 1` gives `|B_R| ≥ (1+1/n)^R`, against the strict assumption. So some `r < R` has `|B_{r+1}| − |B_r| < |B_r|/n`. All sets are finite because `A` is finite.
- One letter `x ∈ A`. `E = B_r` and `Ex` both lie in `B_{r+1}`, so `Ex ∖ E ⊆ B_{r+1} ∖ B_r` and `|Ex ∖ E| < |E|/n`. `E` and `Ex` are finite of equal size, so `|E ∖ Ex| = |Ex ∖ E|`.
- One letter `x^{-1}`. `(E ∖ Ex^{-1})x = Ex ∖ E`, so the same bound holds. This is where a one-sided estimate becomes two-sided, and it is right.
- A word `h = y_1…y_m`, `m ≤ n`. With `h_i = y_i…y_m`: `h_1 = h`, `h_{m+1} = 1`, `h_i = y_ih_{i+1}`. An element of `E = Eh_{m+1}` outside `Eh = Eh_1` lies, for some `i`, in `Eh_{i+1}` and not in `Eh_i`. Right multiplication by `h_{i+1}^{-1}` turns `Eh_{i+1} ∖ Eh_i` into `E ∖ Ey_i`. The side of the multiplication is correct. Summing gives `|E ∖ Eh| < m|E|/n ≤ |E|`, strict because each term is strict and `m ≥ 1`.
- So there are `e, e' ∈ E` with `e = e'h`, that is `h = e'^{-1}e ∈ E^{-1}E`. `h = 1` is in `E^{-1}E` because `E` is not empty. The ball of radius `n` has at most `|E|^2 ≤ γ_S(R)^2` elements, as `r < R`.
- The proof uses only that `S` lies in the group `G` and that `A` generates `G`. No Ore condition is needed. `G = S^{-1}S` comes out when `γ_S` is subexponential, since then some `R` works for every `n`.

### Consequence 1

- `(1+1/n)^n ≥ 2` by Bernoulli, so `(1+1/n)^{n^2} ≥ 2^n`, and `γ_S(n^2) < 2^n` implies the hypothesis with `R = n^2`.
- Exponential growth of `G` gives `γ_G(n) ≥ e^{λn}` for all `n ≥ 1` with one `λ > 0`: `γ_G` is submultiplicative, so `γ_G(n)^{1/n}` is at least its limit, which is larger than 1.
- For each `n`: `γ_S(n^2) ≥ 2^n`, or `γ_S(n^2) ≥ γ_G(n)^{1/2} ≥ e^{λn/2}`. So `c' = min(log 2, λ/2)` works. For general `m`, `γ_S(m) ≥ γ_S(⌊√m⌋^2) ≥ e^{c'⌊√m⌋}`, and `⌊√m⌋ ≥ √m/2` for `m ≥ 1`. So the claim holds with `c = c'/2`, even for all `n ≥ 1`.
- If `log γ_S(n) = o(√n)`, then `log γ_S(n^2) = o(n)`, which is below `n log 2` for large `n`; then `log γ_G(n) ≤ 2 log γ_S(n^2) = o(n)`.

### Consequence 2

- `log γ_S(R) = O(R^β)` gives one `K ≥ 1` for all `R ≥ 1`, since each `γ_S(R)` is finite and `R^β ≥ 1`.
- `log(1+x) ≥ x/2` on `(0,1]`: concave, equality at 0, and `log 2 > 1/2` at 1.
- `KR^β < R/(2n)` gives `log γ_S(R) < R/(2n) ≤ R log(1+1/n)`, which is the hypothesis. It is equivalent to `R^{1−β} > 2Kn`, because `0 < β < 1`.
- With `X = (2Kn)^{1/(1−β)} ≥ 1` the smallest such integer is `⌊X⌋ + 1 ≤ X + 1 ≤ 2X`. So `log γ_G(n) ≤ 2K(2X)^β = O(n^{β/(1−β)})`. The constant depends on `K` and `β` only.

### The other sentences of the claim file

- "Applies to every finitely generated cancellative semigroup of subexponential growth": such a semigroup satisfies `Ss ∩ St ≠ ∅` (otherwise `s, t` are free; if `wv = v` in a cancellative semigroup, then `w` is an identity, and the case of an empty rest word is settled as for monoids). So it embeds in `G = S^{-1}S`. Adding 1 changes `γ_S` by at most 1.
- "Consequence 1 is a lower bound for all monoids as in op-subexp-…": yes, there `G` has exponential growth.
- "Would give a group of intermediate growth": for `β < 1/2` the exponent `β/(1−β)` is less than 1, so `G` is subexponential, and `γ_G ≥ γ_S` is superpolynomial. Correct.

## Required corrections

None.

## Optional remarks

- Consequence 1, proof: say why one `λ` serves all `n ≥ 1` (submultiplicativity).
- Consequence 2 says something only for `β < 1/2`; for `β ≥ 1/2` the bound is no better than the trivial `log γ_G(n) = O(n)`. One clause would help the reader.
- "For all large `n`" in consequence 1 can be replaced by "for all `n ≥ 1`".

## Not checked

The statement quoted from arXiv:1111.0512, the content of Problem 6 of arXiv:2611.16279v1, and the claim that no printed proof was found.
