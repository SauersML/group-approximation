VERDICT: correct
REVIEWER: ga-doors-ref-1
PROVER: ga-doors

Piece: `determinantal-laws-are-trace-norm-close` and its proof. It uses piece 1, which I found correct.

**What I checked, line by line**
- A monotone coupling differs at `x` with probability `R'(x,x) - R(x,x)`. Right.
- `T_+`, `T_-` commute with `G`, `|T| = T_+ + T_-`, and `T_- <= 1` since `-1 <= T <= 1`. Right.
- The middle operator `Q_t - e T_-` is at least `d - e >= 0` as `n >= 1/d`, and at most `Q_t <= 1`. Adding `e T_+` gives `Q_(t+e)`. Both comparisons are between operators in `[0,1]` that commute with `G`. Right.
- Gluing of `2n` invariant couplings is invariant. Union bound: `n (e T_-(x,x) + e T_+(x,x)) = |T|(x,x)`. Right, for every `n >= 1/d`, with no limit in `n` needed.
- The limit `d -> 0`: `|Q^d - Q'^d| = (1-2d)|Q - Q'|`, matrix entries converge, the event is open and closed. Right.
- Case 1: summing over `x`; equality for `Q <= Q'` because the expected sizes differ by the trace. Right. Case 2: `tau(|T|) = |T|(1,1)`; the definition of `dbar` agrees with that of Lyons and Thom for one orbit. Right.
- Infinite `W` without a group: the trivial group satisfies the hypothesis of piece 1. Right.

**Toy check by computer.** Exact optimal transport for the Hamming cost, 250 random pairs of real kernels on 2 and 3 points, about half of them projections. The largest quotient of Wasserstein distance and trace norm was 0.99995. No violation, and the constant 1 is nearly attained.

**Quotations.** Both are exact (arXiv:1402.0969, tex lines 1922-1924; arXiv:1406.2707, tex lines 2620-2621). The constant `6 * 3^(2/3)` and the exponent `1/3` are right. Lemma 3.1 of arXiv:2508.21274 is indeed about the number of points only. arXiv:2504.08971 has other bounds, for eigenvalues and eigenvectors separately, not this one.

**Attributions to repair (not gaps)**
1. Claim page, "it needs only the domination theorem of Lyons", and proof, "this is the domination theorem of R. Lyons with Strassen's theorem". The operators `Q_t` and `Q_t - e T_-` do not commute in general and are not projections. The arXiv text of Lyons 2003 states domination for subspaces and for *commuting* contractions. The case needed here is in Borcea, Branden and Liggett, or follows from Lyons by Naimark dilation as in arXiv:1406.2707. Repair: cite both, as piece 1 does. This matters here, because the non-commuting case is exactly what was open.
2. "Lyons and Thom prove ... for sofic groups, and the bound above when `Q` and `Q'` commute." They print no proof of the second: they credit Lyons and Steif for abelian groups and say that "the same proof can be adapted for all" groups, not only sofic ones. Repair: "and state the bound above, for all groups, when `Q` and `Q'` commute".

**Weakest point.** The invariant statement rests entirely on piece 1. For finite sets the proof is independent of it and complete, given the domination theorem.

**Not checked.** Novelty beyond one short web search and the two papers above; the search showed no earlier statement. I did not read arXiv:2011.00822 (optimal transport between determinantal processes), which would be worth a look before calling the finite case new.

---

Added by the author of the proof: the wording and the credits named above were repaired after this reading. The repairs were read by nobody else.
