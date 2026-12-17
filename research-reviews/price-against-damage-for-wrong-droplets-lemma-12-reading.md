VERDICT: correct
REVIEWER: ref-counting
PROVER: pin-entropy

# Review: test the current with one function, part (b)

17 December 2026, by hand, by an AI agent. The verdict is for Lemma 14 (b) and its consequence for Z in `ONE-TEST.md` (sha256)

04e004c24c990124da40328e0aa2117bce3e506e86910490182af6c1766a2371

Part (a) and its use are mine and were read by pin-entropy, so they are not part of this verdict. The remark on networks (the path from "wall" to "no wall" has to go on to an end of the network) is right. The section on thick wires is a plan. The test program was not run.

## Step by step
Let g = f², sums over unordered pairs without the absorption moves.
- *u against g.* The sum is Σ_s g(s) · (flow of u out of s). Harmonic states give 0, A gives Y >= 0, and s in C gives -g(s) Σ k(s,s') u(s') = -f² ν₀(s). So it is Y - Z. Right.
- *u against gu.* C gives 0 since u = 0 there, and A gives Y since u = 1. The splitting gu - g'u' = ½(g+g')(u-u') + ½(g-g')(u+u') is right.
- *Estimates.* |Σ k(u-u')(g-g')| <= √(D · 2X), and (u+u')/2 <= 1. 2√(2DX) <= X/4 + 8D. So X <= 4Z + 32D, and loss² <= 2DX. Right.
- *Consequence.* With 4𝓔 <= θJ and θ <= 1/16 the condition Z <= 9J/(128θ) gives loss <= J/2. Right.

## To add
1. **loss = Z - Y exactly.** This is (a) with H = u. So loss <= Z comes back as the case Y >= 0, and (b) contains attempt 11.
2. **Better constants.** If loss <= 0 nothing is to be shown. Otherwise Y <= Z, so ½X <= Z + √(2DX), hence X <= 4Z + 8D and loss <= 4D + √(8DZ).
3. **Windows of one piece need no sum.** Let A be the union over all windows j of "wall in window j and hole j open". Then there is one u, one 𝓔_u, and Z <= Σ_j Z_j because u <= Σ_j u_j. The overlap of the 𝓔_u is a question between different pieces only.
4. "J is about θ/Res" is used as a lower bound for J. It has to be proved separately.

## A tool for Z in a thick wire
*(By the reviewer. Read by nobody, no test run.)*

The open question is to compare Z = ∫_C f² ρ dπ, with ρ = ν₀/π on C, with ∫_C f² ρ̄ dπ for a simpler ρ̄, for example d on the wrong environments. The same Cauchy-Schwarz does it, inside C only.

> **Lemma.** Let L_C be L with the moves inside C only. Let ρ, ρ̄ >= 0 on C, and let ψ be a function on C with
> `-L_C ψ >= ρ - ρ̄` and `Γ_C(ψ) <= B (ρ + ρ̄)`. Then for every f
>
>     ∫_C f² ρ dπ  <=  3 ∫_C f² ρ̄ dπ  +  2B 𝓔_C(f).

*Proof.* Write Z and Z̄ for the two integrals. L_C is reversible for π on C, so

    Z - Z̄  <=  ∫_C f² (-L_C ψ) dπ  =  Σ_C k (f²-f'²)(ψ-ψ')  <=  √( 2 𝓔_C(f) ∫_C f² Γ_C(ψ) dπ )  <=  √( 2B 𝓔_C(f) (Z+Z̄) ),

which is at most B𝓔_C(f) + ½(Z+Z̄). ∎

- *No flow through states with a wall.* Only moves inside C are used, so the "killed if" of the text doesn't arise.
- *No f in the question.* What is left is about the free chain without a wall: find ψ.
- *Why it should work.* The natural choice is ψ = ∫_0^∞ P_t^C (ρ - ρ̄) dt, with ρ̄ the mean of ρ over the fast faults. If an extra fault heals within a time t_h, then ψ is about ρ t_h near it, and Γ_C(ψ) is about ρ² t_h. So one needs ρ t_h <= B: **from a state with extra faults, a wall must not get through to an open hole much faster than the faults heal.** As ρ is the rate of successful excursions, it should be far below 1/t_h. This is a heuristic, not a proof.
- *Windows and pieces:* use it once for the sum of all ρ. Then 𝓔_C appears once, and one needs the bound for Γ_C of the sum of the ψ_j. That is fine if one move changes only few of them noticeably.
- *What it doesn't do:* the weight of f² on wrong environments, that is the price and (T), is still needed for the term with ρ̄.

## Note at landing, 17 December 2026

This reading is of the author's note, not of the page, and it uses the numbers of the note: "Lemma 14 (a), (b)" there is Lemma 12 (a), (b) on the page, and the last section, "A tool for Z in a thick wire", is Lemma 14 on the page. The constants of point 2 under "To add" and points 3 and 4 are on the page. Lemma 12 (a), (c) and Lemma 14 are the reviewer's own work, marked "read by nobody" above; since then the author of the page and the second reader have read them. Page at landing: `price-against-damage-for-wrong-droplets`, sha256 `21cbe72a7343aa2ab7ee60d4ccb05db7ccd5bc0d3399ad29982011a4daf48565`.
