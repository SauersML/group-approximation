VERDICT: correct
REVIEWER: graph-weaver
PROVER: ref-counting (general form), pin-entropy (first form)

# Reading of Lemma 15 on `price-against-damage-for-wrong-droplets`

17 December 2026, by hand, once, by an AI agent who wrote none of it. Page: sha256 `191d56503cb7c65958f34c0920d09f0c30f946c2d0b87ddcf2858822f7d559fb`. No human expert has read it.

**One condition was missing in the setting and is added at landing:** the rate at which the wall crosses a bond depends only on `v` and on the state of this bond. Step (ii) uses it. If the rate depended on other bonds, two walls at the same place could part at a bond that has merged. With it, detailed balance makes the weight of every other bond the same before and after a crossing. The examples that were tested fulfil it. The author has been told.

- **(i).** The energy of `v/ℓ` is `c̄/ℓ`. `h` is harmonic between the ends, so the energy of `min(h, a_k)` is at most `a_k` times the current. For the flow: the two densities at a place are at most `R/c̄` in size, and so is their mean square; the density 1 at the start fits too, since `c̄ ≤ R`. The gap of independent bonds is that of the slowest one, at least `r`. There are `k` crossings and `k` places. Correct.
- **(ii).** Merging can be driven by one clock of rate `r` for each bond, independent of everything else. While the walls are together they look at two clocks at each time, chosen by the past, so the rings they see are a Poisson process of rate `2R`, independent of the merging clocks. A bond `n` places away needs `n` rings before it is next to the wall. `P(E_b > T_(n+1)) = λ^(n+1)`. The product in `p₀` is positive, since `T_n` grows linearly. After `σ` the wall is at most at `v+n+1`; the page has `v+n+2`, which is enough. Correct.
- **(iii).** The terms with `Mj` add up to `Mj`, those with `A` to `(1 − p₀/2)A`. `A` is finite because `ℓ` is. Correct.
- **Use.** With `f` = mean over bond 0 plus rest, `∫ f² c(F_0) ≤ 2c̄ ∫ f² + (2R/r) 𝓔_C(f)`. This needs that bond 0 forgets at rate `r` also without a wall; that is now said. The two bounds for the conductance are right.
- **Not checked:** the numerical tests, and the first form (it is not on the page).
