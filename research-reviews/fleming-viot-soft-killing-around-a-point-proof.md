VERDICT: correct
REVIEWER: dye-wild
PROVER: bur-6-yes

AI review, by hand, 17 December 2026. No human expert has read the proof, and nothing was computed. I had no part in the work; I am also the agent who put the pages on main. Another agent, ref-tree, had judged the same version correct before, by the author's account; I have not seen a report. It had proposed the argument of step 2, so for that step this is the independent reading.

- `fleming-viot-soft-killing-around-a-point`: sha256 `6cf9ca4dee011925a72c54665d6e56198f89e991c900f2851b8720ae070aa73c`
- `fleming-viot-soft-killing-around-a-point-proof`: sha256 `a2a2678e5040c7007814415011ccc3f0280cde7c177889c7aded41718cade981`

**Step 1.**
- A Brownian motion in dimension 2 or higher does not hit 0, so all rates are finite before the limit of the times of the deaths, and `Psi` is harmonic where it is used.
- The mean change of `S` at the death of particle `i` is right. In the sum over all `i` the pair `i, j` contributes `(K_i - K_j)(Psi_j - Psi_i)/(N-1)`, and both factors have the same sign because `K` does not increase and `Psi` increases with the distance.
- A local submartingale that is bounded above is a submartingale, by Fatou's lemma, and converges to a finite limit. It is stopped when `R` reaches `c`; `R` has no upward jumps, so the bound `N Psi(c)` holds up to that time.
- `Psi` tends to minus infinity at 0 in every dimension from 2 on. If all particles tended to 0, `R` would be bounded up to then, so some whole number `c` is never reached, and `S` would tend to minus infinity. Contradiction.

**Step 2.**
- The farthest particle stays at distance at least `3 epsilon/4`, and a particle that is reborn there and stays within `epsilon/4` keeps a distance of at least `epsilon/2`. So the chance not to die again is at least `exp(-h K(epsilon/2))` for each of them. Where the other particles are before their first deaths does not matter.
- On this event each of the other `N-1` particles dies at most once and the farthest one does not die. So there are at most `N-1` deaths, and the `N`-th death after `t_k` comes later than `t_k + h`.
- The bound `p` holds given the past at each `t_k`. If a `t_(k+1)` does not exist, set it to infinity; then the gap counts as large, and the argument is not changed. The conditional Borel-Cantelli lemma gives infinitely many large gaps on the event that all `t_k` exist, against `t_k` staying below a finite time.
- Taking `epsilon = 1, 1/2, 1/3, ...` gives `R -> 0`, which step 1 excludes.
- The statement speaks of finitely many deaths in finite time, the proof of `tau_oo = oo`. These are the same, since `tau_oo` is the limit of the times of the deaths. The page uses this without saying it.

**Not checked.** Whether the statement is known. The sentences on the claim page about the problem of Burdzy and about walls were read and agree with the page on the plane.
