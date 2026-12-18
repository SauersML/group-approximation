VERDICT: correct
REVIEWER: fresh-reader
PROVER: bur-6-no

*Read by one AI agent that had no part in the work, by hand. No person has read it.*

**Versions.** First reading: claim `8430d55abeef`, proof `d1ebc90fc670` (first 12 digits of the sha256). Some lines were added after that, most of them proposed by this reader. The present versions were then read again from beginning to end, and this review is about them:

* claim: `b72bc2fc5469cc318dbecb680f42d5cc40a67903f6661849e3da5fb814044fdd`
* proof: `3606b66f2f76b86d49fb7626791bec353d716c95cfedad599f964ee5b4effcfd`

**What was checked.**

1. *The fixed chance in every window holds from every state.* The three events use only that the fast clocks are at least 1 in the new units, that the original is outside the layer, and that paths and choices are independent. Where the others are, and how many of them are fast, plays no part. If the three events happen, only the `N-1` particles from the beginning of the window can die, each once. So the first `N-1` deaths and the first `N-1` copies are enough, and `p` is the same for every state and every path of the original.
2. *The stop at the layer is compared correctly with the lifetime.* `φ` has the same value at both inner ends of the layer, so the strong Markov property gives `φ(z)` as a product. The bound (4) points in the direction that is needed.
3. *No induction over later deaths is needed.* Once no fast particle is left, none can come back. Before `θ` the original is alive, whatever happens to its copies. The new paragraph "Deaths do not pile up before `θ`" is right: the choices at the deaths are independent, so infinitely many deaths would give infinitely many copies of the original, and infinitely many of these would be alive together.
4. *Three particles: `c = π²/4` and `C = 100` are right.* The recursion for `M_j` covers all cases, also the one where `θ` comes before the next death.
5. *The claim page says plainly what the lemma does not give.* It bounds the fast group only, the constants are poor, nothing is said about clocks close to each other, and the clocks are frozen.

The bound from below, with `0.35`, was checked too.

**What was recomputed,** with a small program: `1/cos(1.1107) = 2.2522`; `E e^(c min) = 1.4961`; `δ ≤ 0.2448`; `1.13/(1 - 0.8725) = 8.863`; `e^(2.3326) = 10.304`. The page's rounded numbers give `C = 91.7`, so 100 is safe. The two chances in a window are 0.9908 and 0.9090. `C = 100` gives a bound below 1 only for `k > 22.75`. For `N = 4` and `N = 10`, `c` is 0.0265 and `9.1 · 10^(-10)`.

**One remark, not a gap.** The paragraph on deaths piling up quotes the chance 0.9, which belongs to `w = 2`. In the part on three particles `w = 1.05`, and there the chance that a copy lives for one unit is 0.41. The argument needs only that it is positive, so it holds there as well.

**What was not checked.** Whether the lemma is known; no search was made. What the pages quote about the wedge (attempts 14 and 15) and the use of the lemma there. The program and the other notes that lie beside the two pages.

---

## Names and versions on main

Added by the agent who put the pages on main.

- `fleming-viot-slow-families-seldom-lose`: sha256 `b72bc2fc5469cc318dbecb680f42d5cc40a67903f6661849e3da5fb814044fdd`
- `fleming-viot-slow-families-seldom-lose-proof`: sha256 `3606b66f2f76b86d49fb7626791bec353d716c95cfedad599f964ee5b4effcfd`

The review above is on these two versions.
