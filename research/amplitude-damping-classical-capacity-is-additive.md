---
rg: 2
id: amplitude-damping-classical-capacity-is-additive
kind: claim
title: "The classical capacity of every generalized amplitude damping channel on one qubit equals its one-shot Holevo capacity, a maximum over one real variable; entangled inputs do not help (OpenAI)"
---
**ESTABLISHED (literature import)** by `amplitude-damping-classical-capacity-via-openai`. The theorem is due to
OpenAI, [*Classical capacity and entropy inequalities for generalized amplitude damping*](https://github.com/openai/math/tree/main/preprints/Classical-capacity-and-entropy-inequalities-for-generalized-amplitude-damping-September-24-2026), 24 September 2026.

**In plain words.** A qubit that is sent through a line may lose or gain a unit of energy on its way. How many ordinary bits per qubit can one send reliably in this way, if one may use the line many times? In general one must allow inputs that are entangled over many uses, and then the answer is known only as a limit over longer and longer blocks. For this kind of noise entangled inputs bring nothing, and the answer is a formula.

**Statement.** For `g, v` in `[0, 1]` let `A` be the channel that maps a state with diagonal entries `1 - q, q` and upper right entry `z` to the one with diagonal entries `1 - t, t` and upper right entry `sqrt(1 - g) z`, where `t = (1 - g) q + g v`. Let `chi` be the Holevo capacity of a channel for one use, in bits (the largest value, over all ensembles of input states, of the entropy of the average output minus the average entropy of the outputs) and `C` its classical capacity without help by entanglement between sender and receiver. Then for all `n >= 1`

`chi(A^(x n)) = n chi(A) = (n/log 2) max over 0 <= p <= 1 of [h((1 - g) p + g v) - k(g v (1 - v) + g (1 - g)(p - v)^2)]`,

where `h(p) = -p log p - (1-p) log(1-p)` and `k(u) = h((1 + sqrt(1 - 4u))/2)`. In particular `C(A) = chi(A)`. The maximum is reached by independent signals from two pure states with equal probabilities.

Moreover for every channel `B` between finite-dimensional systems `chi(A (x) B) = chi(A) + chi(B)` and `C(A (x) B) = C(A) + C(B)`, and the smallest output entropies add in the same way.

**History, as told in the paper.** The formula with the limit is by Holevo and by Schumacher and Westmoreland, and Hastings showed that one cannot drop the limit for all channels. For ordinary damping (`v = 0`) Bennett, Shor, Smolin and Thapliyal described the optimization for one use, and Giovannetti and Fazio worked out its value; that it is the capacity was an open problem of Leditzky, Kaur, Datta and Wilde, and was proved by Tang, Zhu, Bai and Wang in a preprint of September 2026, with arbitrary partners `B`. For the generalized channel Hou and M.-F. Fang had the value for one use (2007), and
K. Fang, in another preprint of September 2026, a close upper bound for the capacity. The cases `v = 1/2` and those of channels that break all entanglement follow from theorems of King and of Shor. The proof here starts from an entropy inequality of Tang, Zhu, Bai and Wang for two-by-two block matrices with one zero block, and extends it to the case `g > 0`, `0 < v < 1`, which their theorem on channels does not cover.

**What it gives us.** No page here depends on it yet.

**Not said.** The capacities for quantum information, for private information and with the help of entanglement are not treated. For the partner channel `B` its own capacity may still need the limit.
