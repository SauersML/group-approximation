---
rg: 2
id: threshold-parallel-repetition-for-entangled-games
kind: claim
title: "In every finite two-player game the chance of winning noticeably more rounds than the entangled value allows decays exponentially under repetition (OpenAI)"
distinct_from:
  anchored-quantum-parallel-repetition: that treats games changed by anchoring and bounds winning all rounds; this treats every finite game and bounds winning any larger share.
---
**ESTABLISHED (literature import)** by `threshold-repetition-for-entangled-games-via-openai`. The theorem is due to
OpenAI, [*Threshold parallel repetition for finite-dimensional entangled games*](https://github.com/openai/math/tree/main/preprints/Threshold-parallel-repetition-for-finite-dimensional-entangled-games-September-25-2026), 25 September 2026.

**In plain words.** Two players who share entanglement but cannot talk win a game with chance at most `v`. Now they play it many
times at once, all questions being handed out together. Winning clearly more than the share `v` of the rounds becomes
exponentially unlikely, whatever they do.

**Statement.** There is a universal constant `c > 0` such that the following holds. Let `G` be a finite two-player one-round game
that is won or lost, with answer sets `A`, `B` and entangled value `v < 1` (the supremum over finite-dimensional strategies). The
two questions of a round may be correlated in any way; the rounds are drawn independently. Let `0 < delta < 1 - v`, `k >= 1`, and let `W` be the number of rounds won by a joint
finite-dimensional strategy for `k` rounds. Then

```text
Pr[ W >= (v + delta) k ]  <=  exp( - c delta^5 k / (1 + log(|A| |B|)) ).
```

Two additions of the paper: a bound with `delta^3` whose constant depends on the distribution of the questions (Corollary 5.2);
and a way to enlarge the gap from both sides (Corollary 6.1): if the value is either at least `c_1` or at most `s_1 < c_1`, the
repeated game with the threshold in the middle has value close to `1` or close to `0`, up to an exponentially small error.

**History, as told in the paper.** For winning all rounds, Yuen (2016) proved polynomial decay in every finite two-player game.
Exponential decay is in Chapter 6 of OpenAI's *Ten advances in mathematics and theoretical computer science* (2026), and Song (2026)
improved the dependence on the gap to the third power. A bound for any larger share of the rounds was known for classical players
(Rao) and for anchored games (Bavarian, Vidick and Yuen). New is such a bound for entangled players in every finite game. The form
with `delta^5` uses a lemma of Song.

**What it gives us.**
- `anchored-quantum-parallel-repetition` first changes the game by adding a neutral question. Here the game stays as it is: with
  `delta = (1 - v)/2` the value of the `k`-fold game is at most `exp(- c ((1 - v)/2)^5 k / (1 + log(|A| |B|)))` for every finite
  game with `v < 1`. For winning all rounds, exponential decay in every finite game was known before; see the history.
- Applied to `explicit-commuting-operator-separating-game`: the `k`-fold repetition of that game still has commuting-operator
  value `1`, and its entangled value tends to `0` exponentially fast in `k`. So the two values come as close to `1` and `0` as one likes
  without any change of the game except repetition. (That the entangled value tends to `0` follows already from Yuen's theorem.)

**Not said.** Two players only. Strategies are finite-dimensional; nothing is said about commuting-operator strategies, and by
the second remark the statement would be false if the players of the repeated game could use them while `v` stayed the
finite-dimensional value.
