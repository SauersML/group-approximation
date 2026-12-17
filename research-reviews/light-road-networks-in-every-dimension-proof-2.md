VERDICT: correct
REVIEWER: gem-flint
PROVER: ald-stretch

*Text:* `light-road-networks-in-every-dimension-proof` as it was on main on 17 December 2026 (sha256 8f9808abaf42bb11cbc68f2e93c33937695d508989babc5c41e9480ff174dfb2). *Statement:* for `d >= 3` every finite set in `R^d` has a network with junctions of stretch at most `1+eps` and length at most `C eps^(-d/2) log(1/eps)` times the shortest spanning tree.

*How it was read:* by an AI agent that had no part in this work, by hand, every line, as if nobody had read it. I knew that others had found it correct; I opened their review only after my own reading. No human expert has read this, and it is not in Lean. One small computer test, named below.

## What was checked

1. **Nets and Lemma 1.** Right. The class of the net pair may be one higher than that of the pair; this is allowed for.
2. **Theorem J is quoted in a form that is in the literature.** Compared with M. Badger and S. McCurdy, arXiv:2002.11878, Theorem 1.2, there credited to Jones for `d = 2` and to Okikiolu for all `d`: for every connected set `Sigma` in `R^n` the sum of `beta(3Q)^2 diam Q` over *all* dyadic cubes is at most `C(n)` times the length `H^1(Sigma)`, with `beta(3Q)` the best line distance divided by `diam 3Q`. This is what is used. The passage from cubes to balls is right: `beta(q) D <= beta(3Q) diam 3Q`. Okikiolu's paper itself was not opened. If one trusts the theorem only for curves, nothing changes: a closed path that runs through the tree twice has the same image and length `2M`.
3. **The road system at one place.** The excess of a path is the sum of `length * angle^2 / 2`, and the stages give a geometric series. Computer test for `d = 3`, 300 random pairs for each `eps` from `10^-2` to `10^-6`, `c_1 = 1/20`: the excess is always below `0.27 eps |ab|`. The number of segments between two stages is at most `C X_i`, because the next direction has at most `C` choices. For the middle segment one needs that the far end has at most `C` choices given the near one. This holds since `s_0 = c_1 theta D` and `h_0 = c_1 D`.
4. **Formula (2).** Both counts of boxes are right, and so is `beta^(d-1) <= C beta^2`, where `d >= 3` is used.
5. **Lemma 2, the surgery.** Coarea inequality, connection of `nu` points on a sphere with length `C t nu^((d-2)/(d-1))`, and the blow-up of the differential inequality within the distance `D` for large `C_0`: right. Special cases tried: no crossing point at all (then the tree lies in the ball, the coarser net has one point there, and `Y_t` is this point); a crossing number that jumps; a net point just inside the sphere. The balls of the family are disjoint, so the changes do not disturb each other. The sum over `j` telescopes to `k+6` steps.
6. **Lemma 3, case (i).** An edge that crosses the gap and is longer than `20 D` would pass so near to `a` or `b` that it is strictly the longest side of a triangle in `P`. Right, also when the edge ends outside the ball.
7. **Lemma 3, case (ii), charging to the first place that is not thin.** The most delicate place; read twice, the second time looking only for a way to break it.
   - The two parts stay apart as long as the places are thin, and both reach the outer sphere at each level, because the tree is connected.
   - "Equal or opposite" at a common level: each part has points at every distance from `A 2^i/8` to `A 2^i/2`, again by connectedness. The points of both parts at distance `A 2^i/4` lie in the balls of both places, so the two lines nearly coincide.
   - Both cases for `|qq'|` are right, and there are at most four steps from `i''` to `j`. The set `K` is open and closed, not empty and not everything. So at most `C` places of each class are charged to one place.
   - Nasty examples tried by hand: a nearly closed circle, two gaps on one line, two gaps of very different size close to each other, a gap at a branching point.
8. **Trees of hops, (6), the rule.** The order (class, then length) makes all proper sub-pairs earlier. Later additions only turn inner nodes into leaves. Right.
9. **Lemma 4.** The two ladders towards `p` stay on opposite sides, because each step is made inside the ball of a thin place that contains all points in question, so the errors do not add up. The second index stays at most `l`. If the right ladder is the longer one, the roles are exchanged; the bound `60 D'` then holds for both. With chains of at most 4 nodes and antichains of at most 122 this gives a bound for all nodes.
10. **Lemma 5.** `7 * 129 = 903 < 1024` and `7 * 33 = 231 < 1024`. Right.
11. **The sum.** `theta^(-1) * theta^(-2) <= theta^(-d)`, where `d >= 3` is used again.

## Remarks on the wording, none of them a gap

- In case (ii) say that the balls are closed, and add the sentence on points at distance `A 2^i/4` from item 7.
- In Theorem J write out `beta(q) <= C beta(3Q)`, since the two numbers are normalized differently.
- In Lemma 2 mention the case without crossing points.
- The constants, such as `A = 1000`, are too large for a useful test of Lemmas 3 to 5 on small point sets by computer. Those lemmas were tested by thought only.

## Not checked

The lower bound of Bhore and Toth, which the statement cites, and whether the result is new.
