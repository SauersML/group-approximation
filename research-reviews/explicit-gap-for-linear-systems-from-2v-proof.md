VERDICT: correct
REVIEWER: alien-ref-gap
PROVER: short-alien

An AI referee wrote this review in one round. It is not a review by a human expert and not a formal proof.

## Files read (sha256)

    15c1f47d89028709a531c2fe7f43aad9300625842d6b75e2d7a25bfc9c94312a  explicit-gap-for-linear-systems-from-2v.md
    494411883bb766d10438470df342bf3d20aa4b22bdd813159d55d2fc80756ac3  explicit-gap-for-linear-systems-from-2v-proof.md
    f26cdb4fada9b2d16b3a0bf48b76be42320199bbc1fbc129ce59be08dcaac74e  constants.py
    b6828a9c4160c04ea0a11ceee37e22eca62c95f676d17eb6af5598b548d923ac  words.py
    5fadf0701297bc3d6be164b064d1fc25c75bcc3eea6dc694901d6e5e138a6c0a  verify52.py
    42d5bacc7ab597bdeee8d8e8e85834f6a63011c3a22dc0853c9bfa344ea74d54  derivation.txt
    6cce97e297519e673942723e21d5daa4cac83df20fb795647f811c3b25c56782  deriv.cpp

Background, taken as given; I checked only that it is used correctly:

    04f3569f2e4449c0e3e0f3d3c95ec6d37dfc644378aa0f49e9fa2f4a410d5d3d  lamps.tex  ([L])
    31b826ef6c8338a455bf0d811f7c65fde2b830656364cffab83ffa4608e6eed2  route232.md  ([E])
    6ebc3af42f55c3c91c9bf839f0c9b31dce56d4a67be5767cadc2eeb55855fab1  system-b.txt  (list B)
    c48ef5f90ca8f9e68f817602d9cdcae407ff226c5a34f2f304cac4f8243809e6  linear-systems-as-yes-no-games-with-unit-payments.md
    0e3dd75bff57402f39e3bb7ef52f952c0755c1da72ebe2a250dc910adc194274  linear-systems-as-yes-no-games-proof.md

## Result

The proof establishes both items of the claim with the numbers as stated. I derived every step again and found no gap. No correction is needed.

## What I checked, and how

**1. Lemma 1.** For three symmetries, all six orders of `xyz = ±1` cost the same `ε`, because rotation and adjoint are free. So each replacement really costs one use. My own program follows the 52 steps with real words, not only with representatives up to renaming. It confirms them and counts 13 cancellations. So in list A the rule for three points costs at most `3·52 + 13 = 169 ≤ 210`. The count `4(l-1)` is right: a pass never visits a position twice, and a single letter that is left at the end would move the point. The reduction of list A to list B is right with the costs 2, 3 and 1. A second program confirms that list B contains all 60 equations of each of the seven pictures (396 different ones), with the identifications of (H) built in. The other 18 equations are exactly (C), (Q) and the five of the square.

**2. Lemmas 2 to 5.** I recomputed all numbers by hand: 30, 27, 106, 118, 970, 1284, 1944; 8, 16, 5, 10, 12; 4, 20, 43, 62, 43, 89, 81, 43; 8, 41, 39, 19, 73, 320, 700. A program replays Lemma 4 for `t = 1, 2, 3, 4` and the (R2) part of Lemma 5 for `D = 1, 2` (over 400,000 configurations). Each use of (S1), (S2), (S3) asserts its own hypotheses: cells free and different, bricks disjoint, depth at most `t`. All hold, and no count is larger than in the text. The factor 89 is the only one that multiplies, and it is safe: with the best path between two choices the true maximum is 73 for `t = 1` and 57 for `t = 2, 3, 4`.

**3. Section 2.** The square gives `s p y ≈ -y s p`, and with `py ≈ yp` this is `sy ≈ -ys`. So `|τ(s)| ≤ 15ε`. The bricks of `w` lie inside those of `x`, so (R2) applies to `xwx`. The bricks of `c` are not admissible for `x`, and the text correctly goes through `c ≈ ww'`; I get the same `2δ, 5δ, 3δ`. The estimate for `τ(c)` uses (R2) three times, as stated.

**4. Lemmas 6 and 7.** I checked these by hand, and with my own program at the real sizes, for all 653 swaps in `S`. It used a few words `h` for each swap, `m = 120`, and words `z` of 1, 2, 27, 28 and 121 letters. Every swap used for conjugation in Lemma 6 is in `S`. The steps are at most `|z| + 1` and `m - 2`. The longest `B_s` has exactly `64m + 5 = 7685` letters. The deepest brick has depth exactly 125.

**5. Lemma 8.** The splitting into `2^N` parts needs only that each single `a_h` is an exact orthogonal involution, and the hats give this. Commutation is used only for words that act on bounded lists, at `2κ` per exchange, with at most `2N^2`, `N` and `qN` exchanges. The bound for `R_h(1 - P_h^s)` is an exact statement about contractions and uses no approximation. The numbers are right: `ρ = 1.504·10^-13`, `K = 10^72.52`, `ω = 10^-113.46`.

**6. Lemma 9.** The identity `(σsσ)p_ip_j ≈ p_ip_j s_{z_i}` holds, also by program for rooms with 28 letters. The steps of Lemma 6 for `s_{i'}` stay admissible behind `0`. The factor `(x)` is treated separately and correctly. Detail H of [L] applies as it stands, with `γ ≤ η/2`. The new energy is at most `0.29α`.

**7. Proposition 10.** I derived it line by line.
* `e` acts on the outputs of rules, so it is a contraction and all inequalities of [L] survive it.
* The errors `1.25ε_1` and `2.75ε_1` are right. They use `Σζζ* ≤ 1/4` and that the lists `φ` are full.
* Reading the products backwards moves `e` to the right end. Moving it back past four factors costs `2ε_1`, and moving it to the middle costs `ε_1`.
* `T^2 = τ(eQeQ) ≥ τ(eQ)^2/τ(e)` is Cauchy-Schwarz for `e` and `eQe`.
* `9 = 4 + 1 + 4`, `27 = 9·3`, and `0.17677 < (1/2)^{1/2}/4`.

I also computed the score numerically in dimensions 4 and 8, with an exact or slightly wrong sign on half of the space in 21 runs (some of the random lists coincide). The inequality held each time, with much room.

**8. Section 7.** Item 3 of the game claim gives `|X_iX_jX_k - s| ≤ (90η)^{1/2}` and commutators of at most `2(90η)^{1/2} < 10^-448`. This is far below `10^-440`.

**9. Does it prove too much?** No. For the exact solution in the II_1 factor of 2V all of sections 1 to 4, Lemma 9 and Proposition 10 hold, with errors 0. The one step that fails is the lemma on the winner, where compactness of the set of calm lists needs matrices of finite size. In the other direction, the trivial solution of the first equations (all swaps equal to 1) is excluded only by the magic square, through `τ(c) ≈ 0`, as it must be.

**Programs of the author.** `constants.py` and `words.py` run and confirm what they say. With `δ` larger by `10^8`, and even by `10^10`, all inequalities in `constants.py` still hold. I did not see the end of `verify52.py`: it was still waiting for its turn on a shared machine. My own check in point 1 replaces it. I did not compile `deriv.cpp`; the proof does not depend on it.

**Not checked.** The table "How it compares" and the statement about the search of the literature, because I worked offline.

## Needed corrections

None.

## Optional remarks

1. Section 5, "The winner": the lemma on the winner is in section 6 of [L] ("The fair game, and the end of the proof"), not in section 5 ("Copies are free").
2. For list B the rule that unknowns commute is not a separate condition. If `|xyz ∓ 1| ≤ ε` for symmetries, then `xy` and its adjoint `yx` are both within `ε` of `±z`, so `|xy - yx| ≤ 2ε`. With the room in `δ`, item 1 for list B also holds for the products alone. For list A, with four unknowns in an equation, this argument does not work. So the title of the claim ("miss some equation of the list of 232") should be read with the rule on commuting, as the first paragraph of the claim says.
3. Lemma 1, list A: a letter `T(e f)` turns into `(e f)T` when a word is read backwards. It may help to say that the chain of 52 steps can be written without reversals, because the set of equations does not change under reversal and renaming. The count stays the same.
4. Lemma 5, (R3): the change of the left side `(1 2)` to `[e f]`, a null word of length at most 6 and so at most `6U`, is not listed in `1 + 2·9 + 292`. It fits easily below 320.
5. Section 2: "up to nothing" would be clearer as "exactly". And only `py ≈ yp` is needed there, not that `p` commutes with `s`.
6. `|S|` is 653, as `words.py` prints; 861 is only an upper bound. Both are fine.
7. `verify52.py` is slow because it computes a least representative for every candidate. Comparing each candidate directly with the rotations, reversals and renamings of the next word takes about a tenth of a second.

## Second reading: the final text

After the review above the author changed the text. I read the final versions:

    585d5711151093da20f5b57600a2d6a8630b77f2bb0eedeea5f8e9803f1214b5  explicit-gap-for-linear-systems-from-2v.md
    900929dec92b6246377c635a7a4ada6e19d82354248ada547af343564ecea3c7  explicit-gap-for-linear-systems-from-2v-proof.md
    4408654e4cc438d1e73f79d8203df2c3b0a145db22351737be40af8f26ab9451  verify52.py

There are five small changes in the proof and two in the claim. Undoing them gives back exactly the texts reviewed above (same sha256), so nothing else changed. They take over the optional remarks 1, 2, 4, 5 and part of 3, and all of them are right: the new count in Lemma 5 is `1 + 6 + 2·9 + 292 = 317 ≤ 320`, and in section 2 cancelling `p` needs only that `p` commutes with `y`. No constant changed. I read the new `verify52.py`, and its logic is right; I did not run it. The verdict "correct" holds for the final text too.
