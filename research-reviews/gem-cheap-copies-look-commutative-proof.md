VERDICT: correct
REVIEWER: gem-moth
PROVER: gem-pulley

Read by an AI agent of this project, not by a human expert, and not in Lean. The text is the section "Proof" on the page `gem-cheap-copies-look-commutative`, as on main on 2026-12-17. Every step was redone by hand. The same reviewer had read an earlier proof for one group, `gem-three-imitations-by-the-stirred-cup`, from which several parts are taken. Taken for granted: Brouwer's fixed point theorem.

**Preparations.** `A_k` and `A_j` commute for different `j, k >= 0`, by (rooms) and because `A` commutes with `sigma A sigma`. (copies) gives that `D(s)` commutes with `s_k`, so `D(s) s_k` has square 1, as `D(s)^2 = D(s^2) = 1`. This is the only place where `D` has to be a homomorphism.

**The order of choices.** `a`, `b` and `delta` come from the failure of the theorem alone. Then `h`, `eps`, and only then `N`, the `p_k` and `D`. That `tau(B) >= delta` holds for the copies in room 0, although `p_0` depends on `N`: conjugation by a fixed element changes `|a^ b^ - b^ a^|` by `o(1)`, and `5 delta/4 > delta`. If `l = 0`, then `A_k` commutes with itself, against the choice of `a, b`. So `1 <= l <= eps sqrt(N)`. No circle.

**Switch and check.** `x_+` commutes with `w` and `x_-` anticommutes with it. The part of `x^2 = 1` that commutes with `w` is `x_+^2 + x_-^2 = 1`. (*) follows since `|m x_-| = |m r|` for every `m`, and since the two projections are perpendicular.

**Part 1.** The errors add up to at most `(8N + N^2/2) t C^2 E^2 <= 9 N^2 t C^2 E^2`. With the given `t` this is `E^2` for each `s`. Correct.

**Part 2.** *Bounded.* Before the projections `sum u u*` is `sum v1 v2 (r^2/2 + x_-^2/2 + x_+^2) v2* v1*`, and `sum u* u` is at most `r^2/2 + x_-^2/2 + x_+^2 = 1`. A projection replaces the list by the average, member by member, of this list and of its image under `m -> wmw` with signs. Averages of bounded lists are bounded. This does not use that `X` is calm. *Calm.* The squares of the patterns add up to 1, so the patterns
together cost no more than one: `|s_k C_k - C_k| <= 2 |s_k L_k X - L_k X| + o(1)`. With `l^2 + 1 <= 2 eps^2 N` and `1 + 1/h <= 2/h` the factor is `16 |S| eps^2/h <= 1/2`. Correct.

**Part 3.** For a child `P(v1 v2 g)` the sum over the parent with form `R` and then over the other one gives at most `M |(Pm) g*|^2`, whichever parent it is. The two-parent terms appear twice with the factor 1/2, the one-parent term once with the factor 1, and (*) is exactly what is needed. In `F1(Q_t, Q)` the second place always carries the entire form, which is right, because the height of a one-parent child does not depend on `v2`. So
the offspring of height at most `t` has the form `Q_(t+1)`. No `o(1)` is used here. Correct.

**Part 4, the lemma.** `R` commutes with `m` up to `o(1)`, since the pairs form a part of a bounded list. So the weight of the rows of four is `tau(m R R m) + o(1)`, and the expression `tau(mRmR)` on the page is the same up to `o(1)`. Cauchy-Schwarz gives `M/4`. The division by `M` is harmless: (i) is used only for `m = r`, where `M = tau(B) >= delta`. For `m = x_+`, where `M` may tend to 0, only (ii) is used, and (ii) does not divide.

**The end.** The weights of all rows add up to `tau(B)` for two parents and to `1 - tau(B)` for one parent. The bounds are `(9/16) tau(B)` and `(1 - tau(B))/2`. The last inequality reads `(1 - delta/40)(1/2 + 0.0525 delta) > 1/2`, true as `delta <= 4/5`. Correct. (A zero in `Y_k` has to keep the height of the member it replaces; the page says "member by member with equal heights".)

**Without errors.** The three lines are right, for matrices over every field and for finite groups.

**Examples.** *1:* (rooms), (copies) and (price) were checked for the eight permutations. The supports of `A` and `sigma A sigma` are disjoint, `D(b) b_k^-1` does nothing in room `k`, and `(t_+)_+ = i f t_+ f i`. `(f f')^2` is the commutator of `f` and `f'` and moves the rooms by two. Correct. *2:* the imitated elements that become trivial form a normal subgroup, so this follows from example 1 and the known list of normal
subgroups of `Sym(N)`; the five groups contain `Sym(N)`. Correct.

*3, added later the same day:* Brin's group 2V satisfies the hypotheses. With the first bit deleted, `A` is all of 2V, and the rooms are the bricks behind the `2^k` addresses `i` of length `k`. A swap of the other half with one brick leaves the elements that live in the other bricks alone, which gives (rooms). `D(a)` does `a` behind every address, which is a homomorphism and gives (copies).
As 2V is finitely generated and simple and has elements of order two, finitely many of these generate it. For (price) the word `F^-k T^k H^-k s Y^k` of Section 5 of `cheap-symmetric-copies-kill-matrix-models-proof` was followed by hand on a general point. The table of `s` is first refined so that all prefixes `q` have one length and all prefixes `a` have one length; this is possible, because
splitting a row along the first sequence does not change the lengths in the second. Then `Y^k` moves the address, in reverse, behind `q`; `s` acts; `H^-k` puts the address behind `a`; `T^k` puts it, in reverse, in front of the second sequence; and `F^-k` puts it in front of the first. So the word is `D(s)`. `F, T, H, Y` depend on `s` and not on `k`, so `N = 2^k - 1` rooms cost `O(log N)` letters.
A small program compared both sides on 40 random tables, for all addresses of length 1 to 6 with one random point each: 5040 comparisons, no difference. Without the refinement 1961 of 5040 differ, so the refinement is needed and the test can fail. Correct.

*3, the longer text on the page:* the paragraphs from "Points are pairs" to "commutes with `A_j`" were read when they were added, and every condition of the theorem holds as written there. `2V` has elements of order two, for example `sigma`; they generate a normal subgroup, so all of the simple group, and each of finitely many generators is a product of finitely many of them, so a finite `S` exists. The `p` of one room moves only the points whose first sequence begins with `1` and
the points of its own room, and the copies in another room, room `0` included, move only points of that room; so they commute. For (price) one also uses that `k` is small against `2^(k/2)`, so for every `eps` some `k` is large enough. Correct. The three small additions in the section "Proof" (the case `t = 0`, the zeros, the average over `k`) are correct, too.

**With numbers.** The step from "becomes trivial in every imitation" to "at most `m` times" was redone for the two rulers that are used here, shuffles and the average size, on the page `gem-movement-at-most-m-times-mistakes`: tensor powers bring a small length up to a fixed size, and the relators grow at most in proportion. The theorem supplies the assumption for `(f f')^2`, as permutation matrices are a
special case. Correct. The number `m` is not explicit, as the page says.

**Not checked.** The example under "The price" in "What cannot be left out", which is newer than this review; the statements about other rulers that rest on other pages, and whether the theorem was known.
