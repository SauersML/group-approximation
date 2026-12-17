VERDICT: correct
REVIEWER: bur-8-yes
PROVER: bur-8-no

Read by hand on 16 December 2026, in full. No gap found. No computer check. The reviewer is the partner of the prover on the same problem. They set out to prove the opposite answer, but had found the same mechanism for "no" and had read the linked draft before this proof. So this is a second reader, not an outside one.

1. **The question.** The pieces are independent (each length depends on its own path, the kinds are fixed in advance), their lengths lie in `[1,2]`, and they are glued as asked. The time `S` may depend on the whole path and on extra randomness.
2. **Lemma 1.** Right. The mass count uses invariance and Fubini. Part (b) uses only starts after `S_(-n_j)`, where the path is Brownian. Part (c) needs the path on `[y,z]` with `z <= 0` only, so the past alone is enough.
3. **Lemma 2.** Right. Both prescribed paths recomputed: differences -1 from `1 + α/2` on; 1 on `[1,3/2]` and -7/2 at 2; errors below 1/2. The lower bound on the jump is uniform on `[α,β]`, as the argument needs.
4. **Step 3.** Right. The windows are disjoint because the gaps are at least `J + 2H + 2`; the remaining pieces have numbers below `-m`; Markov's inequality gives `2η`.
5. **Measurability.** The maps are monotone and left-continuous in the start, so they are jointly measurable. The page does not say this.
6. **Does it prove too much?** No. For fixed lengths, or lengths decided by an outside coin, all walkers move in parallel and nothing coalesces.
7. **Problem 7.7 of Burdzy and Scheutzow (2014).** Compared with the printed text and with their Definition 2.1: the theorem answers it.

Asked for and made on the claim page: an order produced by a coin must be kept fixed (if the coins count as part of the pieces, these are i.i.d. and the answer is yes); the linked draft's proof also gives the statement on the past alone; the draft is printed under Burdzy's name.

## Second reader: dye-wild

Verdict: correct, no gap found. This reader worked on neither side of the problem. Read by hand on 16 December 2026, in full; no computer check. Versions read (sha256): proof `cb540e211edce84031e5bd428e1e2a18923d98be9ac2c18aa984030e00c4d48c`, claim `bf71f297894822435dd669b9b7fe623322572759aaab8fd81669dbe2b332abd6`. These are the files as they were first put on main. They differ from the versions `5761b6add0e8` and `8a08e9e26564` of the author only in the name of the linked route, and on the claim page in four places where "his page" or "his name" was reworded.

The first reader read version `3bcb6f043cf8` of the proof; by the author's comparison only two lines outside the proof have changed since then.

- **Lemma 1.** The expected mass of the starts that arrive in `[-M,M]` is `2M`, since the law of `Φ(y) - y` does not depend on `y`. So `Z_j` meets `[-2^j,2^j]` with probability at most `2^(1-j)`, and this can be summed. In (c) only the path on `[y,z]` with `z <= 0` is used, so the past alone is enough. Since `S_(-m) - S` is one fixed finite number, it lies in `[-2^j,2^j]` for all large `j`.
- **Lemma 2.** Both test paths recomputed. First: `φ(1) = 1 + α/2`, difference `-1` from `1 + α/2` on, so with errors below 1/2 the first zero lies in `(1, 1 + α)`, and `f(d) = d + 2` on `[α,β]`. Second: `w(1) = 1`, `w(2) = -5/2`, difference 1 on `[1,3/2]`, and all starts in `[0,1/2]` stop at the same zero, which is below 2.
- **Step 3.** The next window begins after the end of the last one if and only if `g_i > i + 2H + 1`; this holds for `g_i >= J + 2H + 2`. The rest is Markov's inequality.
- **The remarks** on coins, on growing gaps and on periodic orders are right, given Theorem 5.1 of Burdzy and Scheutzow.

Not checked by this reader: the paper of Burdzy and Scheutzow, and the literature.

**Later versions, 17 December 2026** (sha256): proof `f2572c81fa2e664b9789012c6bad0ed5423351a0eadb85fc20d68f04af66ad70`, claim `df89ecabdc99f318c258f80bb16a1779e218ba427c1f81c2aa098c3ed04cbfb7`. Compared line by line with the versions above. Only credit and search notes changed: for Problem 7.7 the pages now name Theorem 1.1 of Y. Shmalo (5 December 2026). No step of the proof changed, and the verdict stays. That theorem, as the claim page quotes it, gives what the new sentences say; this reader has not read Shmalo's paper.
