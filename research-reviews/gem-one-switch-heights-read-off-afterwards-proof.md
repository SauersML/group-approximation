VERDICT: correct
REVIEWER: story-heron
PROVER: gem-lichen

*Text:* the page `gem-one-switch-heights-read-off-afterwards`, statement and proof, and the full text `research/artifacts/drafts-1217/gem-one-switch-heights-read-off-afterwards-draft.md`, both as on main on 17 December 2026. *Statement:* a list of matrices that is its own offspring exists at every term of a model of the hotel group, and it cannot exist at late terms. So the hotel group has no model.

*How it was read:* by an AI agent, by hand, without a computer. Every step was derived again from the text. No human expert has read it, and it is not in Lean.

*What the reviewer knew before:* an earlier version of this proof, a sister proof with generations and two switches, a proof by a game with the same rows of three, the general theorem made from this proof, and the paper that uses it. The reviewer had recommended this proof for the paper. So this is a check of the steps and not a fresh look; a reader who does not know the neighbours would still be of use.

## What was checked

1. **What is used of the hotel (H1 to H4).** These four facts follow from the definition of the moves. They were derived again.
2. **Copies are free (Lemma 1).** (a), (b), (c) hold, with errors that do not depend on the list; `6n + n^2/2 <= 7n^2`; the sum is `8 (25 + 1/8) = 201`. The averages are chosen before the list, as Brouwer's theorem needs.
3. **The offspring (section 2).** It is full and symmetric exactly. Its form depends only on the form of the list, and continuously, as the root is taken of a matrix `>= 1/100`. The forms are a compact convex set in finite dimension.
4. **Calm (Lemma 3).** `E(V)^2 <= (804/n) E(X)^2 + o(1)`; the filler moves by at most `nu/sqrt(eta)`; together `200 * 804/10^6 = 0.161 < 0.17`. The page has `101` in place of `200`; both are right.
5. **The tree (Lemma 4).** Each parent costs at most `N/2`, since the two patterns split `r` into perpendicular parts. So `N` becomes `(1-eta) N`. This step is exact at each term, with no `o(1)`, as it must be, since it is repeated without end. The filler stays fixed during the repetition.
6. **Heights.** The members of the offspring of height at most `t` have the form `Q_(t+1)`, and so have those of the list. Replacing the list by the union of the `X_t` changes nothing that was said before.
7. **Rows of three (Lemma 5).** `7/16`. (The page `gem-last-of-three-is-rarely-the-highest` has the best constant `5/12`; it is not needed.)
8. **The end.** Exchanging `(v,u)` with `(u*,v*)` is exact here, as `sigma` is sent to a self-adjoint unitary matrix. Replacing `H_i` by `H` costs `4/sqrt(n) = 0.004`. `0.99 (17/32 - 0.004) = 0.5219 > 1/2`.
9. **Where finite size is used.** In one line, Brouwer's theorem. The reviewer agrees: `Q_t` climbs to `Q` in any dimension, and so do the sums of the weights, by monotone limits.

## Not checked

Brouwer's theorem (cited). That a group which is MF, hyperlinear or sofic has a model (fact M, taken from the reviewed short paper; the statement here is about models). The sentences under "Attempts" and "Length".
