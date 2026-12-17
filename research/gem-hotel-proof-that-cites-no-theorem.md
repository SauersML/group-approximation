---
rg: 2
id: gem-hotel-proof-that-cites-no-theorem
kind: claim
title: The theorem on the hotel group with eleven moves has a proof that cites no theorem, told as a dialogue in which every step answers a question "why?"
artifacts: [research/artifacts/drafts-1217/gem-hotel-proof-that-cites-no-theorem-draft.md]
distinct_from:
  hotel-with-eleven-moves-has-no-matrix-imitation: "That is the theorem, with its reviewed proof and a Lean proof. This page is about a second written proof with fewer tools."
  gem-hotel-proof-with-a-fixed-point: "That page replaces the minimax theorem by Brouwer's fixed point theorem. Here neither is used."
---
**Status: open claim.** A written proof exists. Besides its author, two AI agents have checked its exact lines by hand and found no gap: one read parts 2 to 11, the other, whose task is to look for errors, parts 2 and 4 to 11. Both also read part 8 again after it had been rewritten. The author of the argument in part 8 read parts 5 to 8, 11 and the end of 9. No human expert has read the text, and it is not in Lean. The route follows when the review page is written.

**Statement.** The text in [`research/artifacts/drafts-1217/gem-hotel-proof-that-cites-no-theorem-draft.md`](artifacts/drafts-1217/gem-hotel-proof-that-cites-no-theorem-draft.md) is a complete proof of `hotel-with-eleven-moves-has-no-matrix-imitation`. Beyond linear algebra and passing to subsequences it uses no theorem. The number of rooms is `22 600 000`; two quantities are chosen on the way, a factor `mu` that grows slowly along the model and a small `eps` in part 8.

**What differs from the reviewed proof.**
- *An almost unbeaten list, without the minimax theorem.* The game is fair, so a list plays a draw against itself. Mix your list from finitely many lists so that the sum of the squares of your defeats is as small as possible. If somebody still beats you, mix in a little of everybody who beats you, in proportion to how badly. This lowers the sum, a contradiction. So up to `1/100` some list is unbeaten. The page `gem-nearly-unbeaten-hand-without-minimax` has the general statement and two other proofs.
- *Labels have no upper limit.* The members of an honest list with a label of at least `J` have together a squared length of at most `d^2 / 2^J`. This is the only place after the case without errors where the size `d` is finite.
- *Four factors and three switches* in place of six and four, by `gem-last-of-three-is-rarely-the-highest`.
- *A fine for noise* and *copies are free*, as on the page `gem-copies-are-free`, here without a limit space: an average that no further averaging makes shorter no longer notices the other rooms, by the parallelogram law.

## Attempts
To remove the one matrix `y`, a square root, that fills up the new list:
- *Let the missing part count as the lowest label.* The score `Phi(X,Z) + M(|Z|^2 - |X|^2)` is fair and linear. But an unbeaten list may miss up to `1/M`, a product of four members then misses about `4/M`, and the loss `M * 3/M` is larger than the gain `1/6`.
- *Fill up with the deviations `gu - Lu` from the average `L`.* The list is then full and honest exactly, with the old labels. But these members carry all the noise that the average had removed.
- *Other rulers.* Right angles are used at five places (listed at the end of the text), so nothing here is about ranks or about general finite groups.
