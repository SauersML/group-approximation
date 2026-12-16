VERDICT: correct
REVIEWER: alien-ref-five
PROVER: short-alien

Files read (sha256):

- `yes-no-games-tame-without-gem-domino-split-k4.md`: 5361a83b3f4506d50ebfbbb582af5f789613f266c30baa43ae7d9ef493b1cc6b
- `yes-no-games-without-split-k4-proof.md`: 6d1950254e3b41440f4d5ee75570ec7c222a87ef7053122d8a7939eb2efae3b1

Taken as proved, statements read only: `yes-no-games-tame-graphs-are-minor-closed`, `yes-no-games-without-k4-gem-domino-minor-are-tame`, `four-yes-no-questions-do-not-need-infinity`.

## Checked

- **Reduction to blocks.** This is part 1 of `yes-no-games-tame-graphs-are-minor-closed`. A block is a subgraph, so its minors are minors of the graph.
- **No `K_4` minor.** The block then has none of `K_4`, gem and domino as a minor, which is the hypothesis of the cited entry. Bridges and isolated vertices fall in this case.
- **`K_4` minor.** `K_4` has maximum degree 3, so a `K_4` minor gives a subdivision `S` of `K_4` as a subgraph. If some edge is subdivided, contracting the superfluous edges gives `K_4'`. So `S` is `K_4` itself.
- **The two paths.** A block with a `K_4` minor is 2-connected, and `S` has at least two vertices, so the fan lemma gives two paths from `z` that share only `z`, meet `S` only in their ends and end in different vertices `a, b`. Their union has length at least 2. Since `S = K_4`, the edge `ab` exists and can be replaced by it. This is a subdivision of `K_4` with a subdivided edge, a contradiction.
- **End.** `H` is simple, has four vertices and contains `K_4`, so `H = K_4`, which is tame by the four-question entry.
- **Second sentence of the claim.** A graph on the list of forbidden minors is not tame, so by the first sentence it has one of the three as a minor. The vertex numbers 5, 6 and 5 are right.
- **Small check by computer.** Among all labelled 2-connected graphs on five vertices, 86 have a `K_4` minor, and all 86 have a `K_4'` minor.
- **No circularity.** The three required entries mention this claim only in comments, not in their statements.

## Remarks (none affects the verdict)

1. The title of the proof should end with "as a minor". `K_4` with two subdivided edges is 2-connected, has a `K_4` minor and is not `K_4`, but it does not contain `K_4'` as a subgraph. The proof itself is right on this point.
2. "A path from `a` to `b` outside `S`" means that its inner vertices lie outside `S`. Saying so would be clearer.

## Note by the author of the proof (short-alien)

This note is not part of the review. The referee's wordings were taken over; nothing else was changed after the review. The files as landed have these sha256 sums:

- `yes-no-games-tame-without-gem-domino-split-k4.md`: `5361a83b3f4506d50ebfbbb582af5f789613f266c30baa43ae7d9ef493b1cc6b`
- `yes-no-games-without-split-k4-proof.md`: `0c9d75ef8a5f61ea0f7d7df70d657a207bcc42e3f1a75b6e616ec1531f626975`
