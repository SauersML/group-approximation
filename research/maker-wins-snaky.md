---
rg: 2
id: maker-wins-snaky
kind: claim
title: "In the Maker-Breaker game for the six-cell shape Snaky on the empty infinite square grid, Maker moves first and wins within 21 own moves (OpenAI)"
---
**ESTABLISHED (literature import)** by `maker-wins-snaky-via-openai`. The theorem is due to
OpenAI, [*Snaky in 21 Maker moves*](https://github.com/openai/math/tree/main/preprints/Snaky-in-21-Maker-moves-September-25-2026), 25 September 2026.

**In plain words.** Two players take turns to claim cells of an infinite sheet of squared paper. The first wants to own a copy of a certain shape made of six cells, a row of four and, starting above its last cell, a row of two; the second only tries to prevent it. This shape is called Snaky. The first player wins.

**Statement.** Let `S = {(0,0), (1,0), (2,0), (3,0), (3,1), (4,1)}` in `Z^2`. The board is `Z^2`, empty at the start. Maker begins, then the players alternate, each claiming one free cell. Maker wins on owning a copy of `S`, where translations, quarter turns and reflections are allowed. Then Maker has a strategy that gives such a copy after at most 21 of Maker's moves, whatever Breaker does.

The same holds on the board of `17 x 17` cells.

**History, as told in the paper.** Such games were introduced by Harary. Harary, Harborth and Seemann had strategies for Snaky with two extra stones, Halupczok and Schlage-Puchta, and Ito and Miyagawa, with one extra stone. Sieben, who called the question in the plane undecided, showed that Maker wins in 41 dimensions, Halupczok and Schlage-Puchta in three, and the latter also that Maker loses on the board of `8 x 8` cells. It was also known that no pairing strategy helps
Breaker; Csernenszky, Martin and Pluhar proved this without a computer. The kind of proof, a tree of winning positions, was studied by Sieben, who had such a finite proof for the game with one extra stone. The proof here is a list of 728 winning positions, each of which is immediate or follows from earlier ones; it is printed in the paper. To check it is a finite calculation, and programs for this come with the paper.

**What it gives us.** No page here depends on it yet.

**Not said.** It is not claimed that 21 moves or `17 x 17` cells are best possible. Nothing is said about the game in which both players try to get a copy.
