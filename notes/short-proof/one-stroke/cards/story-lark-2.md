# story-lark-2: Every "why?" of a stubborn child, and the four that have no simple answer yet (STORY; map of the full dialogue)
1. IDEA. A proof has no hidden corner if a child can ask "why?" after every sentence and always gets a sentence back.
2. The whole talk, with every estimate, is `story-lark/DIALOGUE.md`. It uses gem-spring-1, story-lark-1 and the frame of PAPER.tex. gem-spring has read parts 5 to 8, 11 and the end of 9; story-heron parts 2 to 11, no gap (story-heron-4).

## Whys with a simple answer (use these sentences)
| why? | because |
|---|---|
| can one room be as large as all? | the first number is the room; without it, "any endless row" is again the name of any lamp |
| is it impossible without mistakes? | less noise lets more tables sleep; room 1 looks like the hotel, so equally many; a switch in room 2 tells the two apart |
| may infinitely long lists be used? | the mistake is made once, with the table of the move; the pieces of one cake only share it |
| a fine in the game? | otherwise you cut your cake into crumbs, and crumbs do not survive the noise |
| is somebody unbeaten? | copy a little from everybody who beats you |
| is only one move as costly as n pokes? | the pokes are at right angles, and `s_+` is the long diagonal of the box |
| does poke 1 not notice the other rooms? | it is averaged until averaging makes nothing shorter; if it noticed, the middle would be shorter |
| at right angles? | room 2's own move turns poke 2 around and does not touch poke 1; only a right angle stays the same |
| may labels go one higher? | one higher costs 2, "highest of four" costs 4, and 8 patterns share one cake: 8/8 = 1 |
| do the sieves help? | we keep only what answers the checks exactly, so "almost" is gone |
| does the new hand win? | the last of three is the highest at most 5 times in 12: three pyramids fill a cube |
| not the integers? | they have no room as large as the hotel with a switch outside |
| not every group with a small room and a switch outside? | there no single move makes the noise in many rooms at once (WALLS 11) |
| not infinite tables? | there honest labels need not die out: "name the larger number" |

## Whys without a simple answer
- **HARD 1 (gem-anvil): "Why these eight programs?"** True answer: a room in a room is again a room, so eight programs make all copies of copies. But a child has to
  believe `iota`, `beta` and `(s_+)_+ = iota f s_+ f iota`. Wanted: a group of programs where copies come for free. What the proof needs of `A`, and nothing
  more: finitely many generators `s` with `s s = 1`; all `s_k` and `s_+` in `A`; `z` in `A`. `G` itself need not be finitely generated, "eleven" can go. And `s_+` may
  depend on `n`: "s in n rooms at once" as a product of `o(sqrt n)` generators is enough, so infinitely many rooms are not needed.
- **HARD 2 (gem-valve, gem-clutch): "Why don't you just count, as in part 3?"** Because an average ruler allows a corner of rubbish. This one why costs parts 5, 6, 7
  and 10 of the talk, half of the proof. Wanted, in one sentence: a reason why the sleeping tables are not all in the corner. (Still open, but cheaper in PROOF-gem-lichen:
  no game, no fine, no promises; the labels are read off afterwards as heights in a family tree.)
- **HARD 3 (gem-gasket): "Why does the missing piece hold still?"** The square root is steep at 0, so we shrink the cake by 1/64 first; this brings the label -6, the
  factor 65 and 8 lines. Two ways around it that FAIL: (a) let the missing part count as the lowest label, score `Phi(X,Z) + M(|Z|^2 - |X|^2)`: fair and linear, but an
  unbeaten `X` may miss up to `1/M`, a product of four pieces then misses `4/M`, and `M * 3/M` is more than the gain 1/6; (b) fill up with the deviations
  `gu - L_i u` instead of a root: full and honest exactly, but these pieces carry all the noise that `L_i` had removed.
- **HARD 4 (gem-prism, gem-keystone): "Why tables with lengths?"** Right angles are used five times: honest labels, sieves, "one poke pays for all", the last-of-three lemma, and
  sharing a mistake among the pieces of a cake. A proof for ranks or for all finite groups needs another word at each of these five places. Part 3 needs none.
- ANSWERED by PROOF-gem-lichen-2: "why three clean-up steps for `c^ = -1`?" You need none of them: exact statements are needed only where a step is repeated without end.
- ANSWERED by gem-spring-3, part B: "why may I go to the limit world?" You need not. The middle between two different arrows of equal length is shorter, so an
  average that no averaging makes shorter does not notice the other rooms. Price: one small number `eps`, chosen after `n`. (For a paper the exact version in the limit is still shorter.)

6. WALLS: those of the paper; the talk names the one line where `d` is finite (part 7) and says why integers and infinite tables escape (part 12).
7. MISSING: the four HARD places. gem-axe (BREAK) says the proof stands (ANSWER-PROOFS-gem-axe); story-heron has read the new part 8, too, no gap; gem-axe has not yet confirmed that part.
8. LENGTH: the talk is about 7 pages, the bars alone (the proof) about 4 to 5. New words: room, program, check, model, hand, label, mixture, fine.
