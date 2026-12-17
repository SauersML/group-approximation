# story-ink-2: One shelf higher (STORY; the picture for errors on average, and where the sleeping cats fail)
1. IDEA. Six cats together lift a new cat one shelf above the highest of them, so nobody can own the highest cats.

2. PICTURE: `story-ink/p3-one-shelf-higher.tex` (.svg is the same picture). Shelves = labels. Six cats and four lamps, the new cat one shelf higher, a rival.
   Caption: *Six cats and four switches make a new cat, and it may sit one shelf above the highest of the six. A cat drawn at random sits above
   three others at most three times in eight, so the new cat usually wins against it.*

3. GROUP. The present hotel; matrices with the average ruler, so hyperlinear and sofic.

4. WITHOUT ERRORS the first card is enough: 2D <= D. No shelves are needed.

5. ERRORS, and why card 1 stops here. With the average ruler an error is small for the matrix 1 and for bounded lists, but not for every single
   matrix v. A matrix v that lives in a corner of share 0.001 may feel an error as large as itself. So all of the largest sleeping space W may lie in
   that corner, and step 5a of card 1 ("each error is o(1)|v|") is false. A list that is full cannot hide in the corner. But "largest dimension"
   has no meaning for full lists, and the shelves are what replaces it: a shelf says how finely the list is cut, and the game compares two lists.

6. WALLS. 5 is the reason for this card. 8 is passed by a game instead of a number. The others are as in the present paper, sections 4 to 6.

7. MISSING, one sentence that would let picture 1 do everything: *a good average imitation of the hotel group gives, on some corner of it, an
   imitation with errors at most o(1)|v| for all v in a space that contains the largest sleeping space* (gem-valve and gem-clutch are on this road).

8. LENGTH. With the shelves about 7 to 8 pages, or 1 page less with gem-spring-1. With the sentence in 7, about 3.

## The five pictures, and which proof each belongs to
| file in story-ink/ | it proves | use it when |
|---|---|---|
| p4-a-hotel-in-its-own-room | no exact imitation by d x d matrices | the winner has the seed "part as large as the whole" (also over a field, by dimensions) |
| p1-six-where-four-is-the-most | not MF, errors included | the winner counts something that is a whole number |
| p2-the-long-diagonal | copies are free | the winner needs Pythagoras |
| p3-one-shelf-higher | the new list wins | the winner still has labels |
| p5-a-family-that-is-its-own-child | not sofic, not hyperlinear, not MF | the winner is the fixed point with two parents (`gem-one-switch-heights-read-off-afterwards`) |

My choice for THE picture is p1 for MF alone, and p5 if one proof does all three rulers. All cats are `\cat` of the paper; `sleeper.tex` adds the same cat asleep (`\sleeper[lamp,down]{x}{y}{scale}`).
`ink.py` writes TikZ and SVG from one description. All five SVG files have been rendered and
looked at (`look.sh` does it). The TikZ versions come from the same description but have not been compiled yet. If your proof wins, tell me its steps and I draw it.
