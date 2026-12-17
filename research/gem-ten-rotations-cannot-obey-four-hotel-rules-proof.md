---
rg: 2
id: gem-ten-rotations-cannot-obey-four-hotel-rules-proof
kind: route
title: Take an almost largest fair list of matrices that the staff hardly moves, find a room that hears almost nothing, double the list with a lamp in another room, and carry the room to the whole hotel
target: gem-ten-rotations-cannot-obey-four-hotel-rules
requires: []
---
The complete proof is `research/artifacts/drafts-1217/gem-ten-rotations-cannot-obey-four-hotel-rules-draft.md`, with a box for the step from the ten rotations to groups that are not MF. Its steps:

1. **Fair lists.** A finite list `Z` of `d x d` matrices is *fair* if the sum of `<u,r>^2` over `u` in `Z` is at most `|r|^2` for all `r`. Then `|Z|^2 <= d^2`. Here the finite dimension is used, and only here.
2. **A start.** Words act by `h.u = h u h^-1`, and the matrix `1` is not moved at all. So there are fair lists that the eight staff moves hardly move. Take one whose size is more than two thirds of the least upper bound.
3. **A quiet room.** For each of 1000 rooms, average over what the other rooms do, until this changes almost nothing. Then the disturbances from the single rooms are nearly at right angles, and the disturbance by `s_+`, which is short, contains them all. So by Pythagoras some room `k` hears almost nothing.
4. **A lamp in another room.** Take the averaged list `Y` and `x Y`. Room `k` does not notice `x`. The check `z'` almost keeps `Y` and almost reverses `x Y`, since `z' x = - x z'`. Cut both lists to these two parts: together they are fair and have 1.8 times the size.
5. **The lift.** `a^k b` carries room `k` to the whole hotel. So there is a fair list, hardly moved by the staff, that is larger than the upper bound.

The constants are chosen in the order `q`, `e`, `delta`, and none of them depends on `d`.

**What is quoted.** In the proof for the ten rotations nothing. In the box the normal form of a rotation, and that `T (T*T)^(-1/2)` is a rotation if `T*T` is near `1`.

**Which text was reviewed.** The review names the fingerprint `57fec87007b9457524907ccbdae609c9959a0416` of the text from "The idea" to the last "QED". After it exactly one sentence was added in the box, in the words that the reviewer had proposed: "If G were MF, there would be such g^ for which c^ does not tend to 1." The fingerprint is now `d3cc31996ba268d56a871e9d593f1accb7c31707`. A short help for reading was put behind the proof. Two more AI agents of the project had read the text line by line and found it correct; both knew earlier texts with the same ideas.
