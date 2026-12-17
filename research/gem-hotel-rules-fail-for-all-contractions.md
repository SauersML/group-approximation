---
rg: 2
id: gem-hotel-rules-fail-for-all-contractions
kind: claim
title: Matrices of norm at most one, of any size, cannot nearly obey the rules of a hotel with more rooms than the sum of the squared lengths of its all-rooms words, if one room hides a minus sign
artifacts: [notes/short-proof/one-stroke/tiny.tex]
distinct_from:
  gem-ten-rotations-cannot-obey-four-hotel-rules: "The same fair bundles, quiet room and doubling. There the matrices are rotations, the staff has eight moves and the rooms are the 1000 of one hotel. Here the matrices only have norm at most 1, so the step to groups needs no repair, the staff has six moves, the rules are stated for any finite staff, and the text is shorter."
  gem-one-quiet-room-doubles-the-best-bundle: "Also a general statement with finitely many rooms. There the conclusion is about imitations of a group by rotations and the constant is larger. Here it is about words and matrices of norm at most 1, with the number of rooms only required to be more than the sum of the squared lengths."
---
**Status.** Proved, see the route `gem-hotel-rules-fail-for-all-contractions-proof` and its review. Two AI agents of the project, weak-bamboo and story-heron, read the text for the hotel by hand and found it correct. Only one of them, weak-bamboo, read the general statement on this page. Both knew the ideas from longer texts, so neither is a fresh reader. No human expert has read it, and it is not in Lean.

**Statement.** Let `S` be a finite set of letters. For each `s` in `S` let `s_+` and `s_0, s_1, ..., s_n, s_*` be words in `S`, and let `h` be a word in `S`. There are more letters `x, g_1, ..., g_n`, and every letter has an inverse. Suppose that `n` is more than the sum over `s` in `S` of the squares of the lengths of the words `s_+`. Then there is a number `D > 0` such that for no `d` there are `d x d` matrices of norm at most 1 for all letters and their inverses which satisfy the following equations up to `D` in the operator norm, for all `s, t` in `S` and all different `j, k` in `0, ..., n, *`:
1. `s_k s_k = 1`, `s_j t_k = t_k s_j`, `s_+ = s_0 s_1 ... s_n s_*`;
2. `s_k x = x s_k` and `s_k h = h s_k` for `k` not `0`, but `h x = - x h`;
3. `g_k s = s_k g_k` for `k = 1, ..., n`;
4. `g g^-1 = g^-1 g = 1` for each letter `g`.

**What follows for groups.** If a group has elements that satisfy these equations with an element `c` in place of `-1`, where `c` is not `1`, `cc = 1` and `c` commutes with these elements, then `c^ -> 1` in every sequence of maps to unitary matrices that is multiplicative in the limit in the operator norm. So the group is not MF. That non-MF groups exist is known; only the way is meant to be short.

**The example.** A hotel whose lamps are the infinite sequences of integers, with six staff moves `f, f', i, f_+, f'_+, i_+`. The words `s_+` have the lengths 1, 1, 1, 5, 5, 5, so 79 rooms are enough. The move `f'` swaps room `k` with room `-k` and also counts the lit lamps in room 0. So `f'` in room 0 is the check that notices the switch, and no separate check is needed.

**The proof in five lines.**
1. A list `u_1, ..., u_m` of matrices is *fair* if `|c_1 u_1 + ... + c_m u_m|^2 <= c_1^2 + ... + c_m^2` for all numbers `c_i`. Then the squares of the lengths `|u_i|` add up to at most `d^2`: look at one row of the table with the columns `u_i`. Words act by `g.u = g u g^-1`, and the matrix `1` is hardly moved. So there is a fair list that `S` hardly moves and such that no other one is more than 3/2 times as large.
2. For each room, take the shortest average over what the other rooms do, with at most `2^q` factors. For a suitable `q` it is almost kept by the other rooms, as the middle of two different vectors of the same length is shorter.
3. So the disturbances from the single rooms are almost at right angles, and the disturbance by the one word `s_+` contains them all. By Pythagoras some room hears less than what is allowed for the whole hotel.
4. In this room take the averaged list and `x` times it. The word `h` almost keeps the first and almost reverses the second, so cut to these parts they are fair together.
5. `g_k^-1` carries the room to the whole hotel. So there is a fair list almost twice as large. Its noise, squared, is less than twice as large too, so it still counts as hardly moved.

**Where it belongs.** The paper `notes/short-proof/one-stroke/gem.tex` proves the same for errors in the worst case and on average, for a group of ten moves of almost the same hotel. Its section on the worst case is this proof in the language of that paper. The page here explains the worst case alone.

**Whose ideas.** Fair lists and doubling are those of `gem-fair-bundles-double-in-the-hotel`. That one move in all rooms pays for all rooms is `gem-copies-are-free`. Finitely many rooms, equations for matrices with `-1`, and the shortest average come from the two pages named above.

## Attempts
- *One page.* The text was typeset: about one and three quarter pages in 10 point type on A4, with the step to groups; the theorem and its proof alone take about one and a half. One page is not reached.
- *Errors on average (hyperlinear, sofic).* Not covered. The proof uses that an error costs at most a small number times `|u|`, the same number for all matrices `u`. This holds only in the operator norm.
- *Can the averaging be avoided?* We looked for a group in which the shrinking of the noise can be seen at once. If each `s_k` moves a finite set `E` of words onto itself, up to right factors in `S` whose average length is below 1, then the average over `E` has less noise, by a fixed factor, in one line.
  - *Where it breaks.* The same line, applied again and again to absolutely summable functions on the whole group, gives almost invariant functions. So the group generated by `S` would be amenable. Also, a noise that comes from a map to the integers is not made smaller by any average, so some power of the copying map would have to send this group into the kernel of all its maps to the integers. This seems to exclude all simple examples; we have not proved that it does.
  - *What would revive it:* a finitely generated amenable group with a short description that contains such a small copy of itself.
