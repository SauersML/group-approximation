---
rg: 2
id: gem-ten-rotations-cannot-obey-four-hotel-rules
kind: claim
title: No ten rotations of a finite-dimensional space satisfy the four hotel rules up to a small error that does not depend on the dimension
artifacts: [research/artifacts/drafts-1217/gem-ten-rotations-cannot-obey-four-hotel-rules-draft.md]
distinct_from:
  gem-fair-bundles-double-in-the-hotel: "The same fair bundles and the same doubling. There the statement is about a sequence of imitations of a group. Here it is about ten orthogonal matrices and finitely many equations, with one error that does not depend on the dimension, and the central sign flip is replaced by the number -1."
---
**Status.** A written proof exists. One reader went through it line by line and found it correct; a second compared it step by step with a longer draft and found no step lost. Both knew versions before it, so a fresh reader is still missing. It is in `research/artifacts/drafts-1217/gem-ten-rotations-cannot-obey-four-hotel-rules-draft.md`, about 2.5 pages by its length, and a third of a page more for the step to groups. Hence no route.

**Statement.** Take ten letters: `S = (f, f', i, z, f_+, f'_+, i_+, z_+)`, `x` and `b`. For `s = f, f', i, z` the letter `s_+` is in `S`; for `s = t_+` with `t` one of these four, `s_+` is the word `i f s f i`. Put `a = f'f`, `s_0 = s_+ a s_+ a^-1`, `s_k = a^k s_0 a^-k` and `z' = f z_0 f`. There is a number `delta > 0` such that for no `d` there are ten orthogonal `d x d` matrices for which these equations hold up to `delta` in the operator norm, for all `s, t` in `S` and all different `j, k` in `0, ..., 999`:
1. `s_k s_k = 1` and `(s_+ s_k)^2 = 1`;
2. `s_k` commutes with `t_j` and with `t_+ t_k`;
3. `s_k` commutes with `x` and with `z'`, and `z' x = - x z'`;
4. `(a^k b) s (a^k b)^-1 = s_k`.

**Why it matters.** The moves of an infinite hotel satisfy the four rules, with a central sign flip `c`, not `1`, in place of `-1`. So the group of ten generators in the draft is not MF, if the proof is right. That non-MF groups exist is known. Only the way is meant to be short. The proof uses nothing about the hotel except the four rules and the lengths of the words.

**The proof in five lines.**
1. A finite list `Z` of `d x d` matrices is *fair* if the sum of `<u,r>^2` over `u` in `Z` is at most `|r|^2` for all `r`. Then its size `|Z|^2` is at most `d^2`. Words act by `g.u = g u g^-1`. The matrix `1` is not moved at all, so there are fair lists that `S` hardly moves. Take one of almost the largest size.
2. Average over what the other rooms do. The midpoint of two vectors of equal length is shorter, so repeated averaging must stop changing the lengths. After that the disturbances of the 1000 rooms are nearly at right angles.
3. They are all contained in the disturbance by `s_+`, which is short. So some room `k` hears almost nothing.
4. In room `k` take the list and its product with `x`. The check `z'` tells the two apart, so together they are fair.
5. `a^k b` turns room `k` into the whole. So there is a fair list, hardly moved, of 1.8 times the size.

## Attempts
- *One page.* Not reached. The hotel and step 2 take most of the length.
- *Checks so far.* Small programs confirm the four rules on random states of the hotel for the rooms 0, 1, 2, 7, 500 and 999, the lengths of the words (at most 4015 letters), and the averaging inequality. They do not test steps 2 to 5 as a whole.
- *Errors on average (hyperlinear, sofic).* Not covered. The proof uses that an equation costs at most `2 delta |u|` for all matrices `u` alike, and this holds only in the operator norm.
