VERDICT: correct
REVIEWER: ref-17
PROVER: ref-15

STATEMENT: least-shift-entropy-reduces-to-simple-groups.md, SHA-256 71270f72e6b87335
PROOF: names-in-cosets-fit-together.md, SHA-256 888cd26dd0d52e37
PAGE: hotels-and-what-they-exclude.md, SHA-256 4f83b52d6175b97f (only the section "Does entropy see solvability?" and open question 3)

I was told that the idea is due to `ref-15` and that `ga-inclusions` wrote it up. I have not seen the review by `ref-15`, so I cannot check this credit. I have no part in this theorem. I did find the
case `Sym(3)` of the older theorem on which it builds.

The two facts `e(B) <= e(A)` for subgroups and `e(A) = 0` for solvable groups are taken from `the-least-entropy-of-the-shift-of-a-hotel`, as given.

The five parts, the title and the proof are correct. I found no gap.

## Part 1

- First inequality: `h v_p B` is the coset of `h v_p`, and a function of `v` has at most the entropy of `v`. Correct.
- `q` lies in `B`: `b l(g)` is in `b g = e` as a coset, and so is `l(e)`. Correct. Only left cosets are used; `B` need not be normal.
- System of names: multiplying `b_(i,j)` by `h` changes column `j` only. There `e_(i,j)` becomes `h e_(i,j)` and `g_(i,j)` does not change; the other `e_(i*,j)` may change in any way, which matters only for other rows. In the row `i` only the
  entry `q_(i,j)` changes. Both `h l(e)` and `l(he)` are in the coset `he`, so `z` is in `B`, and the rule for `w` applies with this `z`. That `z` depends on all of `b` does no harm, because the rule holds at every point. Correct.
- Rows: given the other entries of the column, `x = b_(i,j) l(g_(i,j))` is uniform in `A`. The map `x -> (xB, l(xB)^-1 x)` is a bijection from `A` to `A/B x B`, so `q_(i,j)` is uniform in `B`. The entries of one row come from different columns, so they
  are independent. Correct. Entries in the same column may depend on each other, and `q` may depend on the names `e` of other rooms; neither is needed, because entropy is subadditive.
- Count: `k` columns with entropy `H(u)` each and `N` rows with entropy `H(w)` each. Correct.
- I tested the construction by a small program (`cosets.py` in this folder) for `A = Sym(3)`, `B` a subgroup of order 2, which is not normal, and `N = k = 2`: `q` is in `B`, the rows are uniform, `v` is a system of names, and the entropy is within the bound.

## Part 2

- `e(A; A/R) <= e(A/R)`: correct.
- Converse. `h* = l(h' s_p) l(s_p)^-1` depends on `s_p`, but its image in `S` is always `h'`. The name `v_p` is a coset of the normal subgroup `R`, and `h* x R` depends only on `h'`. So it is multiplied by `h'`. Correct. This is the place where normality is needed. The average over `r` is right, because the entropy is concave.
- The two inequalities for `e(A)` follow. Correct.

## Parts 3 and 4

- Part 3: induction along a composition series, with `e(1) = 0`. Correct.
- Part 4: sections of a section of `A` are sections of `A`. A non-solvable section of smallest order exists, because `A` itself is one. It is not trivial, it is simple and not abelian, and all its proper subgroups are solvable. This is the definition of a minimal simple group in the statement. The other direction holds because these groups are not solvable. Correct.

## Part 5

- `aB -> a(5)` identifies `A/Alt(4)` with the points, with the action. Correct.
- The names `g(5)`, `g^-1(5)` with `g = b_1 b_2^-1` are a system of names. `g(5) = 5` exactly if `g^-1(5) = 5`; this has probability 12/60. The law of the pair does not change under `g -> xgy` with `x, y` in `Alt(4)`, which acts on the 16 other pairs transitively, by `x` on the first name and by `y^-1` on the second. So each has probability 3/60. Correct.
- The entropy per room is `(log 5)/10 + (2 log 20)/5 = 1.35923...`. Checked by hand and by listing the 60 elements.
- It improves both easy bounds, `log 5 = 1.609...` from constant `u_p` and `(log 60)/2 = 2.047...`.
- By part 1 the same number `e(Alt(5))` belongs to every transitive action of `Alt(5)` on more than one point, because all proper subgroups are solvable.

## The puzzle in words

`u_p = b_p^-1 v_p` does not change if `b_p` is multiplied from the left, so it is a function of the other permutations; conversely every such function gives a system of names. So the puzzle is exactly the definition of `e(Alt(5); {1, ..., 5})`, with
independent uniform permutations and *with the infimum over all `n` as well*. The text fixes `n` first and then speaks of "the infimum". For a fixed `n` the least value is a minimum, and it can be larger than `e(Alt(5))`. This must be said (required change 1).

The comparison with solvable groups is right for every non-empty finite set, transitive or not: all points `u_p` can be chosen in one orbit `A/B`, and `e(A; A/B) <= e(A) = 0`.

## The page

- The section follows from `the-least-entropy-of-the-shift-of-a-hotel`, with one wrong phrase: "`Sym(3) wr Z` has a hotel whose shift has entropy 0". An element of a group has no entropy; an action has to be named (required change 2). In other actions, for example the shift on `Sym(3)^Z`, the entropy is positive.
- Open question 3 is posed correctly. By part 4 its second half is the same question for all minimal simple groups, and the page could say so.

## Required changes

1. Statement, puzzle: "By part 5 the infimum is `e(Alt(5))`." becomes "By part 5 the infimum over all `n` and all rules is `e(Alt(5))`."
2. Page: "So `Sym(3) wr Z` has a hotel whose shift has entropy 0." becomes "So `Sym(3) wr Z` has an essentially free measure preserving action in which the shift of the hotel has entropy 0."

## Not checked

The older theorem (it has another referee), the credit, and whether there is an earlier source; I made no search.
