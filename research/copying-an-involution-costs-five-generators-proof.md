---
rg: 2
id: copying-an-involution-costs-five-generators-proof
kind: route
title: "Two conjugates of a marked element of order 2 cancel outside the marked places; four arrangements of blocks form a square, and a long word is a walk around it"
target: copying-an-involution-costs-five-generators
requires: []
---

Notation as in the target. Elements act from the left. That `g` *is* `h` *behind* a letter `x` means `g(xw) = x h(w)` for all words `w`. The elements `D(g)` and `[A|B; r]` below fix the first letter of every word.

Two facts are used all the time. `m : Q -> m(Q)` is an isomorphism (induction on the length of words; behind a letter of `F` one sees that it is injective). And `Q` and `m(Q)` have only 1 in common, since `m(q)` fixes the first letter of every word.

For disjoint sets `A`, `B` of `N` letters each, and `r in Q`, write

    [A|B; r] = p m(r) p^-1,     p in Q with p(Y) = A and p(F) = B.

This is `m(r)` behind the letters of `A`, `r` behind those of `B`, and trivial elsewhere. So it does not depend on `p`. Such `p` exist: a transposition of two letters of `F` makes `p` even if necessary. (For `N = 1` we use the notation only for a given `p in Q`.) We say that `p` *carries* `(Y|F)` to `(A|B)`.

## 1. Five are enough

Let `N = 2b`, and let `Y1`, `Y2` be the halves of `Y`, with `b` letters each. Let `R` be a set of `b` letters outside `Y u F`; it exists as `|X| >= 3N`. Let `I` be the set of elements of order 2 of `Q`, and `i in I`. Then `m(i)^2 = 1`, and

    (1)   D(i)    = [F | Y1 u R; i] [F | Y2 u R; i],
          D(m(i)) = [Y1 u R | F; i] [Y2 u R | F; i].

First line: behind `F` stands `m(i)^2 = 1`, behind `R` stands `i^2 = 1`, and behind each letter of `Y` exactly one factor acts, as `i`. Second line: behind `F` stands `i^2 = 1`, behind `R` stands `m(i)^2 = 1`, and behind each letter of `Y` exactly one factor acts, as `m(i)`. In both lines the two factors commute.

If `p`, `p'` carry `(Y|F)` to the two pairs, the product is `p . m(i) . p^-1 p' . m(i) . p'^-1`, with 5 elements of `S`. This proves item 1.

## 2. Fewer are not enough

Let `c != 1` be in `Q`, let `g = D(c)` or `g = D(m(c))`. If `g` is not in `G`, there is nothing to prove. Otherwise write `g` as a product of elements of `S`, as short as possible. Then no factor is 1, and neighbours are of different kinds (one in `Q`, one in `m(Q)`), since otherwise they could be joined. Let `k` be the number of factors in `m(Q)`. So

    g = q_0 m(r_1) q_1 m(r_2) ... q_(k-1) m(r_k) q_k,

with `r_j != 1`, and `q_j != 1` for `0 < j < k`; `q_0` and `q_k` may be missing, and then we put them equal to 1. As `g` fixes all first letters, `q_0 q_1 ... q_k = 1`. With `p_j = q_0 ... q_(j-1)`, `A_j = p_j(Y)`, `B_j = p_j(F)`,

    g = [A_1|B_1; r_1] ... [A_k|B_k; r_k].

If `q_0` is missing, then `(A_1|B_1) = (Y|F)`. If `q_k` is missing, then `p_k = 1` and `(A_k|B_k) = (Y|F)`.

*`k >= 3`.* There are at least `k - 1` factors in `Q`, so at least `2k - 1 >= 5` factors in all.

*`k = 0`.* Then `g = q_0 = 1`, but `g != 1`.

*`k = 1`.* Then `g` is `m(r_1)` behind the letters of `A_1` and `r_1` behind those of `B_1`, and both are different from 1. Behind every letter `D(c)` is `c` or 1, both in `Q`, but `m(r_1)` is not in `Q`. And `D(m(c))` is `m(c)` or 1, both in `m(Q)`, but `r_1` is not in `m(Q)`.

*`k = 2`.* We show that neither `q_0` nor `q_2` is missing. Then there are 5 factors. It is enough to treat `q_0`: the inverse of `g` is `D(c^-1)` or `D(m(c^-1))`, and in the inverse word `q_0` and `q_2` change places. So let `q_0` be missing, that is, `(A_1|B_1) = (Y|F)`.

- Let `g = D(c)` and `y in Y`. Behind `y` stands `c`. The first factor is `m(r_1)` there, and the second one is 1, `m(r_2)` or `r_2`. So `c` is `m(r_1)`, `m(r_1 r_2)` or `m(r_1) r_2`. In the first two cases `c` is in `Q` and in `m(Q)`, so `c = 1`. In the third case `m(r_1) = c r_2^-1` is in `Q`, so `r_1 = 1`. Both are excluded.
- Let `g = D(m(c))`. Behind each `f in F` stands 1. The first factor is `r_1` there. So the second one is `r_1^-1 != 1` there. This is not in `m(Q)`, so `f` is in `B_2`, and `r_2 = r_1^-1`. Hence `B_2 = F`. Now let `a in A_2`. If `a in Y`, then behind `a` stands `m(r_1) m(r_2) = 1`, but it should be `m(c)`. If `a` is not in `Y`, it is not in `F = B_2` either, so behind `a` stands `m(r_2) != 1`, but it should be 1. Both are impossible.

This proves item 2. Of the sizes of `Y`, `F` and `X` we used only that `Y` and `F` are not empty.

## 3. A walk around a square

Let `N = 2b`. The four pairs in (1) are the corners of a square:

    V1  = (F | Y1 u R)   ---   V2  = (F | Y2 u R)          for i in I
         |                          |
    V1' = (Y1 u R | F)   ---   V2' = (Y2 u R | F)          for m(i) in m(I)

*For each side of the square there is `a in I` that exchanges its two ends.* For the two horizontal sides let `a` exchange `Y1` with `Y2` (number the letters and exchange equal numbers). These are `b` transpositions; if `b` is odd, multiply by a transposition of two letters of `F`, which keeps `F` as a set. For the left side let `a` exchange `F` with `Y1 u R`, for the right side `F` with `Y2 u R`. These are `N` transpositions, an even number.

As `|X| >= 3N >= 6`, `Q` is simple, and `I` is not empty and closed under conjugation. So `I` generates `Q`. Let `h` be such that every element of `Q` is a product of at most `h` elements of `I`. Let `S' = I u m(I)`. Call a product

    (2)   q . m(i_1) . t_1 . m(i_2) . t_2 ... t_(n-1) . m(i_n) . q'       with all i_k, t_k in I, and any q, q' in Q

a *good word of size* `n >= 1`. It has at most `2n + 1` factors in `S`.

**(3)** *If `g` has a good word of size `n`, then `D(g)` has a good word of size at most `4n + 4h`.*

*Proof.* Write `q` and `q'` as products of at most `h` elements of `I`. So `g = s_1 ... s_e` with `s_j in S'` and `e <= 2n - 1 + 2h`. As `D` is a homomorphism, `D(g) = D(s_1) ... D(s_e)`. By (1) each `D(s_j)` is a product of two factors, which belong to the two ends of the upper side if `s_j in I`, and of the lower side if `s_j in m(I)`. Their order is free. Choose it for `j = 1, 2, ...` one after the other: if `s_j` and `s_(j+1)` are of different kinds, let `D(s_(j+1))` start at the corner above or below the one where `D(s_j)` ends; if they are of the same kind, let it start at the end of that side where `D(s_j)` does not end, so that the walk goes back along it. Then

    D(g) = [B_1; r_1] [B_2; r_2] ... [B_(2e); r_(2e)],     r_j in I,

where `B_1, B_2, ...` is a walk on the square: `B_(j+1) = a_j(B_j)`, and `a_j in I` belongs to a side. Let `p_1 in Q` carry `(Y|F)` to `B_1`, and let `p_(j+1) = a_j p_j`. Then `p_j` carries `(Y|F)` to `B_j`, and `t_j = p_j^-1 p_(j+1) = p_j^-1 a_j p_j` is in `I`. So

    D(g) = p_1 m(r_1) p_1^-1 . p_2 m(r_2) p_2^-1 ...  =  p_1 . m(r_1) . t_1 . m(r_2) . t_2 ... t_(2e-1) . m(r_(2e)) . p_(2e)^-1,

a good word of size `2e <= 4n - 2 + 4h`. QED

*The count.* Let `s in S'`. By (1), `D(s)` has a good word of size 2: walk along one side. So by (3), for `l >= 1`, `D^l(s)` has a good word of size `n_l` with `n_1 = 2` and `n_(l+1) <= 4 n_l + 4h`, hence `n_l + 4h/3 <= 4^(l-1) (2 + 4h/3)`. So it is a product of at most `2 n_l + 1 <= 4^l (1 + 2h/3) - 8h/3 + 1 <= 4^l (1 + 2h/3)` elements of `S`, as `h >= 1`; for `l = 0` this is clear. Every element of `S` is a product of at most `h` elements of `S'`, since `m` is a homomorphism. So item 3 holds with `C0 = h (1 + 2h/3)`. QED

## 4. The same with half as many letters in `F`: four equal blocks

Change the group: let `F` have only `b = N/2` letters, `b >= 2`, let `Y` be as before, and let `|X| >= 2N`. Let `R` be a set of `b` letters outside `Y u F`, and write `[A|B; r]` for `|A| = N`, `|B| = b`. Then the items 1 and 3 hold again, and also item 2. The four blocks `Y1`, `Y2`, `F`, `R` have equal size, and the square is

    V1  = (F u R | Y1)   ---   V2  = (F u R | Y2)          for i in I
         |                          |
    V1' = (Y1 u R | F)   ---   V2' = (Y2 u R | F)          for m(i) in m(I)

*Proof.* The product of the two upper conjugates for `i` is `D(i)`: behind `F` and `R` stands `m(i)^2 = 1`. The product of the two lower ones is `D(m(i))`: behind `F` stands `i^2 = 1`, behind `R` stands `m(i)^2 = 1`. Now each side of the square exchanges two whole blocks: `Y1` with `Y2` (both horizontal sides), `Y1` with `F` (left), `Y2` with `F` (right). If `b` is odd, multiply by a transposition of two letters of `R`; this block stays in place in all four cases. The rest is as in Section 3 (`Q` is simple, as `|X| >= 2N >= 8`), and Section 2 used no sizes. QED

A drawing of this case with `b = 9`, by the AI agent short-count, is in `notes/new-branches/four-blocks.pdf`.

## 5. Checked by a program

`research/artifacts/copying-an-involution-costs-five-generators/least.py` (pure Python, small cases; it proves nothing).

- Item 1 as permutations of all words of length 3 to 5, for `N = 2, 4, 6, 18` and a few random `i`.
- Item 2: a search with the exact word problem of `G`, for `X` with 5 letters, `N = 2`, all choices in `Alt(X)` with at most three marked elements. It finds 5 for elements of order 2 and nothing shorter. There the predicted number 5 was written down before the first run.
- Item 3 as permutations, for the levels `l <= 4` with `N = 2` and `l <= 2` with `N = 4` and `N = 18`. For `N = 18`, `|X| = 45` the words for `D^l(i)` have 5, 29, 125, 509, 2045, 8189 factors in `S` for `l = 1, ..., 6`; those for `l >= 3` were only counted, not tested. (Before each step the program writes the two ends `q`, `q'` as products of elements of `I`, here two each. In the final word each end is one factor.)

- Section 4: the words and the four sides of the square for `N = 4, 6, 18`. For `N = 18`, `|X| = 36` the words for `D^l(i)` have 5, 25, 105, 425, 1705, 6825 factors in `S` for `l = 1, ..., 6`; again only `l = 1, 2` were tested as permutations. (Here `q` is one element of `I` before each step after the first, and `q'` is a product of two. So `n` marked factors become `4n + 4`.)

Some of these cases have fewer than `3N` letters; the words of Section 1 need only `5N/2`. The program was written for more than this page: its notes on amenability are superseded by `three-marked-letters-are-not-amenable`.
