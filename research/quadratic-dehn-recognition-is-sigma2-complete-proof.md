---
rg: 2
id: quadratic-dehn-recognition-is-sigma2-complete-proof
kind: route
title: Let a program count very slowly, and let the count be the factor in front of n^2
target: quadratic-dehn-recognition-is-sigma2-complete
requires: []
---

Let `W_0, W_1, ...` be the usual list of the recursively enumerable sets of natural numbers. The set `FIN` of all `i` with `W_i` finite is complete for `Sigma^0_2` (a textbook theorem).

**Upper bound in item 1.** For given `P` and `K`, the statement "`d_P(n) <= K n^2` for all `n >= 1`" says: for every word `w` and every van Kampen diagram for `w` over `P` there is a diagram for `w` with at most `K |w|^2` faces. The second quantifier is bounded, because there are only finitely many reduced diagrams to look at (or
finitely many products of at most `K |w|^2` conjugates of relators, with conjugators of bounded length). So the statement is `Pi^0_1`, uniformly in `P` and `K`, and "there is a `K`" is `Sigma^0_2`.

**The function.** Fix `i` and a program that lists `W_i` without repetition, at most one number in each step. For `r >= 1` let `m(r)` be the integral part of `log_2 log_2 (r+3)`, and let

```text
f(n) = 5 + (the number of elements of W_i that are listed in the first m(r) steps),      r = [n^(1/3)].
```

*`f` is suitable in the sense of Olshanskii, Definition 1.2.*

- `f` does not decrease, and `f(n)^3 = O(n)` because `f(n) <= 5 + m(r)`.
- For each `c > 1` there is a number `C_0(c)` with `m([(cn)^(1/3)]) <= m([n^(1/3)]) + C_0(c)` for all `n`. In each step at most one element is listed, so `f(cn) <= f(n) + C_0(c) <= (1 + C_0(c)) f(n)`. The constant does not depend on `i`.
- A nondeterministic machine `M_0` recognizes the values of `f`. On the input `a^k` it writes a word of an arbitrary length `r >= 1`, calculates `m(r)` by repeated halving, runs the program for `m(r)` steps, writes one letter for each element that is listed and five more, and accepts if this word has length `k`. Everything after the first
  phase takes `O(r)` steps, with a constant that can be calculated from `i`. So for `r = [n^(1/3)]` it accepts `f(n)` in time `O(n^(1/3))`. It accepts only values of `f`. A computation that accepts with the guess `r` has at least `r` steps, so `k = f(r^3) <= f(T^3)`, where `T` is its number of steps.

All constants and the machine can be calculated from `i`, as hypothesis E requires.

**The presentation.** By hypothesis E we can calculate from `i` a finite presentation `P_i` whose Dehn function `d` is equivalent to `F(n) = n^2 f(n)^3`: each of the two functions is bounded by `n -> c g(cn) + cn + c`, with `g` the other one and some `c`.

- If `W_i` is finite, then `f` is bounded, so `d(n) <= c F(cn) + cn + c <= K n^2` for some `K` and all `n >= 1`.
- If `d(n) <= K n^2` for all `n >= 1`, then `n^2 f(n)^3 <= c K (cn)^2 + cn + c`. So `f` is bounded, and `W_i` is finite, because `m(r)` goes to infinity.

So `i -> P_i` reduces `FIN` to the set of presentations with quadratic Dehn function. This proves item 1.

**Item 2.** *Lower bound.* We may assume that `g` does not decrease and that `g(n) >= n`, because a larger function with these properties can be calculated with the same oracle. By the limit lemma there is a computable function `g_s(n)` with `g_s(n) = g(n)` for all large `s`.

*A program that waits until the constant is large.* We construct programs `e(0), e(1), ...`. Write `P_M` for the presentation calculated from the program `e(M)`, let `l_M` be its length, and let

```text
B(M) = M + max { l_j : j <= M+1 }.
```

By the recursion theorem the programs may use the function `M -> e(M)`, hence also `P_M` and `B(M)`: the presentation is calculated from the program alone, and the function `f` is suitable for every program, so `B(M)` is defined whatever the programs do. The program `e(M)` works as follows. In stage `s` it has searched for `s` steps for words `w` that are trivial in the group of `P_M`; for each of them the area can be calculated. Let `k_s` be the largest `k <= s` such that one of these words, not empty, has area larger
than `k |w|^2`, and `0` if there is none. If `k_s <= g_s(B(M))`, the program lists a new number; otherwise it lists nothing.

- *The program lists only finitely many numbers.* Otherwise `P_M` is not quadratic, so `k_s` goes to infinity. But `g_s(B(M))` is constant from some stage on. So from some stage on nothing is listed, a contradiction.
- So `P_M` is quadratic. If `k_s <= g(B(M))` for all `s`, then a new number is listed in all late stages, a contradiction. So `k_s > g(B(M)) >= 0` for some `s`, and one word shows that `K_(P_M) > k_s > g(B(M))`.

*All large `N`.* As `K_(P_M) > g(B(M)) >= M`, infinitely many different presentations occur, so the numbers `l_M` are not bounded. Let `N >= l_0`, and let `M` be the largest number with `l_0, ..., l_M <= N`. Then `l_(M+1) > N`, so `B(M) > N`, and

```text
K(N) >= K_(P_M) > g(B(M)) >= g(N).
```

`BB` can be calculated with an oracle for the halting problem, and so can every function calculated from `BB`.

*Upper bound.* The second jump decides for each `P` of length at most `N` whether `d_P` is quadratic, by item 1 (upper bound). If it is, test `K = 1, 2, 3, ...`; each test is a `Pi^0_1` statement. The maximum of the results is `K(N)`. QED
