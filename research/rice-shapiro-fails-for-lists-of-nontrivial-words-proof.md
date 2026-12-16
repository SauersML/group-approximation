---
rg: 2
id: rice-shapiro-fails-for-lists-of-nontrivial-words-proof
kind: route
title: Friedberg's set, moved to groups in which all interesting commutators are equal to 1 or to one central element
target: rice-shapiro-fails-for-lists-of-nontrivial-words
requires: []
---

All groups have two named generators `x` and `t`. A *program for* `G` is a program that prints exactly the words in `x, t` and their inverses that are not 1 in `G`. Programs are numbered `0, 1, 2, ...`; we write `e` for the program and for its number.

## 1. The property

For `k >= 1` let

```text
a_k = [x, t^k x t^-k],        u_k = a_k  if k is odd,        u_k = a_1 a_k  if k is even.
```

These are words. For every program `e` (whether it is a program for a group or not) run `e` and wait for a number `n >= 2^e` such that `e` has printed all the words

```text
u_1, ..., u_n   and   u_n^-1 u_(n+1).
```

If this happens, let `n(e)` be the first such number that we see (the smallest one, if we see several at the same moment). Let `S` be the set of all numbers `n(e)`. A program can print `S`. If `n(e) < 2^k`, then `e < k`. So `S` has at most `k` elements below `2^k`, and **infinitely many numbers are not in `S`**.

The property `A` says that at least one of the following holds in `G`:

- **(1)** all `u_k`, `k >= 1`, are different from 1;
- **(2)** there is an `n` in `S` such that `u_1, ..., u_n` and `u_n^-1 u_(n+1)` are different from 1.

## 2. A machine confirms it

The machine gets a program `e` for `G`. It runs `e`, prints `S` at the same time, and stops as soon as one of these happens:

- `e` has printed the words of (2) for some `n` in `S`;
- `e` has printed `u_1, ..., u_m` with `m = 2^e`.

If `G` has `A`, the machine stops. Suppose that it stops. In the first case `G` has (2). In the second case, `u_1, ..., u_m` are not 1. If all `u_k` are different from 1, then `G` has (1). Otherwise let `n + 1` be the smallest number with `u_(n+1) = 1`. Then `n >= m = 2^e`, the words `u_1, ..., u_n` are not 1, and `u_n^-1 u_(n+1) = u_n^-1` is not 1. So `e` prints all these words at some time, and the number `n(e)` exists. It is in `S`, and `G` has (2) with `n(e)`. So the machine is right.

## 3. The groups

Let `M` be a set of positive integers with `1` in `M`. Let `N_M` be the group with generators `x_i`, `i` an integer, and `z`, and with the relations: `z` commutes with everything, `z^2 = 1`, `x_i^2 = 1`, and for `i != j`

```text
[x_i, x_j] = z  if |i - j| is in M,        [x_i, x_j] = 1  otherwise.
```

Every element is `x_{i_1} ... x_{i_s} z^ε` with `i_1 < ... < i_s` and `ε` in `{0, 1}`, in exactly one way. (One can define `N_M` as the set of pairs `(v, ε)`, with `v` in the vector space over `F_2` with basis `(x_i)`, and the product `(v, ε)(v', ε') = (v + v', ε + ε' + γ(v, v'))`, where `γ` is bilinear and `γ(x_i, x_j) = 1` if `i > j` and `i - j` is in `M`, and `0` otherwise.) The shift `x_i -> x_(i+1)`, `z -> z` is an automorphism. Let

```text
B_M = N_M x| <t>,        t x_i t^-1 = x_(i+1),        x = x_0.
```

`x` and `t` generate `B_M`, since `z = [x_0, x_1]`. In `B_M` we have `a_k = [x_0, x_k]`, so

**(3)** `a_k = z` if `k` is in `M`, and `a_k = 1` otherwise.

*The group `B_odd`.* Let `M` be the set of odd numbers. Then `a_k = z` for odd `k`, and `a_1 a_k = z` for even `k`. So **all `u_k` are equal to `z`**, and `B_odd` has the property `A`, by (1).

*The groups `B_n`, `n >= 1`.* Let `p = 2n + 1`, and let `M` be the set of all `k >= 1` whose distance to the nearest multiple of `p` is odd. For `k <= n` this distance is `k`, and for `k = n + 1` it is `n`. So `u_1 = ... = u_n = z`. If `n + 1` is odd, then `n` is even and `u_(n+1) = a_(n+1) = 1`. If `n + 1` is even, then `n` is odd and `u_(n+1) = a_1 a_(n+1) = z^2 = 1`. So

**(4)** in `B_n` we have `u_1 = ... = u_n = z != 1` and `u_(n+1) = 1`.

*`B_n` has `A` if and only if `n` is in `S`.* By (4), (1) does not hold. In (2) a number `m` in `S` must satisfy `u_1, ..., u_m != 1`, so `m <= n`, and `u_m != u_(m+1)`, so `m = n`.

*All these groups are residually finite.* In all cases there is a number `p` (`p = 2` for `B_odd`, `p = 2n + 1` for `B_n`) such that `|i - j|` is in `M` if and only if the distance of `i - j` to the nearest multiple of `p` is odd. Let `m > 1` be a multiple of `p`. Let `N(m)` be the finite group with generators `x_i`, `i` in `Z/m`, and `z`, and with the same relations; they make sense, because this distance depends only on `i - j` modulo `m`. As above, it has `2^(m+1)` elements, and `z != 1` in it. The shift modulo `m` is an automorphism. The map `x_i -> x_(i mod m)`, `z -> z`, `t -> t` is a homomorphism from `B_M` to the finite group `N(m) x| Z/m`: if `i != j` are equal modulo `m`, then `[x_i, x_j] = 1` in `B_M`, since the distance is 0, and both have the same image. Let `g != 1` be in `B_M`. If `g = t^j h` with `h` in `N_M` and `j != 0`, take `m > |j|`. If `g = x_{i_1} ... x_{i_s} z^ε` with `s >= 1`, take `m > i_s - i_1`. If `g = z`, take any `m`. Then the image of `g` is not 1.

## 4. No finite sets of words

Suppose that there are finite sets `A_1, A_2, ...` of words such that a residually finite group in which a program decides which words are 1 has `A` exactly if for some `i` no word in `A_i` is 1 in it. `B_odd` and all `B_n` are of this kind, because the normal form can be computed. The group `B_odd` has `A`. So there is an `i` such that no word in `A_i` is 1 in `B_odd`. Let `l >= 1` be a number such that all words in `A_i` have length at most `l`.

Whether a word of length at most `l` is 1 in `B_M` depends only on the numbers `k <= l` in `M`. Indeed, such a word is a product of a power of `t` and of at most `l` factors `x_i`, and the indices `i` that occur have distance at most `l` from each other; to bring the product into the normal form we need the relations between these `x_i` only. For `n >= l` the sets `M` of `B_odd` and of `B_n` have the same elements `k <= l`. So for all `n >= l` no word in `A_i` is 1 in `B_n`, and `B_n` has `A`. Hence all `n >= l` are in `S`. But infinitely many numbers are not in `S`, a contradiction. ∎

## Remarks

- *Lists instead of programs.* If the machine gets only the list and not the program, then the first guess is right: let `A_1, A_2, ...` be all finite sets of words after which the machine stops when it reads them, in some order, as the beginning of a list.
- *Finite quotients.* From a program that prints its finite quotients the property `A` is confirmed too, because such a program gives a program for the words that are not 1. Here the reason is visible: in the finite group `N(m) x| Z/m` for `B_odd`, with `m` even, all infinitely many words `u_k` are equal to `z`. One finite picture shows (1).
- *A test.* A small program computed `u_1, ..., u_39` in `B_odd`, and `u_1, ..., u_(n+1)` for `n <= 12` in `B_n` and in three finite quotients of each `B_n`. The results are as in (3) and (4).
