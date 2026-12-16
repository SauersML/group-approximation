---
rg: 2
id: fourteen-equations-force-an-unknown
kind: claim
title: "Fourteen short equations in four letters: three of the letters determine an element for matrices of every size, with constants independent of the size, but no word in the three letters gives that element"
distinct_from:
  sofic-groups-have-nonsurjective-epimorphisms: that proves by compactness that some finite system of this kind exists; this writes one down, and it has four letters.
  nonhyperlinear-groups-with-few-relators: that has 13 relators, through a universal embedding and without a written list; the group here has 16 short relators that are written out.
  explicit-eighteen-relator-nonsofic-group: that is a simple group, Thompson's V with an involution, with 18 relators of total length 322; here the 14 equations have many solutions in finite groups, and the point is that they determine an unknown.
artifacts:
  - experiments/fourteen-equations-2026-12-16/check.py
---

**The card.** Four letters `a, c, k, u`. Write `[g,h] = g h g^(-1) h^(-1)` and

    b = kak,   d = kck,   D = u k u^(-1) k u.

The equations `E` are

    1-4     a^5 = k^2 = D^4 = (kD)^2 = 1
    5-7     u commutes with a, b, c
    8       d = D^(-1) c^(-1) D
    9       a commutes with [a,b]
    10-13   [a,c] commutes with a, c, d, D^2 c D^(-2)
    14      u d u^(-1) = [[c,a],[b,d]]

The three letters `a, c, k` are given. The question is what they say about

    y = u^(-1) d u.

**Theorem.**

1. *Finite matrices.* For every `eps > 0` there is `delta > 0` such that for every size `n`: if `(a, c, k, u)` and `(a_1, c_1, k_1, u_1)` are unitary `n x n` matrices that satisfy `E` up to `delta`, and `a, c, k` are within `delta` of `a_1, c_1, k_1`, then `y` and `y_1` are within `eps`. Distances are in the normalized Hilbert--Schmidt norm. In particular this holds for permutations of `n` points and the proportion of points where they differ.
2. *No formula.* For every finite list of words in `a, c, k` there is an exact solution in permutations of a finite set for which `y` differs from each word of the list at every point.
3. *Infinite matrices.* In the unitary group of some von Neumann algebra with a faithful normal trace, `E` has two exact solutions with the same `a, c, k` for which `y` and `y_1` are orthogonal in the trace, so their distance is `sqrt(2)`.

**Where the equations come from.** Over the Laurent polynomials in `X, Y` with coefficients in the field with 5 elements let

    a = e_12(1),   c = e_31(X),   b = e_23(1),   d = e_31(Y).

`k` is the flip that exchanges `a` with `b` and `c` with `d`, and `u` is the substitution that fixes `X` and sends `Y` to `XY`. Equation 14 says `e_31(XY) = [e_32(X), e_21(Y)]`. So `y = e_31(Y/X)`: the letters `a, c, k` only know polynomials, and `y` divides by `X`. In a finite world `1/X` is a positive power of `X`. Which power depends on the solution, so there is no formula. But the value is forced.

**A group from the same card.** Replace `k` by a letter `g` with `k = g^3`, replace `k^2 = 1` by `g^6 = 1`, and add that `g^2` commutes with `a` and `c`. This group has 4 generators `a, c, g, u` and 16 relators. It is not hyperlinear, so not sofic: `[g^2, y]` is not 1, but every homomorphism to a hyperlinear group sends it to 1.

**Limits.** `delta` is not explicit, because the theorem on internal commutants that we use gives no constant. The equations do not form a linear system game as they stand.

**Open problems.**

1. An explicit `delta(eps)`.
2. Fewer equations. 9 does not follow from the others: take `c = u = 1`, `a = (1 2 3 4 5)` and `k = (1 2)`. We do not know whether 11 or 13 follow, nor whether the theorem holds without 9, 11 or 13. For permutations we expect that 13 is not needed; see the first open problem of `commutants-normalized-without-ambient-gap`.
3. What is the smallest number of equations that force an unknown which is not a word in the given letters?

**Inputs and credit.** The method is due to OpenAI, G. Kun and A. Thom (https://arxiv.org/abs/2608.06222) for permutations, and to Thom (https://arxiv.org/abs/2609.27795), J. Liu, and V. Alekseev, J. Liu and Thom (https://arxiv.org/abs/2609.37761) for matrices; the pair with three variables and `SL_3(Z)` is Theorem E of Kun and Thom. The small groups with property (T) are of the type found by M. Ershov and A. Jaikin-Zapirain; we use the criterion of M. Kassabov (https://arxiv.org/abs/0911.1983, Theorem 1.2). New here: two variables and `SL_2(Z)` suffice (`commutants-normalized-without-ambient-gap`), and so the list is short. A first version had 18 equations; the AI referee of this page noticed that four of them follow from the others.

**Searched on 2026-12-16:** this graph for small presentations, compression pairs and equations; two web searches, on compression pairs without property (T) of the big group, and on finite systems of equations for unitary matrices that determine an unknown independently of the size. We found no earlier statement. Explicit systems that separate finite from infinite matrices are known: 1,417,152 linear equations by Gao, Yu and Zhi, https://arxiv.org/abs/2610.10248, and a polynomial in six variables by Wang and Zhi, https://arxiv.org/abs/2610.01536. They are about the existence of a solution or the value of a polynomial, not about an unknown that is forced.

## Attempts

* *One substitution instead of two, only `Y -> XY`.* Then nothing is forced in this way. The end of `commutants-normalized-without-ambient-gap-proof` gives matrix models with one compressor, exact except on one block of `L`, in which an element commutes with `Gamma` and not with `u^(-1) Gamma u`. A shorter card needs another way to exclude the drift.
