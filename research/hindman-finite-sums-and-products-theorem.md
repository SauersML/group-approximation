---
rg: 2
id: hindman-finite-sums-and-products-theorem
kind: claim
title: "However the positive integers are coloured with finitely many colours, some m of them have all their sums and all their products in one colour (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Monochromatic finite sums and products in the positive integers*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Monochromatic-finite-sums-and-products-in-the-positive-integers-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** For all `r, m >= 1` and every map `χ` from the positive integers to a set with `r` elements there are distinct positive integers `a_1, ..., a_m` such that `χ` takes one and the same value on all sums and all products of the `a_j` over nonempty subsets of
`{1, ..., m}`. For given real numbers `R` and `D` the `a_j` can be chosen with `a_1 > R` and with each later `a_d` larger than `R (s + q)^D`, where `s` is the sum and `q` the product of the earlier ones.

**The question it answers.** Hindman's conjecture on finite sums and products. Already the four numbers `x, y, x + y, xy` were open for more than two colours; Moreira had `x, x + y, xy` for all finite colourings. Over the rational numbers the full theorem was known before (Alweiss), and in large prime fields the case `x, y, x + y, xy` (Green and Sanders); by the paper, the step
from rational numbers to integers is more than clearing denominators. An infinite set with this property need not exist (Hindman).

**What it gives us.** A finite partition of a ring cannot keep sums and products apart. Two forms that can be quoted: (a) In every unital ring of characteristic zero, commutative or not, each finite colouring has such sets of every finite size, because the ring contains the positive integers.
(b) For all `r` and `m` there is a number `N` such that for every prime `p > N` each colouring of the field with `p` elements by `r` colours has such a set of `m` elements. This follows by compactness: some `N` works for all colourings of `{1, ..., N}`, with all sums and products
at most `N`, and these numbers stay distinct modulo `p`. (The same argument gives (b) already from the theorem of Alweiss over the rational numbers, and (a) for rings that contain the rational numbers; for other rings, for example the integral group ring of any group, (a) uses the theorem here.)
