---
rg: 2
id: finite-memory-ghosts-give-bernoulli-paradox-proof
kind: route
title: Given everything outside sparse windows the fillings are independent, and partial isomorphisms collect them into full coins
target: finite-memory-ghosts-give-bernoulli-paradox
requires:
  - bernoulli-entropy-or-paradox
  - bernoulli-shifts-with-equal-base-entropy-are-isomorphic
---
Let `t: A^G -> X x X'` be the homeomorphism, and `mu` the uniform measure on `A^G`.

**The image of `mu` is a product measure.** The relation "`a` and `a'` differ at finitely many places" is preserved by equivariant homeomorphisms, and on `X x X'` it is the product of the two relations. On `A^G`, `mu` is the only
probability measure invariant under it. If `nu` and `nu'` are the marginals of the image of `mu`, then `nu` and `nu'` are invariant under the relations on `X` and `X'`, so `nu x nu'` is invariant under the product. By uniqueness it is the image of `mu`.
So `X x X' = B_(log|A|)` as measured actions.

**Step 1: a window with at least two fillings.** Changing one site of some `a` changes its `X`-part; otherwise the `X`-part would be constant on a dense set, hence constant. This happens on an open set of `a`, and the change of `x` stays inside a finite window
`V`. If `x` on `V` were almost surely a function of `x` off `V` there, then `a` and the changed `a'` would have the same `X`-part for almost every such `a`, a contradiction, because changing one site preserves `mu`. So with positive probability the law of `x` on `V`, given `x` off `V`, is not a point mass.

**Step 2: sparse windows are independent.** Let `Y = B_c`, a free ergodic action. Choose a measurable `M` in `Y` of positive measure, so sparse that every coordinate of `t(a)` and of `t^-1(x, x')` sees at most one enlarged window. Here the
windows are the translates of `V` at the places of `M` in the orbit of `y`, and an enlarged window contains all coordinates of `a` that depend on, or influence, the window.
- Condition on `y`, on `x'`, and on `x` off all windows. Then `a` is determined off the enlarged windows. Each remaining condition concerns the part of `a` in one enlarged window. So these parts are independent, first for finitely many windows
  and then, in the limit, for all.
- So the fillings of the windows by `x` are independent. As `x`, `x'` and `y` are independent, `x'` drops out: the fillings are independent given `y` and `x` off the windows.

**Step 3: windows of one kind.** The law of a filling is the image of a uniform measure on a finite set that depends on finitely many coordinates. So only finitely many laws occur. Fix a law `Q`, not a point mass, that occurs with positive
probability. There is one, by Step 1, since `y` is independent of `x`. Let `Z = (y, x off the windows)`, a factor of `Y x X`, and `M'` the set of `z` in `Z` whose window at the identity exists and has law `Q`. Given `z`, the fillings at the places of `M'` are i.i.d. with law `Q` and independent of all other fillings.

**Step 4: collecting.** Take `m` independent copies of `X` beside the same `Y`, and let `Z_m = (y, all copies off the windows)`. This action is free, because `Y` is, and ergodic, because it is a factor of a Bernoulli shift. The `i`-th copy gives a set `M'_i` in
`Z_m` of the measure of `M'`. If `m measure(M') >= s` for an integer `s`, then partial isomorphisms inside the orbit relation of `Z_m` move labels from the disjoint union of the `M'_i` onto `s` full copies of `Z_m`. The
labels are i.i.d. with law `Q` given `Z_m`, and `Q` does not depend on `z`. So they split off as an independent Bernoulli shift: `Y x X^m = B_(s H(Q)) x W`.

**Item 1.** Take `s H(Q) >= k`.

**Item 2.** Let `h_1 = log|A|`. By uniqueness of `mu`, as above, `B_(h_1) = B_(h_1) x X` as measured actions. So `B_(h_1 + c) = B_(h_1) x X^m x Y = B_(h_1 + s H(Q)) x W`, and `s H(Q)` can be made larger than `c` and as large as we like. So every
`B_k` is a direct factor of `B_(h_1 + c)`, for every `c > 0`.

**Item 3** is item 3(b) of `bernoulli-entropy-or-paradox`. []
