---
rg: 2
id: stable-finiteness-failure-gives-bernoulli-paradox-proof
kind: route
title: Beside a cheap coin the orbit relation has a simple ring, so several copies of the absorbed algebraic factor contain a full fair die
target: stable-finiteness-failure-gives-bernoulli-paradox
requires:
  - bernoulli-entropy-or-paradox
  - bernoulli-shifts-with-equal-base-entropy-are-isomorphic
---
`G` is infinite, since `M_n(F[G])` is finite-dimensional for finite `G`, and then `ST = 1` forces `TS = 1`. Put `q = 1 - TS`. Then `q` is a nonzero idempotent, `Sq = 0` and `qT = 0`.

**The orbit ring.** Let `Y = B_c` with `0 < c < log|F|`. This action is free and ergodic. Let `R` be its orbit relation and `[y]` the orbit of `y`. Let `A` be the ring of measurable functions `a: R -> F` with a bounded number
of nonzero entries in every row and every column, with the matrix product. It acts on `F^[y]`, the group of all functions on the orbit, by `(a x)(z) = sum over w of a(z, w) x(w)`.

- *A bundle.* `{(y, x) : x in F^[y]}` with `g(y, x) = (gy, x)` is the action `Y x F^G`: identify `x` with the function `k -> x(k^-1 y)` on `G`. `G` then acts on `F^G` by the shift, and Haar measure on `F^[y]` is the uniform product measure.
- *The group ring.* Put `a_g(z, w) = 1` if `w = g^-1 z`, and `0` otherwise. Then `a_g a_h = a_(gh)`, and `F[G]` embeds in `A`, because the action is free. The elements of `F[G]` act on `F^G` by right translations, which commute with the shift.
- *Idempotents.* For an idempotent `p` in `M_n(A)` let `D(p) = {(y, x) : x in p (F^[y])^n}`, with Haar measure on the fibres. This is an action of `G` over `Y`. If `p = ab` and `r = ba` for rectangular matrices over `A`, then
  `x -> bx` is an isomorphism `D(p) = D(r)` over `Y`. If `p` and `p'` are orthogonal idempotents, then `D(p + p') = D(p) x_Y D(p')`, the product over `Y`.

**Step 1.** Let `X = q (F^G)^n` with Haar measure. The map `x -> (Sx, qx)` is an isomorphism `(F^G)^n = (F^G)^n x X` with inverse `(y, z) -> Ty + z`. So `B_(h_1) = B_(h_1) x X` for `h_1 = n log|F|`. And `D(q) = Y x X`.

**Step 2: beside `Y`, the piece `X` contains a die at the points of a set `M`.** Some entry of `q`, multiplied by some `a_g`, has the form `c_0 + (sum over g in E of c_g a_g)` with `c_0 != 0` in `F` and `E` a finite set without the identity. The action is
free, so there is a set `M` in `Y` of positive measure that is disjoint from `gM` for all `g` in `E`. Multiplying by the indicator `1_M` on both sides leaves `c_0 1_M`. So `1_M = u q v` with a row `u` and a column `v` over `A`.
Then `p = (q v 1_M)(1_M u q)` is an idempotent with `pq = qp = p`, and `(1_M u q)(q v 1_M) = 1_M`. So `D(q) = D(1_M) x_Y D(q - p)`.

**Step 3: several copies contain a die at every point.** Let `m >= 1/measure(M)`. By ergodicity `Y` is a union of `m` disjoint measurable sets, each of which is moved into `M` by a partial isomorphism inside `R`. So the unit of `A` is equivalent to an
idempotent below the diagonal matrix with `m` entries `1_M`, hence to one below `diag(q, ..., q)`. The factor `D(1)` is `Y x F^G`. So
`Y x X^m = D(1) x_Y D(r) = F^G x W` for an idempotent `r`, where `W = D(r)` with its map to `Y`, an action of `G`.

**Step 4.** By Step 1, `B_(h_1 + c) = B_(h_1) x X^m x Y = B_(h_1) x F^G x W = B_(h_1 + log|F|) x W`, and `log|F| > c`. So the paradox of `bernoulli-entropy-or-paradox` holds at height `h_1 + c` for every small `c > 0`,
that is `h_0(G) <= n log|F|`. If it holds at `h` with gap `a`, then `B_h = B_(h + ma) x Z^m` for all `m`, so every `B_k` with `k` finite is a direct factor of `B_h`, and the same holds at every larger height. This is item 1.

**Items 2 and 3** are items 1, 3(b) and 4 of `bernoulli-entropy-or-paradox`. []
