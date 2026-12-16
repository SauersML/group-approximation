---
rg: 2
id: infinite-group-with-small-involution-centralizers-proof
kind: route
title: "Finitely supported functions on a Burnside group and a parity condition"
target: infinite-group-with-small-involution-centralizers
requires: []
---
This is the proof of B. G. Di Siena ([note on Problem 20.56](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/10/20-56.pdf)), in our words. The one input from outside is S. I. Adian's theorem that `B(2, n)`, the group with two generators `a, b` and the relations `w^n = 1` for all words `w`, is infinite for every odd `n ≥ 665`.

**The groups.** Let `H = B(2, n)`. The map `a ↦ a^-1`, `b ↦ b^-1` defines an automorphism `α` of `H` with `α² = 1`, because it maps `n`-th powers to `n`-th powers. Let `Q` be the semidirect product of `H` with a group `{1, τ}` of order 2, where `τhτ = α(h)`. It acts on the set `Ω = H` by

`h · x = hx` and `τ · x = α(x)`.

*The stabilizer of a point has order 2:* `h · x = x` only for `h = 1`, and `τh · x = x` means `α(hx) = x`, that is, `h = α(x)x^-1`. So for a finite nonempty subset `S` of `Ω` there are at most `2|S|` elements `q ∈ Q` with `q · S = S`.

Let `V` be the group of the functions `f : Ω → F_2` with finite support, with basis `e_x` for `x ∈ Ω`. The group `Q` acts on it by `q · e_x = e_(q·x)`. Let `W` be the semidirect product of `V` and `Q`, with the elements `(q, f)` and

`(q, f)(r, v) = (qr, f + q · v)`.

Let `ε : Q → F_2` be the homomorphism with kernel `H`, and let `|f|` be the sum of the values of `f`. As `|q · f| = |f|`, the map `(q, f) ↦ ε(q) + |f|` is a homomorphism. Let `K` be its kernel, the set of all `(q, f)` with `|f| = ε(q)`.

**Step 1.** *The centralizer `D` in `K` of an involution `z = (q, f) ∈ K` has a normal elementary abelian 2-subgroup of finite index.*

*Proof.* We show that there is a finite nonempty set `S ⊆ Ω` with `r · S = S` for all `(r, v) ∈ D`. Then the image of `D` in `Q` has at most `2|S|` elements, and the kernel `D ∩ V` is as desired. From `z² = 1` we have `q² = 1` and `q · f = f`.

*Case `q = 1`.* Then `f ≠ 0`. If `(r, v)` commutes with `(1, f)`, then `r · f = f`. So the support `S` of `f` works.

*Case `q ≠ 1`.* The group `H` has odd exponent, so it contains no involution, and `ε(q) = 1`. As `z ∈ K`, the support of `f` has an odd number of elements. It is mapped to itself by `q`, and `q² = 1`. So the set

`S = {x ∈ Ω : q · x = x and f(x) = 1}`

has an odd number of elements, and it is finite and not empty. Let `(r, v) ∈ D`. Then `qr = rq` and `f + q · v = v + r · f`. By the first equation `r` permutes the fixed points of `q`. At such a fixed point `x` we have `(q · v)(x) = v(q^-1 · x) = v(x)`. So the second equation gives `f(x) = (r · f)(x) = f(r^-1 · x)`. Hence `r · S = S`. ∎

**Step 2.** *The generators.* Let `m = (n + 1)/2`, so `2m = n + 1`. Put

`s_0 = (τ, e_1)`, `s_1 = (τa^-1, e_(a^m))`, `s_2 = (τb^-1, e_(b^m))`,

and let `G` be the subgroup of `W` that they generate.

*They are involutions in `K`.* The first components are not in `H` and the second ones have one-point support, so all three are in `K` and none is 1. We have `τ · 1 = 1`, so `s_0² = 1`. We have `(τa^-1)² = (τa^-1τ)a^-1 = aa^-1 = 1` and `τa^-1 · a^m = α(a^(m-1)) = a^(1-m) = a^m`, because `2m - 1 = n` and `a^n = 1`. So `s_1² = 1`, and in the same way `s_2² = 1`.

*They are conjugate in `G`.* Let `u = s_1 s_0`. As `τa^-1τ = a` and `τa^-1 · 1 = a`,

`u = (a, e_(a^m) + e_a)`, and `u^n = (a^n, Σ_(j<n) (e_(a^(m+j)) + e_(a^(1+j))))`.

Both `m + j` and `1 + j` run through all residues modulo `n`, and `a^n = 1`. So the two sums are equal, and `u^n = 1`. From `s_0 u s_0 = s_0 s_1 = u^-1` we obtain `u^m s_0 u^-m = u^(2m) s_0 = u s_0 = s_1`. In the same way `s_2` is conjugate to `s_0`.

**Step 3.** *Conclusion.* The image of `G` in `Q` contains `τ`, `τ · τa^-1 = a^-1` and `τ · τb^-1 = b^-1`, so it is `Q`. As `H` is infinite, so are `Q` and `G`. For `w ∈ W` the image of `w²` in `Q` lies in `H`, so `w^(2n)` lies in `V` and `w^(4n) = 1`. Finally `G ≤ K`. So the centralizer in `G` of an involution of `G` is a subgroup of the group `D` in Step 1, and it also has a normal elementary abelian 2-subgroup of finite index. ∎
