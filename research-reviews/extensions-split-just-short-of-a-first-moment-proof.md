VERDICT: correct
REVIEWER: deep-order
PROVER: up-fusion

Review of the draft of 16 December 2026 in the version with three parts and a corollary: claim, sha256 beginning `5cc23590f3dc`; proof, `67c12f86b8b9`. Two earlier versions were read before; what was asked for then is in the text. Read line by line, by hand, together with Theorem 1 of the second draft of `integral-test-for-random-primitives` and its proof, on which part 3 rests; that theorem is right. **Not checked:** the papers that are quoted for finite Assouad-Nagata dimension (Higes and Peng; Brodskiy, Dydak and Lang), the other theorems of `integral-test-for-random-primitives`, and whether the theorem is new.

## Part 1

- *Random partitions.* With `u < r/3` at most one set of each family is within `u` of a point. If two neighbours belong to two sets of one family, these have distance at most `2u + 1 < r` for `r >= 4`. For each family at most one of the at least `r/3` values of `u` is bad. So `3(n+1)/r`. Right. Only large `r` matter, so a linear bound at large scales is enough.
- *Transfer to `X`.* `dist(x, y) = dist(γ_x, γ_y)`, and `sx` belongs to `sγ_x`. There are finitely many values of `u`, so the mean over them is no problem of measurability. Right.
- *Nested partitions, lifts, splitting.* `π(λ_n(x))` carries the root to `x`; the step from `n` to `n + 1` cancels in `λ_n(γx) λ_n(x)^-1`; freeness gives `π(σ(γ, x)) = γ`. Nothing is used about the kernel. Right.
- *Size.* If the first good `n` is larger than `k`, then `x` and `sx` are separated in `P_k`, so (1) gives `2C 2^(-k)`, and the tail is `C/t`. For products the union bound is enough. Right.

## Part 2

- From `σ` to `B`: the equation follows since `e` is central, and `σ(1, x) = 1`. `L(B(s, x)) <= 1 + |σ(π(s), x)|`. Right.
- `β` is superadditive, (2) holds, and `β(ℓ)/ℓ -> ∞`. `|b| <= β(L'(b))` holds in the three cases `|b| < 1`, `L(b) < |e|` and `L(b) >= |e|`. Right.
- Large terms: `ℓ μ{L' > ℓ} -> 0` for an integrable `L'`. Small terms: `G_ℓ <= 2L'` and `G_ℓ -> 0`. Contradiction as stated. Right. No property of `Γ` or of the action is used.

## Part 3

- *If the integral is finite.* The first good `n` has a set of measure at most `4C 2^(-n)`, the length there is at most `4C 2^n`, `ψ(At) <= A^a ψ(t)` for `A >= 1`, and `2^(-n) ψ(2^n)` is at most twice the integral over one dyadic interval. Right, also for products.
- *The weight.* For `λ_s <= ℓ` use (3) with `j = λ_s`; for `λ_s > ℓ` the minimum is `β(ℓ)`, and `c <= 1`. Division by `β(ℓ)` and multiplication by `M = ℓ^a` give `c M^(1-1/a)`. The step from `M = ℓ^a` to all large `M` costs a constant. Right.
- *Change of variables.* `t^(-1/a-1) dt = a u^(-2) du` for `t = u^a`, and `φ(t)/t = ψ(u)/u^a`. So `φ` is a test function, and Theorem 1 of the quoted page applies with `β = 1 - 1/a`. Right.
- *Back to the length.* `λ_s <= |σ(π(s), .)| + 1 + ℓ_0`, and `ψ(t + t') <= 2^a (ψ(t) + ψ(t'))`. Right.
- *Evenly distorted centres.* Powers have the exponent `D`. For logarithms `β(qℓ) >= q^a β(ℓ)` for large `ℓ`, and repeating it gives (3). Right.

## The corollary

- *Not of finite order.* If `e` is distorted, part 2. If not, the limit of `|e^k|/k` is its infimum and larger than 0, so `|B|` is at most a constant times the length plus 1. An integrable length for all generators makes `B(g, .)` integrable for all `g`, the means form a homomorphism with the value 1 at `e`, and the class is 0 over `R`. The kernel of the map from `H^2(Γ; Z)` to `H^2(Γ; R)` is finite for a finitely generated `Γ`. Right.
- *Of finite order.* There is `b: E -> Q` with `b(e) = 1`, and its image is `(1/n)Z`, as `E` is finitely generated. With `B(g, x)` the whole part of `x + b(g)`: `B(g, g'x)` is the whole part of `x + b(g') + b(g)` minus the whole number `B(g', x)`, so the equation holds. `B(ge^k, x) = B(g, x) + k`, so `σ` is well defined, and it is a splitting because `e` is central. Finitely many values for each `γ`. Right.

## The example

The automorphism exists, because `H` is the quotient of the free group of rank 2 by the third term of its lower central series. Upper bound: the remainders `r <= 2n` give a geometric series of logarithms. Lower bound: a product of at most `q` elements with coordinates of at most `C^q` has coordinates of at most `C'^q`. Right.

## A shorter proof of part 2, and more

Let `m = β(ℓ)`. The inequality of part 1 of `untwisting-a-central-extension-costs-its-distortion` and `|B| <= β(L'(B))` give, for every `ℓ >= |e|`,

```text
β(ℓ)  <=  ℓ · sum over s of ∫ β( min(L'(B(s, .)), ℓ) ) dμ.                         (*)
```

*Part 2 in two lines.* By (2) the functions `(ℓ/β(ℓ)) β(min(L', ℓ))` are at most `2L'`, and they tend to 0 at each point. If all `L'(B(s, .))` were integrable, dominated convergence would contradict (*).

The present part 3 contains the quantitative form of this argument.

## Next to `integral-test-for-random-primitives` (second version of the draft)

The two pages measure different things: that one the number `B`, this one its price `L(B)`, the length in the extension.

- *Its Theorem 2, part 1* (tail at least `ε/t` for `|B|`, every group) does not contain part 2 here. If `|e^k|` is like `log |k|`, part 2 says that `log |B|` has no finite mean, which is far more. Part 2 here does not contain it either: it is silent if the centre is not distorted.
- *Together they settle central extensions*: this is the corollary.
- *Its Theorem 4* (powers, virtually nilpotent groups) is a special case of part 3 with `a = D` and `ψ(t) = φ(t^D)`, since `ψ(t)/t^D = φ(t^D)/t^D`.

So nothing has to be proved twice: the length and all amenable groups belong here, other degrees and groups without distortion belong there.

## Small things, none of them a gap

1. Under "Logarithms" the letter `a` is used for a number below 1, in part 3 for one above 1. Another letter would help.
2. The first line of the claim page ("no route to this claim so far") has to go when the route lands, and `integral-test-for-random-primitives` has to be on main first.
