---
rg: 2
id: noisy-channels-over-groups-follow-rokhlin-entropy-proof
kind: route
title: "Proof: the channel is simulated with shared dice; the code uses a random code book whose dice are then written into the message"
target: noisy-channels-over-groups-follow-rokhlin-entropy
requires: []
---

Definitions and statements are those of `noisy-channels-over-groups-follow-rokhlin-entropy`. The numbers of theorems, lemmas and sections are those of the text that was read.

## The corollary

*Proof of the corollary from the theorem.* Let the alphabet be infinite. "If": a finite quotient of the source agrees with it up to `ε`. "Only if": let `M_1` be a finite quotient of `M`. Letter by letter, `M` is a function of `M_1` and of independent dice, so a code for `M` is a code for `M_1` with
dice at the sender. So `min(H(M_1), s(G)) <= C`, and `H(M_1)` is as close to `H` as we like. ∎

## 2.2 Only if: the channel can be simulated

Let `M` pass `W`, with dice `U` or without. Fix `ε`, and a code with error less than `ε`. Up to a further error `ε` the guess `M'(1)` depends only on `Y` at a finite set `F` of sites (and on `U`).

*Step 1: simulation.* Let `Q*` be the output law at capacity. Then `D(W(.|x) || Q*) <= C` for **every** input letter `x`. Let `K = (K_0, K_1)` be new dice. The orbit relation of a Bernoulli shift contains an aperiodic automorphism, so by Rokhlin's lemma `K_0` gives an equivariant family
of disjoint ordered cells of `n` sites that cover each site with probability at least `1 - δ`. Consider a cell with sites `c_1, ..., c_n` and inputs `x_1, ..., x_n`. Let `P = W(.|x_1) x ... x W(.|x_n)`, `Q = Q* x ... x Q*` and `λ = n(C + δ)`. The dice `K_1(c_1)`
give words `y_1, y_2, ...`, independent with law `Q`, and `u_1, u_2, ...` uniform in `[0,1]`. Let

    J = the first j with (P/Q)(y_j) <= 2^λ and u_j <= 2^(-λ) (P/Q)(y_j).

Then `y_J` has the law `P` conditioned on `{P/Q <= 2^λ}`. Under `P`, `log(P/Q)` has mean at most `nC` and variance at most `const n`. By Chebyshev's inequality the law of `y_J` is within `η` of `P` in total variation, uniformly in the inputs, and `η -> 0` as `n -> oo`.

*Step 2: its price.* Given `K_0` and the inputs, each trial succeeds with probability at least `2^(-λ)/2`. So the mean of `J` given `K_0` is at most `2^(λ+1)`. A positive integer variable with mean `u` has entropy at most `log(eu)`, so `H(J | K_0) <= λ + 3`. Put `q(c_1) = J`, and `q = 0` at all other sites. A site is
the first one of a cell with probability at most `1/n`, so `H(q(1) | K) <= C + δ + 3/n`.

*Step 3: decoding the simulated output.* Let `Y^` be `y_J` on each cell and a fixed letter elsewhere. It is a function of `(q, K)`. Given `(M, U, K_0)`, both `Y` and `Y^` are independent over the cells. So they can be coupled such that they differ at a given site with probability at most `η + δ`. Hence the decoder applied to `Y^`
has error at most `2ε + |F|(η + δ) <= 3ε`, if `δ` is small and then `n` is large. Let `E(g)` be `M(g)` where it errs and 0 elsewhere. Then `(q, E)` generates `M` together with `K` and `U`, so

    R(M | K, U) <= C + δ + 3/n + h(3ε) + 3ε log|A|.                                                     (2.1)

*Step 4: dice are worth nothing.* For a free action `M` and any dice, `R(M | dice) = R(M)` (Seward, 1602.06680, Corollary 1.3). Now let `ε -> 0`. ∎

## 2.3 If: a code with dice

Let `P*` be an input law at capacity. We say that a code with dice known to both ends has **standard form** if the dice are `(K_0, K_1)`, where `K_1(g)` is a list of `N + 1` independent letters of law `P*`, and

    X(g) = K_1(g)[m(g)],   m(g) in {0, ..., N} a function of M and K_0 only.

**Lemma 2.3.** *Let `J_1, ..., J_r` be ergodic processes over `G` on finite alphabets with an invariant joint law, and `H(J_1(1)) + ... + H(J_r(1)) < C`. Then `(J_1, ..., J_r)` passes `W` by codes in standard form.*

*Proof.* Let `δ` be small. As in 2.2, `K_0` gives ordered cells of `n` sites. We scatter them. Let `μ` be a symmetric probability on `G` with `μ(1) > 0` whose support generates `G`. Every site `g` rolls, with `K_0`, an element `v_g` with the law `μ*...*μ` (`j` factors), and joins the cell that contains `g v_g`;
new cells are ordered by further dice. Let `f` be the indicator of one letter of `J_i` at the site 1, minus its probability. The operator `T` of the random walk with steps in `μ` is self-adjoint with spectrum in `(-1,1]`, and on functions of mean 0 it does not have the eigenvalue 1, since `J_i` is ergodic. So `T^j f -> 0` in `L^2`.
Given the old cells and `J_i`, the sum of the values of `f` over a new cell has mean

    sum over the n sites w of the old cell of (T^j f)(w^-1 J_i),

and variance at most `n`, since the `v_g` are independent. The old cells are independent of `J_i`, so for large `j` and then large `n` the mean is below `δn/2` with probability near 1. So with probability near 1 every letter of every `J_i` has its right frequency in the new cell up to `δ`. In the same way the new cell has
between `(1 - δ)n` and `(1 + δ)n` sites. The number of such words is at most `N = 2^(n(C - 3δ'))` for some `δ' > 0` that does not depend on `n`, if `δ` is small. Let `m(g)` be the number of the word in the cell of `g`, and 0 if there is no cell or no such word. This is a random code book of rate below capacity, known to both
ends and independent of the words. So by Shannon's argument (joint typicality) the word of a cell is found with probability near 1. ∎

Now let `R(M) < C`. By Seward's generator theorem (1405.3604, Theorem 1.1) there is a finite generating partition with entropy less than `C`. Let `p(g)` be the name of the site `g`. Given `ε`, there is a finite set `S` such that `p` on `S` determines `M(1)` up to an error `ε`. The process `p` is ergodic, so by Lemma 2.3 it
passes with error less than `ε/|S|`. So `M` passes by codes in standard form. It remains to remove the dice.

## 2.4 If: removing the dice

**Lemma 2.4.** *If a source `M` passes `W` by codes in standard form, then it passes with dice at the sender only. If `M` is free, it passes without dice.*

*Proof.* We may assume `C > 0`. Fix `ε` and a code in standard form with error less than `ε`. After a small change, `K_0` has finitely many values, and there is a finite set `V` such that `m(g)` depends on `M` and `K_0` at the sites of `gV`, and the guess at `g` depends on the output and the dice at the sites of `gV`. The error is still
less than `2ε`. All this stays fixed. So the guess at 1 uses the dice at the sites of `V` and of `VV`. Let `r = 100` and `k = 2r(|V| + 1) + |V| + |V|^2`, and let `L -> oo`.

*Markers and seeds.* Let `D` be a random set of sites that contains each site with probability `L^(-3)`, independently. Each `d` in `D` has an independent uniform **seed**: a polynomial of degree less than `k` over a field with about `L^(9r)` elements. This takes `b = O(log L)` bits. Let `s_1, s_2, ...` be an enumeration
of `G`. A site `g` reads its dice from the first marker `d = g s_i`, `i <= L^4`: it evaluates the seed of `d` at the point `i` and turns the result into a value of the dice. If there is no such marker, which has probability at most `e^(-L)`, it takes a default value. Two sites with the same marker have different `i`. So, given `D`, the
dice at any `k` sites are independent and have the right law, up to `L^(-8r)` and up to default values.

*Pattern.* Choose a finite set `F` in `G`, the disjoint union of sets `F_0` and `F_(j,0), F_(j,1)` for `j = 1, ..., b`, each with `l = floor(L/(2b+1))` elements, such that `|gF n F| <= 2` for all `g != 1`. This is possible in every infinite group: choose the elements one by one; a new element `f` that avoids finitely many values
adds to each `g` at most the two representations `g = f f_1^(-1)` and `g = f_2 f^(-1)`. As `C > 0`, there is a letter `x_0` with `W(.|x_0) != Q*`, and a function `t` on the outputs with values in `[-1,1]`, with mean 0 under `Q*` and mean `a > 0` under `W(.|x_0)`.

*The code.* A marker `d` writes `x_0` at the sites of `dF_0` and, for each `j`, of `dF_(j,β)`, where `β` is the `j`-th bit of its seed. All other sites send `X(g) = K_1(g)[m(g)]`, with the dice read from the seeds. The receiver forms for each `g` the sums of `t(Y)` over `gF_0` and over the sets `gF_(j,β)`. He declares `g` a marker if
the first sum is at least `al/2`, and takes for the `j`-th bit the `β` with the larger sum. Then he reads the dice and decodes.

*The errors.* (i) Where `x_0` is written, the noise is independent. So the sum over a written set is at least `3al/4`, except with probability `exp(-cl)`. (ii) Suppose first that no marker writes. Given `D`, the letters `X` at any `2r` sites are independent with law `P*`: they use the dice at no more than `k` sites, and `m` does not depend
on `K_1`. So the outputs there are independent with law `Q*`, each of the `2b + 1` sums at `g` has a `2r`-th moment of at most `const l^r`, and it exceeds `al/8` with probability at most `const l^(-r)`. This is an average over all seeds, also over the seed of `g`. (iii) Now let the markers write, with the same noise. A marker other than `g`
changes at most 2 sites of `gF`, and more than `r` such markers meet `gF` with probability at most `L^(-r)`. So their effect on the sums is at most `4r`. The marker at `g` itself, if there is one, changes only the sets that it writes on, and these are treated in (i). (iv) So for large `L` marker and seed at a site are found correctly except with
probability `L^(-r/2)`. The dice at the sites of `V` and `VV` depend on at most `2|V|^2 L^4` sites, and a marker writes at a site of `V` with probability at most `|V| L^(-2)`. So the total error is at most `2ε + o(1)`. This proves the first statement: `D` and the seeds are dice of the sender.

*Without dice.* Let `M` be free. Then the product of `M` with any Bernoulli shift is weakly contained in `M`, jointly with `M` (Abért-Weiss; in the form needed here Seward, 1602.06680, Corollary 5.2). So there are markers and seeds that are functions of `M`, and whose joint law with `M`, on the finite set of sites that matters for the guess at 1, is
within `L^(-r)` of the law used above. ∎

This completes the proof of Theorem 2.1.
