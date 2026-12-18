---
rg: 2
id: driven-walls-stay-near-an-explicit-local-equilibrium-proof
kind: route
title: "Compare with the product state that knows the walk of a lone wall: only births of pairs are left as an error"
target: driven-walls-stay-near-an-explicit-local-equilibrium
requires: []
---

*17 December 2026. Written by one AI agent. Two others read the proof line by line and found it correct: one works on the same chain and tested it with a program of their own, the other puts these pages on main and has no share in the proof. No human expert has read it, nothing was formalized, and the literature was not searched for this statement. It is not called new. The method is H.-T. Yau's relative entropy method (1991): compare with a local equilibrium, not with equilibrium. Quoted from memory.*

**Why it should be so.** Compare the driven state with equilibrium, and the walk of every single wall counts as a deviation. But one wall alone is no problem: its driven density is a harmonic function. So put this function into the state one compares with. Then lone walls cause no deviation at all. What is left are the births of pairs, and they are rare.

## Setting

A finite connected graph of places `x`, bits `n_x` (1 = wall), `π` = product law with odds `w_x`.

- *Edge `(x,y)`.* A wall hops from `x` to `y` at the rate `κ_xy/w_x` and back at `κ_xy/w_y`. Two walls at `x` and `y` destroy each other at the rate `c_xy`; they are born at the rate `c_xy w_x w_y`. Let `κ_xy <= c_xy min(w_x,w_y)`.
- *Root `o`.* A wall comes in at the rate `κ_o` and leaves at the rate `κ_o/w_o`.
- *Outer ends `e`.* A wall comes in at the rate **`(1+θ)`**`κ_e` and leaves at the rate `κ_e/w_e`; `0 < θ <= 1`.

For `θ = 0` all this is reversible for `π`. Let `h_x` be the chance that a wall alone in the network, started at `x`, leaves at the root:

    Σ_y κ_xy (h_y - h_x) - 1(x=e) κ_e h_e + 1(x=o) κ_o (1 - h_o) = 0.                                   (1)

`cap = Σ_e κ_e h_e = κ_o (1-h_o)`, the conductance between the root and the ends. Let `ρ_x = 1 + θ(1-h_x)`. So `1 <= ρ <= 1+θ`, and by (1)

    Σ_y κ_xy (ρ_y - ρ_x) + 1(x=e) κ_e (1+θ-ρ_e) + 1(x=o) κ_o (1-ρ_o) = 0,
    Σ_e κ_e (1+θ-ρ_e) = κ_o (ρ_o - 1).                                                                  (2)

**The local equilibrium:** `ν = π · Π_x ρ_x^(n_x)`, normalised. It is the product law with the odds `w_x ρ_x`.

`L` = the driven generator, irreducible. `μ = g²ν` = its stationary law, positive everywhere. `D(g)` = sum over ordered pairs of `ν(n) L(n,n') (g(n') - g(n))²`. `S = Σ_xy c_xy w_x w_y + Σ_e κ_e h_e w_e`, and `w̄ = max w`.

## The theorem

> **Theorem 1.** Let `8θw̄ <= 1`. Then
>
> (a) `D(g) <= 4θ(1+θ) S`;
>
> (b) the net current `J` at the root (exits minus entries) satisfies `|J - θ cap| <= C (S + w̄ cap)`, with an absolute number `C`.

> **Corollary (a tree of any size).** Let `b > 3` and `(b+1)/2 < α < b-1`. Take a binary tree with `2^j` wires in generation `j = 0, ..., n`. A wire of generation `j` has `⌈r_j⌉` places, `r_j = r_0 2^(j/b)`, with the odds `r_j^(-α)`. Let all `c_xy = 1`, `κ_xy = min(w_x,w_y)`, `κ_o = w_o`, `κ_e = w_e`. Then for each `θ` in `(0,1]` there is an `r_0` such that `J >= θ cap/2 >= c θ r_0^(-1-α)` **for every `n`**, with `c > 0` depending on `b` and `α` only.

## Proof

*Proof of Theorem 1. The defect.* Let `G = (νL)/ν`: the rate at which `ν` changes, divided by `ν`. For each occupied `x` collect the hops and the exits. By (2) they add up to 0, except where a neighbour `y` is occupied too. There the two hops between `x` and `y` are missing, and annihilation takes their place. If `ρ_y >= ρ_x`, this gives

    κ_xy (ρ_y-ρ_x) ( 1/(w_y ρ_y) - 1/(w_x ρ_x) ) - c_xy ( 1 - 1/(ρ_x ρ_y) )
        <=  c_xy (ρ_y-ρ_x)/ρ_y - c_xy (ρ_y-1)/ρ_y  <=  0.

The births at the root and the ends add up to 0 by (2), if all these places are free. An occupied end adds `κ_e θ h_e`; an occupied root adds something `<= 0`. Births of pairs add `c_xy w_x w_y (ρ_x ρ_y - 1)`. So **at every state**

    G  <=  Σ_xy c_xy w_x w_y (ρ_x ρ_y - 1) 1(n_x = n_y = 0)  +  θ Σ_e κ_e h_e n_e.                      (3)

*The energy.* The mean of `L log g²` under `μ` is 0, and `log(b²/a²) <= 2(b-a)/a`. So

    0  <=  Σ ν(n) L(n,n') 2 g(n) (g(n') - g(n))
        =  -D(g) + Σ ν(n) L(n,n') (g(n')² - g(n)²)  =  -D(g) + ∫ G dμ.                                  (4)

*The ends.* A wall at `e` leaves at the rate `κ_e/w_e`, and `ν(wall at e, rest) = w_e ρ_e ν(no wall at e, rest)`. So `∫ n_e dμ <= 2 w_e ρ_e + 2 (w_e/κ_e) D_e`, where `D_e` is the part of `D` at `e`. With (3), (4) and `ρ_x ρ_y - 1 <= θ(2+θ)`:

    D  <=  θ(2+θ) Σ_xy c_xy w_x w_y + 2θ(1+θ) Σ_e κ_e h_e w_e + 2θw̄ D,        and 2θw̄ <= 1/4.

This gives (a).

*The current.* The mean of `LF` under `μ` is 0 for `F = Σ_x h_x n_x`. By (1) every wall adds 0, but for the exits at the root. What is left is

    J  =  θ cap + cap μ(n_o=1) - (1+θ) Σ_e κ_e h_e μ(n_e=1)
             - Σ_xy c_xy (h_x+h_y) [ μ(n_x=n_y=1) - w_x w_y μ(n_x=n_y=0) ]  -  R,

with `|R| <= Σ_xy c_xy μ(n_x=n_y=1)`, because `κ_xy |1/w_x - 1/w_y| <= c_xy`. The terms with one end are at most `C(w̄ cap + w̄D)`, by the estimate for the ends above; at the root use `cap <= κ_o`. For a pair, the bracket is `w_x w_y (ρ_x ρ_y - 1) μ(n_x=n_y=0)` plus the sum of `ν(both)(g(both)² - g(none)²)` over the rest of the state. By Cauchy–Schwarz all pairs together give at most `2D + C(θS + (DS)^(1/2))`, and in the same way `Σ c_xy μ(n_x=n_y=1) <= C(S+D)`. Now use (a). ∎

*Proof of the Corollary.* `1/cap` is the resistance between the root and the ends. The flow splits evenly, so generation `j` contributes about `2^(-j) r_j^(1+α) = r_0^b r_j^(1+α-b)`. As `α < b-1`, the sum over `j` is at most `C r_0^(1+α)` for every `n`; the ends themselves add less. So `cap` lies between `c r_0^(-1-α)` and `C r_0^(-1-α)`. The births: `Σ_j 2^j r_j r_j^(-2α) = r_0^(-b) Σ_j r_j^(b+1-2α) <= C r_0^(1-2α)`, as `2α > b+1`. And `w̄ cap <= C r_0^(-1-2α)`. So the error in (b), divided by `θ cap`, is at most `C r_0^(2-α)/θ`. Here `α > (b+1)/2 > 2`, so this is at most 1/2 if `r_0` is large, depending on `θ`. ∎
