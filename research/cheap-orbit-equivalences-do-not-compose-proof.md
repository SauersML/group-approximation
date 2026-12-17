---
rg: 2
id: cheap-orbit-equivalences-do-not-compose-proof
kind: route
title: "Two transformations with the same cells and different letter runs: the letters have to be collected twice, and only one collection is cheap"
target: cheap-orbit-equivalences-do-not-compose
requires: [odometer-price-is-decided-by-names, prices-of-orbit-equivalence-with-odometers]
---

Theorem A, the class `Φ` and φ-LK are those of `odometer-price-is-decided-by-names` and its proof. Theorem C is part 5 of `prices-of-orbit-equivalence-with-odometers`. Propositions 1 and 2 and the family of transformations are in Section 2 of `prices-of-orbit-equivalence-with-odometers-proof`.

`φ` is *metric-compatible* if it is nondecreasing and subadditive, `φ(0) = 0`, `φ(t) > 0` for `t > 0`. Then the least concave function above `φ` is at most `2φ`. So we may always replace `φ` by a concave function: the integrability conditions are the same.

**Theorem.** *Let `φ` be metric-compatible. "φ-integrably orbit equivalent" (both cocycles) is an equivalence relation on the ergodic transformations if and only if `φ` is bounded or `liminf φ(t)/t > 0`.*

*More precisely: if `φ` is unbounded and `φ(t)/t -> 0`, there are ergodic transformations `T` and `Q` of entropy 0 such that*

- *`T` and `Q` are φ-integrably orbit equivalent,*
- *`Q` is φ-integrably orbit equivalent to every odometer,*
- *`T` is φ-integrably orbit equivalent to no odometer.*

*Two easy cases.* For bounded `φ` all ergodic transformations are equivalent (Dye). If `φ(t) >= at - b` with `a > 0`, both cocycles are integrable, so by Belinskaya's theorem the relation is conjugacy up to a flip. A concave `φ` with `liminf φ(t)/t = 0` has `φ(t)/t -> 0`. So the second part is what we have to prove. Let `φ ∈ Φ` be unbounded, `φ(1) <= 1`.

## 1. The two transformations

We use the family of `prices-of-orbit-equivalence-with-odometers-proof`, Section 2, twice, with the same `q_i = 2^(i+5)`, the same types and polynomials, and the same heights `H_i`. At the step from `i` to `j = i+1` write `q = q_i`. There will be numbers

    R < ρ < ρ' < R'     (depending on j),

where `ρ/R`, `ρ'/ρ`, `R/H_i` and `R'/(qρ')` are integers. The new blocks of type `f` are

    for T:   B_f  = ( product over t of ( product over s of (s, f(s)+t)^(R/H_i) )^(R'/(qR)) )^N,
    for Q:   B'_f = ( product over t of ( product over s of (s, f(s)+t)^(ρ/H_i) )^(R'/(qρ)) )^N.

So both have cell runs of the same length `R'` in the same order. The letter runs have length `R` in `T` and the larger length `ρ` in `Q`. Both words contain each letter equally often and have the same length `H_j = NqR'` in points.

**Choice of the numbers.** Given `j >= 2`, `q` and `H_i`, put `ρ = 2^(5j+5) q⁴ R`. Let `u` be the least integer with `φ(u) >= 2^j qR`. If `R` is large, then `u/R` is as large as we like, since `2^j qR <= φ(u) = o(u)`; and `φ(u) <= φ(u-1) + φ(1) <= 2^j qR + 1`. Let `ρ'` be a multiple of `ρ` with `2^(3j+2) qu <= ρ' <= 2^(3j+3) qu`. Let `R'` be the least multiple of `qρ'` with `φ(2^(-j) R') >= 2^j u`. Then, for `R` large enough depending on `j` and `q`:

    (a)  φ(2qρ)/R  <=  2^(5j+6) q⁵ · φ(R)/R  <=  2^(-j);
    (b)  φ(2q²ρ')  <=  2^(3j+4) q³ φ(u)  <=  2^(3j+4) q³ (2^j qR + 1)  <=  2^(4j+5) q⁴ R  =  2^(-j) ρ;
    (c)  φ(2^(-j) R')  <=  2^j u + φ(qρ')  <=  2^j u + qφ(ρ'),  so
         φ(2qR')  <=  2^(j+1) q (2^j u + qφ(ρ'))  <=  2^(-j) ρ' (1/2 + 2^(2j+1) q² φ(ρ')/ρ')  <=  2^(-j) ρ';
    (d)  φ(u) >= 2^j qR   and   φ(2^(-j) R') >= 2^j u.

At last choose `N` with `H_j >= 4^j qR'` and `φ(2H_j)/H_j <= 2^(-j)`, and `R >= 2^j H_i` from the start. `T` and `Q` are ergodic with entropy 0, as shown there.

**`Q` is φ-OE to every odometer.** This is Proposition 1 for `Q`: its `R_j` is our `ρ`, its `ρ_j` is our `ρ'`. By (b) and (c) the two terms are at most `1/ρ + 2^(-j)` and `1/ρ' + 2^(-j)`. So `Q` is φ-LK, and Theorem A applies.

**`T` is φ-OE to no odometer.** By (d) Proposition 2 applies to `T`. So `T` is not φ-LK, and Theorem A applies.

## 2. An orbit equivalence between `T` and `Q`

*The bijections.* For each type `f` of level `j` there is a bijection `θ_f` between the places of the word `B_f` and the places of `B'_f` that preserves the letters (the types of level `i`): in each cell run divide the periods of `B_f`, of length `qR`, into groups of `ρ/R` consecutive ones. The `g`-th group has the length `qρ` of the `g`-th period of `B'_f`. The `e`-th letter run of `(s, f(s)+t)` in the `g`-th group goes to the `e`-th piece of length `R` of the letter run `(s, f(s)+t)^(ρ/H_i)` in the `g`-th period.

Measured in points, `θ_f` has breaks at the ends of the pieces of length `R`, on both sides, with jumps at most `2qρ`. The break at the end of a cell run is not worse, since `θ_f` maps each cell run onto the cell run at the same place.

*The orbit equivalence.* A point `x` of the space of `T` is given by its types `ℓ_j(x)` and its heights `h_j(x) ∈ [0, H_j)` in the blocks of all levels `j`. Define bijections `Θ_(j,f)` of `[0,H_j)` by `Θ_1 = id` and, for `k` a place in `B_f` with the letter `l`, `0 <= h < H_i`,

    Θ_(j,f)(kH_i + h) = θ_f(k) H_i + Θ_(i,l)(h).

Since `θ_f` preserves the letters, the maps are compatible: `(ℓ_j, h_j) -> (ℓ_j, Θ_(j,ℓ_j)(h_j))` for all `j` together define an isomorphism `Ψ` of the space of `T` onto the space of `Q`. (At each level all towers have the same measure in both spaces.) For almost every `x` the points `x` and `Tx` are in the same block of level `j` for all large `j`, so `Ψ(x)` and `Ψ(Tx)` are in the same block of level `j`, and the difference of their heights is the same for all large `j`. So they are in the same orbit of `Q`. By symmetry `Ψ` maps orbits onto orbits.

*The price.* Let `j` be the first level at which `x` and `Tx` are in the same block, `j >= 2`, `i = j - 1`. Then `x` is the last point of a block of level `i`, say at the place `k` of `B_f`, and `Tx` is in the block at the place `k+1`. So the distance of `Ψ(x)` and `Ψ(Tx)` along `Q` is at most `(|θ_f(k+1) - θ_f(k)| + 1) H_i`. If there is no break after `k`, this is `2H_i`; the set of these `x` has measure at most `1/H_i`. If there is one, the distance is at most `2qρ + H_i <= 4qρ`; the set of these `x` has measure at most `1/R`. So

    ∫ φ(distance) dμ  <=  φ(2) + sum over i >= 2 of φ(2H_i)/H_i  +  sum over j >= 2 of 2φ(2qρ_j)/R_j  <  ∞

by (a) and the choice of `N`. In the other direction the same count holds, since the breaks of `θ_f^(-1)` are also at distances at least `R`, with jumps at most `2qρ`. So `T` and `Q` are φ-integrably orbit equivalent. ∎

## 3. Remarks

**Why the composition fails.** From `T` to `Q` and from `Q` to an odometer each step is cheap. Their composition is not, and by the theorem no other way is cheap either: the letters have to be collected twice, first from distance about `ρ`, then from distance about `R'`, and `φ(R')` is much larger than `R`.

**Powers.** For `φ(t) = t^s` one can take `R' = R^C` with any `C` with `1/s² < C < 1/s³`. Then `T` has the exponent `p*(T) = C^(-1/2)`, as close to `s^(3/2)` as we like, and `p*(Q) = (Cs)^(-1/2) > s`.

**How sharp is Theorem C?** In the example `T` and `Q` are `t^a`-OE for `a` near `s`, and `p*(T)/p*(Q) = s^(1/2)`. Theorem C says that this quotient is always at least `a/2`; the example shows that no bound better than `a^(1/2)` is true.
