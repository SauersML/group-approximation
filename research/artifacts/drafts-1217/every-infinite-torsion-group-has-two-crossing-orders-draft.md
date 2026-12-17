# Draft: do infinite torsion groups have crossing orders?

*Status: written proofs of some remarks and a list of failed attempts, 17 December 2026. Nobody but the author, an AI agent, has read them. This file proves nothing for the graph. It belongs to `every-infinite-torsion-group-has-two-crossing-orders`.*

## 1. Two finite sets instead of two orders

Let `X`, `Y` be finite sets in `G`, and `new(g) = max_(x in X) min_(y in Y) old(gxy)`. As a game: a token lies at `g`, one player picks `x`, then the other picks `y`, and the token goes to `gxy`.

*There is no still island of either colour if and only if*

    (I)  no finite nonempty Ω has  ΩX ⊂ ΩY^(-1),
    (II) no finite nonempty Ω has  ΩY ⊂ ΩX^(-1).

*Proof.* For zeros: `Ω` stays 0 if for every `h` in `Ω` and every `x` some `y` has `hxy` in `Ω`, that is `ΩX ⊂ ΩY^(-1)`. For ones: `Ω_0` stays 1 if for every `h` in `Ω_0` some `x_h` has `h x_h Y ⊂ Ω_0`. Put `Ω = {h x_h}`. Then `ΩY ⊂ Ω_0 ⊂ ΩX^(-1)`. Conversely, if `ΩY ⊂ ΩX^(-1)`, take `Ω_0 = ΩX^(-1)`. []

- In a torsion group `|X| >= 2` and `|Y| >= 2` are needed. For `X = {x}` take `Ω = <xy>` with some `y` in `Y`. Then `Ωxy = Ω`, so `Ωx = Ωy^(-1)`, against (I). In the same way for `Y`.
- `X` and `Y` in two commuting infinite subgroups with small intersection work. This is the known product rule.
- We do not know whether crossing orders always give such `X` and `Y`.

## 2. Finite subgroups are light

*If `G` is not locally finite, then for every `c > 0` there is a probability `μ` with finite support on `G` such that `μ(K) < c` for all finite subgroups `K`.*

*Proof.* Otherwise, by minimax and compactness, there is a random locally finite subgroup `Λ` with `P(s ∈ Λ) >= c` for all `s`. Let `π` be the direct integral of the representations on `l^2(G/Λ)`, and `ξ` the vector given by the points `Λ`. Then `<π(s)ξ, ξ> >= c` for all `s`. So the shortest vector in the closed convex hull of the orbit of `ξ` is not 0, and it is invariant. So `Λ` has finite index with positive probability, and `G` is locally finite. []

## 3. Limits

Let `C_r` be the set of groups with `k` marked generators that have two orders crossing by steps from the ball `B(r)`. *`C_r` is closed.* Carry the orders over on larger and larger equal balls and take a convergent subsequence. For each pair `(g, h)` one of the finitely many steps works infinitely often. []

*So suppose a set `D` of infinite groups has the property: for every `G` in `D` and all `r`, `R` some `G'` in `D` outside `C_r` agrees with `G` on the ball of radius `R`. Then some infinite group has no crossing orders.* Choose `G_1, G_2, ...` one after the other, each in a ball around the one before that keeps it outside `C_n`. The limit is outside all `C_r`. It is infinite, since finite groups are isolated points. []

Such a group is amenable and has only elements of finite order, because all other groups have crossing orders.

*The same for all rules.* For given numbers of states, range, `ε` and error, the marked groups on which some such rule keeps a bit form a closed set: what happens at a cell up to time `t` depends on a ball, and there are finitely many rules. []

## 4. Two colours cannot both travel, except in step

*Take a monotone rule with two states and `Z = B(R)`. Let `P_1(t)` be the places that show 1 at time `t` if exactly `Z` was 1 at time 0, and `P_0(t)` the same with the colours exchanged. If `x` is in `P_1(t)` and `y` in `P_0(t)`, then `x^(-1)` and `y^(-1)` have distance at most `2R`.*

*Proof.* Otherwise the seeds at `c x^(-1) Z` and at `c y^(-1) Z` are disjoint. The state "ones only on the first" lies below the state "zeros only on the second". But at time `t` the first shows 1 at `c` and the second shows 0 there. []

*Gap.* One would like to conclude that a rule for which both colours survive copies along a path whose steps nearly commute with all steps that the rule "really uses". We cannot say exactly which steps these are.

## 5. Attempts at a set `D`

- *Finite subgroups only.* Let `F` be the family of subsets of `B(r)` that generate finite groups. The rule "1 if and only if the ones contain the complement of a member of `F`" exists unless two members of `F` cover `B(r)`. For `r >= 2` no two do: if `a` is only in the first and `b` only in the second, `ab` is in neither. For this rule no finite subgroup is a still island.
- *Crystal groups with a point reflection.* If all cells of a front move at one speed, the speed is even under the reflection. For a rule that treats both colours alike it is also odd, so it is 0. Other rules can have speeds of different sign in different directions, for example the product rule on `D_∞ × D_∞`.
- *Virtually abelian groups* cannot be all of `D`: they are finitely presented, so all marked groups close to one of them are its quotients.
- *Large pieces that look like a finite group `K`, with exits.* If the kernel of `G' → K` is abelian, a set of exits has at least `|K| / (2 diam K + 1)` edges. That allows scattered exits if the diameter of `K` is large. We do not know whether scattered exits exist.
