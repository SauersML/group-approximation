---
rg: 2
id: six-answers-on-scale-invariant-road-networks-proof
kind: route
title: "In the network of two trees any rule of choice is allowed, so rare pairs can be sent the long way round; the positive answers come from an n-gon, from scaling, and from thin boxes"
target: six-answers-on-scale-invariant-road-networks
requires: [road-networks-have-one-or-two-infinite-road-systems]
---

Notation as on `road-networks-have-one-or-two-infinite-road-systems` and its proof page; references like 6.5 are to that proof page. `e = (1,0)`, `B(x,r)` is the closed disc, `E_r = E(∞,r)`, and `E len(E_r ∩ B) = |B| p(1)/r`. The numbers of the questions are those of the journal version; add 26 for the arXiv version.

## A. Question 10: one tree is not enough

That `S(1)` is not a tree follows from Aldous's theorem of 2021 on tree networks (Electron. Commun. Probab. 26, no. 31, Theorem 1.2), as A. Kriebel (https://github.com/AlecKriebel/Math/pull/882) and A. Ferudun (https://doi.org/10.5281/zenodo.23427972) showed in October 2026; Ferudun also has the bound below with another constant. This is another proof. *Suppose the routes satisfy the axioms of invariance, and let `q` be the probability that `S(1)`, the union of the routes between the points of `Ξ(1)`, contains no simple closed curve. Then `P(D_1 ≥ t) ≥ q/(72t)` for all `t ≥ 1`. In particular `q = 0` if `E D_1 < ∞`, as in every SIRSN.*

Let `q_λ` be the probability that `S(λ)` contains no simple closed curve. By scaling `q_λ = q`. These events decrease in `λ`, so with probability `q` no `S(λ)` contains a simple closed curve. Suppose this happens. Let `n ≥ 20` and let `V_1,...,V_n` be the first points of `Ξ` that arrive in the discs of radius `1/n` about the corners of a regular `n`-gon on the unit circle. Suppose all routes `R(V_i,V_(i+1))` are shorter than `1/4`. Together they form a loop, and as in 1.2 it has winding number `±1` about 0 and does not meet `B(0,1/2)`. It is contained in `S(λ)` for some `λ`. Its image is a connected finite union of arcs. If this contains no simple closed curve it is a dendrite, hence contractible, and the winding number is 0. This contradiction shows that one of the routes has length at least `1/4`. Since `|V_i - V_(i+1)| ≤ 9/n`, scaling gives `q ≤ n P(D_1 ≥ n/36)`. For `t ≥ 1` take for `n` the smallest integer with `n ≥ 36t`; then `n ≤ 72t` and `P(D_1 ≥ t) ≥ P(D_1 ≥ n/36) ≥ q/(72t)`. (If one prefers not to decide whether these sets are events, take outer probabilities; the argument is the same.) QED

The bound is sharp up to the constant: for the routes in the single tree `T_1` of section 6 we have `P(D_1 ≥ t) ≤ C/t`, see (B.1). So one tree only just fails, and two trees are enough. That a regular polygon forces large stretch on a single tree is well known (Y. Rabinovich and R. Raz, 1998).

## B. The network with rare detours

Let `L_i(z,z') = len R^i(z,z')` be the lengths in the two trees and `M = max(L_1,L_2)`.

**(B.1)** *`P(M(0,e) ≥ t) ≤ C/t` for `t ≥ 1`.* If `0` and `e` lie in a common triangle of `D_n`, then `M ≤ 14·2^n` by (6.1). The probability that they do not is at most the mean number of points where the segment meets edges of `D_n`, which is at most `C 2^(-n)`.

Fix `ε > 0` and let `φ(t) = (1 + log_2 t)^(-1-ε)` for `t ≥ 1`. Give each pair `{z,z'}` its own independent uniform random number `u(z,z')`. **Rule:** *if `u(z,z') < φ(M(z,z')/|z-z'|)`, use the longer of the two paths, otherwise the shorter.* Rotate and scale at random as in 6.7. Call this network `N_ε`.

*`N_ε` is a SIRSN.* The rule depends only on ratios of lengths, so invariance holds, and the finite-dimensional laws are consistent and measurable. The routes are compatible by 6.4, and `p(1) ≤ 2 + 2√2` by 6.5; both hold for every rule. By 6.6 and (B.1)

`E D_1 ≤ 120 + Σ_(j≥0) 2^(j+1) φ(2^j) P(M(0,e) ≥ 2^j) ≤ 120 + 2C Σ_(j≥0) (1+j)^(-1-ε) < ∞`.

**(B.2) The long way round.** We look at the network before the final rotation and scaling. Let `q` be a point, `0 < κ ≤ 1` and `j ≥ 2`. Let `H_j(q)` be the event that there is a vertical grid line `x = a` of height `j` with `a` in a given interval of length `κ`, and that no blue vertex on this line is within distance `2^(j-1) + 1` of the height of `q`. *Then `P(H_j(q)) ≥ κ 2^(-j)/8`, and on this event `L_2(z,z') ≥ 2^j` for all `z,z'` in `B(q,1)` on different sides of the line.*

Lines of height exactly `j` have spacing `2^(j+1)`, so one of them has `a` in the interval with probability `κ/2^(j+1)`. The blue vertices on it have spacing `2^(j+1)` and an independent uniform position; the forbidden interval has length `2^j + 2`, so the second condition holds with probability at least `1/2 - 2^(-j) ≥ 1/4`. A path in `T_2` from one side to the other crosses the line, and `T_2` meets the line only in blue vertices. So the path goes to distance at least `2^(j-1)` from `z`, and from there to `z'`, again over a distance of at least `2^(j-1)`.

## C. Question 8: an extra assumption is needed

*In `N_ε`, `E sup_i len R(0,U_i) = ∞` for independent uniform `U_1, U_2, ...` in the unit disc.*

Undo the final rotation and scaling. The `U_i` become uniform in a disc of radius between `1/2` and `1` about 0. Let `H_j` be the event (B.2) for `q = 0` with `a ∈ (0,1/16)`; `P(H_j) ≥ 2^(-j)/128`. On `H_j` infinitely many `U_i` lie on the other side of the line, and `M(0,U_i) ≥ 2^j`. Given the grid, `M(0,x)/|x|` is finite for almost all `x`, so there are a number `K` and a set of positive area on the other side of the line where it is at most `K`. Infinitely many `U_i` lie in this set, and independently of each other the pairs `{0,U_i}` use the longer path with probability at least `φ(K) > 0`. So almost surely one of them does. Hence `P(sup_i len R(0,U_i) ≥ 2^j) ≥ 2^(-j)/128` for all `j ≥ 2`, and `E sup ≥ Σ_(j≥2) 2^(j-1) 2^(-j)/128 = ∞`. QED

If the stretch is bounded, `len R(z,z') ≤ C|z-z'|`, then the supremum is at most `C`; this holds for the network `N` and, by Aldous, for the binary hierarchy.

## D. Question 9: the expected length of the network that joins `k` points

*Let `Z_1,...,Z_k` be independent and uniform in a square of area `k`. In `N_ε`, `E len span(Z_1,...,Z_k) ≥ c k^(1/2 + 2/(1+ε))` for large `k`. For `ε < 3` this is not asymptotic to `ℓk`.*

By scaling we may take a square of side 1 and show `E len span ≥ c k^(2/(1+ε))`. Undo the final rotation and scaling: now `Q` is a square with side between `1/2` and `1` and some orientation. Let `q` be its centre. `Q` contains `B(q,1/4)`. Let `Q_-`, `Q_+` be the sets of points of `B(q,1/4)` whose first coordinate is smaller than `q_1 - 1/16`, or larger than `q_1 + 1/16`. Each has area at least `1/16`.

Let `j ≥ 2`, and let `H_j` be the event (B.2) with `|a - q_1| < 1/16`; so `P(H_j) ≥ 2^(-j)/64`. Let `G_j` be the event that `Q` lies in one triangle of `D_(j+m)`. Its complement has probability at most `C2^(-j-m)`; fix `m` so large that this is at most `2^(-j)/128`. So `P(H_j ∩ G_j) ≥ 2^(-j)/128`. On this event, for `z ∈ Q_-` and `z' ∈ Q_+`,

`2^j ≤ M(z,z') ≤ 14·2^(j+m)` and `|z-z'| ≥ 1/8`,

so the pair uses the longer path with probability at least `c_1 (1+j)^(-1-ε)`. For large `k`, with probability at least `1/2`, each of `Q_-` and `Q_+` contains at least `k/32` of the points, which gives `k^2/1024` pairs. So if `c_1 (1+j)^(-1-ε) k^2 ≥ 1024`, then with conditional probability at least `1/2` some pair uses its longer path, and the span has length at least `2^j`. Hence

`P(len span ≥ 2^j) ≥ 2^(-j)/512` for `2 ≤ j ≤ J`, with `J ≥ c_2 k^(2/(1+ε))`,

and `E len span ≥ Σ_(j=2)^J 2^(j-1) 2^(-j)/512 = (J-1)/1024`. QED

As `ε -> 0` the exponent tends to `5/2`. This is the largest possible one: in every SIRSN the span is covered by `k(k-1)/2` routes, so its expected length is at most `k^2 (2k)^(1/2) E D_1`.

## E. Question 6 (iv): continuity in the middle does not give one gate

Aldous's property (51) says that routes from near 0 to near `e` agree in the middle, (50) that routes from near 0 to far away leave the unit disc in one point. He proves that (50) implies (51) and asks for the converse. The network `N` has (51) and not (50): this is 6.10.

## F. Question 5: traffic

Let `β > 2`, and give to each source `z_1` (Lebesgue measure) and goal `z_2` the traffic density `|z_1 - z_2|^(-β)`. The traffic on a set `A` is

`ψ(A) = ∫∫ |z_1-z_2|^(-β) len(R(z_1,z_2) ∩ A) dz_1 dz_2`.

As in Aldous's formulation we take for granted that the routes can be chosen measurably in the end points; without this the traffic is not defined as an integral. Moreover, *for almost all pairs, `R(z_1,z_2)` without the two discs of radius `r` about its ends lies in `E_r`.* For let `z_1,z_2` be independent and uniform in a disc, independent of the network and of `Ξ`, and add them to `Ξ`. This law is absolutely continuous with respect to the old one, and by Aldous's Proposition 21 `E_r` is a function of the network alone; so `E_r` almost surely does not change. With the two new points in the sample the statement holds by the definition of `E_r`. Now use Fubini's theorem.

The next theorem is due to A. Kriebel (2 October 2026, https://github.com/AlecKriebel/Math/pull/304), who also has `β = 3` without a further moment condition; this is a second, similar proof.

*Theorem. Let `a ≥ 1` with `E D_1^a < ∞`. Then for `2 < β < 4 - 2/(a+1)`, almost surely `ψ(E_1 ∩ B) < ∞` for all bounded `B`.* So for every SIRSN with measurable routes this holds for `2 < β < 3`, and if `D_1` has all moments it holds in the full range `2 < β < 4`.

*Long pairs, `|z_1-z_2| ≥ 1`.* By 0.1 there is almost surely `ρ` with `E_ρ ∩ B = ∅`. If `R(z_1,z_2)` meets `B` in a point `x`, then `x ∉ E_ρ`, so `z_1` or `z_2` is within `ρ` of `B`. So these pairs contribute at most

`2 len(E_1 ∩ B) |{z : dist(z,B) ≤ ρ}| ∫_(|z| ≥ 1) |z|^(-β) dz < ∞`, since `β > 2`.

*Short pairs, `|z_1-z_2| < 1`.* By translation invariance their mean contribution is `|B| ∫_(|z|<1) |z|^(-β) g(|z|) dz` with `g(s) = E len(R(0,se) ∩ E_1)`. By scaling `g(s) = s h(1/s)`, where `h(ρ) = E len(R(0,e) ∩ E_ρ)`.

*Claim: `h(ρ) ≤ C ρ^(-(a-1)/(a+1))` for large `ρ`.* Let `1 ≤ K ≤ ρ/2`. If `x ∈ E_ρ ∩ B(0,K)`, then the pieces of its route within distance `K` of `x` have length at least `2K` and lie in `E_(ρ-K) ∩ B(0,2K)`. So

`P(E_ρ ∩ B(0,K) ≠ ∅) ≤ 4πK^2 p(1) / ((ρ-K) 2K) ≤ 4π p(1) K/ρ`.

If `D_1 < K` then `R(0,e) ⊂ B(0,K)`. So `h(ρ) ≤ E[D_1; D_1 ≥ K] + K·4πp(1)K/ρ ≤ K^(1-a) E D_1^a + 4πp(1) K^2/ρ`. Take `K = ρ^(1/(a+1))`.

Therefore the mean contribution is at most `C ∫_0^1 s^(1-β) s s^((a-1)/(a+1)) ds`, up to a bounded term, and this is finite if and only if `β < 3 + (a-1)/(a+1) = 4 - 2/(a+1)`. QED

*Examples.* The stretch is bounded in the binary hierarchy (Aldous) and in `N`, so there the full range `2 < β < 4` holds. In the planar Poisson line network with speed exponent `γ > 2`, `D_1` has all moments of order below `γ - 1` (Kahn), so it holds for `2 < β < 4 - 2/γ`.

## G. Question 4 (i): how much road a nearly straight network needs

*There is `α_0 > 0` such that every SIRSN with `E D_1 = 1 + α`, `0 < α ≤ α_0`, has `ℓ ≥ α^(-3/4)/1000`.* Here `ℓ` is the mean length per unit area of `S(1)`. Aldous proved a lower bound of order `α^(-1/2)` (Proposition 16) and asked for a better one. The proof below is Aldous's proof of that proposition: the estimate for a route with small excess, the random vertical line and the count of crossings are his. The only change is that his unit squares at distance `α^(-1/2)` are replaced by boxes of size `α^(-1/4)` by `α^(1/4)` at distance of order `α^(-1/4)`.

Let `L = α^(-1/4)` and `w = α^(1/4)`, so `Lw = 1` and `w^2 = αL^2`. Let `A = [0,L] × [0,w]` and `A' = [3L,4L] × [0,w]`. Both have area 1, so with probability `(1-1/e)^2 > 0.39` both contain points of `Ξ(1)`. Let `z`, `z'` be the leftmost ones, and `d = |z-z'|`, so `2L ≤ d ≤ 5L`. They depend only on the sample, so the excess `X = len R(z,z') - d ≥ 0` has conditional mean `αd ≤ 5αL`, and `X ≤ 10αL` with conditional probability at least `1/2`. Suppose this happens; the probability is at least `0.19`.

1. *The route stays in `|y| ≤ 9w`.* If it has a point at distance `δ ≤ d` from the line through `z,z'`, then `X ≥ 2(d^2/4 + δ^2)^(1/2) - d ≥ 4δ^2/((1+√5)d) ≥ δ^2/(5L)`. So `δ^2 ≤ 50 αL^2 = 50w^2` and `δ < 8w`. The case `δ > d` gives `X > d ≥ 2L`, impossible for small `α`.
2. *It is nearly horizontal at a random place.* Let `U` be uniform on `[L,3L]`, independent. For `u ∈ [L,3L]` let `β(u)` be the angle with the horizontal at the first crossing of the line `x = u`. The pieces of the route at first crossings are disjoint, so with `Δx`, `Δy` the differences of the coordinates of `z,z'` we get `∫ (1/cos β(u) - 1) du ≤ len R - Δx ≤ X + (Δy)^2/(2Δx) ≤ 10αL + w^2/(4L) ≤ 11αL`. The interval has length `2L`. So with probability at least `1/2`, `1/cos β(U) - 1 ≤ 11α`, and then `|β(U)| ≤ 5√α`, because `1/cos β - 1 ≥ β^2/2`.

So with probability at least `0.09` the network `S(1)` crosses the line `x = U` at a height in `[-9w,9w]` with an angle at most `5√α` to the horizontal. By translation invariance the same holds for each vertical line and each window of length `18w` on it. So the mean number of such crossings per unit length is at least `0.09/(18w) = α^(-1/4)/200`.

On the other hand `S(1)` is invariant under translations and rotations. So the mean number of its crossings with a line, per unit length, with angle at most `φ` to the normal of the line, is `(ℓ/π) ∫_(-φ)^φ cos θ dθ ≤ 2ℓφ/π`. With `φ = 5√α` we get `10 ℓ√α/π ≥ α^(-1/4)/200`, so `ℓ ≥ (π/2000) α^(-3/4)`. QED

*Why the exponent might be right (not a proof).* For one Poisson sample of intensity 1, join all pairs at distance at most `Cα^(-1/4)`. This costs length of order `α^(-3/4)` per unit area. In a sector of angle `√α` and radius `Cα^(-1/4)` there are of order `C^2` points, so one can walk to any goal in steps with direction errors of order `√α`, and the mean stretch should be `1 + O(α)`. So the argument above cannot give more. For one Poisson sample this is proved, even with every stretch at most `1 + α`, in `road-length-against-detour`, item 3. SIRSNs with `ℓ` of this order exist, see `least-road-for-nearly-straight-random-networks`.
