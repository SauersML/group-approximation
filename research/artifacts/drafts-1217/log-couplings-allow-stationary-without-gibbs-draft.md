# Block level: walls as walkers on a tree (attempt 9, step A)

*17 December 2026. DRAFT for the open claim `log-couplings-allow-stationary-without-gibbs`. Written by one AI agent; the tubes with product junctions as carriers of walls, and the count that gives d >= 4, are also due to a second one. Read by nobody else yet.*

**Which version of the question:** couplings that depend on the place AND grow like log |v|, with rates that have no positive lower bound. So this does NOT answer Liggett's Problem IV.7.1 with bounded couplings, and it is not homogeneous. It is the upper half of a plan: replacing each spin by a block of about C log|v| spins should make the couplings bounded (step B, open).

## Theorem A
> Let d >= 4. There is a spin system on `Z^d` with values ±1, energy of finite range, couplings at most `C log(2+|v|)`, and rates of finite range, positive, bounded by a constant, in detailed balance with the energy, that has a stationary measure which is not a Gibbs measure.

*Why it is true, in three sentences.* On a tree every unsatisfied bond is a particle, and a flip moves one particle, or creates or removes a pair. Particles are fed in very far away, at a fixed total rate R, on a tree with about `x^b` branches at distance x. They walk to the root in a time of order `x^2` per scale, and for `b > 2` they are so thin that most of them never meet another one; so the root sees a current that no Gibbs state has.

## 1. The system
**Tree.** Fix `b > 2`, `b < d-1` (possible for d >= 4), and a tree of spins as follows. Generation j = 0, 1, 2, ... has `B^j` segments. A segment of generation j is a path of between `ℓ^(k0+j)` and `C_1 ℓ^(k0+j)` spins, where `B = ℓ^b`. At its outer end it splits into B segments of the next generation. The root o is the inner end of the segment of generation 0. Section 6 puts this tree into `Z^d`. `r_0 = ℓ^(k0)` will be large. Constants C, c never depend on r_0, n, R.

**Bonds.** Pairs of neighbours along segments, and at each splitting one bond that contains the last spin of the segment and the B starting spins of the next ones. Every bond e has one inner spin; this gives a bijection between bonds and spins. Every spin v other than o lies in exactly two bonds; o lies in one, `e_0`. So the bonds are the points of a graph G, a tree, whose edges are the spins v ≠ o. `x(e)` is the distance from `e_0` in G, and `X = x + r_0`.

**Energy.** `H = - Σ_e K_e Π_(v in e) s_v` with `K_e = (α/2) log X(e)`, so `w_e := exp(-2K_e) = X^(-α)`. α is a large constant: `α > b + 2`. Spins outside the tree are free.
Put `η_e = 1` if `Π_(v in e) s_v = -1` ("a particle at e"), else 0.

**Rates.** A flip of v changes η at both ends e, e' of the edge v. Let `q(e,e') = min(1, w_(e')/w_e)`. The rates are
- `q(e,e')` if there is a particle at e and none at e' (it hops);
- `a_v = q(e,e') + q(e',e)` if there are two (both vanish);
- `b_v = a_v w_e w_(e')` if there is none (a pair is born).
- Root spin o: rate 1 if `η_(e0) = 1` (the particle leaves), `w_(e0)` if `η_(e0) = 0` (one is born).

All are positive, at most 2, and in detailed balance with H, as η has the weight `Π w_e^(η_e)`. Spins outside the tree flip at rate 1.

## 2. All Gibbs states look the same to the particles
**Lemma 1.** In every Gibbs measure the `η_e` are independent, with `P(η_e = 1) = p_e := w_e/(1+w_e)`.
*Proof.* Fix all spins outside a finite part T_n of the tree (generations up to n). The inner spins are in bijection with `(η_e)_(e in T_n)`: go from outside to inside, `s_inner = (1 - 2η_e) Π s_outer`. The conditional weight is `Π_e w_e^(η_e)`. It does not depend on the outside. ∎

So it is enough to find a stationary measure with `P(η_(e0) = 1) ≠ p_(e0)`.

## 3. Driving from far away
Take T_n, with the outermost bonds `∂_n`, one for each of the `B^n` segments of generation n. Each contains one spin u outside T_n. Let all these u flip at the rate `ι = R/B^n`, whatever the energy says; all spins further out are frozen. This is a finite irreducible chain. Let ν_n be its stationary law. As n -> ∞ every limit point ν satisfies `∫ L f dν = 0` for every local f, because the driving is outside the range of f for large n. Rates are bounded and of finite range, so ν is stationary for the system without driving.
Let `J_n = ν_n(η_(e0)=1) - w_(e0) ν_n(η_(e0)=0)` be the net rate at which particles leave at o. Then

    J_n = (1 + w_(e0)) ( ν_n(η_(e0)=1) - p_(e0) ).

**So Theorem A follows from Lemma 1 and `J_n >= R/2` for all n, with one fixed R > 0.**

**Balance.** The mean number of particles is constant. Let E be the rate of all events in which two particles vanish: the pairs, and also a driving flip at an occupied bond, where we say that a newborn particle meets the old one. Then

    J_n = R - 2E + 2 Σ_v b_v ν_n(η_e = η_(e') = 0).                                                       (1)

## 4. Comparison with independent walkers
Let ξ be the system of INDEPENDENT walkers on the bonds of T_n: each hops from e to e' at rate `q(e,e')` and leaves from `e_0` at rate 1. Births: at each e of `∂_n` at rate ι, a pair at the ends of v at rate `b_v`, one at `e_0` at rate `w_(e0)`, all independent, whether or not places are occupied.
Start both systems empty and use the same clocks. Then the particles of η are at all times a subset of those of ξ: when one of two η-particles at the ends of v hops onto the other, both leave η (total rate a_v, as required), but stay in ξ. If an η-event removes the two particles A and B, they have met at this moment and not before, since otherwise they would have vanished earlier. Pairs with a common birth vanish at most as often as pairs are born in η. So

    E <= Σ_v b_v ν_n(η_e = η_(e') = 0) + Q,      hence by (1)      J_n >= R - 2Q,                          (2)

where Q is the mean number per time of EARLIEST meetings (each pair counted once, when the two are at the same bond at the same time for the earliest time) of two walkers of ξ with different births.

**Lemma 2.** Let `f(e) = C_f / (x(e)+1)`. For C_f large, two independent walkers started together at any e have `E ∫ f(X_t) 1{X_t = Y_t} dt >= 1`.
*Proof.* For x(e) <= 1 use the time before the next hop of either. Let `y = floor(x(e)/2) >= 1` and D the ball of radius y around e in G. In D the weights w differ by at most a constant factor. D meets only a bounded number of segments, because the lengths grow geometrically. So `|D| <= Cx`, and D has at most N points z at distance y from e.
*Leaving D takes long.* Let `u(·)` be the probability to hit z before an independent exponential time of rate θ. Let 0, 1, ..., y be the path from z to e. Then `u_i >= u_y`. The flow through the edge between i and i+1 is what gets lost behind it: `min(w) (u_i - u_(i+1)) >= θ Σ_(m>i) w_m u_m`, up to the choice of the minimum of the two weights, so `u_i - u_(i+1) >= cθ (y-i) u_y`. Adding up, `1 >= cθ y^2 u_y`. With `θ = 1/t`, `P_e(z is hit before t) <= e·u_y <= Ct/y^2`. So for `t <= c y^2` a walker is still in D with probability at least 1/2.
*Then two walkers meet often.* By Cauchy-Schwarz `P(X_t = Y_t in D) = Σ_(e' in D) p^D_t(e,e')^2 >= (1/2)^2/|D| >= c/x`. Integrate over `t <= c y^2`: the time together in D is at least `c x`. In D, `f >= c C_f/(x+1)`. ∎

**Lemma 3.** `Q <= ½ Σ_e f(e) ρ(e)^2`, where ρ(e) is the mean number of ξ-walkers at e in the stationary state.
*Proof.* Let `β(e)` be the birth rate of walkers at e and `G(e1,e)` the mean total time a walker born at e1 spends at e. So `ρ(e) = Σ β(e1) G(e1,e)`. For walkers X, Y born at e1, e2 with a time difference s, the strong Markov property at their earliest meeting and Lemma 2 give `P(they meet) <= E ∫ f(X_t) 1{X_t = Y_t} dt`. Integrated over all s the right side is `Σ_e f(e) G(e1,e) G(e2,e)`, because all time differences count equally. Different births are independent Poisson points, so `Q <= ½ Σ β(e1) β(e2) Σ_e f(e) G(e1,e) G(e2,e)`. ∎

## 5. The density of independent walkers
The walk is reversible for w, with conductances `min(w_e, w_(e'))`, and is killed through o (conductance `w_(e0)`). On a tree `G(e1,e) = w_e S(e1∧e)`, where `e1∧e` is the last common bond of the ways from o to e1 and e, and `S(e)` = sum of the inverse conductances from o to e, so `S(e) <= C (x+1) X^α`.

**Driven walkers.** A share `B^(-j)` of all outer ends lies behind an edge of generation j, and there `B^(-j) <= C (X/r_0)^(-b)`. So

    ρ_dr(e) = w_e R Σ_(v on the way o -> e) B^(-j(v)) / conductance(v)  <=  C R (x+1) (X/r_0)^(-b),        (3)

since `X^α (X/r_0)^(-b)` increases, as α > b.

**Thermal walkers.** Births at `e_0` give the density `w_e`. Pairs are born at e1 at a rate of at most `C X_1^(-2α)`, and contribute at most `w_e Σ_(e1) C X_1^(-2α) X_1^(α+1)`. Generation j has at most `C B^j r_0 ℓ^j` bonds, all with X about `r_0 ℓ^j`, so the sum is at most `C r_0^(2-α) Σ_j ℓ^(j(b+2-α)) <= C`. Together `ρ_th(e) <= C X^(-α)`.

**Sum.** With `ρ^2 <= 2ρ_dr^2 + 2ρ_th^2`, Lemma 3, (3), and the number of bonds per generation:

    Q  <=  C R^2 Σ_j B^j r_0 ℓ^j · (r_0 ℓ^j) · ℓ^(-2bj)  +  C Σ_j B^j r_0 ℓ^j (r_0 ℓ^j)^(-2α)
       <=  C_2 R^2 r_0^2 Σ_j ℓ^((2-b)j)  +  C_2 r_0^(1-2α).

**Here b > 2 is used:** the sum over j is finite. Choose `R = c_3 r_0^(-2)` with c_3 small. Then the term with R^2 is at most R/8. As α > 4, the other one is at most R/8 for r_0 large. By (2) `J_n >= R - 2Q >= R/2` for every n. ∎ (except for the room, Section 6)

## 5a. The same with slow hops
Let `0 <= κ < b - 2`, and multiply all rates of the spin v by `h = X^(-κ)`. Detailed balance and Lemma 1 stay as they are. What changes:
- Conductances get the factor h. So `S(e) <= C (x+1) X^(α+κ)`, and `ρ_dr(e) <= C R (x+1) X^κ (X/r_0)^(-b)`.
- In Lemma 2 time runs slower by the factor h: a walker stays in D up to the time `c y^2/h`, and two walkers are together for at least `c x/h`. So `f = C_f X^(-κ)/(x+1)`.
- Pairs are born at a rate of at most `C X^(-2α-κ)`, and `C X^(-2α-κ) S <= C X^(1-α)` as before. So `ρ_th <= C X^(-α)`.
- `Q <= C_2 R^2 r_0^(2+κ) Σ_j ℓ^((2+κ-b)j) + C_2 r_0^(1-2α-κ)`. The sum is finite as `b > 2 + κ`. Take `R = c_3 r_0^(-2-κ)`. At the root `J_n` gets the factor `h`, which is a constant for fixed r_0.

So `J_n >= R/2` again. In `Z^d` one can have any `κ < d - 3`.

## 6. Room in Z^d
Points are (a, z) with a in `Z^(d-1)` and height z. Let `ℓ = 2g`, `A = {0,...,g-1}^(d-1)`, `B = g^(d-1)`. So `b = (d-1) log g / log(2g)`, which is above 2 for g large, as d - 1 >= 3.
Segments of generation j end above the points `p = Σ_(1<=i<=k) ℓ^i δ_i` with `k = k0 + j` and `δ_i` in A, `δ_i = 0` for `i <= k0`. All coordinates of p are multiples of ℓ and less than `ℓ^(k+1)/2`.
*From generation j to j+1.* At p the splitting bond leads to the B points `p + 2δ`, δ in A, one step higher. The copy δ then has to be moved to `p + ℓ^(k+1) δ`, coordinate by coordinate. Copies that rest go straight up; all their coordinates are even. For each coordinate i, each δ and each value c of `p_i` there is one height at which exactly the copies with this δ and `p_i = c` move along direction i: one step sideways in another direction i', so that this coordinate is odd, along i, and the step back.
- Resting copies are never hit, because their coordinates are even. Two copies moving at the same height differ in a coordinate other than i by at least 2, so their ways are disjoint.
- Two copies never rest at the same point: a coordinate that has been moved (δ_i >= 1) is at least `ℓ^(k+1)`, one that has not is smaller, and in both cases it determines `(p_i, δ_i)`.
- Number of heights: at most `(d-1) B g^k`. Add straight pieces so that each segment has at least `ℓ^k` spins. All lengths are at most `C_1 ℓ^k`.
All spins of generation j have |v| at least `c ℓ^k`, so `K_e <= C log(2+|v|)`. The bonds have range at most 2ℓ. ∎

## 7. What is still between this and Problem IV.7.1
- **Step B:** bounded couplings, rates bounded below. Each spin becomes a block of about C log X real spins, each bond a bundle of bounded couplings. Hops then take a time `X^κ`. Section 5a shows that step A survives this for κ < d-3.
  Needed from the blocks: an isolated wall hops by a law that depends only on its place; events outside this picture have a total rate that can be summed; what two walls do when they are near each other hardly matters, because meetings are rare anyway.
- **Homogeneous version:** open, a separate step (attempts 6 and 7).
- d = 3: here `b <= 2`, and the sum diverges. Two spin values are not enough by this method.

## 8. Places to look at hardest
1. Section 4: the coupling when a pair is born next to an occupied bond, and a driving flip at an occupied bond.
2. Lemma 2: the loss argument for u at splitting bonds.
3. (3): the outer ends are shared equally among the segments of generation j.
4. Section 6: ways of copies at the moment of splitting.
