---
rg: 2
id: rare-births-let-a-current-of-walls-reach-the-root-proof
kind: route
title: "Entropy production with respect to the equilibrium is at most θ times the current, so few particles are lost; a sum by parts against the unit current then bounds the current from below"
target: rare-births-let-a-current-of-walls-reach-the-root
requires: []
---

The couplings in Section 2 depend on the place and grow like `log|v|`. For the idea see the claim. Remarks (a) and (b) at the end were not checked by the readers.

**Numerical check** (a small program of the author): stationary law computed exactly for a tree with 7 places (128 states). 240 random cases; (1), (2), the conservation law and the final inequality of Step 3 (in its form for symmetric trees) hold in all of them. 52 cases satisfy the hypotheses of the theorem; there the current is at least 0.99 θ/Res.

## 1. Theorem W
**The chain.** A finite tree Γ with places v and edges c = {v,v'}. A root place o with an exit. Outer places e in ∂, each with a reservoir. States n in {0,1}^V. Numbers w_v in (0,1), C_c, a_c, C_0, C_e > 0 with

    C_c <= a_c min(w_v, w_v').                                                                      (H)

- Edge c = {v,v'}: a particle at v hops to an empty v' at rate C_c/w_v. Two particles at v, v' vanish at rate a_c. If both are empty, a pair is born at rate a_c w_v w_v'.
- Exit: a particle at o leaves at rate C_0/w_o; if o is empty, one enters at rate C_0.
- Reservoirs: a particle at e leaves at rate C_e/w_e; if e is empty, one enters at rate (1+θ) C_e.

Without the factor 1+θ the chain is reversible for π, the product measure with odds w_v. Let L be the part without reservoirs; it is reversible for π.
**Two numbers.** B = Σ_c a_c w_v w_v' bounds the rate of all births in equilibrium. Res is the resistance of the network with conductances C_c, C_0, C_e between the outside of ∂ and the outside of o. J_in and J_out are the net rates at which particles come in from the reservoirs and leave through the exit, in the stationary state μ. (A priori they may be negative.)

> **Theorem W.** Let 0 < θ <= 1/3, w_e <= θ/16 for e in ∂, and B · Res <= θ/40. Then `J_out >= θ/(5 Res)`.

*The size of the tree does not appear.*

*Proof.* m = μ/π, f = √m, so E_π f² = 1. For pairs {n,n'} of states joined by a move of L let k = π(n) L(n,n') = π(n') L(n',n), and `𝓔 = Σ_{n,n'} k (f(n)-f(n'))²`.

**Step 1: the entropy production is at most θ J_in.** By stationarity the mean of (generator) log m under μ is 0. A pair of L contributes `-k (m-m') log(m/m') <= -4k (f-f')²`. Now a reservoir e, n with n_e = 0, n' with n_e = 1, k = π(n) C_e. It contributes

    -k ((1+θ)m - m') log(m/m')  =  -k ((1+θ)m - m') log((1+θ)m/m')  +  k ((1+θ)m - m') log(1+θ).

The last terms add up to J_in log(1+θ). So with `𝓔_e = Σ k (√((1+θ)m) - √m')²`

    4𝓔 + 4 Σ_e 𝓔_e  <=  J_in log(1+θ)  <=  θ J_in.                                                  (1)

In particular J_in >= 0.

**Step 2: few are lost.** Let Λ = Σ_c Λ_c, Λ_c = rate at which pairs vanish at c minus rate at which they are born there. The mean number of particles is constant, so J_out = J_in - 2Λ. With the sum over n empty at c, n' with a pair there, and k = π(n) a_c w_v w_v':

    Λ = Σ k (f'^2 - f²)  <=  ( Σ k (f'-f)² )^(1/2) ( Σ k (f'+f)² )^(1/2).

As (f'+f)² <= 8f² + 2(f'-f)², and Σ k f² <= Σ_c a_c w_v w_v' E_π f² = B,

    Λ  <=  ( 𝓔 (8B + 2𝓔) )^(1/2)  <=  √2 𝓔 + √(8B𝓔)  <=  3𝓔 + 2B.                                    (2)

With (1): `J_out >= J_in - (3/2) θ J_in - 4B >= J_in/2 - 4B`.

**Step 3: the current is not small.** Let i be the unit current of the network from outside to the root, U its potential, U = 0 outside the exit, U = Res outside ∂. So for c = {v,v'}, v the outer place, `i_c = C_c (U_v - U_v') >= 0`; `i_e = C_e (Res - U_e)`, Σ_e i_e = 1; `C_0 U_o = 1`. (i_c >= 0 because Γ is a tree and U is the same outside all outer places; in a dead end i_c = 0.)
Let ρ_v = μ(n_v = 1), τ_c = μ(n_v = n_v' = 1), y_v = ρ_v/w_v - 1. The net currents of particles are

    J_c = C_c (y_v - y_v') - C_c (1/w_v - 1/w_v') τ_c,
    J_e = C_e ( θ - y_e - (1+θ) ρ_e ),        J_out = C_0 ( y_o + ρ_o ).

Look at `S = Σ_e (i_e/C_e) J_e + Σ_c (i_c/C_c) J_c + (1/C_0) J_out`.
- *First way.* The terms with y cancel, since i has no sources inside. So `S = θ - (1+θ) Σ_e i_e ρ_e - Σ_c i_c (1/w_v - 1/w_v') τ_c + ρ_o`.
- *Second way.* S = Σ (drop of U) · J. What comes into v and does not leave it is Λ_c summed over the edges at v. So `S = Res · J_in - Σ_c (U_v + U_v') Λ_c`. Here `Λ_c = a_c τ_c - a_c w_v w_v' μ(none at c)` and 0 <= U <= Res. So `S <= Res J_in + 2 Res B - Σ_c U_v a_c τ_c`.

By (H) `i_c/w_v <= (C_c/w_v) U_v <= a_c U_v`. So the terms with τ_c cancel or have the good sign, and

    θ  <=  Res J_in + 2 Res B + (1+θ) Σ_e i_e ρ_e.                                                   (3)

*The last term.* `ρ_e = w_e Σ_n π(n) m(n') <= w_e ( 2(1+θ) + 2𝓔_e/C_e )`, the sum over n with n_e = 0. As i_e/C_e <= Res, (1) gives `Σ_e i_e ρ_e <= max w_e · ( 2(1+θ) + θ Res J_in/2 )`. With w_e <= θ/16 the last term of (3) is at most θ/4 + θ Res J_in/16.
So `J_in (1 + θ/16) >= (3/4) θ/Res - 2B`, hence J_in >= 0.73 θ/Res - 2B, and

    J_out  >=  J_in/2 - 4B  >=  0.36 θ/Res - 5B  >=  (0.36 - 0.125) θ/Res  >=  θ/(5 Res).   ∎

## 2. Spins on Z^d, d >= 5
Take the tree of spins of the page `log-couplings-allow-stationary-without-gibbs` (Sections 1 and 6 of its text), with other constants. (Only the geometry and the form of the rates are taken from there; the α there is large.) Generation j has B_0^j segments, each with between r_j and C r_j spins, r_j = r_0 ℓ^j, B_0 = ℓ^b, and b can be any number below d-1 up to a small error. A wall sits on a bond e, with weight w_e = r_j^(-α). A flip of a spin moves a wall, or creates or removes two. The rates are as there: C_c = min(w,w'), 1 <= a_c <= 2, C_0 = w_o. So (H) holds.

Choose b in (3, d-1) and then

    (b+1)/2  <  α  <  b-1.

- *Births:* `B <= C Σ_j B_0^j r_j r_j^(-2α) = C r_0^(1-2α) Σ_j ℓ^((b+1-2α)j) <= C r_0^(1-2α)`.
- *Resistance.* Send the unit current in equal parts through all segments of a generation: i = B_0^(-j). On a tree i/C is the gradient of some U, with `U <= U_max := C Σ_j B_0^(-j) r_j r_j^α <= C r_0^(1+α)`, because 1+α < b. Choose the conductances C_e of the reservoirs so that U is 2U_max outside every one of them. Then i is the unit current of the network, and Res = 2U_max. For spins this means: the spin outside e flips at the rate (1+θ)C_e if there is no wall at e, and C_e/w_e if there is one. Both stay bounded for all n, as C_e <= 2i_e/Res and α < b.
- *Together* `B · Res <= C r_0^(2-α)`. As b > 3, α > 2. So for r_0 large all hypotheses hold, for every number of generations. (w_e -> 0 at the outer ends.)

By Theorem W the driven system with n generations has a stationary law with `J_out >= θ/(5 Res)`, a fixed number. J_out is the mean of a local function, `(C_0/w_o) 1{wall at o} - C_0 1{no wall at o}`. Let n -> ∞. A limit point μ is stationary for the system without reservoirs, and the mean of this function is still positive. In a Gibbs measure the flip of the root spin is in detailed balance, and the mean is 0. So μ is not Gibbs. ∎

**Remarks.** (a) *Why α must be small.* In earlier versions α was large, so walls were much rarer in equilibrium than in the current; h was unbounded, each generation produced a fixed amount of entropy, and the sum grew with n. With α < b-1 the current is a small disturbance of the equilibrium everywhere. (b) *d = 4.* If a pair that has just been born is counted as 2·(distance/scale) instead of 2, births count less by the factor 1/r_j. This should give b > 2. Not written. (c) *Any graph.* Only Step 3 uses the tree, and only through i_c >= 0. On any finite graph turn each edge so that this holds.

(d) *The inflow* is bounded too: J_out <= C_0/w_o, so by Step 2 J_in <= 2C_0/w_o + 8B. In Section 2 more is true: J_in <= (1+θ) Σ_e C_e <= 2(1+θ)/Res.

Real spins with bounded couplings and finite range: not proved here.
