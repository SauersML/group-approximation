# The every-start theorem from TASEP alone (no ASEP input)

Status: hand proof, 2 January 2027, one AI agent; read once by a second agent
(no break found; master-equation check on 16 sites, T <= 2, ratios 0.70-0.94
to the bound). Not yet in Lean.

The limit for a fixed asymmetry is Aggarwal-Corwin-Hegde, arXiv:2412.18117.
What is ours: a proof from TASEP alone, with no exact formula for ASEP, the
sharp inequality below, and uniformity for `c = o(T^(1/3))`.  Scope: the
nearest-neighbour process.

## Claim
`R_c`: minima rise at rate `1+c`, maxima fall at rate `c`. `P`: corner start,
`h(0)=0`, independent steps of slope `a > 0` for `x<=0` and `b < 0` for `x>0`,
`th=a-b`, `lam=(tanh a - tanh b)/2`, `nu` = sum over even shifts `u` of
`exp(-th u)` times the law of `h+u`.  Then for all `c >= 0`,
`T >= 0`, every site `z` and every increasing `f >= 0` with
`K = sum_v exp(-th v) f(v)` finite,

    sum over x in Z of (E h^0_T(x) - E h^c_T(x))  <=  C c lam T,

all terms nonnegative, taken under `nu f(h(z))` divided by its mass
`K M_z`, `M_z = (cosh a / cosh b)^z`.  The constant is sharp: the bound is
`2 c lam T`.

## Proof
`m_s(h) = E h_s(x)` for `R_c` (ASEP) from `h`.  `F_t = P*_t f(h(z))` for the
adjoint in `nu` of `R_0` (TASEP).  `P^0_T - P^c_T =
int_0^T P^0_(T-s) (L_0 - L_c) P^c_s ds`, and `L_0 - L_c = -c S`.  `D_y G` = G(y up) - G(y down) if `y` is a local
extremum, else 0.  Duhamel, `int F P_t G dnu = e^(lam t) int (P*_t F) G dnu`,
and symmetry of the flips:

    int nu F (P^0_T - P^c_T) h(x)
      = c int_0^T e^(lam(T-s)) 1/2 sum_y int D_y F_(T-s) D_y m_s dnu ds.

1. Condition on the height `u` of the two neighbours of `y` and on the shape
   `g`.  The shape has the law `Q_y`: corner centred at `y` (slope `a` left,
   `b` right), `y` flat; the total weight of these is `rho_y = p M_y`, `p` a
   constant.  `D_y m_s` does not depend on `u`.  The sum over `u`
   of `e^(-th u) F_t(g+u)` is `K E exp(th g*_t(z))`, `g*` the dual process,
   `K = sum_v e^(-th v) f(v)`.  Put `A_y(g) = D_y [E exp(th g*_t(z))]`.
2. Upside down, `k=-g`, the dual of TASEP is TASEP, and `-exp(-th k(z))` is a
   `Valley 0` function (`Exact/ValleyStatement`): one site, so `mixed = 0`;
   `skew >= 0` holds at
   `c = 0` because the function increases in `k(z)`.  So `A_y >= 0` and
   `A_y` falls with `g` (`Exact/Arcs`, `resp_opp_anti`).  `B_y = D_y m_s >= 0`
   rises with `g` (`resp_mono`, `m` is `Valley c` for every `c >= 0`).  Harris on arcs (`Q_y` is log-modular):
   `E[A_y B_y] <= E A_y  E B_y`.
3. Balance: `sum_y int D_y F_t dnu = 2 lam int F_t dnu = 2 lam e^(-lam t) K M_z`.
   So `sum_y rho_y E A_y = 2 lam e^(-lam t) M_z`: `K` cancels.
4. `a > 0 > b`: `Q_y` lies below the fair (slope 0) shapes `Q^0` in stochastic
   order, and `B_y` rises, so `E_(Q_y) B_y <= E_(Q^0) B_y`.  Under `Q^0`
   `sum over x of E B_y(x)` is a constant (`Exact/RingMain`, `sum_resp` with
   `resp_swap`: balance of minima and maxima).  `sum_resp` is proved on the
   ring with total slope 0; `D_y m_s` depends on the shape near the sites
   within distance of order `s` up to an error that is exponentially small in
   the ring length, so the ring measure tends to the fair product measure on
   `Z` and the bound passes to `Z` (first for finitely many `x`).
5. Sum over `x`: at most `c int_0^T e^(lam(T-s)) 2 lam e^(-lam(T-s)) ds = 2 c lam T` after dividing
   by the mass `K M_z`: the factor `M_y` of `rho_y` is used up in step 3, and
   `M_z` cancels with the mass.  QED

Check: in the hydrodynamic limit the two differ by the viscosity `c h_xx`,
whose integral over space and time is `c (a-b) T`.  The bound is sharp.

## Consequence: `ExclusionsAgree` (main, `Growth/Law/CornerStatement`)
`a = a'/rho`, `b = -b'/rho`, `T = tau rho^3`.  Then the sum over `x` is
`O(c rho^2)`.  `loss(F,G) = int nu F (P^0-P^c) G >= 0` for increasing `F,G`
(`Falls`).  For `f(h(z))`, `g(h(x))` with `g` `L/rho`-Lipschitz,
`(L/rho) h(x) - g(h(x))` rises, so `loss(f,g) <= (L/rho) loss(f,h(x))`, and
the mass of `nu f` is `O(rho)`.  Averaged over `x` in a window of `eps rho^2`
sites this is `O(c/eps)`, against `J` of order `rho`.  Neighbouring `x` differ
in height by `O(sqrt eps) rho` (couple with the two product measures).  So
`loss = o(rho)` at every `x`.  The intermediate functions are centred at the
drifted height (`v t` added at time `t`), so that their masses stay of order
`rho`.  Several start and end sites and several times:
`Exact/Loss` (Newman's covers; `P` keeps covers; the loss over a part of the
time is at most the loss over all of it).  The slopes `a<0<b` follow by time
reversal (reverse time and turn upside down: `F` and `G` change places).
(Checked by the author, not by the second reader: the adjoint of `R_c` upside
down is `R_c`; `k = -h` turns the slopes `(a, b)` into `(-a, -b)`; decreasing
functions of `h` are increasing in `k`; the shift of the weight by the drift
`v T` cancels `e^(lam T)` up to `O(T^-2)` in the exponent.)

So the corner limit of every asymmetric exclusion process follows from that of
TASEP.  Then `Growth/Law` and `Growth/Starts` of main (relative to
`ExclusionLimit`) give all rules and every start.  `c (a-b) = o(1)` is needed,
so the argument stops at `c ~ rho`, the KPZ equation, as it must.
