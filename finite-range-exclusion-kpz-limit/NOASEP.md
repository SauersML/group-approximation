# The every-start theorem from TASEP alone (no ASEP input)

Status: hand proof, 2 January 2027, one AI agent. NOT yet reviewed, not yet
in Lean. It replaces the use of Aggarwal-Corwin-Hegde, arXiv:2412.18117.

## Claim
`R_c`: minima rise at rate `1+c`, maxima fall at rate `c`. `P`: corner start,
`h(0)=0`, independent steps of slope `a > 0` for `x<=0` and `b < 0` for `x>0`,
`th=a-b`, `lam=(tanh a - tanh b)/2`, `nu` = sum over even shifts `u` of
`exp(-th u)` times the law of `h+u`.  Let `c (exp(2 th) - 1) <= 1`.  Then for
all `T`, and every site `z` of the start (weight `f(h(z))`, `f` increasing),

    sum over x in Z of (E h^0_T(x) - E h^c_T(x))  <=  C c lam T,

all terms nonnegative (taken under `nu f(h(z))`, normalised), with
`C` independent of `c, T, a, b` for bounded `E_P exp(th h(z))`.

## Proof
`m_s(h) = E h_s(x)` for `R_c` from `h`.  `F_t = P*_t f(h(z))`, `R*` the
adjoint of `R_c` in `nu`.  `D_y G` = G(y up) - G(y down) if `y` is a local
extremum, else 0.  Duhamel, `int F P_t G dnu = e^(lam t) int (P*_t F) G dnu`,
and symmetry of the flips:

    int nu F (P^0_T - P^c_T) h(x)
      = c int_0^T e^(lam(T-s)) 1/2 sum_y int D_y F_(T-s) D_y m_s dnu ds.

1. Condition on the height `u` of the two neighbours of `y` and on the shape
   `g`.  The shape has the law `Q_y`: corner centred at `y` (slope `a` left,
   `b` right), `y` flat.  `D_y m_s` does not depend on `u`.  The sum over `u`
   of `e^(-th u) F_t(g+u)` is `K E exp(th g*_t(z))`, `g*` the dual process,
   `K = sum_v e^(-th v) f(v)`.  Put `A_y(g) = D_y [E exp(th g*_t(z))]`.
2. Upside down, `k=-g`, the dual is `R_c` again, and `-exp(-th k(z))` is a
   `Valley c` function (`Exact/ValleyStatement`): one site, so `mixed = 0`;
   `skew >= 0` is `(1+c)(1-e^(-2th)) >= c(e^(2th)-1)`.  So `A_y >= 0` and
   `A_y` falls with `g` (`Exact/Arcs`, `resp_opp_anti`).  `B_y = D_y m_s >= 0`
   rises with `g` (`resp_mono`).  Harris on arcs (`Q_y` is log-modular):
   `E[A_y B_y] <= E A_y  E B_y`.
3. Balance: `sum_y int D_y F_t dnu = 2 lam int F_t dnu = 2 lam e^(-lam t) int f dnu`.
   So `sum_y Q(y flat) E A_y = C lam e^(-lam t)`: `K` cancels.
4. `a > 0 > b`: `Q_y` lies below the fair (slope 0) shapes `Q^0` in stochastic
   order, and `B_y` rises, so `E_(Q_y) B_y <= E_(Q^0) B_y`.  Under `Q^0`
   `sum over x of E B_y(x)` is a constant (`Exact/RingMain`, `sum_resp` with
   `resp_swap`: balance of minima and maxima).
5. Sum over `x`: at most `c int_0^T e^(lam(T-s)) C lam e^(-lam(T-s)) ds = C c lam T`. QED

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
`loss = o(rho)` at every `x`.  Several start and end sites and several times:
`Exact/Loss` (Newman's covers; `P` keeps covers; the loss over a part of the
time is at most the loss over all of it).  The slopes `a<0<b` follow by time
reversal (reverse time and turn upside down: `F` and `G` change places).

So the corner limit of every asymmetric exclusion process follows from that of
TASEP.  Then `Growth/Law` and `Growth/Starts` of main (relative to
`ExclusionLimit`) give all rules and every start.  `c (a-b) = o(1)` is needed,
so the argument stops at `c ~ rho`, the KPZ equation, as it must.
