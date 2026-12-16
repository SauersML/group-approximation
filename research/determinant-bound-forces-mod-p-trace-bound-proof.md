---
rg: 2
id: determinant-bound-forces-mod-p-trace-bound-proof
kind: route
title: Lift the factorization mod a power of p, build OpenAI's integral matrix, compare idempotents by adding complements, and extend the state
target: determinant-bound-forces-mod-p-trace-bound
requires: []
artifacts:
  - https://github.com/openai/math/tree/main/preprints/A-Counterexample-to-the-Group-Ring-Determinant-Conjecture-September-23-2026
---
Complete proof. Notation as in the target. For an operator `T` with bounded inverse, `log det(T) = (1/2) tau(log(T* T))`. On
invertible matrices over `N(G)` the determinant is multiplicative (Fuglede--Kadison 1952; Lück, *L^2-Invariants*,
Theorem 3.14). The determinants of `T` and `T*` agree, so matrices may act on the left or on the right.

**Step 0. Square-zero perturbations.** If `N^2 = 0` then `det(1 + N) = 1`. Indeed `(1 + N)^2 = 1 + 2N`. Let `R` be the
projection onto the closure of the range of `N`. Then `NR = 0`, `RN = N`, and with `h = 2R + (1 - R)` one has
`h (1 + N) h^(-1) = 1 + 2N`. So `det(1 + N)^2 = det(1 + 2N) = det(1 + N)`. This covers block shears.

**Step 1. The factorization lifts mod `q = p^k`.** Let `S = (Z/q)[G]`, let `e` be the reduction of `P` in `M_m(S)`, and let
`u_0, v_0` be any lifts of `u, v` over `S`. Put `Z = e u_0 v_0 e` and `W = e - Z`. Mod `p`, `Z` is `P' P' P' = P'`, so every
coefficient of `W` is divisible by `p`, and `W^k = 0`. In the ring `e M_m(S) e` with identity `e`, the element
`Y = e + W + ... + W^(k-1)` is a two-sided inverse of `Z = e - W`. So `u_1 = Y e u_0` and `v_1 = v_0 e` satisfy
`u_1 v_1 = Y Z = e`.

**Step 2. The integral matrix.** Let `D` be prime to `p` with `D P` integral, and let `q = p^k > 1` with `q = 1 mod D`. Let
`U, V` be integral lifts of `u_1, v_1`. Put

    A = [ q I_r , V ;  U , q^(-1) (UV - P - q(I - P)) ].

- `P + q(I - P) = qI + (1 - q)P` is integral since `D` divides `q - 1`. Mod `q` it equals `e`, and so does `UV`. So the
  last block is integral, and `A` is in `M_(r+m)(Z[G])`.
- With `J = -q^(-1) P - (I - P)`,

      A = [ I , 0 ; U/q , I ] diag(q I_r, J) [ I , V/q ; 0 , I ].

  `J` has inverse `-qP - (I - P)`, because `P` is idempotent. So `A` is invertible over `Q[G]`.

**Step 3. The determinant.** Let `R` in `M_m(N(G))` be the projection onto the range of `P`, which is closed. Then `PR = R` and
`RP = P`, so `N = P - R` satisfies `N^2 = P - R - P + R = 0`, `NR = 0` and `RN = N`. Hence
`(1 - N) R (1 + N) = R + RN = P`. So `J` is conjugate to `-q^(-1) R - (I - R)`, whose absolute value is
`q^(-1) R + (I - R)`. Also `tau(R) = tau(P)`. By Step 0 and multiplicativity,

    log det(A) = r log q - tau(P) log q.

If `det(A) >= 1`, then `tau(P) <= r`. This is item 1 with its quantitative form.

**Step 4. Comparison.** Let `P` have size `m` and `Q` size `n`, with `Q' = x P' y`. Put

    u = [ x P' ; I - P' ]  of size (n + m) x m,        v = [ P' y , I - P' ]  of size m x (n + m).

Then `u v = [ x P' y , 0 ; 0 , I - P' ] = diag(Q', I - P')`. Item 1 for the idempotent `diag(Q, I - P)` with `r = m` gives
`tau(Q) + m - tau(P) <= m`. This is item 2.

**Step 5. The state on a subgroup.** Let `R_p = F_p[G]`. In this step `+` between matrices means block sum. In `K_0(R_p)` write `x <= y` when `y - x` is the class of a finitely
generated projective module. The class `[R_p]` is an order unit. Let `H` be the set of all `[P'] - [Q']` with `P, Q`
idempotent matrices over `Z_(p)[G]`. It is a subgroup containing `[R_p]`. Put `f([P'] - [Q']) = tau(P) - tau(Q)`.
- *Positivity.* Suppose `[P'] - [Q'] >= 0`, that is `[P'] = [Q'] + [E]` for an idempotent matrix `E` over `R_p`. Then for
  some `k` the module of `P' + I_k` is isomorphic to that of `Q' + E + I_k`. So `Q' + I_k` factors as
  `x (P' + I_k) y`. By item 2, `tau(Q) + k <= tau(P) + k`.
- *Well defined.* If `[P_1'] - [Q_1'] = [P_2'] - [Q_2']`, then `[P_1' + Q_2'] = [P_2' + Q_1']`, and positivity applied in both
  directions gives `tau(P_1) + tau(Q_2) = tau(P_2) + tau(Q_1)`.

So `f` is a positive homomorphism on `H` with the induced preorder, and `f([R_p]) = 1`.

**Step 6. Extension (Goodearl--Handelman).** Let `H` be any subgroup of `K_0(R_p)` containing the order unit `c = [R_p]`, with a
positive homomorphism `f` and `f(c) = 1`, and let `x` be in `K_0(R_p)`. Put

    a = sup { f(h)/n : h in H, n >= 1, h <= n x },      b = inf { f(h)/n : h in H, n >= 1, n x <= h }.

Both sets are nonempty, since `-jc <= x <= jc` for some `j`. If `h <= n x` and `n' x <= h'`, then `n' h <= n n' x <= n h'`, so
`f(h)/n <= f(h')/n'`. Hence `a <= b` and both are finite. Choose `t` in `[a, b]` and put `f(h + n x) = f(h) + n t` on `H + Zx`.
If `h + n x >= 0` with `n > 0`, then `-h <= n x`, so `-f(h)/n <= a <= t` and `f(h) + n t >= 0`. If `n = -n' < 0`, then
`n' x <= h`, so `t <= b <= f(h)/n'` and again `f(h) + n t >= 0`. For `n = 0` it is positivity of `f`. So the extension is
positive, and applying this to elements equal to `0` in both signs shows that it is well defined. By Zorn's lemma `f` extends
to a state `s` on `K_0(R_p)`. This is item 3.

**Finite subgroups.** For `F` finite of order prime to `p`, `P = (1/|F|) sum_(g in F) g` is an idempotent over `Z_(p)[G]` with
`tau(P) = 1/|F|`. ∎
