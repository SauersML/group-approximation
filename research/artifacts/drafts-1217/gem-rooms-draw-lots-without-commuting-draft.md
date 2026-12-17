# Draft proof for `gem-rooms-draw-lots-without-commuting`

A written proof exists; nobody but its author has read it. A few random matrices were used to test the identities and the bound 1/3 in step 3 of B; this is no proof.

`tau` = average of the diagonal, `|v|^2 = tau(v* v)`, `<u,v> = tau(u* v)`, `||v||` = worst-vector norm. `h_k = s_k e_k s_k`, `s_k` unitary, `s_k^2 = 1`.

## A. Three rooms

Let `S = e_1 + e_2 + e_3`. Fix `k`.

*The swap.* Conjugation by `s_k` exchanges `e_k` and `h_k` and keeps `e_k + h_k`. So `tau(e_k (e_k+h_k)^-1) = tau(h_k (e_k+h_k)^-1)`. The sum of the two is `1`, so each is `1/2`.

*The comparison.* For `j != k` let `Y = h_k - 2 e_j` and `p` be as assumed. Then `Y = pYp + Z` with `pYp >= 0` and `Z = (1-p)Y + pY(1-p)`, of rank at most `2 e d`. Take the average of
`h_k = 2 e_j + Y` over the two `j != k`. So `e_k + h_k = C + Z'` with `C >= S` and `Z'` self-adjoint of rank at most `4 e d`.

*Few directions cost little.* The matrices `X = e_k^(1/2) (e_k+h_k)^-1 e_k^(1/2)` and `X' = e_k^(1/2) C^-1 e_k^(1/2)` have eigenvalues in `[0,1]`, since `e_k <= e_k + h_k` and `e_k <= S <= C`. So `||X - X'|| <= 1`. As
`U^-1 - V^-1 = U^-1 (V-U) V^-1`, the rank of `X - X'` is at most `4 e d`. So `|tau(X - X')| <= 4e`. Inversion reverses the order of positive matrices, hence

    1/2 = tau(X) <= tau(X') + 4e <= tau(e_k S^-1) + 4e.

*Three times one half.* Add up over `k = 1, 2, 3`: `3/2 <= tau(S S^-1) + 12 e = 1 + 12 e`. So `e >= 1/24`. QED

## B. Many rooms

Let `s` run through the finitely many eigenvalues of all `e_k`. Write `E_k(s)` for the projection to the eigenvectors of `e_k` with eigenvalue `s`, `A_k(s) = 1_(e_k < s)`, `q_k(s) = 1_(h_k <= s)`.
For fixed `k` the sum of `E_k(s)` over `s` is `1`. A family `(v(s))_s` of matrices is one long vector: `|v|^2 = sum_s |v(s)|^2`. For example `|E_k|^2 = 1`.

**Step 1: the swap gives 1/2.** Let `P_k = sum_s tau(E_k(s) q_k(s)) = |q_k E_k|^2`. Draw `(s,t)` with probability `tau(1_(e_k = s) 1_(h_k = t))`. Conjugation by `s_k` shows that `(s,t)` and `(t,s)` are equally likely. So
`t <= s` has probability at least `1/2`, that is, `P_k >= 1/2`.

**Step 2: the hotel beats all other rooms.** For `j != k` let `w, r` be as assumed and `A'_j(s) = w A_j(s) w*`. Put `A'_k = A_k`, and let `B(s)` be the average of `A'_1(s), ..., A'_n(s)`. The assumption and its adjoint say
`(1 - A'_j) q_k = (1 - A'_j) r q_k` for `j != k`. As `r` commutes with `q_k(s)`,

    |r q_k E_k|^2 = sum_s tau(E_k(s) r q_k(s) r E_k(s)) <= sum_s tau(E_k(s) r) = tau(r) <= e.

So `q_k E_k - B q_k E_k`, the average of the `(1 - A'_j) q_k E_k`, has length at most `1/n + sqrt(e)`. Hence

    P_k = <E_k, q_k E_k> <= <B E_k, q_k E_k> + 1/n + sqrt(e) <= |B E_k| sqrt(P_k) + 1/n + sqrt(e).

Divide by `sqrt(P_k) >= sqrt(1/2)`: `sqrt(P_k) <= |B E_k| + sqrt(2)/n + sqrt(2e)`.

**Step 3: small rotations.** Let `A(s)` be the average of `A_1(s), ..., A_n(s)`. *Then `|B E_k| <= |A E_k| + 3a + 2 sqrt(a)`.* It is enough to show `|(w A_j w* - A_j) E_k| <= 3a + 2 sqrt(a)` for `j != k`. Let `u = w - 1`, so
`|u| <= a`, `||u|| <= 2`, and

    w A_j w* - A_j = A_j u* + u A_j u* + u A_j.

- `|A_j u* E_k| <= |u* E_k| = |u*| <= a`, and `|u A_j u* E_k| <= 2 |u* E_k| <= 2a`.
- `|u A_j E_k|^2 = tau(u* u G)` with `G = sum_s A_j(s) E_k(s) A_j(s)`. *We have `|G|^2 <= 3`.* For `s < t` we have `A_j(s) A_j(t) = A_j(s)`, so the product of the terms for `s` and `t` has the trace
  `tau(E_k(s) A_j(s) E_k(t) A_j(s)) >= 0`. The sum over all `t > s` is at most `tau(E_k(s) A_j(s)) <= tau(E_k(s))`, and the sum over `s` at most `1`. The pairs with `s > t` give the same. The pairs with `s = t` give at most
  `sum_s tau(A_j(s) E_k(s) A_j(s)) <= 1`. So `tau(u* u G) <= |u* u| |G| <= 2a sqrt(3)`, and `|u A_j E_k| <= 2 sqrt(a)`.

**Step 4: few are the highest.** Number the values of `s` as `s_1 < ... < s_m`, and let `D_i = A(s_i)` for `i <= m`, `D_(m+1) = 1`. Then `D_1 = 0`, and `D_(i+1) - D_i` is the average over `k` of `E_k(s_i)`. So

    average over k of |A E_k|^2 = sum_i tau( (D_(i+1) - D_i) D_i^2 ).

Klein's inequality says `tau(f(V)) - tau(f(U)) >= tau((V-U) f'(U))` for a convex function `f` and self-adjoint `U, V` with eigenvalues where `f` is convex. Take `f(x) = x^3/3` on `[0,1]`. The sum is at most
`sum_i tau(f(D_(i+1)) - f(D_i)) = tau(f(1)) - tau(f(0)) = 1/3`. (Klein's inequality in one line: in eigenbases `v_a` of `V` and `u_b` of `U` it is the sum over `a, b` of `|<v_a,u_b>|^2` times
`f(x_a) - f(y_b) - (x_a - y_b) f'(y_b) >= 0`.)

**The end.** Some `k` has `|A E_k|^2 <= 1/3`. For this `k`

    sqrt(1/2) <= sqrt(P_k) <= sqrt(1/3) + 3a + 2 sqrt(a) + sqrt(2)/n + sqrt(2e).

As `sqrt(1/2) - sqrt(1/3) > 1/8`, this is the claim. For `n >= 12` we have `sqrt(2)/n < 1/8`. QED
