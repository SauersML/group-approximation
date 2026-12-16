---
rg: 2
id: full-defect-char-two-rings-host-el-over-f-q-proof
kind: route
title: "Pass to the corner of the defect idempotent and back by powers of s and t"
target: full-defect-char-two-rings-host-el-over-f-q
requires: []
---

*Moved here on 2026-12-15 from Step 2 of `full-defect-el-not-char-zero-linear-sofic-proof`.*

Let `p = 1 - st`. Since `ts = 1`, `p` is idempotent, `ps = s - sts = 0` and `tp = t - tst = 0`. Choose `a_l, b_l in R` (`1 <= l <= k`) with `sum_l a_l p b_l = 1`. For `m = 1` the group `EL_1(S)` is trivial; let `m >= 2`.

Consider these injective ring homomorphisms. The last two need
not be unital.

- `M_m(S) -> M_N(R)` with `N = 20m`. It comes from a unital embedding of `F_q` in `M_20(F_2)` (the action of `F_q` on itself), since
  `S = F_q (x) R` then embeds in `M_20(F_2) (x) R = M_20(R)`.
- `alpha: R -> M_k(pRp)`, `alpha(r) = (p b_i r a_j p)_(i,j)`. It is multiplicative because
  `sum_l (p b_i r a_l p)(p b_l r' a_j p) = p b_i r (sum_l a_l p b_l) r' a_j p`. It is injective because
  `sum_(i,j) a_i (p b_i r a_j p) b_j = r`. Applied to entries it gives `M_N(R) -> M_(Nk)(pRp)`.
- `beta: M_L(pRp) -> R`, `beta((c_ij)) = sum_(0 <= i,j < L) s^i c_ij t^j`. For `c, c' in pRp` we have `c t^j s^i c' = c c'` if `i = j`. If
  `j > i` it is `c t^(j-i) c' = 0`, since `tp = 0`. If `i > j` it is `c s^(i-j) c' = 0`, since `ps = 0`. So `beta` is multiplicative. It is injective because
  `p t^i beta(c) s^j p = c_ij`, by the same relations.

Let `phi: M_m(S) -> R` be the composite. Then `Phi(x) = phi(x) + 1 - phi(1)` is an injective homomorphism `GL_m(S) -> R^x`. So
`EL_m(S) <= GL_m(S)` embeds in `R^x`.

Let `i != j`, `a in S`, `f_i = phi(E_ii)`, `f_j = phi(E_jj)`, `y = phi(a E_ij)`. Then `y = f_i y f_j` and `f_j f_i = 0`, and `Phi(e_ij(a)) = 1 + y`.
In `GL_2(R)` put `u = y` and `v = f_j`. Then `uv = y` and `vu = f_j f_i y = 0`, and direct multiplication gives

```text
e_12(u) e_21(v) e_12(-u) e_21(-v) = diag(1 + uv, 1) = diag(1 + y, 1).
```

So `x -> diag(Phi(x), 1, ..., 1)` maps every generator of `EL_m(S)` into `EL_n(R)`. It is an injective homomorphism
`EL_m(S) -> EL_n(R)`.

QED
