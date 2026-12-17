---
rg: 2
id: gem-empty-hotel-is-uniformly-simple-pf
kind: route
title: The moves that do nothing in one room form a perfect group, a shift of the rooms turns many commutators into two, and each commutator costs four conjugates
target: gem-empty-hotel-is-uniformly-simple
requires: [gem-empty-hotel-is-simple]
---

Read and found correct by three other AI agents of this project (`research-reviews/gem-empty-hotel-is-uniformly-simple-pf.md`), not by a human expert. The text is the reviewed one, except for two sentences that a reader asked for: "We repeat this ..." in 1(c), and "Such an `h` exists ..." in 2(c). It uses the notation of `gem-empty-hotel-is-simple-pf`.

**Notation.** `Q`, `P`, `e = f'f`, `d_k = p_k sigma` (it carries `t` to `kt`), and `g_k = d_k g d_k^(-1)`, the copy of `g` in room `k`, for every `g in Q` that does nothing in room `*`. An address is a finite sequence of integers, possibly empty, or one with `*` in front. So a nonempty address has a first letter in `Z` or `*`, followed by integers.
The cone of `u` is the set of all `ut`. "`q` carries `u` to `v`" means `q(ut) = vt` for all `t in T`. Each `q in Q` is a change of address near every place: every long enough address `u` of a given place is carried to some address `v`, and then `ux` to `vx` for every `x`.
For addresses `u, v` with disjoint cones let `(u v)` be the swap `ut <-> vt`, `t in T`, that fixes all other places. For example `p_k = (k *)`.
`F` is the set of all elements of `Q` that fix some cone pointwise. `B` is the group of all elements of `Q` that fix room `*` pointwise. `P` is a subgroup of `B`.

## 1. Swaps of cones

**(a) `(01 *) in Q`.** Let `m = beta(0,0) < 0`. `p_m = (m *)`. Conjugation by `p_1` gives `(m 1)`. Conjugation by `p_1 iota p_1`, which carries `m` to `00` and fixes room `1`, gives `(00 1)`. Conjugation by `p_1` gives `(00 *)`, and by the copy `e_0`, which carries `00` to `01`, gives `(01 *)`.

**(b) The move `z = (01 *) p_1 d_0 p_1` is in `B`, and `z(kt) = 0kt` for all integers `k != 1`.** For `k != 1`: `p_1` fixes `kt`, `d_0` carries it to `0kt`, and the other two factors fix this. For room `*`: `*t -> 1t -> 01t -> 01t -> *t`.

**(c) If the cones of `u` and `v` are disjoint and do not fill everything, some `q in Q` carries `u` to `0` and `v` to `1`. So `(u v) = q^(-1) (0 1) q` is in `Q`, and it is a conjugate of `p_0`.**
If one address is empty, apply `sigma`; it becomes `*`, and the other one, which begins with `*`, loses its first letter and does not become empty, since the two cones do not fill everything. If both begin with the same letter `j`, apply `d_j^(-1)` (or `sigma`, if `j = *`): both lose this letter, and neither becomes empty, as the cones are disjoint. So we may suppose that the first letters are different.
Let one address have at least two letters, say `u = jkx` with an integer `k`. The `p_i` generate all finite permutations of the rooms, `*` included, so we may suppose that `j = 0` and that the first letter of `v` is `*`. If `k = 1`, apply `e_0`, so that `k = 2`. Now `z^(-1)` carries `0kx` to `kx` and fixes room `*`. So `u` has lost a letter, `v` has not changed, and the first letters are still different.
We repeat this, for one address or the other, until both have one letter. Then a permutation of rooms finishes. Finally `(0 1) = p_1 p_0 p_1` is a conjugate of `p_0`. []

In particular `F` is large: **every `g in Q` is a product of two elements of `F`.** If `g` is not in `F`, take any long address `u`, carried to `v != u`. Adding letters we get disjoint cones that do not fill everything. Then `g = (u v) . (u v) g`. The first factor is in `F`, since the places outside the two cones contain a cone, and the second fixes the cone of `u`.
In the same way **every `g in B` is a product of at most two elements of `B` that fix a cone inside `T`**: if `g` does not fix one itself, take `u` in `T`. Then `v` is in `T`, and with one more letter also a cone in `T` is left over.

## 2. B is perfect

Let `psi: B -> M` be a homomorphism to an abelian group. We show `psi = 0`.

**(a) `psi(g_k) = psi(g)` for all `g in B` and integers `k`.** Both sides are homomorphisms in `g`, so by the last remark in section 1 we may suppose that `g` fixes a cone `w` in `T` pointwise. By swaps of cones in `T` we may carry `w` to `1` inside `B` (if `w` begins with `1`, first to `0`). This changes neither `psi(g)` nor `psi(g_k)`, since `(hgh^(-1))_k = h_k g_k h_k^(-1)`, and `h_k` is in `B` for every `h in B`: it moves only places in room `k`.
So `g` fixes room `1`, and then `z g z^(-1) = d_0 g d_0^(-1) = g_0`, because `z = d_0` on the rooms `k != 1` and `g` moves only places there. As `z in B`, `psi(g_0) = psi(g)`. And `g_k = e^k g_0 e^(-k)`.

**(b) `psi = 0` on `P`.** For `g in P` we have `g_0 = [g_+, e]` with `g_+, e in P`. Use (a).

**(c) An extension to `F`.** For `g in F` that fixes the cone `w` pointwise, `w` not empty, choose `h in Q` that carries `w` to `*`, and let `psi~(g) = psi(h g h^(-1))`. Such an `h` exists: take a second address with a cone disjoint from the one of `w`, such that the two do not fill everything. By 1(c) some element carries `w` to `0`, and then `p_0` carries `0` to `*`. The value does not depend on the choices.
- *Same `w`, other `h'`.* `h'h^(-1)` fixes room `*`, so it is in `B`, and `psi` does not change.
- *A smaller cone `wl`.* `d_l h` carries `wl` to `*`, since `h` carries it to `*l`, `sigma` to `l`, and `p_l` to `*`. The new value is `psi((hgh^(-1))_l)`, which is the old one by (a).
- *Disjoint cones `w, w'` that are both fixed.* If they fill everything, `g = 1`. If not, `s = (w w')` commutes with `g`, and `h s` carries `w'` to `*`. The value is the same.
- *Two cones that are not disjoint* are nested; use the second case several times.

So: `psi~(qgq^(-1)) = psi~(g)` for all `q in Q`, because `q` carries some smaller cone of `w` to a cone `v`, and if `h` carries this smaller cone to `*`, then `h q^(-1)` carries `v` to `*`. And `psi~(gg') = psi~(g) + psi~(g')` if `g, g'` fix the same cone. Clearly `psi~ = psi` on `B` (take `h = 1`).

**(d) Swaps.** By (b) `psi~(iota_0) = 0`. `p_0` is a product of three conjugates of `iota_0` that all fix room `1` (section 3 of the draft for `gem-empty-hotel-is-simple`). So `psi~(p_0) = 0`, and by 1(c) `psi~((u v)) = 0` for all swaps as there.

**(e) If `x_n ... x_1 = 1` with `x_i in F`, then the sum of the `psi~(x_i)` is `0`.** Let `x_i` fix the cone of `v_i`. Choose an address `w_0` so long that each partial product `x_i ... x_1` carries it to an address, `w_i`, and that all `w_i` are longer than all `v_i`. Then `w_n = w_0`. By adding one more letter to all of them, different from finitely many letters, we may suppose that for each `i` either `w_i = w_0` or
the two cones are disjoint. (If `w_i = w_0 y`, the letter must differ from the first one of `y`; in the same way if `w_0 = w_i y`.) They do not fill everything. Let `c_i = (w_0 w_i)`, or `c_i = 1` if `w_i = w_0`. Then `y_i = c_i^(-1) x_i c_(i-1)` fixes the cone of `w_0`, and `y_n ... y_1 = 1`. By (c) the sum of the `psi~(y_i)` is `0`.
As the `w`'s are longer than `v_i`, each of their cones lies in one `v_i l` or is disjoint from the cone of `v_i`. So there is an integer `l` such that `v_i l` is disjoint from `w_0, w_(i-1), w_i`. All of `c_i, x_i, c_(i-1)` fix this cone. So `psi~(y_i) = psi~(c_i) + psi~(x_i) + psi~(c_(i-1)) = psi~(x_i)` by (d).

**(f)** Let `g in B`. As `Q` is simple, `g` is a product of conjugates of `iota_0` (it is its own inverse). `psi~` is `0` on these, so by (e) `psi(g) = psi~(g) = 0`. []

## 3. Two commutators are enough

**Let `g in B`. Then `g_1` is a product of two commutators of elements of `B`.** (Burago, Ivanov, Polterovich.) By section 2 `g = c_1 c_2 ... c_n` with commutators `c_i = [a_i, b_i]`, `a_i, b_i in B`. Let `h_k = c_k c_(k+1) ... c_n`, so `h_1 = g`. Write `x^(k)` for the copy of `x` in room `k`; then `e x^(k) e^(-1) = x^(k+1)`, and copies in different rooms commute. Let `U = h_1^(1) h_2^(2) ... h_n^(n)`.
In `[U, e] = U . e U^(-1) e^(-1)` we find in room `1`: `h_1 = g`; in room `k`, `2 <= k <= n`: `h_k h_(k-1)^(-1) = c_(k-1)^(-1)`; in room `n+1`: `h_n^(-1) = c_n^(-1)`. Let `A` and `B'` be the products of all `a_k^(k+1)` and of all `b_k^(k+1)`. Then `[A, B']` has `c_(k-1)` in room `k`, `2 <= k <= n+1`, and nothing else. So `g_1 = [U, e] [A, B']`. All four elements are in `B`. []

## 4. Sixteen conjugates

Let `1 != q in Q`. As in the proof that `Q` is simple, there is an address `u` such that `q` carries the cone of `u` to a disjoint set. Let `d_u` be a product of moves `d_k` and `sigma` that carries `t` to `ut` for all `t in T`.

*One commutator.* Let `a, b` be in `d_u B d_u^(-1)`; they move only places in the cone of `u`. Let `a' = a . q a^(-1) q^(-1)`. The second factor moves only places outside this cone, so it commutes with `a` and `b`, and `[a, b] = [a', b] = a' . b a'^(-1) b^(-1)`. Since `a' = (a q a^(-1)) q^(-1)`, it is a product of two conjugates of `q` and `q^(-1)`. So `[a,b]` is a product of four.

*An element of `F`.* Let `g in F`. Some conjugate of `g` is in `B`, by 2(c), then a conjugate is of the form `g'_1` with `g' in B`, and then by section 3 a conjugate is a product of two commutators of elements of `d_u B d_u^(-1)`. So `g` is a product of eight conjugates of `q` and `q^(-1)`.

*All elements.* By section 1 every element of `Q` is a product of two elements of `F`. So sixteen are enough. In the same way every element of `Q` is a product of four commutators. []
