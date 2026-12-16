VERDICT: correct
REVIEWER: ga-cite-exist-ref-2
PROVER: ga-cite-exist

Target: full-defect-el-groups-not-char-zero-linear-sofic. I found no error and no gap in the deduction. It is conditional on
the two required statements, which I took as given and did not review. Two small wording points in the claim file are at the end.

## What I checked by hand

**The idempotent.** `p^2 = 1 - 2st + s(ts)t = 1 - st`, `ps = s - s(ts) = 0`, `tp = t - (ts)t = 0`. Correct in any characteristic.
`R != 0` forces `k >= 1`, so `d = 3 + 2k >= 5` and `m = 8d >= 40`.

**Step 1.** `F_q (x) R` is a unital `F_q`-algebra with `F_q` central. `R` embeds because `F_q` is free over `F_2`. `S_0` is finitely
generated over a finite field, so it is countable. It has the same `1` as `S`. The relations `ts = 1` and `sum a_l p b_l = 1` hold inside
`S_0`, because all the elements in them are generators. The list has `1 + 2 + 2k = d` entries, one of which is `1`. If entries coincide, the number
of distinct generators only drops, and `m >= 8d` still holds.

- Hypotheses of `char-two-elementary-rank-models-give-unitary-models` for `(S_0, d, m)`: nonzero, associative, unital, `F_q`-algebra, `d` generators
  including `1`, `m >= 8d`. All hold.
- Hypotheses of `full-defect-rings-have-full-hyperlinear-radical` for `(S_0, m)`: countable, nonzero, unital, `ts = 1`, full ideal, `m >= 2`. All hold.

**Step 2, the maps.**

| map | multiplicative | injective | unital |
|---|---|---|---|
| `M_m(S) -> M_(20m)(R)` | yes, tensor of ring maps | yes, `R` is flat over `F_2` | yes |
| `alpha: R -> M_k(pRp)` | yes, the inner sum over `l` is `sum a_l p b_l = 1` | yes, `sum a_i alpha(r)_ij b_j = 1 r 1` | no in general |
| `beta: M_L(pRp) -> R` | yes, see below | yes, see below | no in general |

For `beta`, with indices `0..L-1` and `c = cp`, `c' = pc'`: `t^j s^i` is `1`, `t^(j-i)` or `s^(i-j)`. The second is killed on the right by `tp = 0`, the third on the left
by `ps = 0`. In `p t^i beta(c) s^j p` all terms except `(i,j)` vanish for the same reasons. The sizes agree: `N = 20m`, `L = Nk`.

**`Phi`.** With `e = phi(1)` idempotent and `phi(x) = e phi(x) e`, `Phi(x) = phi(x) + (1 - e)` is multiplicative, sends `1` to `1`, and is
injective. So it maps `GL_m(S)` into `R^x`. This gives part 2.

**The matrix identity.** For general `u, v` the product is
`[[ (1+uv)^2 - uv, -uvu ], [ vuv, 1 - vu ]]`. With `vu = 0` it is `diag(1+uv, 1)`. Here `uv = y f_j = y` and
`vu = f_j y = f_j f_i y = 0`, since `f_j f_i = phi(E_jj E_ii) = 0`. The order of the factors matters and is right. All four factors are elementary over `R`,
because `y` and `f_j` are in `R`. So the image is in `EL_n(R)` for every `n >= 2`, also for `n = 2`. Since `EL_m(S_0) <= EL_m(S)`, the restriction is fine.

**Step 3.** The groups are countable, and linear soficity over `K` passes to subgroups by restriction. The target of `pi` in the first required claim is
the object for which the second one gives triviality (unitary group of a tracial matrix ultraproduct). `e_12(1)^2 = e_12(2) = 1` and `e_12(1) != 1`. The
contradiction is correct.

## Tests

1. **Exact computation in the binary Leavitt algebra.** I implemented `L_(F_2)(1,2)` with normal forms, `F_4` in place of `F_q`, and `m = 2, 3`. I tested every map
   of Step 2 on random elements: `phi` multiplicative, recovery of `r` from `alpha(r)`, recovery of all `c_ij` from `beta(c)`, `Phi(e_ij(a)) = 1 + y`,
   `f_j f_i = 0`, and the `2 x 2` identity for all `i != j`. I used `k = 1` and also the noncommuting choice `k = 2`, `a = (s_0 t_1, 1)`,
   `b = (s_1 t_0, 1)`, which would expose a wrong index order. All passed. In every case `phi(1) != 1`, so the correction `1 - phi(1)` is needed.
   (Script: scratchpad/ref2/leavitt.py. The sizes `q = 2^20`, `m = 8d` were not run; the formulas do not depend on them.)
2. **`End(V)`, `V` of countably infinite dimension over `F_2`.** It satisfies the ring conditions but has cardinality `2^(aleph_0)`, so the claim does not apply
   to it. The word "countable" is needed only because linear soficity is defined for countable groups. A countable subring that contains `s, t, a_l, b_l` is covered. No conflict:
   `GL(V)` contains every countable group.
3. **A ring that nearly satisfies the hypotheses.** In `F_2<s,t | ts = 1>` the ideal of `1 - st` is the finite-rank matrices, so it is proper. The claim does not apply, and the
   proof fails at the choice of `a_l, b_l`, as it should.
4. **Is the generality suspicious?** No. Put `x = sum_l s^l p b_l`, `y = sum_l a_l p t^l` (`0 <= l < k`), `x' = s^k x`, `y' = y t^k`. Then `yx = y'x' = 1` and `yx' = y'x = 0`. So every
   such `R` contains a unital copy of the Cohn algebra or the Leavitt algebra of type `(1,2)` over `F_2`, and the Leavitt algebra contains a copy of the Cohn
   algebra. So the theorem for all `R` is not stronger than the theorem for one ring.
5. **Finite quotients.** `S_0` has no nonzero finite quotient ring, because `ts = 1` gives `st = 1` in a finite ring. So there is no cheap source of rank models from congruence quotients.

The example in the claim file is right: `1 - s_0 t_0 = s_1 t_1`, `t_1 (s_1 t_1) s_1 = 1`, and `L_F(1,2)` is countable for countable `F`.

## Issues (none affects the proof)

- **Minor, claim file, "Limits".** "Nothing follows about rank models over finite fields" is too strong. If a countable group is not linear sofic
  over any field of characteristic zero, then for some finite table and tolerance there are, for each fixed `n`, no `1/4`-separated models of dimension at most `n` over fields of large
  characteristic. Otherwise an ultraproduct of the fields would give characteristic-zero models of every table. The page
  `root-splits-into-large-and-fixed-characteristic-witnesses` cites `c-linear-sofic-iff-bounded-dimension-large-characteristic` for this. Suggested text: "This does
  not exclude rank models over finite fields in unbounded dimension, and it does not decide weak soficity."
- **Cosmetic, claim file, "Where it comes from".** It credits the internality theorem to Alekseev, Liu and Thom. The page of the required claim credits Liu's
  manuscript of 20 September 2026 and Thom's conditional implication. The two pages should agree.

## Weakest point

The two required statements, not the deduction. `char-two-elementary-rank-models-give-unitary-models` comes from a manuscript that is one day old and not
refereed, and the other rests on an unrefereed internality theorem. If either is wrong for finitely generated `F_q`-algebras with full defect, the target loses its proof. Inside the route the most
delicate place is the use of two non-unital maps, and it is handled correctly by `Phi`.
