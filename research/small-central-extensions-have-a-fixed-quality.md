---
rg: 2
id: small-central-extensions-have-a-fixed-quality
kind: claim
title: A central extension of a hyperlinear group by the integers is imitated by matrices up to 1.82 times the defect of a height function; Deligne's extension of Sp(4,Z), not known to be hyperlinear, is imitated up to 0.36
distinct_from:
  powers-amplify-the-error-of-matrix-imitation: that says where a fixed quality is enough; this gives groups where a fixed quality is reached and hyperlinearity is not known.
  fixed-quality-suffices-for-lamplighter-groups: that is about lamplighter groups, where a fixed quality is enough.
---
**Setting.** `q(G)` is the quality of the best imitation of a countable group `G` by unitary matrices, defined in `powers-amplify-the-error-of-matrix-imitation`: errors of all products and all traces `tr(u_y* u_z)`, `y` not `z`, at most `q(G) + eps` on every finite subset. `q(G) = 0` means that `G` is hyperlinear.

`E` is a countable group and `z` a central element of infinite order. A *height function* is a map `f: E -> R` with `f(z) = 1`, `f(e z^k) = f(e) + k` for all `e` in `E` and integers `k`, and `|f(ab) - f(a) - f(b)| <= d` for all `a, b`, with a number `d`, its *defect*. (There is one if and only if the class of the extension `E` of `E/<z>` is bounded, and the smallest `d` is the Gromov norm of this class, the smallest bound of a real cocycle in it.)

**Statement.** Let `f` be a height function on `E` with defect `d`.

1. `q(E) <= q(E/<z>) + (pi/3^(1/2)) d`.
2. For all `m >= 1`: `q(E) <= q(E/<z^m>) + (pi/3^(1/2)) d/m`. Here `pi/3^(1/2) < 1.82`.
3. *(What a yes would give.)* Suppose that there is a number `c > 0` such that every countable group `G` with `q(G) <= c` is hyperlinear. Then `E` is hyperlinear as soon as `E/<z^m>` is hyperlinear for one single `m >= 1.82 d/c`.
4. *(All, none, or the divisors of one number.)* This part needs no height function. Let `A` be the set of all `m >= 1` for which `E/<z^m>` is hyperlinear. If `E` is hyperlinear, then `A` contains all `m`. If `E` is not hyperlinear, then `A` is empty or consists of the divisors of one number `m_0`.
5. *(An example.)* Let `E` be the preimage of `Sp(4,Z)` in the universal cover of `Sp(4,R)`. Then `q(E) <= 0.36`.

**What it says.** Is one fixed quality of imitation enough for every group? It is for groups that contain their own square (`powers-amplify-the-error-of-matrix-imitation`). The first place where we cannot say so is a central extension with a small defect. Write the central element as a phase `e^(2 pi i t)`. For small `t` an honest representation of the quotient, multiplied by the phase `t f(e)`, is almost multiplicative, for all elements at the same time. The average over all `t` has the right traces, and its error is small if the defect is. Nothing in this construction says that the group is hyperlinear.

So a yes for every group would be a strong tool: one large `m` would decide about the whole extension. In the language of part 4: if `E` is not hyperlinear and `A` is not empty, then `m_0 < 1.82 d/c`. And no number `c >= 0.36` can be shown to be enough for all groups without showing that Deligne's group is hyperlinear, which is an open question. (For comparison: guessing, which works for every group, gives 0.732, and groups that contain their own square have no value between 0 and that number, see `imitation-by-matrices-is-perfect-or-guessing`.)

**What it does not say.** 0.36 is above `1/13`, so this is no example against the number `1/13`. We know no group with `0 < q(G) <= 1/13`, and no group with `q(G) <= 1/13` whose hyperlinearity is open.

**Known before.** Checked 16 December 2026 (web searches and full text of the papers named here, this repository). Deligne (1978) proved that the finite-index subgroups of this `E` all contain `z^2`, so `E` is not residually finite. Dogon ([arXiv:2211.10492](https://arxiv.org/abs/2211.10492)) proved that `E` is not hyperlinear if `Sp(4,Z)` is weakly ucp-stable, and treats its hyperlinearity as open; Chakraborty and Flores ([arXiv:2609.40246](https://arxiv.org/abs/2609.40246), September 2026) prove that all central extensions of `SL(n,Z)` by countable abelian groups are hyperlinear and list the same question for `Sp(2n,Z)` as open. That bounded classes give almost multiplicative maps for small phases is a known idea ([arXiv:2502.04590](https://arxiv.org/abs/2502.04590), for the operator norm). We found no version of parts 1 to 5 with a fixed error.
