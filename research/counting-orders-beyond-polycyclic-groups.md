---
rg: 2
id: counting-orders-beyond-polycyclic-groups
kind: claim
title: "For every finitely generated metabelian group the number of left orders that differ on elements of length at most r is bounded, or lies between r^2 and a power of r, or is at least exponential; for BS(1,n), n >= 2, it is asymptotic to the size of the ball, and for Z wr Z^d its logarithm grows like r^(d+1)"
distinct_from:
  how-many-orders-can-be-told-apart: "That treats polycyclic groups, and all groups of polynomial growth. This treats metabelian groups, most of which are not polycyclic, and gives the exact answer for BS(1,n) and for the groups Z wr Z^d."
---

`o_G(r)` is the number of different sets `P n B(r)`, where `P` runs through the positive cones of the left orders of `G` and `B(r)` is the ball of radius `r`, as in `how-many-orders-can-be-told-apart`. All groups are finitely generated and have a left order.

**Theorem 1.** Let `G != 1` be metabelian. Exactly one of these three cases holds (for all `r >= 1`).

1. `o_G` is bounded. Then `G` has exactly `2^j` left orders for some `j`.
2. `c r^2 <= o_G(r) <= C r^k` for some `k`.
3. `e^(cr) <= o_G(r) <= e^(C r^(a+1))`, where `a` is the rank of `G/A` for any abelian normal subgroup `A` that contains `[G,G]`.

So in this class, too, there is nothing between bounded and quadratic, and nothing between the powers and the exponential function.

**Theorem 2.** Let `BS(1,n)` be the group of pairs `(x,k)`, `x` in `Z[1/n]`, `k` in `Z`, with `(x,k)(x',k') = (x + n^k x', k+k')`, and with the generators `(1,0)` and `(0,1)`.

- For `n >= 2` the number `o(r)` is 2 plus twice the number of maximal cyclic subgroups outside `Z[1/n]` that meet `B(r)` in more than 1, for `r >= 1`. As `r` goes to infinity, `o(r)/|B(r)|` goes to 1.
- For `n = 1`, the group `Z^2`, `o(r)` is the number of primitive vectors in `B(r)`, and `o(r)/|B(r)|` goes to `6/π^2`.
- For `n <= -1`, `o(r) = 4` for all `r >= 1`.

So for `n >= 2` almost every element of the ball asks a new question about orders, and almost no element is a proper power.

**Theorem 3.** For `Z wr Z^d`, `d >= 1`, there are constants with `exp(c r^(d+1)) <= o(r) <= exp(C r^(d+1))`.

So `exp(r)`, `exp(r^2)`, `exp(r^3)`, ... all occur (up to constants in the exponent), the first for `BS(1,2)`, the second for `Z wr Z`.

**Example** (case 2 does not need polynomial growth). Let `x` in `Z[1/2]` act on `Z^2` by the `x`-th power of a matrix of order 3 (this makes sense, because 2 is invertible modulo 3), and let `t` act on `Z[1/2]` by multiplication with `-2` and on `Z^2` trivially. The group `E = Z^2 x| (Z[1/2] x| <t>)` is metabelian and has exponential growth, but `o_E(r)` lies between `c r^2` and `C r^2`.

**Theorem 4 (cutting along a subgroup).** Let `K` be any subgroup of any finitely generated group `G` with a left order. Let `p(r)` be the number of sign patterns of left orders of `K` on the elements `!= 1` of `K n B(r)`, and `q(r)` the number of cosets `Kg` that meet `B(r)`. Then

    o_G(r) <= p(2r) · (|B(r)| + 1)^(q(r)).

**Open.** Is there any finitely generated group for which `o` is unbounded and slower than `r^2`, or faster than all powers and slower than all exponentials? By Theorem 1 it is not metabelian; by the earlier page it is not virtually polycyclic. The same question for solvable groups of derived length 3 is the natural next case.

**An attempt that fails.** For slow growth one would like a finitely generated group with an infinite chain of normal subgroups `G = N_0 > N_1 > ...` such that all quotients `N_i/N_(i+1)` are torsion-free abelian of rank 1 and some element of `N_i` acts on `N_(i+1)/N_(i+2)` by a negative number. Then each step gives only one sign, and the steps might become visible very slowly. But such a chain has length at most the number of generators plus 1: `G` acts on each quotient by rational numbers, and the signs of these numbers are homomorphisms `G -> {1,-1}` which are independent of each other.

**Credit and earlier work.** The left orders of `BS(1,n)` are known: Rivas ([arXiv:0907.4340](https://arxiv.org/abs/0907.4340)) for `n = 2`; [arXiv:2405.08442](https://arxiv.org/abs/2405.08442) states it for all `n >= 2`. That `Z wr Z` has left orders of a wilder kind than affine ones goes back to Plante; we do not need a classification of its orders. That metabelian groups satisfy the maximal condition on normal subgroups is due to P. Hall. The lower bound in Theorem 3 uses a well-known count of orders on `{0,1}^n` (compare Billera, Moore, Moraites, Wang, Williams, [arXiv:1209.2309](https://arxiv.org/abs/1209.2309)). Two more web searches on 16 December 2026 (excerpts only) gave no count of the orders of these groups on balls.

**Status.** Proved by hand in `counting-orders-beyond-polycyclic-groups-proof`. No human expert has read it. The review file says who read it.
