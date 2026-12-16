---
rg: 2
id: names-in-cosets-fit-together
kind: route
title: Write the rooms as a table, give each column names in A/B, correct every entry to an element of B, and give each row names in B
target: least-shift-entropy-reduces-to-simple-groups
requires:
  - the-least-entropy-of-the-shift-of-a-hotel
---

# Proof

We use from `the-least-entropy-of-the-shift-of-a-hotel` that `e(B) <= e(A)` for subgroups `B`, and that `e(A) = 0` for solvable `A`. All `b` are uniformly random.

**Part 1, first inequality.** If `v` is a system of names in `A` for `n` rooms, then `(v_1 B, ..., v_n B)` is a system of names in `A/B`, and its entropy is not larger.

**Part 1, second inequality.** Let `d > 0`. Let `u` be a system of names in `A/B` for `N` rooms with `H(u) <= (e(A; A/B) + d) N`, and let `w` be a system of names in `B` for the group `B` and `k` rooms with `H(w) <= (e(B) + d) k`. Choose a map `l : A/B -> A` with `l(x)` in `x` for every coset `x`.

Take `N k` rooms, written as pairs `(i, j)` with `1 <= i <= N`, `1 <= j <= k`. For `b = (b_(i,j))` in `A^(Nk)` let `e_(i,j)` in `A/B` be the `i`-th name that `u` gives to the column `(b_(1,j), ..., b_(N,j))`. Put

    g_(i,j) = b_(i,j)^-1 e_(i,j)                      in A/B,
    q_(i,j) = l(e_(i,j))^-1 b_(i,j) l(g_(i,j)),
    v_(i,j) = l(e_(i,j)) w_j(q_(i,1), ..., q_(i,k))    in A.

The element `b_(i,j) l(g_(i,j))` lies in the coset `b_(i,j) g_(i,j) = e_(i,j)`, so `q_(i,j)` is in `B`, and `v` is defined.

*It is a system of names in A.* Replace `b_(i,j)` by `h b_(i,j)`. Then `e_(i,j)` becomes `h e_(i,j)`, and `g_(i,j)` stays the same. So `q_(i,j)` becomes `z q_(i,j)` with `z = l(h e_(i,j))^-1 h l(e_(i,j))`, an element of `B`. The other entries of the row `i` belong to other columns, so they stay the same. So `w_j(q_(i,1), ..., q_(i,k))` is
multiplied by `z` from the left, and `v_(i,j)` becomes `l(h e_(i,j)) z w_j(...) = h l(e_(i,j)) w_j(...) = h v_(i,j)`.

*The rows are uniform.* `g_(i,j)` does not change if `b_(i,j)` is multiplied from the left by any element of `A`, so it depends only on the other entries of the column `j`. So `x = b_(i,j) l(g_(i,j))` is uniformly distributed in `A`. The coset of `x` is `e_(i,j)`, and `q_(i,j) = l(x B)^-1 x`. So `q_(i,j)` is uniformly distributed in `B`. Different columns are independent. So for each `i` the
row `(q_(i,1), ..., q_(i,k))` is uniformly distributed in `B^k`.

*The entropy.* `v` is determined by the names of the `k` columns and by the names that `w` gives to the `N` rows of the `q_(i,j)`. So

    H(v) <= k H(u) + N H(w) <= k (e(A; A/B) + d) N + N (e(B) + d) k.

Divide by `N k` and let `d -> 0`.

If `B` is solvable, then `e(B) = 0`, and both inequalities are equalities.

**Part 2.** Let `S = A/R`, and write `s'` for the image of `s` in `S`. If `u` is a system of names for `S`, then `b -> u(b'_1, ..., b'_n)` is a system of names in `A/R` for `A` with the same entropy. So `e(A; A/R) <= e(S)`. For the converse let `v` be a system of names in `A/R` for `A` and `n` rooms, and let `l : S -> A` choose preimages. For `r` in `R^n` and `s` in `S^n` put
`v^r(s) = v(l(s_1) r_1, ..., l(s_n) r_n)`. If `s_p` is replaced by `h' s_p`, with `h` in `A`, then `l(h' s_p) r_p = h* l(s_p) r_p` for an element `h*` of `A` with the same image `h'` in `S`. So the `p`-th name is multiplied by `h'`, and `v^r` is a system of names for `S`. If `r` and `s` are uniform and independent, then
`(l(s_1) r_1, ..., l(s_n) r_n)` is uniform in `A^n`. So the average over `r` of `H(v^r)` is at most `H(v)`, and some `v^r` has at most the entropy of `v`. So `e(S) <= e(A; A/R)`.

Now part 1 with `B = R` gives `e(A/R) <= e(A) <= e(A/R) + e(R)`, and `e(R) <= e(A)` because `R` is a subgroup.

**Part 3.** By part 2, if `e(A) = 0`, then `e(R) = e(A/R) = 0` for every normal subgroup `R`, and conversely. Induction along a composition series gives the first statement. Closure under quotients and extensions is part 2, closure under subgroups is `e(B) <= e(A)`.

**Part 4.** One direction is clear. For the other let `A` be a finite group that is not solvable. Among the quotients `B/R` of subgroups `B` of `A` that are not solvable choose one, `C`, of the smallest order. If `N` were a normal subgroup of `C` with `1 != N != C`, then `N` and `C/N` would be solvable, because they are of the same kind and smaller, and `C` would be solvable. So `C` is simple, and
it is not abelian. Its proper subgroups are of the same kind and smaller, so they are solvable. So `C` is a minimal simple group. By part 2 and `e(B) <= e(A)`, `e(C) <= e(A)`. So `e(C) > 0` implies `e(A) > 0`.

**Part 5.** `Alt(4)`, the stabilizer of the point 5 in `A = Alt(5)`, is solvable, and `A/Alt(4)` is the set `{1, ..., 5}`. So part 1 gives the equality. For `n = 2` let the names of `b = (b_1, b_2)` be `g(5)` and `g^-1(5)` with `g = b_1 b_2^-1`. If `b_1` is replaced by `h b_1`, the first name becomes `h g(5)`; if `b_2` is replaced by `h b_2`, then `g^-1 = b_2 b_1^-1`
becomes `h g^-1`, and the second name becomes `h g^-1(5)`. So this is a system of names. `g` is uniform in `Alt(5)`. With probability 1/5 it fixes the point 5, and then both names are 5. Otherwise both names are different from 5. The group `Alt(4)` is transitive on `{1, 2, 3, 4}`, and `x g y` with `x, y` in `Alt(4)` is again uniform among the elements that do not fix 5, so all 16 pairs of names in
`{1, 2, 3, 4}` have the same probability `(4/5)/16 = 1/20`. So the entropy of the two names is `(1/5) log 5 + (4/5) log 20`. Divide by 2. The value is 1.3592...

**The comparison with solvable groups.** Let a solvable group `A` act on a finite set. The names `b_p(u_p)` may lie in different orbits, but one can choose all `u_p` in one orbit `A/B`, and `e(A; A/B) <= e(A) = 0`.
