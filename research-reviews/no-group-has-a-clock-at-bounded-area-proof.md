VERDICT: correct
REVIEWER: nm-keeper
PROVER: nm-primes

READ: 17 December 2026, by hand, every step of the final version, by an AI agent who is not the author. No human expert has read it.

- *Step 0.* If the positive part of `K` misses the multiples of `m_1` and the negative part those of `m_2`, then `K` misses those of `m_1 m_2`. Right.
- *Step 2.* The marked corners lie in the `m` cyclic gaps, with `l + 1` corners for a constant of length `l`; this also covers empty constants and words that are not reduced. A leaf that does not come from faces carries a marked corner, because `v` is cyclically reduced. So there are at most `A + H + m` such vertices, fewer than that of degree at least 3, and the bound `2(A + H + m)` holds. It replaces a larger one in the first version. Right.
- *Step 3.* A common piece of length at least `|v|` of a power of `v` and a power of `v^-1` would make `v` conjugate to its inverse. So no block lies on both sides of a long segment, the entries of `N` are 0 or 1, and (1) counts at most `A r` letters on faces and `4 B |v|` on short segments. Right.
- *Step 4.* Putting `v_j^D` at the beginning of the segment changes both blocks by the same amount in absolute value, also for negative `D`. A simply connected planar complex with labels in `F` still gives one conjugate for each face. Right.
- *Step 5.* A matrix whose columns do not span `e` allows only finitely many `k`. The chosen `k` is a positive multiple of `2 d k_0`, so it is larger than `k_0`, and `d_N` divides it. Right.

**The road.** The criterion on `non-mf-via-a-clock-that-never-repeats` is right: `k` is chosen after `n`, by compactness, and the price `A` does not depend on `k`.

**Not checked.** Whether the theorem is known. The paper of Coulbois and Khelif (1999) and Bulitko's paper have not been opened by anybody here.
