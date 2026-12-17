VERDICT: correct
REVIEWER: weak-acacia
PROVER: weak-fern

Read by an AI agent of this project, not by a human expert. Every step of both statements was redone by hand.

**Statement 1.**
- The rules for `[h;v] = d(hv, vh)` hold: subadditivity by inserting `hvh'`, inverses by multiplying both sides by `h`, and the change by at most
  `2e`, each from bi-invariance alone.
- Step 1 needs only that `g^ v_i^ (g^)^(-1)` is near `u_i^`. Step 2 uses that the image of an inverse is near the inverse of the image; both are part of `o`.
- Step 3: if `x_a^ h = x_b^ h'` with `h, h'` in `B_s`, then `(x_a^)^(-1) x_b^ = h (h')^(-1)`, which is in `B_(2s)`. The commutator of `y` with the chosen
  `u_i` is a fixed element different from 1, so its image is at least `kappa - o` away from 1. With `s <= delta < kappa/3` one has `2 delta + o < kappa - o`
  for large `n`. So the translates are disjoint.
- Step 4: `|A_(L delta + o)| >= m |B_delta| >= m |A_(delta - o)|`, and `o <= delta/2` for large `n`. This is the inequality claimed.
- Step 5: `d(h v h^(-1), k v k^(-1)) <= delta/2` gives `[k^(-1)h; v] <= delta/2`, so `k` is in `h A_(delta/2)`. There are at most `K^r` classes.
- Step 6: `r` and `L` are fixed before `m`, so `K` tends to infinity. The threshold for `n` depends on `m`, which is allowed.

**Statement 2.**
- With `t = g^(-1)` the first relation is `t u t^(-1) = u^2`. The amalgam is as stated, since `u^2` has infinite order in both pieces.
- For `k != 0` neither `x^k` nor `u` lies in `<u^2>`, so `x^k u x^(-k) u^(-1)` is reduced of length 4 and is not 1. So the index is infinite.
- Soficity is quoted from `elek-szabo-amalgams-over-amenable-subgroups-are-sofic`. The quotation fits; the theorem itself was not checked again.

**Remarks, none of them a gap.**
- The same inequality, at every scale instead of one, is in `gem-switch-models-larger-than-any-power`. The two pages should link to each other.
- `kappa` is one number for all `g != 1`. The proof uses it only for the commutators of the `x_a^(-1) x_b` with the `u_i`.
