VERDICT: correct
REVIEWER: ga-inclusions-ref-8
PROVER: ga-inclusions

## Files read (shasum, SHA-1)

- T7-claim.md `a1ed523d5521dbc3f2b24f5d58dd5e377f207008`
- T7-proof.md `e2de94a8d3f5ccfb60d5fe32f80af97a7535f7a3`
- used: T6-proof.md `76c721afa0e7f5950ee233937ea7f6c916f7ed01` (only the paragraph with (a), (b), (c) and what it needs), T1-claim.md `b13437ecb25bb44e369838749715efdddda39d6c`, T1-proof.md `66b152e5f02890600bb2e4a7fff31af44c6c77b8`

T6 as a whole has another referee. The theorem of Sandhu and Thom (existence of `D`) and those of Kun and Thom (second example) were taken as correct.

## What was checked, and how

By hand. The label rule of the direction from 1 to 2 was also run exactly on an honest action (Sym(3) on three points, `A` the group itself, `pi_a(x) = a^(-1) x`, lamps in Sym(3), so that a wrong order of factors would show). It holds at every point.

**The definition.** It agrees with Definition 2.1 of arXiv:2401.04945v3: `s` is unital and has defect `< eps` on `F`; one finite set `B` for all points; `A_0` has more than `(1 - eps)|A|` elements; `pi_(s(q) a)(x) = pi_a(q^(-1) x)` for `q` in `F` and `x` in `E` whenever `s(q) a` is in `A_0` and `q^(-1) x` is in `E`. The definition does not ask that `s(q)` moves many points. This matters below.

**From 1 to 2.**
- *Where labels are read.* The label of `phi(f, q)` at `a` uses the map `pi` at the end point `s(q) a`. In a product the label at `a` is (label of the first factor at `b = s(q') a`) times (label of the second at `a`), by the product formula for `H wr Sym(A)`. The first uses `pi_(s(q) b)`, the second `pi_b`. Equivariance at the point `b` with `q` in `F` gives `pi_(s(q) b)(q y) = pi_b(y)`. So `f'(y)` stands in the coordinate of `x = q y`, and `f'(y) = (q f')(x)`. The order `f(x) (q f')(x)` is right for nonabelian `D`.
- *No collisions.* For `x` in `E` outside `q supp(f')`, the second label is `1` in the coordinate `pi_(s(q) b)(x)`, because `pi_(s(q) b)` is injective. So the product label has no other entries.
- *Size of `F` and `E`.* Needed are: `q, q', q q'` in `F` (yes, as `F` contains the second components for `F_1` and `F_1 F_1`); `supp f'` and `q supp f'` in `E` (yes, images under `F`); `supp(f . q f')` in `E` (yes, products are included). Enough.
- *Exceptional points.* `b` in `A_0`, `s(q) b` in `A_0`, `s(q) b = s(q q') a`: each fails at a share less than `eps`. So `4 eps` is safe.
- *Share.* This is the only place where soficity of `Q` is used, and it is needed there, because the definition of a sofic action does not make `s(q)` free. The product with `Z` adds only the defect of `s'`. For `q = 1` and `f != 1` the label at `a` in `A_0` has an entry `f(x) != 1`, since `s(1) = 1` and `1` is in `F`. Correct, and the share is `1`.

**Steps (a), (b), (c) of T6 in the general situation.** They were followed for an arbitrary countable `X`, an arbitrary action, and `Q` without any assumption. What they use is: `D_x` lies in `Rad(G)`, so permutation parts are trivial on it almost everywhere (the Lemma of T1 with `S = 1`); `D` is finitely presented, so labels define homomorphisms `f_(i,x)`; nontrivial quotients of `D` are not abelian, and centralizers in `D` are cyclic, which gives (a); the share `c`, which gives (b); and `q a_x q^(-1) = a_(qx)`, which gives (c). In (c) the label is conjugated by `h_i(q)`, and conjugation in a direct sum acts in each coordinate, so the set of nontrivial coordinates does not change. Property (T), transitivity, infinite `X` and the free permutation parts arranged in T6 are not used. The statement in T7 is right.

**From 3 to 1.**
- *Order of choices.* `m` depends on `c`, `|E|` and `eps` only; then `k` is taken large. The defect of the `m`-th power is at most `m` times the defect of `s_k`, and tends to `0` for fixed `m`. Correct.
- *Independence.* The coordinates of a uniform point of `Y_k^m` are independent, so `C_a(x)` is empty with probability at most `(1 - c + o(1))^m`, which is at most `(1 - c/2)^m` for large `k`. The union over `E` gives less than `eps/2`. Correct, also for `c = 1`.
- *Disjointness and equivariance.* The index `l` is part of the elements of `C_a(x)`, and `s(q)` keeps `l`. So both follow from (a) and (c) in each of the `m` places, up to a share `o(1)`.
- *Least element.* The sets are nonempty, finite and pairwise disjoint on `A_0`, so `pi_a` is injective. The order is fixed and does not depend on `a`, and `C_(s(q) a)(x) = C_a(q^(-1) x)` is an equality of sets, so the least elements are equal. Correct. `B` is finite for each `k`, and one `k` is enough.
- `s(1) = 1` is arranged by a change at a share `o(1)`.

**Edge cases.** `X` empty: all three statements hold. `X` finite: all three hold (Remark 2.18 of arXiv:2401.04945: actions on finite sets are sofic), and the proof does not change. Trivial action, and actions with infinitely many orbits: nothing special happens. `F` or `E` empty: trivial.

**Is soficity of `Q` needed?** Yes, for 1 to 2. Let `Q` be the lamp group `W_(Z/2)` and `X` one point. The action is sofic, but `D x Q` is not below `H`, since the radical of `Q` has torsion and `H` has none. The direction from 3 to 1 does not use it.

**Examples.** Theorem 2.17 (amenable groups) and Theorem 2.19 (free groups) are quoted correctly, and these groups are sofic. That the action on `Q/Gamma` is not sofic is said by Kun and Thom after their Theorem A. It agrees with part 1 of T6.

**Meaning.** The question is Question 4.4 of arXiv:2401.04945: for nontrivial `G` and `H`, is `G wr_X H` sofic if and only if `G`, `H` and the action are sofic? The open direction is described fairly, and the claim says that it is not answered.

## Required changes

None.

## Optional changes

- Say "infinitely many copies of `D`" instead of "countably many". The step "take `B` as a finite set of coordinates of `H`" needs infinitely many.
- Give the number: Question 4.4.
- Say in the claim or the proof that only the step from 1 to 2 uses that `Q` is sofic.

## Prior art

No earlier form was found. The step from 1 to 2 is close to the proof of Theorem 3.6 of arXiv:2401.04945, as the claim says. Three searches (2026-12-16):
1. sofic action of a group on a set, converse: generalized wreath product K wr_X Q sofic implies action sofic, Gao Kunnawalkam Elayavalli Patchell Question 4.4 answer
2. characterization of sofic actions on sets by approximation of generalized wreath product with nonsofic lamps, permutations with labels in direct sum of copies of a hyperbolic group without sofic quotients
3. "sofic action" coset space nonsofic action equivalent conditions relative soficity wreath product lamps 2026 arXiv Kun Thom Gao "sofic actions"

They gave the papers cited in the claim, and arXiv:2402.17150 (all actions of LERF groups are sofic) and arXiv:2601.18742, neither of which has this statement in the parts seen.

## Weakest point

The direction from 3 to 1 borrows (a), (b) and (c) from the proof of another entry with stronger assumptions. They hold here, but a reader has to check that. It would be safer to state them once as a lemma for all actions.

## Note by the author, added after this review

After the review the author made these changes of wording, all of them suggested in it, and no other: the claim says "infinitely many" copies of `D`, names Question 4.4, and says that only the step from 1 to 2 uses that `Q` is sofic; the proof lists what (a), (b) and (c) use. No step of a proof changed. The checksums above are those of the versions that the referee read.
