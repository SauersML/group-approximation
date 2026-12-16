VERDICT: correct
REVIEWER: ref-almost
PROVER: ga-arithmetic

# Report on "almost symmetries of a sofic group are sofic" (third round)

I found no gap, and no repair is open.

History: in the first round I found no error and made eight suggestions, all of which were taken up. In the second round the verdict was "gap" for one reason: the definition of "sofic" that had been added at the start of section 4 allowed the empty set, so every group satisfied it. This is repaired (P:103).

"C:n" is line n of the claim page, "P:n" is line n of the proof, both as they stand now. In the first round I read both texts, and lines 1-480 and 930-1139 of the text of arXiv 2610.25415. In the second and third round I read both texts again completely and compared them by reading, not by a program. Everything was checked by hand. No programs, no web.

## The changes since the first round

- P:14 (all `s in M`): correct. For a product `st` the exceptions lie in `Exc_s(g)` and `{p : ps in Exc_t(g)}`, and the second set is finite because right multiplication by `s` is injective.
- P:38 (different islands have different images): correct, and now it says what is used. The sets `g(C_j)` and `g(I)` are infinite and pairwise disjoint, each is cofinite in the image of its island, and two cofinite subsets of one infinite island meet.
- P:42 (`x alpha_i(s)`; for (F) all points are good): correct, `f(w) = x alpha_i(w)` is injective because the action is free.
- P:61 (`w != 1`, points already seen as values of `beta_i^-1`): correct.
- P:81 (`gw` does not depend on `r`, `a`, `R`): correct. The definition uses `phi` only on `g^-1(K_(r+1))` and `Exc_s(g^-1)`, and by uniqueness `phi` for a smaller `R` is the restriction.
- P:24 (heading of section 1, changed in the third round): correct. It is now restricted to the arrows of a finite or one-ended factor, which is what Lemma 1 says.
- P:103 (definition of sofic, "not empty" added in the third round): correct. It is equivalent to Definition 2.1 of the preprint: `E` lies in `E E`, and `2 eps` instead of `eps` does not matter. P:107 proves exactly this.
- P:111 (the group in the corollary is `Alm(G)`): correct, by P:14.
- C:31, C:35, C:37, C:39: correct, and they agree with the preprint (Theorem 6.1, Remark 6.3, Corollary 6.4 (2)).

I saw no other changes, and nothing that was right before is broken.

## Section 0

- Group: composition and inverse are right. `g^-1(ps) = g^-1(p)s` is the same as `g(us) = g(u)s` for `u = g^-1(p)`.
- `FSym(P)` lies in `Alm(P)` because right multiplication by each `s in T` is injective, also for kind (N).
- Lengths and islands: the normal form gives the unique lowest point `q` and `|qw| = |q| + |w|`. An arrow of kind (N) always goes from length k to length k+1, so a shortest path from D never runs back along one.
- Converse: left multiplication is a faithful action by automorphisms.

## Section 1 (Lemma 1)

Kind (F). `T_i` is all of `M_i` except 1, so outside `W` the two actions agree for the whole group, and `W` is invariant under both. Two free actions of a finite group on the same finite set are isomorphic. For `p` outside `W` the formula holds since `ps` is outside too. Correct, also for the trivial group and for empty `W`.

Kind (E).
- Removing finitely many edges from a one-ended, locally finite, connected graph leaves exactly one infinite component and finitely many points outside it.
- An edge that is left has no description `{p, ps}` with `p in F`, so `g` commutes along it. So `h = g` on `C_j`.
- Injective: see P:38 above. Surjective: the image is a union of islands with finite complement, and islands are infinite.
- `tau = sigma^-1` has the stated property. I recomputed it.

Example: `M = A * B`, both `Z^2`, `a, a'` in `A`, `g` exchanges `aw` and `a'w` for all `w` that begin with a letter of `B`, and fixes the rest, also `a` and `a'`. For `B`: `h` exchanges the islands `aB` and `a'B` completely, `sigma` is the transposition of `a` and `a'`, so `tau_B = (a a')`. For `A`: `tau_A = 1`. In the changed network `a` keeps its A-arrows and gets the B-island of `a'`. This is what formula (3) gives.

Why (Z) and (N) must be treated separately: with `D` two points and `M = Z`, `g` can shift one half line by +1 and another by -1. No such `tau` exists. The proof does not claim one; for (Z) it allows all permutations.

## Section 2

- Uniform distribution: `beta alpha beta^-1 = beta' alpha beta'^-1` exactly if `beta^-1 beta'` commutes with `alpha`. All fibres are cosets of the centralizer and have the same size. The parts for different `i` and the map `e` are independent. So the network is uniform in `Omega`.
- Good models: the usual reformulation of soficity for finitely generated groups (Definition 2.2 of the preprint). Disjoint copies keep the share, so one `n` can be a common multiple of all sizes and of the orders of the finite factors.
- Step by step argument. When the pair `(q, i)` comes, `phi(q)` was found in an earlier step. The values seen in part `i` are values of `phi` at points of other i-islands. As all values of `phi` are different so far, `x = phi(q)` is not among them. Given what was seen, `beta_i` is uniform among the permutations that fit, and the other parts give no information on it. So `y` is uniform on at least `n - c` points.
- Count of bad points: for a good `y`, `f(w) = z` determines `y` from `z` and `w`, because the `alpha_i(s)` are permutations. So at most (ball size) times (points seen). The ball size is at most `c`, since at `q in D` the whole R-ball is looked at.
- The new values of `beta_i` avoid each other automatically, and the old values of `phi` with probability at least `1 - c^2/(n-c)`.
- (Z) and (N): correct. A new point has not been asked before, since it differs from all values of `phi`.
- (1) in the end, and the uniqueness of `phi`: correct.

## Section 3

- Constants. (2): beyond `K_j` each step of the path has an end point outside `K_j`, so its starting point is not exceptional, and `g` maps edges to edges. With `a >= r+1` and `R >= 2a+r+2` all points at which `phi` is used lie in `K_R`. The largest needed are `K_(2r+1)` and `K_(a+1)`.
- The definition of `gw` is unambiguous, as `phi'` is injective and `Exc_s(g^-1)` and its s-neighbours lie in `K_(r+1)`.
- (a) Correct.
- (b), the heart. (Z): two bijections that agree outside a finite set carry this set to the same set; both sets are transported by `phi`. (F), (E): I checked (3) in all cases.
  - `x = phi(u)`, `u in K_a`, `g(u)` exceptional: both sides are `phi(g^-1(g(u)s))`.
  - `x = phi(u)`, `u in K_a`, `g(u)` not exceptional: both sides are `x.s`. The rule for `.'` gives `x.s` because `phi(u) = phi'(p)` forces `p = g(u)`.
  - `x` outside `phi(K_a)`: if `x.s = phi(v)` with `v` moved by `tau_i`, then `vs^-1 in K_a` and injectivity of `x -> x.s` give a contradiction. And `g^-1(Exc)` lies in `K_a`.
  - So the new i-th part is the old one conjugated by `t`, and `t beta_i` is the permutation that is needed. The rule for `.'` does not mention `tau_i`, so one definition serves all factors at once. This is what makes the proof work.
- (c) Correct.
- (d) The map of `g(g'w)` is `(phi g'^-1) g^-1`, that of `(gg')w` is `phi (gg')^-1`. They are equal, so the order is right and it is a left action. The points where arrows are changed come from a finite set in `P` that does not depend on `w`: `g(Exc(g'^-1))`, `Exc(g^-1)` and `Exc((gg')^-1)`. Correct.
- (e) Correct.

Examples.
1. `M = N`, `D` two points, `w` with rays `x0 -> x1 -> x2 ...` and `y0 -> y1 -> y2 ...`. Let `g` exchange the rays from the first step on, and `g'` exchange the first two points of ray 1. Then `g'w` starts at `x1` with `x1 -> x0 -> x2`. `g(g'w)` starts at `x1, y0` with `x1 -> y1`, `y0 -> x0 -> x2`. The formula `phi g'^-1 g^-1` gives the same. The other order gives start `y1`, `y1 -> x0 -> y2`, `y0 -> x1`, and it agrees with `phi g^-1 g'^-1`. The two results differ, so this really tests the order.
2. Free monoid with two generators, `g = sigma_x` from the preprint, (3.4). With `0 : (a,p)`, `p : (b,c)` the rule gives `0 : (p,c)`, `p : (a,b)`. This is exactly formula (4.2) of the preprint.
3. `M = Z`, `D` two points, `g` shifts one positive half line by +1 and the other by -1. There are three exceptional points of `g^-1`, and the two sets of values in (b) are equal.
4. `M = Z/2`, `D` two points: `Alm(P) = Sym(4)`, the networks are free involutions, and `g` changes the pairing of four points. A free involution comes out.

## Section 4

`1w = w`, so (d) with `g^-1` and `g` gives injectivity on `Good`, and an injective map from a subset of a finite set extends to a permutation. The count `1 - 2 eps` is right. `R` is chosen before `n` and `alpha_i`, and it depends only on `E`. `Omega` is not empty, since `n >= 1`, as the definition at the start of the section demands.

## Section 5

Grushko: finitely many freely indecomposable factors. Stallings: such a factor, if finitely generated, torsion-free and not trivial, has one end, or two ends (then it is Z), or infinitely many; the last would split it over the trivial group, which is excluded. Correct. If `G` is sofic, its factors are, as subgroups.

## The claim page

- Setting, theorem, corollary: they say what is proved. "In words" and "Why it is true" are correct as descriptions.
- Preprint: described correctly.
- It contains `F` and `V`: true, by the action of a copy of `V` on the finite words at the end of section 6 of the preprint.
- One-ended example: true. The proof gives `g = h sigma`; since `FSym(P)` is normal the order does not matter.
- Example `H * N`: true. The only way into `htM` is the arrow from `h` to `ht`, so exchanging two branches has exactly two exceptional points, and left multiplication on one branch has one. Copies for different branches have disjoint supports.
- Open question 1: the description of what is missing is right.
- Not checked: the reference to Cornulier's paper and the web searches.

## Attempts to break it

- Countability: not used. (`Alm(P)` is countable anyway: outside a finite set `g` is fixed by one value for each of finitely many components.)
- Groups that are not finitely generated: `Alm(P)` need not be finitely generated, but the definition by finite subsets is used, so this does no harm. Only the factors (E) need generators, and they are finitely generated by assumption.
- Torsion in factors of kind (E): allowed, nothing breaks. Other rigidity of a factor is not relevant, the factor enters only by its models `alpha_i`.
- One-ended `M`, `D` one point: `Alm(P)` is `FSym(M)` extended by `M`. The construction becomes: conjugate the model by finite permutations and move the base point. Consistent.
- I know no group of the form `Alm(P)` with sofic factors that is known not to be sofic.

## Repairs

### Must

None.

### Would be nice

None.
