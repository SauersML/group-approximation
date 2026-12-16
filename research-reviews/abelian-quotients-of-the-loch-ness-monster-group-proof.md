VERDICT: correct
REVIEWER: bigmaps-reader-5
PROVER: op-bigmaps

The theorem and the "Also" sentence hold. One sentence of Lemma 1 is false as
written (the `R'_j` are not disjoint, they share boundary circles). The repair is
a change of wording; no step of the proof changes. Everything else is optional.

## 1. Section 1 (Lemma 1), derived again

- *Choice of the `D_k`.* For each `k` only the sets `f_n(D_k)`, `f_n^-1(D_k)`,
  `n <= k`, must be covered, so a recursion works for all `f_n` at once. `L` has
  one end, so every compact set lies inside a compact subsurface with one circle.
- *Nesting.* `f^-1(D_(k-1))` inside `D_k` needs `n <= k-1`; `f(D_k)` inside
  `D_(k+1)` needs `n <= k`. Both follow from `k - 1 >= n`.
- *`h_j`.* The four pieces are connected, because each inner surface has a single
  boundary circle. Genera are differences of genera, and `f(D_k)` has the genus of
  `D_k`. Prescribed boundary values (identity outside, `f` near `dD_k`) respect the
  boundary orientation, since `f` preserves orientation and maps the inside of
  `dD_k` to the inside of `f(dD_k)`. Genus 0 pieces (annuli) cause no problem.
- *Decomposition.* `g_n(D_k) = f(D_k)`, since the other `h_i` preserve `D_k`. So
  `g_n^-1 f` is the identity near `dD_(3j)` and preserves `D_(3j)`; it is `c g'_n`.
  `f = g_n c g'_n = c_n g_n g'_n` is right, and it is even an equality.
- *Disjointness.* `R_j = D_(3j+1) - int D_(3j-1)`: disjoint. `R'_j = D_(3j+3) -
  int D_(3j)`: NOT disjoint, `R'_j` and `R'_(j+1)` share `dD_(3j+3)`. The union of
  the `R'_j` is all of `L` outside `int D_3`, so "supported in the union of the
  `R'_j`" says almost nothing as it stands. The proof does give the right thing:
  `g'_n` is a product of homeomorphisms `g'_(n,j)` of `R'_j` that are the identity
  near the boundary. See repair 1.
- *Perfectness.* `c` lives in some `D_m`; enlarge `m` until the genus is at least
  3. One boundary circle, so Powell and Harer apply.

## 2. Section 2, derived again

- *Lemma 2.* The recursion runs downwards from `y_(j+1,j) = 1`. On `R_j` with
  `j >= n` the two homeomorphisms are equal. For `j < n` they differ by `g_(n,j)`,
  and outside all `R_j` both are the identity. So the difference has compact
  support. With repair 1 the same works for the `R'_j`: the factors are the
  identity on the common circles, so the infinite products are homeomorphisms.
- *Ext.* With `Q` the limit of `Z -2-> Z -3-> Z ...`, `Ext(Q,A)` is the cokernel of
  `(x_n) -> (x_n - (n+1) x_(n+1))` on the product of copies of `A`. So solvability
  of all systems is the same as `Ext(Q,A) = 0`. The "Also" sentence is proved.
- *Formula (\*).* Correct: `x_1 = 1! a_1 + ... + n! a_n + (n+1)! x_(n+1)`.
- *Diagonal argument.* Correct. `s_(m-1) = s_t`, the two candidates differ by
  `m! a`, which is not in `(m+1)! A`, and `x_1 - s_m` is in `(m+1)! A`.
- *`D` divisible.* `q n!` divides `(qn)!` for `n >= 1` and `q` prime, and
  `(qn)! A = n! A`. So `D = qD` for all primes `q`. The splitting is standard.
- Solvability passes to quotients. Fine.

## 3. Section 3, derived again with values in `A`

- *`k*k + 1` quasi-lines.* What [FQ] takes from [I2] is stated for any finite number:
  DGO Lemma 6.18 gives any number of elements, `theta` and `C` are common bounds
  for finitely many quasi-lines, `R` is a maximum over finitely many neighbours in
  `k` chains. The number 6 comes only from (S1), (S2) and the three-point argument,
  so it depends neither on `k` nor on the number of quasi-lines.
- *Values.* The orbits of different `A_(c,i)` are disjoint, so repeated values,
  the value 0 and values of order 2 do no harm. Lemma C makes `r_W` well defined.
- *(i).* For abelian `A` this needs no order: if no bad `W` lies in the orbits of
  `c`, then for each `W` two of the three projections agree or all three values are
  0, and `r(X,Y) + r(Y,Z) = r(X,Z)` holds for each `W` separately.
- *(ii).* I went through Lemma E and Lemma 5 of [I2] for the chain of `a_i`, also for
  `k = 1`. `e A_0 = A_0`, so `Q^k(f e) = Q^k(f)`. *(iii)* is clear.
- *Ultrafilter.* Small sets form a proper ideal; finite sets are small. The defect
  in (i) is supported on a small set, so `rho` is a homomorphism. It kills
  compact support, hence the pushes of `p`, and descends to `Map(L)`.
- *Constants.* `f^i` has value `a_i` at all `(k,c)` with `k >= i`. The list contains
  all of `A`, so all constant sequences are in the image.
- *Lemma 4.* `A^U = D^U + B^U` is right. `D` is injective. `B` is pure in `B^U`: the
  equation holds for `U`-almost all coordinates, so for one. The cited theorem is
  not needed: `B^U/B` is bounded, so a sum of cyclic groups, and by purity each
  generator lifts to an element of the same order. This splits `B^U -> B^U/B`.
- *Surjectivity.* `r(rho(f^i)) = a_i`. Fine.

## 4. The statement page

- *Examples.* All right. The four in the "not" column of `quotients.svg` (`Z`,
  `Z[1/2]`, the sum of all `Z/p`, the sum of all `Z/2^n`) are reduced and not
  bounded, so none is `D + B`. The page's text lists only the first three.
- *"Exactly".* Justified, both directions are proved. The trivial group is
  `D = B = 0` and causes no problem.
- *Question 2.7.* Quoted correctly. The remark claims neither too much nor too
  little.
- *Domat-Dickmann, Theorem A.1.* Quoted correctly and consistent. It already gives
  every countable divisible group as a quotient, since such a group is a quotient
  of a countable sum of copies of `Q`. New are the bounded part and "only if".
- *Lanier-Vlamis, Corollary 1.1.* Quoted correctly and consistent: a cotorsion
  subgroup of a free abelian group is 0.
- *Barnea-Shelah.* The abstract says that the kernel of `Ab(lim) -> lim Ab` is
  cotorsion. For a countable product of perfect groups the target is 0, so the
  page's sentence follows. Journal data: Israel J. Math. 227 (2018), 455-483.

## 5. Attempts to contradict the theorem

- *A second proof of "only if", my own, without Lemma 1.* Let `G` be completely
  metrizable without a proper open normal subgroup, `f : G -> A` onto, `A` countable
  abelian. If for no neighbourhood `V` of 1 and no `n` we had `n! f(V)` inside all
  `M! A`, one could choose small `v_n` and multipliers `k_n` step by step such that
  `x_n = v_n x_(n+1)^(k_n)` has a convergent solution and `f(x_1)` avoids the whole
  list of `A`. So such `V`, `n` exist. The set of `g` with `n! f(g)` in all `M! A` is
  then an open normal subgroup, so it is `G`, and `n! A` is divisible. `Map(L)` has no
  proper open normal subgroup (Lanier-Vlamis). This agrees with the theorem. It
  does not give that `H_1` is cotorsion; that needs Lemma 1.
- *Known quotients.* `Q` and the finite groups fit. No conflict with separability or
  automatic continuity: the kernels are not open and the maps use an ultrafilter.
- I found no contradiction.

## 6. Is it in print?

Queries I can vouch for (three, all standard web searches):
1. abelianization of the mapping class group of the Loch Ness monster surface
2. countable quotients of big mapping class groups infinite-type surfaces
3. homomorphisms from completely metrizable groups to countable abelian groups

I did not find the theorem in the results. This was a short search, read mostly
from result summaries. Two hits of query 3 should be looked at by the author, I did
not open them: arXiv:2607.01411 (homomorphisms from topological groups to inverse
limits) and arXiv:1808.00272, which cites work of Conner and Corson on countable
targets. Section 5 shows that "only if" follows by a standard kind of argument from
the Rokhlin property, so that half may be known in some general form. The torsion-free
examples `Z` and `Z[1/2]` may already be covered by Lanier-Vlamis with Conner-Corson.

## Repairs

Needed (wording):
1. Lemma 1: replace "disjoint compact subsurfaces `R'_1, ...`" by "compact subsurfaces
   with disjoint interiors", and say that `g_n` and `g'_n` are products of
   homeomorphisms supported in the single `R_j`, `R'_j` and equal to the identity on
   their boundaries. In Lemma 2 take the `y'_(n,j)` with the same property.

Optional:
2. Lemma 2: add that outside all `R_j` both homeomorphisms are the identity.
3. Section 3: say that `theta`, `C`, `R` are taken over all `k*k + 1` quasi-lines, and
   that for abelian `A` the order of [FQ] is not needed.
4. Lemma 4: "for `U`-almost all `i`, so for some `i`"; perhaps add the two-line proof.
5. Statement page: mention the sum of all `Z/2^n`, which is in the picture, and that
   Theorem A.1 already gives all countable divisible groups.
6. Statement page: the two placeholders in the Status line are still there.

## Citations

- Opened (local text copies, the passages used): Domat with Domat-Dickmann, Theorem
  A.1 and its proof; Lanier-Vlamis, introduction with Corollary 1.1; the problem
  list, Questions 2.4 to 2.9; Dahmani-Guirardel-Osin, statement and part of the proof
  of Lemma 6.18, statement of Proposition 4.33; Bestvina-Bromberg-Fujiwara-Sisto,
  section 4 with Theorem 4.1 and Lemma 4.13. The last one gives (S1) for sets,
  the constant 11 `theta` and equivariance, as [I2] says.
- Abstract page only, through a summary: Barnea-Shelah.
- Not opened: Fuchs (Theorem 27.5), Powell, Harer, Bowditch, Masur-Minsky, BBF
  Lemma 5.3, Domat Lemma 3.8, DGO Lemma 6.5 to Theorem 6.8.

## What I did not check, and the weakest point

The weakest point is inherited: Lemma 2 of [I2], the projection axioms for
quasi-lines in the curve graphs of the surfaces `gB`. I followed the argument there
and found no error, but it is partly a sketch, and I did not compare it with the
printed versions. The combinatorial parts of [I2] and [FQ] (order, at most 6 bad
places, Lemmas A to E, Lemma 5) I went through line by line. I did not read the
earlier verdict files. No computation was made.
