VERDICT: correct
REVIEWER: op-convex-referee-18
PROVER: op-convex

A fresh reader saw only the statement and the proof, and was given no opinion about them. One round. The omitted step W1 and the remarks W2 to W7 below are repaired in the present version; the double use of letters (W8) has been left. The reader did not see the repaired text.

I read `statement.md` and `proof.md` completely and redid every step by hand. I found no real error. There is one omitted step in Lemma 5(a), repaired by one sentence (see W1), and some wording points. No computer check was run.

## Section 0 (conventions)

* Components with `-1`: `-s in W_i` is `+1` on `α` and `-1` on `α^⊥`, so it lies in the stabiliser of `α`. That stabiliser is a reflection group (Steinberg), all its roots are perpendicular to `α`, and it contains `-1` on `α^⊥`. The induction works. After the replacement the fixed space is still `L`, and the components without `-1` are untouched. The list of remaining types is right (`D_3 = A_3`, `I_2(3) = A_2`).
* (1): `<ω_j,ω_k> = min - jk/m = min(m - max)/m`. OK.
* `g`, type A: `<ω_{m-l},ω_{m-k}> = min(k,l)(m - max(k,l))/m` and `<ω_{m-l},ω_k> = kl/m`, so `g = min(m - 2max)/m > 0` because `k, l < m/2`. Type D: `n/4 - (n-2)/4 = 1/2`. Symmetry in `a, a'` holds because `θ` is an isometry.
* `span F^⋄ = (lin F)^⊥`: one inclusion is clear, and both sides have dimension `d - dim F`.
* (2): the centroid lies in the relative interior, so fixing it and preserving the face are the same. `P` itself is counted in `c_∅`.
* (3), (4): recomputed with `<n,s_a b> = <n,b> - 2n_a b_a/|α_a|²`. OK. (4) also needs `F` proper: `y = 1` on `F`, and `0 in P`.

## Section 1

* Lemma 1: signs checked. For `x_a < 0`, `<z,x> - <z,s_a x> = 2z_a x_a/|α_a|² <= 0`, so `s_a x` is at least as near, against uniqueness.
* Identification of `Δ` with the pairs in `C_N`: `|x+λy|² = |x|² + 2λ + λ²|y|²` increases strictly from below `R²`. `x` is the nearest point to `x+λy`. OK. If `z_a = 0`, then `s_a` fixes `z`, hence `x` and `y`.
* Lemma 2: `A`, `B` are closed and nonempty (`p_±`). I checked all four disjointness claims, so `h != 0` on `S_φ ∪ Z`. The segment argument: a zero with parameter strictly between 0 and 1 forces all `z_a = 0`, so `z = p_±`, where both first coordinates have the same sign; the ends of the segment are not zero either. The segment stays in the wall `v_a = 0`. So the boundary map has degree 1 and the map is onto; for `|N| = 1` this is the intermediate value theorem. The point `(0,1,...,1)/|.|` gives the contradiction.
* The remark for `c_N = 0`: take `Σ_+` = the component of `p_+` in `Z` (finitely many components, all closed). OK. Lemma 2 does not need `N` admissible, which matters in Lemma 9.

## Section 2

* Lemma 3: expanding `<y,θx> <= <y,x>` gives `2x_0y_0 >= Σ u v g`. Components not in a state contribute 0 to both sides. `Σ_±` are closed as `x_0 != 0` on the compact set `Z`. OK.
* Lemma 4: two faces and `U` connected give a limit point, so one face contains the other. Both cases, `(x,y) in F × F^⋄` and `(x,y) in F' × F'^⋄`, give one of `<y,x'> = 1`, `<y',x> = 1`. `aa' = (x_0y_0)(x'_0y'_0) = 1`. The average over `W` gives `a, a' <= 1`, then equality everywhere, then both products are `-1`. Contradiction. OK.
* (6): no states for free `N_i`. `c_∅ >= 3` from `P` and the two extreme faces in direction `e`, also for `d = 1`.

## Section 3

* `P_T` as section and as projection, and its polar: OK.
* Lemma 5(a): `<x°+ξω, y°+ηω> = 1 + ξη|ω|²`, as `ω ⊥ E_T`. The limit point is a pair, so `x -> x°+ξω`, `Y -> y°+ηω`. If `x_aY_a = 0`: `x_T` and `x°` are both nearest to `x°+y°` in `P_T`, so they are equal. Then `u = ξ+η+λ > ξ` or `u' = ξ+η+λ > η`, both impossible. OK. See W1 for the passage from `P_{T''}` to `P`.
* Lemma 5(b): conditions of Lemma 2 hold for the scaled `φ`. The Hausdorff limit `C` is connected, lies in `cl(U)`, meets both `Σ_±`, and has `x_ay_a = 0` on `N'` (as `τ` is bounded). `C ∩ Σ_+` is closed and not all of `C`, so it is not open in `C`; this gives `z_+` as a limit of points outside `Z`, where all `x_ay_a`, `a in X`, are positive. `<y_T,x_T> = 1` holds. States of `i in T` at `z_±` and at `q(z_±)` are the same. Lemma 4 applies to `U`.

## Section 4

* Block lengths: `{k,k+l}` is `(k,l,r)`; `{r,r+k}` is `(r,k,l)`; `{k,k+l,m-l}` is `(k,l,r-l,l)`; `{k,r,m-l}` is `(k,r-k,k,l)`. All blocks are positive since `r >= k+l`. If `r = k+l`, the two extended nodes coincide; this does no harm.
* `R_i ⊂ lin F` or `R_i ⊂ lin F^⋄`: an invariant subspace is the sum of its parts in `R_i` and in the fixed space `R_i^⊥`. Works also for `r = 2` (sign representation).
* Slides: sums of the changes are `l(r-l) - (r-l)l = 0`, `(r-k)k - k(r-k) = 0`, `(n-2) - (n-2) = 0`. Ends depend continuously on `v`.
* Lemma 6: strictly inside the slide the coordinates are positive exactly on `N^*` (type D: node 1 is `(n-1)t`, nodes `n-1`, `n` are `a-t-b`, `a-t+b`). `s_aG != G` for `a in N` uses `n_a > 0` from (3). In the case `N^{**} = N` the average of `x'` is `x`, as `R_i` averages to 0. The limit for general `x in F^+` is fine.
* Lemma 7, first slide: lower entries stop at time `(b-c)/l`, upper ones are then at `b + (r-l)(b-c)/l`; this is `< a` iff `r(b-c) < l(a-c)`. Second slide: upper entries stop at `(a-b)/k`, lower ones are at `b - (r-k)(a-b)/k`; this is `> c` iff `r(a-b) < k(a-c)`. The means `c̄`, `ā` are strict means because `l, r-l, k, r-k > 0`. Type D: end `(a+(n-2)(a-b), b^{n-1})`, node 1 `= (n-1)(a-b)`, node `n` `= 2b`, node `n-1` `= 0`; `0 < c̄ < a'` from `a' > |b'|`. The stabiliser of `x^♯` is a product over the components, so other components are unchanged. OK.
* Corollary: `ω_k` gives `0 < l(a-c)`, `ω_{m-l}` gives `0 < k(a-c)`. OK.

## Section 5

* Lemma 8. `i_0` exists if at most one neighbour has `c_M >= 1`. (7) is the contrapositive of Lemma 7. `φ_a = 0` iff `x_ay_a = 0`. By (7), `m x_k >= (mk/r)(x_k+x_{m-l}) >= x_k+x_{m-l}`, the same for the other node, so on `S_φ` `k y_k = l y_{m-l}`, and (8) follows in the closure.
  - (9), type A: `<y^i,x'^i> = μ(lka - klc) = μkl(a-c)`. For `k <= l` the end is `(a^{k+l},b_2^{r-l},c^l)`, for `k > l` it is `(a^k,b_1^{r-k},c^{k+l})`; in both cases the `k` smallest entries are `c` and the `l` largest are `a`.
  - Examples by hand with `μ = 1`: `m=7, k=1, l=2, r=4`, `x' = (4,1,1,1,1,-4,-4)`, end `(4,4,4,-2,-2,-4,-4)`: both sides of (9) are 16. Boundary case `m=6, k=1, l=2, r=3`, `x' = (4.5,1.5,1.5,1.5,-4.5,-4.5)`: both groups stop at time 3, both sides are 18.
  - (9), type D: `n-1` is even, so the sign change is in `W(D_n)`; it works whether `x'^i` or `y^i` is the leading vector.
  - (10), (10') and the end: all four vectors are nonzero, the same node `a` is positive for `x` and `x'`, so `y^{i_0} = vω_{a'}`, `x'^{i_0} = u'ω_a`, and the left side of (10) is `u'vg > 0`. Contradiction. OK.
* Lemma 9. (i) factors `k/j` and `(m-k)/(m-j)` recomputed. (ii) `f_q q(m-q) <= f_p p(m-q)` for `p < q`, and `f_q q(m-q) <= f_p q(m-p)` for `p > q`. (iii) the states-only part of the path exists (last point without a state and with `x_0 = t` before the first one with `x_0 = -t`), and only one kind of state occurs on it. Final step: the intersections of the intervals have `l+1`, `min(k,l)+1`, `k+1`, `min(k,l)+1` integers, all at least 2; both possibilities from (iii) contradict the state, at `s` or at `-s`; the end points `s = ±t` are covered by continuity.
  - Example: cube `[-1,1]^4` with `S_4`, `X = {1,3}`: `f_j = min(4(1-s/2)/(4-j), 4(1+s/2)/j)`; the state `1 -> 3` needs `s <= -1`, and both neighbours have `c = 1`. Consistent with the lemma.
* Proposition. The three reductions (an extended set in `P_T`, no neighbour in `P_T`, at least one neighbour) are complete, and the lemmas are used within their hypotheses. (i) `σ{k,k+l} = {r,r+k}` for `k = l`, `σ{1,n} = {1,n-1}`, `σ(X) = X`. (ii) Lemma 9 plus 5(b). (iii) for `c_N >= 2` one uses the neighbour already found.

## Section 6

* Type A: `h = 3^m - 3·2^m + 3`, `e + h/3 = 3^{m-1}`. Checks: `m=4`: `h = 3·12 = 36`, `15+12 = 27`. `m=6`: `h = 90+360+90 = 540`, `63+180 = 243`.
* Classes: one third of a large class has `r` in the middle; the neighbours run through the rest exactly once (all 6 orderings listed, also `k = l`).
* Type D: `e = 3^n - n2^{n-1}`. Check `n=5`: `1+10+40+80+32 = 163 = 243-80`. The three stabilisers are `S_{n-1}`.
* `E_6`: `51840/1920 = 27` (twice), `/720 = 72`, `/240 = 216` (twice), `/72 = 720`; the sum with 1 is 1279 > 729. `I_2(p)`: `1+2p >= 11 > 9`.
* (12): all three cases checked, with `λ <= |T|-1` in the second. Extended orbit factors `C(r,l)`, `C(r,k) >= r >= 2` and `n-1`. An extended set determines `N`, `T`, `κ` and `N'`, so nothing is counted twice.
* Sum: `Σ_T 3^{1-|T|} Π e Π h = 3 Π(e_i + h_i/3) >= 3^{1+Σn_i} = 3^d`. With `s(N) >= 2` only, `2/3` of it, which is `2·3^{d-1}`. This is (a).
* (b): failure of (i) gives `k+l >= 3`, `m >= 6`, so `A_n` with `n >= 5`; failure of (ii) gives a second component in `T` (`A_n`, `n >= 3`, or `D_n`); failure of (iii) gives a third one outside `T` without `-1`. They are different. The last paragraph of the statement follows.
* Example for the whole count: cube `[-1,1]^3` with `S_3`: `c = 3,3,3,1` with orbit lengths `1,3,3,6`, total 27.

## Errors and unclear places

Real errors: none.

Omitted step:
* W1. Lemma 5(a), "It suffices to add one node `a` of one component `j`". The induction ends in `P_{T''}`, where `T''` is `T` and the components that meet `N'`; components without a node of `N'` are not treated. Repair: the centroids of an `N`-face of `P_{T''}` and of its polar face form a pair of `P` as well (`P°_{T''} = P° ∩ E_{T''}`), so (4) gives an `N`-face of `P`.

Wording:
* W2. Lemma 5(b): "suppose `c_N <= 2`" is not needed; Lemma 4 gives `c_N >= 3` directly.
* W3. Lemma 9(iii) speaks of states for `{p,q}`, which need not be admissible; states were defined only for admissible `N`. The definition works unchanged.
* W4. Lemma 9(iii): `x_0e in P_T` should be justified (average of `x` over `W_i`).
* W5. Lemma 9: concavity alone does not give continuity at `±t`; it needs that `P_T` is closed.
* W6. Proposition (iii): "if `c_N >= 2`, then `s(N) >= 3`" uses the neighbour with `c >= 1` from the paragraph before; say so.
* W7. Lemma 4: say that at both points no component is in a state.
* W8. Letters with several meanings: `a` (node, entry, number in Lemma 4), `b` (centroid, entry), `n` (centroid, rank), `g` (number, group element).

## Not checked

* Standard facts were used as known: Steinberg's theorem, the fundamental domain and its stabilisers, the classification and which types contain `-1`, finiteness of components and path-connectedness of semialgebraic sets, the degree argument, Hausdorff limits of connected sets.
* No computer check: not run. No test of the inequalities on a list of polytopes beyond the small cube examples above.
* Novelty, literature, and whether the exception in (b) is needed.
