VERDICT: correct
REVIEWER: fresh-referee-finitary-1
PROVER: fm-bieri

The page and the route were written out by op-manifolds from the prover's text.

# Last reading, of the text as it is on main

SHA-256 of the files as read:

- `fin.md` (claim page): `b674846265526a40fec540e39490406256ed942782b2c1e832655d36845ecac3`
- `fin-pf.md` (route): `9c0004ea6250cbba9d6dc2671f595f1a49427708662f9ad0b0582aff57d7f56f`

Compared with the versions of the second review exactly three lines changed: the report on the review in the Status section, the reason in brackets in (F12), and the last sentence of (K2) before (K3). All three are right, and nothing is left to repair.

This judgement rests on the derivation of all steps in the first review and on the check of the changes in the second. The limits named there still hold: the referee is an AI agent that may be the same model as the authors, it proposed the proof of (F12) itself, and it did not check the quotations from the literature, whether the group is new, the proofs on the two older pages, the history of the project, or the formalization in Lean.

# Earlier reading, before the repairs

VERDICT: correct after small repairs

One repair is left. It is in the Status section of the claim page, and not in the mathematics. The route needs no further change. If the replacement text in part 2 is put in as it stands and nothing else is changed, nothing is left to repair and the verdict is "correct".

This is the second reading by the same referee, an AI agent. It may be the same model as the authors.

SHA-256 of the files as read:

- `fin.md` (claim page): `c2c007ac66bb26ba9f643ecd9506b3d71f61ffaba9d1c4addf9cec10c3a37bc3`
- `fin-pf.md` (route): `29bf3653e06bcb0ea56ac8d16aaa17e838947e1a27806324b966a74fa220c817`

The older versions `fin-1.md` and `fin-pf-1.md` have the sums given in the first review. So the comparison with them shows every change. What did not change was derived in the first review and was not derived again.

### 1. What was checked

**The route**

- **`1 <= m <= n` for `T(m,n)`, and `a = a' = 1` in (F1):** right.
- **(F3), new clause.** Holds. For `k` different from `i` and `i+1` the piece `hμ_i[k-1,k]` is `h[k-1,k]` or `h[k-2,k-1]`, and its midpoint is the same. This is what the end of (F5) needs. Also tested.
- **(F12)** holds as it stands.
  - `Ω` is contained in the dyadic numbers: `e^{-1}(i)` can be taken as an integer, since `e` is injective and `i` is the image of an integer. Then `t` of an integer is dyadic.
  - All dyadic numbers occur: `x ↦ x/2` from `[0,2n]` to `[0,n]` splits every piece once, and one repeats this.
  - `te^{-1}` has its breaks among the points `e(i)`, and its slopes are quotients of powers of 2.
  - For the converse: on a piece `f(x) = 2^a x + b`, and `b` is dyadic, because `f(0) = 0` and the breaks are dyadic. So the image of `[k/2^s,(k+1)/2^s]` is `[l/2^i,(l+1)/2^i]` with `i = s-a` and `l = k + 2^{s-a}b`, and `l` is an integer for large `s`.
  - An interval of this form inside `[0,1]`, other than `[0,1]`, does not contain `1/2` in its interior. So `1/2` is an end point of the division, and the induction works: put `μ_1` first and then the elements for the two halves side by side.
  - `ft` and `t'` are affine on the same unit intervals and have the same values at the integers. So they are equal.
- **(K2), the new reason for `h ≠ h_0`:** right.
- **(K2), the cross-reference:** right. The part "At `Z`" does not use (K2).

**The claim page**

- **The sentences on lists:** right now.
- **"triangular matrices of finite size", "size `>= 2`", "at most a fixed number of pieces":** right.
- **Brown's criterion:** the added sentence is right. It describes (A6) together with (K3).
- **"Both groups are torsion-free".** For `G` this is right. An element of finite order has a trivial part in `F`, because an order automorphism of finite order is 1. So it is in `N`. Its diagonal entries are powers of `p` of finite order, so they are 1. A unipotent matrix over `Z[1/p]` of finite order is 1. For the other group this is what its own page says; I did not check it.
- **"The first page proves more in other respects":** agrees with the beginning of that page.

### 2. What is left

**Status section: the report on the first review is not exact.** It says that the referee "asked for one correction and some additions". The first review named two things that were wrong: a false sentence on the claim page (the stabilizers of the lists) and a wrong cross-reference in the route. It also named misleading words. The Status section further says that small cases of Section 5 were tested. They were tested only with a field of 2 or 3 elements in the place of `Z[1/p]`, so not for the group itself.

*Repair:* replace the two sentences from "That agent found no false step" to "by hand only." by:

> That agent found no false step in the proof. It found one false sentence on this page (in "The idea in short") and one wrong cross-reference in the route, and it asked for a proof of (F12) and for clearer words in some places. All this is done, and the agent has read the changes. It also tested small cases by exact computer calculations: parts of Section 1, the procedure in the proof of (C4), and the complex of Section 5 with a field of 2 or 3 elements in the place of `Z[1/p]`. The other parts were checked by hand only.

### 3. Optional remarks (not errors)

- (F12), "If `s` is large": a reason in brackets would help, "(on each piece `f(x) = 2^a x + b` with `b` dyadic)".
- (K2), last sentence: "the beginning of the proof of (K3), which does not use (K2)" can be read as if all of (K3) did not use (K2). Better: "that part does not use (K2)".

### 4. Computer checks for this reading

Exact arithmetic.

- **(F3), new clause:** 300 random elements of `H_n`, `n <= 7`, with all splittings.
- **(F12):** `x/2^s` is in `T(1,2^s)` for `s <= 6`. For 340 random maps `f` with breaks in `Z/16` and slopes between `2^{-3}` and `2^3`, made without use of trees, `f = t't^{-1}` with `t`, `t'` in `T(1,2^s)`. For 334 of them this was compared at all multiples of `1/3`, for the other 6 at 30 of these points each. The least `s` that works was between 4 and 9.
- A first script for (F12) stopped with an error, because it tried only `s <= 8`. One must allow `s` up to 10 for these slopes. With the right range there was no failure.

### 5. What was not checked

- The proof of (F12) follows a proposal from the first review. So this referee is not an independent reader of that step; the writer of the page is the second reader. (F12) is not used in the proof of finiteness or for the centre.
- As before: the quotations from the literature, whether the group is new, the proofs on the two older pages, the history of the project, and the formalization in Lean.

# Earlier reading, before the repairs

VERDICT: correct after small repairs

The mathematics of the route is correct. I derived every labelled step again and found no false step, no wrong index in a formula, no wrong sign and no wrong inequality. The repairs concern one wrong cross-reference in the route, one identification that is stated but not proved, one false sentence in the summary on the claim page, and two misleading words there. None of them touches the argument.

The referee is an AI agent. It had not seen the proof before. It may be the same model as the authors.

SHA-256 of the files as read:

- `fin.md` (claim page): `d269b5495a7726342049020edced8f0934720e48c52f99108b224ecb5398ffa3`
- `fin-pf.md` (route): `d29ff631c16188f8be5f76ae7ca408af72cb18b27fe01df52166ae2d06c19ae1`

### 1. The steps

#### Section 0

- **Definitions.** Holds. `FP_{n+1}` implies `FP_n` by induction. The route's `FP_n` gives a resolution by free modules that is finitely generated in degrees `<= n`, so it implies the definition on the claim page.
- **(A1)** holds. For `n = 0` clear. For `n >= 1` the kernels form a short exact sequence, and both outer ones are `FP_{n-1}`.
- **(A2)** holds. The kernel of `Q→M` maps onto `K` with kernel `K_1`. For `n = 0`, `M` is a quotient of a finitely generated module.
- **(A3)** holds. The kernel `K` of `C_0→M` has the shorter sequence `C_n→…→C_1→K→0`, and `C_i` is `FP_{(n-1)-(i-1)}`. For `n = 0` only exactness at `M` is used.
- **(A4)** holds. Both projections of the fibre product are onto. The one to `Q'` splits. (A2) with `Q'` as kernel gives the claim for `K`. Then one repeats this with `K`.
- **(A5)** holds. Induction is exact and maps free modules of finite rank to such modules.
- **(A6)** holds. It is (A3) for `C_i = Z[X_i]`. Empty `X_i` do no harm.
- **(A7)** holds. `Z[G/A]^k` is `FP_n` for all `n` by (A5) and (A1).
- **(A8)** holds. `φ` is well defined because `τaτ^{-1}` is in `A`. It lowers `χ` by exactly 1 on cosets, so no `x ≠ 0` is fixed. In the cokernel `gA = φ^j(gA) = φ^i(A) = A`, so the cokernel is `Z`. Injectivity is needed for `n >= 2`, and it is there.

#### Section 1

- **(F0)** holds. I compared both sides on `x <= j`, `j <= x <= j+2` and `x >= j+2`. The case `j = i+1` is included. Also tested.
- **(F1)** holds. For `i = j` take `a = a' = 1`. For `i < j` the factor `μ_{j+1}` is allowed, since `j+1 <= m+1`. Squares with sides of length at most one fill any finite rectangle.
- **(F2)** holds. I multiplied out both products. `T(1,n) ⊆ H_n` with `e = 1`.
- **Breakpoints, midpoints, splitting.** Holds. `h(x) = x-(n-1)` for large `x`, so `n` is determined. For `n = 1` there is no breakpoint and one midpoint.
- **(F3)** holds. The new midpoints are the images of `i-3/4` and `i-1/4`. If `i < j`, the old midpoint number `j` has the number `j+1` after the splitting at `i`. This is what (F0) needs.
- **(F4)** holds. `h'(i') = h(i'-1/2) = k` forces `i' = i`. `μ_i e` is in `T(n,N)`.
- **(F5)** holds. After merging at `k` the only new pair of neighbours consists of the two old neighbours of `k`, and these are not in `K`. The piece with midpoint `k` is not touched by the other mergings. Empty `K` is fine. Also tested.
- **Order, (F6), (F7), (F8)** hold. In (F6) the number `r` is `|B(h_0)|-|B(h)|`, so the induction is well founded; for `r = 1` necessarily `m = m_1`. In (F7) `h <= he = t`. In (F8) the left end of the piece is at least every element of `E` below `c`.
- **(F9)** holds. Every gap has at least one piece, and splitting adds one piece at a time. `S = ∅` gives `|S|+1 = 1` gap and is fine.
- **(F10)** holds. `e` and `t` agree in `0, …, N`, are affine between these points, and agree outside.
- **(F11)** holds. I checked `ρ_n μ_i ρ_{n+1} = μ_{n+1-i}` on the three intervals. Also tested.

#### Section 2

- **The dual `g*`, `N_T`, `𝔾`, supports.** Holds. `g*` is unique because the pairing is not degenerate. Row `t` of `g^{-1}` gives the statement on `g*e_t`.
- **(L1)** holds. The first part compares the largest index of `ge_q` and the smallest index of `g*e_x`. In the second part the rows and the columns with index in `S` are trivial, so `A` is in `N_{T-S}`.
- **(L2)** holds. `e_t` with `t = min T` spans an invariant line. `K` is generated by `A` and `τ` in the way (A8) needs. For `|T| = 1` the group `A` is trivial and `K` is infinite cyclic. For `T = ∅` the group is trivial.
- **The centre.** Holds. `z(r)` is in `G`, because `a < c`, `⟨e_c,e_a⟩ = 0` and `a ≠ c`. For the converse: `ge_x` is an eigenvector of `t_x` for `p`, so it is in `Re_x`. The maps `t_x` and `v ↦ v+⟨e_y,v⟩e_x` used there are in `G`, since `x`, `y` are not `a` or `c`. `Ω` is infinite and almost all `d_x` are 1, so all are 1. Then only `ge_c` is left, and `t_x` removes every coefficient except the one at `a`. `r ↦ z(r)` is an injective homomorphism.

#### Section 3

- **`θ` and the orbit of `e_c`.** Holds. `θ(g)* = ρgρ`, so `ρQ_0` becomes the set of fixed coordinates and `ρP_0` the set of fixed vectors. In the orbit, `y` may have coefficients at points of `Q_0`; this is allowed.
- **Simplices.** Holds. Leaving out `y_k` removes `λ_k` for `k < q`, and `λ_{q-1}` for `k = q`. For `q = 0` there is no condition.
- **(P1)** holds. `λ` is not in `P_0`, because it is between `m` and `c`. `y-y_j` has the largest index `λ` with coefficient 1. `∂(y,z) = z-(y,∂z)`. For `m = -∞` (F8) is applied without `m`.
- **(P2)** holds. `z_i = y_i-y_q` has the largest index `λ_i` with coefficient in `P`. `A` is in `N` and in `Γ`. An element that fixes `e_c` and `e_c+e_{λ_i}` fixes `e_{λ_i}`. The element `b` from (F9) preserves the order, and all `λ_i`, `λ'_i` are in the gap `(m,c)`, so it fixes `P_0 ∪ Q_0` pointwise.
- **Proposition 1** holds. For `q = 0` the symmetric difference drops by one, so the second induction gives `FP_n`. For `1 <= q <= n` only `FP_{n-q}` is needed, and the first induction gives it for all pairs `(P_0,Q_0)`. For `n = 0` nothing is to be shown.

#### Section 4

- **(C1)** holds. I computed `⟨f,ge_x⟩` for `x = k`, `x < k`, `x > k` and `x` not in `T`. The step from `d = 1` to general `d` is right on both sides, `u` and `f`. Also tested.
- **(C2)** holds. At most three elements of `Δ` are lost: `k` and one on each side.
- **(C3)** holds. The empty clique has the stabilizer `N_T`. Types in a clique are different, so the stabilizer of the set is the stabilizer of the list. If `K` is pairwise far, `{s_k : k in K}` is a clique.
- **(C4)** holds. I derived the preparation, (a), (b) and (c) with signs. The numbers are right: `4q+1-3 = 4q-2 >= 4(q-1)+1` in (a) and `4q+1-1-3 = 4(q-1)+1` in (b). In (a), if `v` has type `j⁺`, then type `j` is excluded because the relation is symmetric. In (b), `v'` is not in `a`, because all types in `a` are far from `k`. Each step lowers the number it should lower and brings in no type `j` or `j⁺`. For `q = 0` and `r = 0` a single vertex is enough. For `r = 1` the chain `a` is an integer and the induction is used for `r = 0`. Also tested.

#### Section 5

- **Cubes, the action, `∂`.** Holds. The formula defines an action, since `bN_{T(h)}b^{-1} = N_{T(bh)}` for `b` in `F_S`, and `a`, `b` are determined by `ab`. `∂∂ = 0`, and the sum of the coefficients of `∂` of an edge is 0. No sign appears in the action, as `F` preserves the order. Also tested.
- **(K1)** holds. `bh = h` gives `b = 1` as maps. The orbit of a cube is determined by `n`, `h^{-1}S` and `h^{-1}K`.
- **(K2)** holds. All bottoms are `<= x_0`. `y⊗a` has the front part `-y⊗∂a`, with the signs of the text. With `a = ∂(m∧a)` the term `y⊗a` cancels, and only back faces come in. The process ends since `|h| <= |h_0|`. For `q = 0` the remaining multiple of `x_0` has coefficient 0. Also tested on finite models.
- **(K3)** holds. `|h'| >= r+1` gives `|T'| >= 4n+2`. (C4) is used for `q := n` and `r := q+1 <= n`. Points of `S` count as separators between elements of `T'`, and the text defines "far" correctly by neighbours in `B(h')`. The correspondence with cliques is bijective and respects signs. A front face with top `x` would need a cube of `c` with `|h'|+1` breakpoints. For `S = ∅` nothing changes. The start "at `Z`" does not use (K2), so there is no circle.
- **(K4)** holds. The case `n = 0` is trivial, the others are (A6).
- **The end** holds.

### 2. Errors and gaps, in order of weight

1. **Claim page, "The idea in short", second sentence: false for longer lists.** It says that the stabilizers of the lists are groups "in which the special rows and columns agree more". This is true for lists with one entry only. For a list with `q+1` entries the stabilizer is `Γ(P_0, Q_0 ∪ {c, λ_0, …, λ_{q-1}})`. Its symmetric difference has `|P_0 Δ Q_0| - 1 + q` elements. For `q = 1` it is not smaller, and for `q >= 2` it is larger. Example: for `G = Γ({c},{a})` and `q = 2` one gets `Γ({c},{a,c,λ_0,λ_1})`, with difference 3 instead of 2. The route treats this correctly. *Repair:* "The stabilizer of a list with one entry is a group of the same kind in which the special rows and columns agree more. For longer lists a weaker finiteness property is enough, and it is known by induction."

2. **Route, Section 1, together with the theorem on the claim page: an identification is used but not proved.** The claim page defines `Ω` as the set of dyadic numbers in `(0,1)` and takes `F` to be Thompson's group. The route defines `Ω` as the union of all `B(h)` and `F` as `H_1`, and says that the identification "is not used". It is not used in the proof, but it is needed to know that the theorem is about the group on the claim page. It is true and easy. *Repair, either:* define `Ω` and `F` on the claim page as in the route, *or* add these lines. "Each `μ_i` maps dyadic numbers to dyadic numbers, and every integer is the image of an integer. So `h(i) = t(e^{-1}(i))` is dyadic. Conversely the map `x ↦ x/2^s` on `[0,2^s]` is given by an element of `T(1,2^s)`, so every dyadic number occurs. The elements `te^{-1}` are piecewise affine with dyadic breaks and slopes powers of 2. Conversely let `f` be such a map of `[0,1]`. If `s` is large, `f` is affine on each `[k/2^s,(k+1)/2^s]` and maps it onto an interval of the form `[l/2^i,(l+1)/2^i]`. A division of `[0,1]` into intervals of this form comes from an element of `T(1,N)`: it is `[0,1]` alone, or `1/2` is one of its end points, and one uses induction on both halves. So `f` is in `F`."

3. **Route, (K2), last sentence: wrong cross-reference.** "see the end of (K3)". The existence of a point is shown at the beginning of the proof of (K3), under "At `Z`". *Repair:* "see the beginning of the proof of (K3); that part does not use (K2)".

4. **Claim page, "The idea in short": "finite triangular group(s)" is misleading (three places).** The groups `N_T` are infinite. Only the size of the matrices is finite. A reader could think of finite groups as stabilizers. *Repair:* "groups of triangular matrices of finite size". In the last paragraph add "of size at least 2", since for size 1 the first and the last entry coincide and the group is trivial.

5. **Claim page, Status: "No part of it was tested by computer" is no longer true** after the checks in Section 4 below. *Repair:* "Small cases of some steps were tested by computer by the referee; see the review."

6. **Route, (K2): a short reason is missing at "Then `h ≠ h_0`".** *Repair:* "All bottoms are `<= x_0`. A bottom with `h = h_0` is equal to `x_0`, and every other one has fewer breakpoints than `h_0`. So the smallest `|h|` is less than `|h_0|`."

Items 5 and 6 are very small. A careful reader can fill in 6 alone.

### 3. The claim page

- **Title and theorem.** They say what the route proves, up to item 2. "Centre exactly `Z[1/p]`" means isomorphic to it, and the theorem says so.
- **`N`.** The description on the claim page agrees with `N` in the route: a matrix that differs from 1 in finitely many entries is in some `N_T`.
- **"The proof uses no theorem from the literature".** This is right. I found no hidden quotation. The facts used without proof are elementary: exact sequences, and that `Z[G]` is free over `Z[H]`.
- **"Not used is Brown's criterion".** Right as said. (A6) together with (K3) proves here the part that is needed. It would be fair to say so in half a sentence.
- **Groups of type F.** `G` contains `Z^k` for all `k` (diagonal matrices), so the remark is right.
- **"are not of type `FP_∞` (Abels and Brown)".** This agrees with what I know of their theorem. It is not used.
- **"The first page proves more in one respect".** I read only the beginning of the page on the other group. It also states that its group is torsion-free, and it gives the finiteness type and the centre of a quotient by a central `Z`. So "in one respect" is a little too small. Torsion-freeness holds for `G` too, for an easy reason.
- **Attempts.** The error described there is real: with coefficient 1 and rescaling, the diagonal matrix with `p` at `k` fixes the standard vertex, and it is not in `N_{T-k}`. The present version does not have this error.
- **Status.** Apart from item 5 I can confirm only what concerns this review.

### Optional remarks on wording (not errors)

- "So `h` is a partition of `[0,1]`": better "a marked partition". `h` is not determined by `B(h)`.
- "partitions into few pieces" on the claim page: better "into at most a fixed number of pieces". The number grows with `n`.
- `T(m,n)` is meant for `1 <= m <= n`. This could be said.
- In (F1) one could add that `a = a' = 1` for `i = j`.
- Letters with several meanings: `S` (ring, finite set), `K` (kernel, subgroup, set of midpoints), `T` (forests, index set, `T(h)`), `M` (module, number, midpoints), `c` (point of `Ω`, chain), `r` (element of `R`, degree, bound), `P` and `P_0`.
- `r >= 4n+|S|` would be enough in (K3).
- (F3) is stated for midpoints, but at the end of (F5) it is used for pieces. Its proof gives both.

### 4. What was tested by computer

Exact arithmetic, small scripts, no floating point numbers.

- **(F0), (F11):** all `i < j <= 8` and all `i <= n <= 8`, at 136 rational points each.
- **(F3), (F4):** 300 random elements of `H_n`, `n <= 6`, not only trees.
- **(F5), (F6):** 42 random elements `h'` of `H_n`, `n <= 7`. All `h` below `h'` were found by merging without use of (F5). The sets `K` that occur are exactly those without neighbours, each once. (F6) was checked for all pairs `h <= h'`.
- **(C1)-(C4) over `Z[1/2]`:** the procedure of the proof of (C4) was carried out as written, with all intermediate claims checked: joined vertices, falling counts, the formula in (b), the bound for `Δ'`, and `∂c = z` at the end. Cases: `q = 1` with 5 to 8 indices and several relations "far"; `q = 2` with 9 and 11 indices and non-zero 2-cycles; `q = 3` with 13 indices and one non-zero 3-cycle with 40 terms.
- **(C4) for `q = 1` on finite models** (`Z[1/p]` replaced by the field with 2 or 3 elements): the graph is connected for 5 indices, for all sets `Δ` of 5 types among 7, and for several relations. With 3 indices it is not connected, so some bound is needed.
- **Section 5 on finite models** (the same fields): `∂∂ = 0`; the complex of all cubes with top `<= x_0` has reduced homology 0; the cubes with a given top correspond to the cliques, with the same signs. Cases: field with 2 elements, `|B(h_0)|` = 3, 4, 5 and `|S|` = 1, 0, 1; field with 3 elements, `|B(h_0)|` = 3 and `S` empty. The homology was computed modulo one large prime.
- One larger case (2 elements, 5 breakpoints, `S` empty) was stopped by the time limit and gave no result.

These tests cannot prove the statements. Sections 0, 2 and 3, (K1) and the reduction of tops in (K3) were checked by hand only.

### 5. What was not checked

- The quotations and their places: Bieri 1980, Belegradek's Question 2.5, and the papers named under Credits. No literature was opened.
- Whether the group is new, and whether the comparison with the two older pages is complete. Of these pages only the beginning of one was read, and none of their proofs.
- The history of the project in the Status section, the formalization in Lean, and the searches.
- Whether `G` is finitely presented. The page does not claim it.
