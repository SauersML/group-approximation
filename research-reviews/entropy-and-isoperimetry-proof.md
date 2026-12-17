VERDICT: correct
REVIEWER: af02f033af5cde61f
PROVER: dye-map

*Note by the prover. The reader is an AI agent who wrote no part of the text; the prover started it and gave it the two files to read. After the second reading the four small changes A to D that it asks for were made in the words proposed there, and nothing else. The reader has not seen the text again after these four changes. The hashes of the landed files are 2bee44906b12f8449b850da433daab5f6356211606e3c0d6c9b82d0e03701be2 (claim) and d961f1ed20f2dc3edffb894769f0f2d273c012470d8394cd1f24b903a3e2641d (proof).*

sha256 of the files read:

- `entropy-and-isoperimetry.md`: fd9ce19f09dbabe921cc4ec26a95902a2e527885770bf89113c452cbf4ccbf78
- `entropy-and-isoperimetry-proof.md`: 941acf5611072329438f2e5a2b06c4cf4fc4f501507fc501792ebdfb7d507efb

I found no error that touches the theorem. There is one real omission in the count of bits (finding 1, repaired in one line), some places where a step is stated too briefly (2 to 6), and three sentences of the claim page that should be changed (7 to 9). Everything was checked by hand. The cited papers were not opened: where I compare with them, I do it from memory, and I say so.

## Findings, the most serious first

**1. Section 4, "Description of one C": the number `m` is not told.** Part 1 is a string of `m` code words, and nothing says where it ends and part 2 begins. As written the description is not decodable. Repair: first tell `m`, with at most `2 log m + 3` bits. Since `∫_Y m dμ <= 2ε <= 1` and `μ(Y) <= η`, concavity of `log` gives a cost of at most `η (2 log(1/η) + 3)`, which tends to 0 with `η`. Add this to "The length". The constant `κ(ε)` is not changed.

**2. Section 4, "The clusters": the bound for `X'` treats only the points of `X'` that lie in `S_i`.** A point `x` of `X'` may lie outside `S_i`, while `B(x)` meets `S_i` in another point `x'`. Repair: let `X''` be the set of the `x'` in some `S_i` with `B(x')` not contained in this `S_i`. The argument of the text bounds `μ(X'')` by `μ{B(x) not in the n-ball} + |ball(n)| η`. Every `B` in `X'` contains a point of `X''` and has at most `N_1` points, so `μ(X') <= N_1 μ(X'')`. As `N_1` is fixed before `n` and `η`, this is enough.

**3. Section 3, Lemma 3: "the pictures have a code with lengths ℓ(C)".** In Section 4 the code word of `C` depends on more than the picture for `A` and `P` (on the tree, on the sets `B`, on `Q`). The proof of Lemma 3 covers this, because it only needs that the names are a function of a word from a prefix-free set. The statement should say: "if to each `C` a word of a fixed prefix-free set is assigned, of length `ℓ(C)`, which determines the rooted picture".

**4. Section 3, Lemma 4 and Section 4 for `U = S`: amenability of `Λ` is used and never said.** `h(S)`, Lemma 4 and Lemma 3 need `Λ` amenable, and the Bernoulli shift is free only because `Λ` is infinite. Both follow: the orbits are infinite, and a group with a free action that preserves a probability measure and has a hyperfinite orbit relation is amenable. One sentence is needed, on the claim page also.

**5. Section 3, Lemma 4, small points.**
- A point `ω` can lie in two sets `A_k`. Then it is the root of two sets `B`. The integral over the roots should be a sum over the `B`.
- The single points should be announced by one bit, not by a number `k <= r`. Otherwise one needs `ε' log r(ε') -> 0`. That is true, but it is not said.
- The remark in brackets after the lemma is not needed: the picture `{(f, Q(Ũ_f root))}` is defined also if the root is not in `B`.

**6. Section 4, order of the children.** The decoder must know which later `B` belongs to which marked edge. Say: the edges that go out from one `B` are ordered like the pairs `(y,s)`, and the depth first order follows this order; inside a `B` the points are ordered by a fixed enumeration of the group of `U`. Say also that the first point of the first `B` is the root of `C`.

**7. Claim page, "What is not claimed", first item.** "Nothing is said about groups that are not finitely generated" contradicts the theorem, where `Λ` is any countable group. It should be: "Nothing is said if `Γ` is not finitely generated, or about sofic entropy."

**8. Claim page, Kerr and Li, "it is enough that one of the two groups is finitely generated, and then one cocycle suffices".** Not any one cocycle: it must be the cocycle of the finitely generated group, that is `α(s,·)` for the generators `s` of `Γ`, with values in the other group. The other cocycle alone is covered only if `Λ` is finitely generated too, with the roles exchanged. The title has the same ambiguity in a weaker form.

**9. Claim page, first line of the table.** For two actions of `Z` a finite mean of `log(1+|α|)` implies finite Shannon entropy of `α`. So for *both* cocycles this line follows from Kerr and Li, and as I remember it Correia says this and shows that it is nearly optimal. New in this line is that one cocycle is enough. The page should say so. The sentence "For `Γ = Λ = Z` yes" rests on `one-way-dye-theorem`, which I have not read; the page should give the status of that claim.

**10. Trifles.**
- Corollary 2: `Σ b(V)` counts an edge between two classes twice; define `β` by `Σ_s μ{y : T_s y not in the class of y}`.
- Claim page, "Why it is true": the bound `54 Σ j(price of e)` omits the term for the edges that leave the piece. Add "and a small term for the border of the piece".
- Section 4: "If `h(U,Q) = ∞` there is nothing to show" can be deleted, since `Q` is finite.
- The status line "Nobody else has read them yet" is no longer true.

## What was checked, step by step

**The function `j`.** `|∂C| >= 1` because `Γ` is infinite and the graph is connected, so `j(v) <= v` and `j` is finite. A nonnegative concave function on `[0,∞)` is nondecreasing. `j(1) > 0`, so `j > 0` on `(0,∞)`. (J1) is the definition. (J2) holds since `w/j(w)` is nondecreasing. (J3) is concavity with `j(0) = 0`. Every edge has exactly two descriptions `(y,s)`, `(T_s y, s^(-1))`, also if `s = s^(-1)`.

**Section 1, the process.**
- *Laminar family:* clusters only unite, so two of them are nested or disjoint.
- *(1.1):* after `e` is full its two ends are in one cluster, so no later cluster has `e` in its border. For `e` in `∂V` with weight `τ` it follows from (1.3) at the inner end of `e`.
- *(1.2):* for a union the sums add, `<= |S| + |S'|`; an active cluster is stopped at equality; a union of two frozen clusters has equality again, also if its time is 0.
- *(1.3):* a point is in one cluster at each time.
- *Size:* going back from an active `S_i` through active parts gives a point `v_i` whose clusters were active all the time. Their times add up to `τ`, and all of them are in `S_i`. So `τ <= |S_i|`.

**Section 1, pruning.** For every cluster `S`, active or frozen, the part of `R` inside `S` stays connected. Let `Z'` be removed. If `Z'` contains `S`, or is disjoint from it, this is clear. If `Z'` is inside `S`, it hangs on one edge: either this edge ends in `S`, and a tree without such a branch is a tree, or it leaves `S`, and then nothing else of `S` was left. So contracting the clusters at a time `t` gives a tree. A frozen `Z` that meets `C_i` does not contain `v_i`, so at least one edge leaves it, and after the pruning at least two.

**Section 1, degrees.** `2k - 2 - 2k' < 2(k - k')` is right. Edges of weight 0 leave no cluster of positive time. Only clusters inside `S_i` have edges of `R_i` in their border. So `w(R_i) <= 2 Σ y_S` over `S ⊂ S_i`.

**Section 1, dropped points.** Each lies in a cluster that was frozen at some time. The maximal ones are disjoint, and (1.2) is an equality for them. So there are at most `D`, and the total is at most `3D`.

**Section 1, `D <= 18 Σ j(w(e))`.** `∂S` is the border in the whole orbit, so (J1) and (J2) may be used for each `S ⊂ V`, and the edges that leave `V` are counted with weight `τ` on both sides.
- *Light part:* factor 2 from "at least half", then (J2) for `w(e) < |S|`, then (1.1). Total 2.
- *Heavy part:* more than half of `∂M` is heavy; `w(e) >= |M|` gives `j(w(e)) >= 2^κ`; each edge is in the border of at most two disjoint `M`; so `2^(κ+1) · 2 · 2 = 2^(κ+3)`. The sum over all integers `κ` with `2^κ <= j(w)` is at most `8 · 2 j(w)`. Total 16.
- Sum 18, times 3 is 54.

**Section 1, choice of `τ`.** The process does not depend on its final time. `∫ N(t) dt <= w_0 · #edges` by (1.1), and the interval `[τ_*, 2τ_*]` has length `τ_*`. Right. The first estimate holds for every `τ`, so also for this one.

**Section 1, small examples.**
- *Path:* `Γ = Z`, `j(v) = v/2`, `n` points, all weights `w <= 2`. All edges are full at time `w/2`. Tree `(n-1)w`, `D = nw/2 + (τ - w/2)` as long as nothing is frozen. The inequality holds. For `w > 2` all points freeze at time 1 and all are dropped: `D = n`.
- *Cycle:* a unit square in `Z^2`, equal weights `w <= 2`. All four edges are full at time `w/2`; three become links, the fourth is inside the cluster. Tree `3w`, and `2D >= 4w`.
- *Wall:* `Γ = Z`, two blocks `A`, `B` with weights 0 inside, between them `k` single points (`k` even) and `k + 1` edges of weight 3. The single points freeze at time 1. `A` takes the first one at time 2, then one more per unit of time, `B` too. They meet at time `k/2 + 3/2`, if both have at least that many points. Then `D >= 2k + 3`, the tree costs `3k + 3 <= 2D`, no wall point is pruned (all have degree 2). If `τ` is smaller, the wall points taken by `A` are pruned one after the other from the end, `C = A`, and the `k` dropped points are paid by their own times. If both blocks are too small, everything is frozen, and `D = |V|`.

**Section 2.** `q_s(α) = 0` happens only on a null set, since `j` is unbounded. `w` does not depend on the description, since `Λ_0` is symmetric. `j(1 + ⌈t⌉) <= j(2) + j(t)`, so `D(Λ_0)` is finite and tends to 0 by dominated convergence. The order is right: `Λ_0` depends on `ε` only; then `w_0`; then `τ_*`; then `β` with `54 β j(2τ_*) <= ε/2`. **(c) is arbitrarily small for a fixed `Λ_0`:** an edge that leaves `S_i` leaves `V` (measure `β`), or has weight above `w_0` (small by the choice of `w_0`), or has positive weight at most `w_0` (share `w_0/τ_*`). Edges of weight 0 never leave a cluster. None of the three needs a new `Λ_0`, and (a) does not get worse, because its main term does not contain `τ`. (b) is `|S_i| >= τ_*`. In the extension the law of `α` is the same, so the same `Λ_0` works.

**Lemma 3.** From `A_f x = r` and the picture of `C` one gets the names at `A_(δf) x`. The mean number of roots is at most `η|F|`; `H` is concave and increasing up to `1/2`. The sets `C` do not depend on `F`, so the points in sets `C` that are cut by the border of `F` are negligible for invariant `F`. Correct.

**Lemma 4.** The sets `A_k` and the disjoint subsets depend on `ω` only, so given `ω` the names on `F_k` have their law under `μ`. This is the reason for the factor `Ω`, and it is used correctly. The estimates for the three parts are right. `P` and `Q` are functions of `x`, and both actions on `X × Ω` are extensions of the old ones. So `h(·,P)` and `h(·,Q)` are the old ones **for both actions**. For `U = T` I checked: `S̃_λ (x,ω) = (S_λ x, U'_(β(λ,x)) ω)`; it is an action by the cocycle identity, preserves the measure since it is piecewise in the group of `T̃`, is free, has the same orbits, and `T̃_g = S̃_(α(g,x))`.

**Section 4, order.** `P, ε -> Λ_0 -> Q -> X̃, B, N_1`, code words `-> n -> η -> S_i, C_i`. Nothing chosen later is used earlier.

**Section 4, the decoder.** With `m` (finding 1) and the order of the children (finding 6):
- *`U = T`:* the place of `T_s y` is `s` times the place of `y`. So `W` is known for `T`. The edges inside `C` with known `α` contain `R` and give the places for `S`.
- *`U = S`:* the next `B` is entered at `S_λ y`, `λ = α(s,y)`. If `λ` is in `Λ_0`, `Q(y)` tells it. If not, the edge has positive weight and is marked at its fixed description, at `y` or at the first point of the next `B`. Both are known at this moment, so part 3 gives `λ` or `λ^(-1)`. Then the edges with known `α` give the places for `T`.

**Section 4, sets `B` that meet several `C_i`.** Question 1 separates `C` from the rest of `W`. Such a `B` is described once for each `C_i` that it meets, at most `N_1` times. It lies in `X'`, and `N_1`, the number of points and the longest code word are fixed before `η`. A `B` outside `X'` that meets `C_i` lies in `S_i`, so its other points are in `S_i \ C_i ⊂ Z`. Correct.

**Section 4, the count.** Answers 1: `2ε + 4ε + ε = 7ε`. The function `N H(k/N)` is concave and homogeneous in `(k,N)`, so the integral is at most its value at the integrals. The terms `2 log N + 3` cost `O(η log 1/η)`. Part 3 costs at most the weight of the trees, because `L` is at least the length of the code word. `κ` depends on `|Σ|` only, and `Q` does not enter the error. This is essential, and it is true.

**Section 5 and the table.** `V(r) >= r + 1` as `Λ` is infinite. The vector `q` is right, `log 1/q <= 3 log V + log 1/c`, and `j(3v) <= 3 j(v)`. The remark on constants is right. The five lines of the table follow from the given profiles. The profiles are the standard ones, as I remember them: `v^(1/d)` for polynomial growth, `log v` for polycyclic groups of exponential growth and for lamplighters over `Z` with finite lamps.

## Attempts to break the theorem

- **Odometer against Bernoulli, `Γ = Λ = Z`.** Pieces of length `v` with `2^(cv)` names need jumps of size `2^(cv)` at a share `1/v` of the points. The mean of `log|α|` gets a fixed amount from each scale and diverges; for `φ = o(log)` one can choose scales with a finite sum. No conflict.
- **`Z^2` against `Z`.** Squares with side `n`: share `1/n` of the edges, `2^(cn²)` names, so `(log|α|)^(1/2)` gets a fixed amount per scale. The natural equivalence, which runs through a hierarchy of squares, has integrable `log|α|`, and there the two entropies are indeed equal.
- **Locally finite `Λ` against `Γ = Z`.** Let `L_n` be the groups of order `2^n` in `⊕ Z/2`, `T` the odometer, `S_1` the action with the same orbits by the digits, `S_2` a Bernoulli action with the same orbits (Vershik), and let the classes of `L_n` for `S_1` lie in classes of `L_(k(n))` for `S_2`. The cocycle from `T` to `S_1` is good, both entropies are 0. With `q` uniform on the groups `L_(k(n))` the theorem says: if `Σ 2^(-n) k(n)` is finite, then `h(S_2) = 0`. So it forces `k(n)` to be about `2^n` for many `n`. This is what a direct count gives: a class of `2^n` points has `2^(c 2^n)` names, so one needs `|L_k| = 2^k >= 2^(c 2^n)`. "Bounded" in Vershik's sense means finitely many values for each element, without a rate. So there is no contradiction, and the theorem is sharp here. For two locally finite groups it says nothing, since `Γ` must be finitely generated.
- **Lamplighter against `Z`.** Følner pieces with side `n` have about `2^n` points: share `1/n`, distance about `2^n`. For the natural equivalence `log|α|` is at the border, `log log|α|` is integrable, and the entropies agree, as the theorem says.
- **Austin; Kerr and Li; Carderi, Joseph, Le Maître and Tessera; Delabie, Koivisto, Le Maître and Tessera.** From memory of the statements: integrable cocycles and cocycles with finite Shannon entropy satisfy the condition here, as `log V(r) <= Cr` and `j(v) <= v`, and the conclusions agree. The non-invariance results that I know are below the logarithm for `Z`, or for locally finite groups. The bounds by isoperimetric profiles concern the existence of couplings, not entropy. No contradiction.

## Not checked

- The numbers of theorems and lemmas in the cited papers, and what Kerr and Li write about the open case.
- Novelty.
- `one-way-dye-theorem` and `no-quantitative-dye-theorem`.
- The heuristic for general groups under "Is the rate the right one?". It is marked as not proved, and it is consistent with the examples above.

# Second reading

16 December 2026, the changed text. The hashes at the top of this file belong to the first text; the new ones are

- `entropy-and-isoperimetry.md`: e195f8648ebd9e04bd6ee8d3221eea53dd3d7fd35be7361228b5a4da7f006d3c
- `entropy-and-isoperimetry-proof.md`: 8ceaab08cb61d4b511852ebfbb694bfb22300173fd1407cf0b7ae50af5be2fa5

**Verdict on the changed text: correct.** The mathematical repairs are right, and nothing new is wrong in the proof. One sentence on the claim page claims too much (A). That is partly my fault, see there. B to D are changes of a few words.

## Changes still needed

**A. Claim page, the sentence under the table: "New in this line is only that one cocycle is enough".** By the page's own account of Kerr and Li (their Lemma 3.3), the inequality `h(T) <= h(S)` is known for `Γ = Z` with one cocycle, if `Λ` is finitely generated and virtually abelian. `Λ = Z` is such a group. So in this line only the other inequality, `h(S) <= h(T)` from the same cocycle `α`, can be called new. My finding 9 made the same mistake. Proposal: "With one cocycle, `h(T) <= h(S)` is also theirs (Lemma 3.3 of the second paper). New in this line is the other inequality, from the same cocycle." I have not opened the paper; this follows from what the page says about it.

**B. Lemma 4, statement.** It says "a countable amenable group `Δ`", and the proof then says "Let `Δ` be infinite". For a finite `Δ` the lemma is false for small `ε`: a set `B` has at most `|Δ|` points, so the roots have measure at least `1/|Δ|`. Put "infinite" into the statement. The use in Section 4 is not affected.

**C. Lemma 4, roots outside of `B`.** Section 3 defines a picture only for a root `r` in `C`. The root `(x,ω)` of `B` may lie outside of `B`, and the remark on this was deleted, on my advice. Add to the bracket: "the root may lie outside of `B`; the picture is defined in the same way". Nothing else changes.

**D. Corollary 2, `β`.** This item of finding 10 was not changed. An edge between two classes is counted in `b(V)` for both. Since `β` is as small as we like, only a factor 2 is concerned. Either define `β` by `Σ_s μ{y : T_s y not in the class of y}`, or write `2β`.

## The repairs, one by one

- **1, the number `m`:** correct. `m` can be told with `2 log m + 3` bits by a prefix code. `∫_Y m <= 2ε`: roots of the `B` outside `X'` at most `ε`, the others at most `ε` for small `η`. With `t = μ(Y) <= η` the cost is at most `t (2 log(2ε/t) + 3) <= η (2 log(1/η) + 3)`, since `2ε <= 1` and `t (2 log(1/t) + 3)` increases for `t < 1`. The description is now decodable: `m`, then `m` code words, then a number of answers that is known from them, then the marked code words.
- **2, `X''` and `X'`:** correct. `X''` is small by (c) and the choice of `n`, then `η`. Each `B` in `X'` contains a point of `X''`, and `|B| <= N_1`.
- **3, Lemma 3:** correct, and it is what Section 4 uses.
- **4, amenability of `Λ`:** correct, in the proof and on the page.
- **5, Lemma 4:** sums over the `B` and the bit for single points are correct. The single points now cost at most `ε'(2 + log|Q|)`, without `log r`. See B and C.
- **6, order of the children:** correct. With the depth first order each new `B` belongs to the next marked edge that is not yet used, and the first point of the first `B` is given.
- **7, "not claimed":** correct.
- **8, which cocycle:** correct, in the statement and in the paragraph on Kerr and Li. The title can stay.
- **9, first line of the table:** the sentence on both cocycles is correct: with `q(n) = c/(1+|n|)²` a finite mean of `log(1+|α|)` gives finite Shannon entropy. For one cocycle see A. The status of `one-way-dye-theorem` is given; there is a review file with the verdict "correct" for it. I did not check that proof.
- **10, trifles:** the border term, the deleted sentence and the status line are done. `β` is not, see D.

The rest of the proof (Sections 1, 2 and 5) reads as in the first text. Still not checked: the cited papers themselves, and novelty.
