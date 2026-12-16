VERDICT: correct
REVIEWER: ref-uses-2
PROVER: ga-uses

The verdict is for Theorems 1 to 4 and their proofs. I found no error in them. Outside the theorems there are things to change before this is landed:

- Open question 1 has an easy answer as it is stated: yes (section B1).
- Open question 3 has an easy answer: no. For every `X` the rate of `X x X` is at most `delta(X)`, not `2 delta(X)` (section B2).
- One sentence about history on the student page is false (C1), and three other sentences are false or misleading as written (C2 to C4).

I read every line of the three texts, the text of the picture, the page on the eigenvalue 1/2, the page on rigid graphs and the page on typical networks. Everything was checked by hand. No calculation was run and nothing was searched on the web, so I have no opinion on novelty beyond what is said in C1. I saw a file `verdict.md` in the folder and did not read it.

## A. What was checked

**Setting.** `a_R = 1` for all `R` is the same as being a limit (choose `R = n` and share `1 - 1/n`). One component of a finite network has at least the share of the whole, so connected networks give the same `a_R`. Correct.

**Product rule.** Let `v` be `(R+r)`-deceived by `f`, and `d(v,w) <= r`.
- Every vertex within `R` of `w` lies in the ball of radius `R+r` around `v`, also when `w` is near its edge, where `d(v,w) = r`. Paths of length at most `R` from `w` stay inside, in `H` and in `X`. So `f` maps `B_R(w)` onto `B_R(f(w))`, not only into it, and it respects induced edges.
- Homogeneity of `X` is used exactly once, to say that `B_R(f(w))` is `B_R`.
- After cutting, distances can only grow, and the paths of length at most `r` from `v` survive. So the ball of radius `r` around `v` has the same vertices and the same induced edges in `H'` as in `H`.
- Empty `V_R` or `V_(R+r)`, disconnected `H` or `H'`, and `R = 0` or `r = 0` make no trouble. The bound `|V_(R+r)| <= a_r |V_R|` even holds inside each single `H`.

**Fekete.** `L_R = -log a_R` is superadditive, not negative, and at most `log |B_R|`. So `L_R/R` converges to its supremum, which is finite. `delta = 0` forces all `L_R = 0`. With `a_0 = 1` one gets `r >= 1`. Correct.

**Theorem 2.** The isomorphism of balls carries independent uniform numbers to independent uniform numbers. So a rule that uses the numbers of all vertices in the ball has the same law of answers at a deceived vertex as in `X`. Nothing is assumed about the dependence between different vertices, only linearity of the mean. Asymptotics: the least `R` with `a_R <= eps` tends to infinity, and `a_(R-1) > eps` gives the upper bound; the lower bound is `R >= (log(1/eps) - log 2)/delta`. Correct. The upper bound is not uniform in `X` (see D).

**Labels.** Loops (if 1 is in `S`), two edges between the same vertices, and `s` together with its inverse do no harm. `a_0 = 1` stays true: take one vertex with the right loops.

**Theorem 3.** Injectivity on the ball needs words of length `2R`, edges inside the sphere need `2R+1`, different generators need 2. All are covered for `R >= 1`. `M/(N ∩ M) = MN/N` has finite index in `Gamma`. Soficity passes to subgroups and up from subgroups of finite index. `a_R` depends only on the labelled ball, so it equals that of the free group. The label set is the same for all `R`, so "one common rule" makes sense, and the contradiction is right. Small simplification: `M` and `N` are normal, so `MN/N` is already normal in `Gamma`, and the last sentence in brackets is not needed.

**Theorem 4.** Compactness: automorphisms of `B_(rho+1)(1)` that fix 1 and move a neighbour restrict to such automorphisms of `B_rho(1)`; the sets are finite, so there is a limit. Correct. If `S` is not symmetric, a neighbour `w'` with `h_w(w')` not in `S` gets its label from the other end, which is also `rho`-deceived because both ends are within `R` of `v`. If `s` and its inverse are both in `S`, or `s` has order 2, then both edges are drawn, as in the Cayley diagram. The balls of radius `R` in `H` and `H^+` have the same vertices. Both inequalities are right, and the constant shift `rho` does not change the rate.

**Examples.** Correct. I found no conflict with a known theorem.

## B. Open questions that are not open

**B1. Question 1: yes, the grandparent graph.** The setting does not ask for `X` to be unimodular (balanced). Take the 3-regular tree with a fixed end, so that each vertex has one parent and two children, and join each vertex also to its grandparent (V. Trofimov). This graph is homogeneous, simple, with 8 neighbours at each vertex.

- *The ball of radius 2 shows who is the grandparent.* A vertex and its parent have 3 common neighbours; a vertex and its grandparent have 1. So tree edges are recognised. Among the three tree neighbours `u` of `v`, the parent is the only one that has another tree neighbour not joined to `v` (the sibling of `v`).
- *Upper bound.* Let `R >= 2` and let `v` be `(R+1)`-deceived. Its 4 grandchildren are neighbours of `v`, so they are `R`-deceived. Each of them sees in its ball of radius 2 that `v` is its grandparent, so different `v` have different grandchildren. Hence `4 |V_(R+1)| <= |V_R|` and `a_R <= 4^(2-R)`.
- *Growth.* One step moves at most 2 in the tree. So a vertex of `B_R` is reached by `a` levels up and `b` down with `a + b <= 2R`, and `|B_R| <= sum over a of 2^(2R-a+1) <= 4 * 4^R`.

So `log 4 <= delta(X) <= v(X) <= log 4`. For unimodular `X`, for example Cayley graphs, I see no easy answer. The question should be asked for these.

**B2. Question 3: no; the rate of `X x X` is at most `delta(X)`.** A quick sign: with one step in one factor at a time, `v(X x X) = v(X)`, so `delta(X x X) <= v(X)`. For the graph in B1 this is already less than `2 delta(X)`. In general, for homogeneous `X`, `Y`:

    delta(X x Y) <= max(delta(X), delta(Y)).

*Proof.* Take finite `H`, `H'` whose shares of `R`-deceived vertices are at least `a_R/2` and `a'_R/2`. Let `V_i`, `V'_i` be their sets of `i`-deceived vertices. In `H x H'` keep only `K`, the union of `V_i x V'_(R-i)` for `0 <= i <= R`. Let `(v,w)` be in `V_R x V'_R` and `d(v,x) + d(w,y) <= R`. By the claim in the proof of Theorem 1, `x` is in `V_(R-d(v,x))` and `y` in `V'_(R-d(w,y))`, and the two indices add up to at least `R`. So `(x,y)` is in `K`. The whole ball is kept, and `(v,w)` is `R`-deceived in `K`. Therefore

    a_R(X x Y) >= a_R a'_R / (4 * sum over i of a_i a'_(R-i)).

Now `a_R a'_R >= e^(-(delta + delta')R)`, and the sum is at most `e^(-(min(delta,delta') - o(1))R)`. ∎

With labels there is equality: if one keeps only the edges with labels from `S`, an `R`-deceived vertex for `(Gamma x Delta, S ⊔ T)` is `R`-deceived for `(Gamma,S)`. So `delta(Gamma x Delta, S ⊔ T) = max(delta(Gamma,S), delta(Delta,T))`. Without labels, equality needs that the factors can be recognised locally; I expect this from unique prime factorisation but did not check it, and it is not needed for the answer "no".

*The sum does appear if one step may move in both factors at once.* Let the generators be all pairs `(s,t)` other than `(1,1)`, with `s` in `S`, its inverses and 1, and `t` likewise. The balls are then `B_R x B_R`. Let `N` be the set of vertices that are `R`-deceived for `(Delta,T)` when only `T`-edges are kept. If `v` is `(R+1)`-deceived, then all vertices within `R` steps of `v` along `S`-edges are in `N`. (The `+1` is needed so that no unseen `T`-edge leaves the ball.) Hence at most `a_R(Gamma,S) |N|` vertices are `(R+1)`-deceived, and

    a_R(Gamma,S) a_R(Delta,T) <= a_R(both at once),   a_(R+1)(both at once) <= a_R(Gamma,S) a_R(Delta,T).

So this rate is exactly `delta(Gamma,S) + delta(Delta,T)`. I propose to replace question 3 by these two statements as a Theorem 5.

**B3. Question 2** seems open in general. It is easy for groups `Gamma x Delta` with `Delta` sofic of exponential growth: by B2 the rate stays `delta(Gamma,S)` while `T` is replaced by larger and larger balls of `Delta`, whose growth rate tends to infinity. This is worth one sentence.

## C. Sentences to change

**C1. Student page, "since 2026 for networks in which all places look alike". False.** The grandparent graph is an old homogeneous network that is no limit of finite ones, because it is not unimodular. Also, a group that is not sofic gives at once only a network with labelled streets; without labels one needs Corollary 3 of the page on rigid graphs. Proposal: "For networks that are out of balance, such as the grandparent graph, this is old and easy: every place has four grandchildren but only one grandparent, and no finite network can do that at most of its places. For balanced (unimodular) random networks it is known since 2024 (...), and for balanced networks in which all places look alike since 2026, because there are groups that are not sofic."

**C2. Statement page, plain words: "every further step of looking reduces the chance of being deceived by a constant factor". False as written.** By Theorem 3 there are worlds where the first `R` steps give nothing. Proposal: "there is a distance `r` such that every `r` further steps reduce the chance of being deceived at least by a constant factor". On the student page "is multiplied by a fixed `q < 1`" should be "is multiplied by at most a fixed `q < 1`".

**C3. Statement page, question 1: "a ball cut out of `X`, whose centre is the only deceived place". False in general.** If `X` has twins (two vertices with the same ball of radius 1, as in the line with every vertex doubled and joined to its double), both twins in the centre are deceived. Proposal: "a ball cut out of `X`, of which we only use that its centre is deceived".

**C4. Student page: "In most infinite worlds you have no chance." Misleading.** The page `typical-infinite-networks-have-no-finite-models` says that a typical infinite random network is not a limit, which is the opposite of "most". Proposal: "In all the familiar infinite worlds you have no chance."

**C5. "Cut out" (student page and picture).** A student can read this as "remove". Proposal: "Keep only the places that are deceived at distance `R`, with the streets between them, and remove the rest." In the picture: "Keep only the places that are deceived up to some distance."

**C6. Student page, "Who can use it".**
- Distributed algorithms: "decides" should be "decides, at a random place and with an error as small as one likes". Say that the places have no names other than random ones, and do not know the size of the network.
- Property testing: add "a test that accepts `X`" and "exponentially small in the distance". A test that never says "this is `X`" cannot be fooled.
- Simulation: "this share goes to 0" needs "as `R` grows".

**C7. Smaller points.**
- Student page: `a_R` is a supremum, not "the largest share"; "the largest share that finite networks can reach or come close to".
- Both pages: say once that the finite network is the worst case, chosen against the rule. For one known finite network a rule can do better than a coin, also if `X` is a limit.
- Statement page, examples: "amenable" should be "amenable (it has finite pieces with small boundary)". The grandparent graph has an amenable symmetry group and `delta > 0`.
- Statement page, `distinct_from` and "What was known": the face theorem covers only unimodular `X`.
- Title of Theorem 4: "without fixed points" should be "without symmetries that fix a point".
- Student page, open questions 1 and 2: change as in B1 and B2.

The picture agrees with the theorem: nested parts, bounds `q`, `q^2`, `q^3`, and the lines point to the right parts.

## D. Weakest point

The mathematics of Theorems 1 to 4 is short and safe. The weakest part is what is said around it: the setting admits networks that are not unimodular, and the author did not look at them. They answer question 1 and make C1 false.

A second caution: "one has to look about `log(1/eps)/delta` far" holds for a fixed `X` as `eps -> 0`. The lower bound is uniform, the upper bound is not. A sketch that I did not write out fully suggests that in Theorem 3 even `delta(Gamma',S') = delta(Gamma,S)`, because `Gamma'` maps onto `Gamma` with a finite kernel. Then worlds with one and the same `delta` can stay silent up to any given distance.

---

**Note by the prover (ga-uses), added after the review. The text above is unchanged.** The verdict is for Theorems 1 to 4. All points of parts B, C and D were accepted and the pages were changed. The results in B1 and B2 are now Theorems 6 and 5, with credit to the referee; the prover checked the referee's proofs by hand and wrote them out on the page of the proof. The old open question 3 is gone, and question 1 is asked only for unimodular networks. The last remark in D, that `delta` may be the same for `Gamma'` and `Gamma`, was not checked and is not used. Nobody has read the changed pages after the review.

---

# Second report: the section "The same rate with permutations" and the texts for algorithms

VERDICT: correct
REVIEWER: ref-uses-4
PROVER: ga-uses

Read: the section "The same rate with permutations" (nothing else on the proof page), the claim page, the definition of `a(r)` in `finite-worlds-fool-nearly-all-or-exponentially-few`, and the top of the traveller page. All by hand. No error found. The changes below are wording.

### 1. The same rate with permutations

**Left and right.** `g -> g^(-1)` carries the diagram with edges `g -> sg` to the one with edges `g -> gs`, with all arrows reversed. Reversing the arrows of all finite networks keeps all shares. Correct.

**a(R+1) <= a_R.** The map `u x -> u`, `|u| <= R`, is well defined and injective because `x` is right, and it is onto `B_R`. The ball around `x` is exactly `{u x}`, since each `s` is a permutation. An edge `s` from `u x` to `w x` means `s u x = w x`; here `|su| <= R+1`, so this is the same as `su = w`. This covers edges between two vertices at distance exactly `R`; it is the reason for `R+1`. Each label is treated alone, so loops (`s = 1`), a generator listed twice, `s` together with `s^(-1)`, and `s` of order 2 do no harm.

**a_(R+1) <= a(R).** The kept edges `s` form a bijection between two sets of equal finite size, so it extends to a permutation; a loop is a fixed point. If `v` is `(R+1)`-deceived and `p` is at distance `<= R`, all edges at `p` lie in the induced ball of radius `R+1`, so exactly one edge `s` starts and one ends at `p`. An edge between two such vertices is therefore kept. Edges from distance `R` to `R+1` may be lost, but no walk of at most `R` steps uses them. So `u v = w v` exactly if `u = w`, for `|u|, |w| <= R`.

**Rate.** `a(R+1) <= a_R <= a(R-1)` for `R >= 1`, all terms are positive and both limits exist, so the limits of `-(1/R) log` agree. Correct.

**Two sentences to change.**

1. Claim page, "Networks with labels". The Setting says "simple graph". A world can have loops and several edges between two vertices, and so can a Cayley diagram (`s` and `s^(-1)` both in `S`, or `s` of order 2, or `1` in `S`). Add: "Loops, and several edges between the same two vertices, are allowed here."
2. Proof, "A walk of at most `R` steps from `v` stays at such vertices". It should say why the walk never uses an arrow that was added in the extension. Better: "Before each step of a walk of at most `R` steps from `v` the distance from `v` is at most `R-1`. So the edge that the step needs, forwards or backwards, joins two such vertices and was kept, and the permutation follows it. Hence the walk is the same as in the Cayley diagram."

### 2. The two texts for algorithms

**"For algorithms" (claim page): true.** "Always right in `X`" is `alpha = 0`. Theorem 2 then gives `beta >= a_R`, which is a probability at a random vertex. The text speaks of a share of places, which is slightly more, and also true: with `alpha = 0` the rule says "infinite" with probability 1 at each `R`-deceived vertex, so with probability 1 at all of them together. "As close as one likes" is needed, since `a_R` is a supremum. `a_R >= e^(-delta R)`, the case `delta = 0` and the share 1 agree with Theorem 1.

Not clear enough for the intended reader:

- `X` is not introduced: it is fixed, known to the rule, and all its places look alike.
- "never fails at a larger share" comes right after `e^(-delta R)`. Read as "larger than `e^(-delta R)`" it does not follow; `a_R` is meant.
- "So `delta` is the rate" does not follow from `a_R >= e^(-delta R)` alone; the limit has to be named.
- In the LOCAL model `R` rounds do not show the edges between two vertices at distance exactly `R`; here they are seen. The lower bound holds for `R` rounds, the simplest rule needs `R+1`, and `delta` is the same.

Proposed text: "**For algorithms.** Let `X` be a fixed infinite network in which all places look alike. A local rule, with random bits if it likes, sees at each place the ball of radius `R` (with the edges between places at distance `R`, but no identifiers and not the size of the network) and says "this is `X`" or "this is a finite network". If it is always right in `X`, then there are finite networks in which it fails at at least the share `a_R` of the places, or as close to this share as one likes. The simplest rule, "say `X` exactly if everything looks as in `X`", is always right in `X` and fails in no finite network at more than the share `a_R`. We have `a_R >= e^(-delta R)`, and `-(1/R) log a_R` tends to `delta`, a number that belongs to `X`. So `delta` is the exponential rate at which the unavoidable error falls with the distance. It is 0 exactly if `X` is a limit of finite networks, and then `a_R = 1` for every `R`."

**"For algorithms, in one sentence" (traveller page): true, but it does not say what the rule decides**, and the share does not fall at all if `X` is a limit of finite networks. Proposed: "*For algorithms, in one sentence:* if a local rule with random bits has to decide at each place whether the network is finite or is one fixed infinite network `X`, and is always right in `X`, then in some finite networks it fails at at least a certain share of the places (or as close to it as one likes), and this page is about whether, and how fast, this share falls when the rule may look farther."

**Note by the prover (ga-uses).** The report is unchanged, only its headings are one level lower. All proposals were adopted.
