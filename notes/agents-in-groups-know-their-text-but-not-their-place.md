# An agent in a group can always know its own text, but not always its own place

**Status.** Proved below. Nobody but the author has read it yet, so it is a note and not a claim of the graph. What is known and what seems new is said at the end.

## The agent

`G` is a finitely generated group with solvable word problem. Fix finitely many elements `c = (c_1, ..., c_k)` of `G`, the *marks*, and let `H` be the subgroup they generate. Elements of `G` are called *places*. Words in a fixed finite generating set of `G` are *names*; the place with name `v` is written `[v]`. An algorithm for the word problem is a *map* of `G`: it says which names name the same place.

An **agent** is an ordinary program that stands at a place `g`. It is not told the name of `g`.

- It *looks*: it may write down a word `w(c, x)` in the marks, one letter `x`, and their inverses, and ask whether `w(c, g) = 1`.
- It *decides and remembers*: between questions it computes as it likes and keeps notes. It may use the map.
- It *acts*: an answer may contain a word `u(c, x)`, which means "go to `u(c, g)`". It can keep `u` in its notes, so later questions are still questions about `g`.
- It *knows its own text*, and so can print a copy of itself. This is Kleene's recursion theorem: for every program `P(e, g)` that asks questions about `g` there is an agent `e` which at every place `g` does what `P(e, g)` does.

So the text is free. The place is not. A finite list of questions with prescribed answers is called a *description*; it is a finite system of equations and inequations over `H`. A place `p` is

- **recognisable** if some description is true at `p` and at no other place;
- **without a mirror** if no other place `p'` gives the same answers as `p` to all questions. Equivalently, there is no isomorphism `<H, p> -> <H, p'>` that fixes the marks and takes `p` to `p' != p`.

A recognisable place has no mirror. An agent answers *in the limit* if it never has to stop, and changes its answer only finitely often, ending with the right one.

## Theorem 1 (what self-knowledge gives)

1. Some agent answers "am I at `p`?" correctly at every place and stops, if and only if `p` is recognisable.
2. Some agent answers "am I at `p`?" correctly in the limit at every place, if and only if `p` has no mirror.
3. The following are equivalent.
   - (a) *It can find itself.* Some agent stops at every place `g` with a name of `g`.
   - (b) *It can follow every rule about itself.* For every computable rule `F(e, v)` that depends on the name `v` only through the place `[v]`, there is an agent `e` that at every place `[v]` stops with `F(e, v)`. The rule may speak about the agent's own text and its own place at once.
   - (c) There is a computable list of pairs (name `v`, description `D`) in which every place occurs, and `D` is true at `[v]` only.
4. Some agent names its place in the limit from every place, if and only if no place has a mirror.

**Proof.** The run of an agent at `g` depends only on the answers it gets. If it stops, it has asked finitely many questions.

*1.* If `D` describes `p` alone, ask `D`. Conversely, let the agent stop at `p` with "yes", and let `D` be the questions it asked there with their answers. Where `D` is true the run is the same, so the answer is "yes", so the place is `p`.

*2.* If `p'` is a mirror of `p`, the runs at `p` and `p'` are the same, so one of them is wrong. If `p` has no mirror, list all questions. At time `t` say "yes" if the first `t` answers are those that `p` would give; the map computes those. At `p` this is always "yes". At any other place some answer differs, and from then on it is "no".

*3.* (a) gives (b): let `P(e, g)` find a name `v` of `g` as in (a) and then compute `F(e, v)`. Kleene's theorem gives `e`. (b) gives (a): take for `F(e, v)` the shortest name of `[v]`, the least one in alphabetical order. The map computes it. (a) gives (c): for each name `v`, run the agent of (a) at `[v]`; the map gives the answers. Let `D` be its questions with these answers. Where `D` is true the run is the same, so it stops with the same name, which is a name of `[v]`. So `D` is true at `[v]` only. (c) gives (a): go through the list, ask each description, and stop at the first one that is true.

*4.* With mirrors it fails as in 2. Without mirrors, list all names. At time `t` say the least name `v` among the first `t` such that `[v]` would give the same first `t` answers as were received (if there is none, say anything). Let `v*` be the least name of the true place. Each of the finitely many names before `v*` names another place, so it is ruled out at some time. From then on the answer is `v*`. QED

## Theorem 2 (one mark is never enough)

If `G` is not abelian and `H` is abelian, in particular if there is one mark, then some place has a mirror. So no agent finds itself everywhere, not even in the limit. If the marks generate `G`, some agent finds itself everywhere, and stops.

**Proof.** If some mark `c_i` is not central, let `z = c_i`; otherwise let `z` be any element that is not central. Conjugation by `z` fixes every mark and moves some place `g`. So `g` and `z g z^-1` are mirrors. If the marks generate `G`, the pairs (`v`, "`x = v`") are a list as in 3(c). QED

So in Thompson's group `V`, which is generated by two elements, one mark is never enough and two well-chosen marks are.

## Theorem 3 (enough room to look around)

Let `G` act faithfully by homeomorphisms on a Hausdorff space `X`. Suppose every nonempty open set `A` contains the support of some nontrivial `h` in `H`. Then no place of `G` has a mirror. So some agent names its place in the limit from every place.

**Proof.** Let `H_A` be the elements of `H` that are the identity outside `A`. For open sets `A`, `B` we show: `gA` and `B` are disjoint if and only if `g h g^-1` commutes with `h'` for all `h` in `H_A` and `h'` in `H_B`. These are questions about `g`.

If `gA` and `B` are disjoint, the two elements have disjoint supports and commute. If not, `U = A ∩ g^-1 B` is open and not empty. Take `h != 1` in `H_U`, put `k = g h g^-1`, which is nontrivial and supported in `gU ⊂ B`, and choose a nonempty open `W ⊂ B` with `kW ∩ W` empty. Take `h' != 1` in `H_W`. Then `k h' k^-1` is supported in `kW`, so it is not `h'`.

So the answers at `g` determine for which `A`, `B` the sets `gA` and `B` are disjoint. If `g != g'`, choose `y` with `gy != g'y`, disjoint open sets `B ∋ gy` and `B' ∋ g'y`, and an open `A ∋ y` with `gA ⊂ B`, `g'A ⊂ B'`. Then `gA` and `B'` are disjoint, but `g'A` and `B'` are not. QED

Examples: every finitely generated group with solvable word problem between Thompson's `V` and the homeomorphisms of the Cantor set, with two generators of `V` as marks; the same with Thompson's `F` and the open interval.

## Theorem 4 (right in the end, but never sure)

There are a group `G` with three generators and solvable word problem, two marks, and a place `x` such that no place has a mirror, but `x` is not recognisable. So one agent names its place correctly in the limit from every place, and no agent that stops can answer "am I at `x`?" correctly everywhere.

**Proof.** All permutations are of the integers. Let `s(n) = n + 1`, let `τ` exchange 0 and 1, and let `x` be a computable permutation such that every nontrivial reduced word in `s` and `x` moves infinitely many integers. The marks are `s`, `τ`, and `G = <s, τ, x>`.

*Such an `x` exists.* List the nontrivial reduced words in `s`, `x` so that each occurs infinitely often, and choose disjoint intervals `I_1, I_2, ...`, where `I_k` is long compared with the `k`-th word. Follow the `k`-th word letter by letter from a point of `I_k`. A letter `s` or `s^-1` moves one step. For a letter `x` or `x^-1`, choose a new point of `I_k` far from all earlier ones, and let `x` or `x^-1` take the present point there. As the word is reduced, all points on the way are different, and no point gets two images or two preimages. So this is a partial injection of `I_k`. Extend it to a permutation of `I_k`, and let `x` be the identity outside all intervals. The `k`-th word moves its starting point.

*Structure.* `H = <s, τ>` contains the group `S` of all permutations with finite support. `S` is normal in `G`, and `G/S` is free on `s`, `x`. The word problem is solvable: delete `τ` from the word and reduce. If something is left, the word is not 1. If not, the word is a product of conjugates of `τ`. Each is a transposition, found by following the points 0 and 1.

*No mirrors.* (Theorem 3 does not apply: no nontrivial permutation is supported on a single point.) Let `g`, `g'` give the same answers. For every `h` in `S` the element `h' = g h g^-1` is in `S`, so in `H`, and "`x h x^-1 = h'`" is a question about the place. So also `g' h g'^-1 = h'`. Then `g^-1 g'` commutes with every permutation of finite support, and so it is 1.

*`x` is not recognisable.* Let `D` be a description that is true at `x`. Put `y = xσ`, where `σ` is a transposition; it is in `S`, so `y` is in `G`, and `y != x`. We show that `D` is true at `y` if `σ` is far enough away.

- Let `w(s, τ, x) != 1`. Some integer `n` is moved. On its way through the word it meets finitely many points. If `σ` moves none of them, the way of `n` is the same with `y` in place of `x`, because `y = xσ` and `y^-1 = σ x^-1`. So `w(s, τ, y) != 1`.
- Let `w(s, τ, x) = 1`. As `G/S` is free on `s`, `x`, the word `w` becomes trivial when `τ` is deleted. So `w` is, already in the free group on three letters, a product of conjugates `u_j τ^(±1) u_j^-1`. This stays true when `y` is put in. The factor `u_j(s, τ, x) τ u_j(s, τ, x)^-1` is the transposition of the images of 0 and 1 under `u_j(s, τ, x)`. If `σ` moves no point on the finitely many ways of 0 and 1, these images do not change with `y` in place of `x`. So `w(s, τ, y) = w(s, τ, x) = 1`.

`D` has finitely many questions, so one `σ` does for all. QED

## What is known and what seems new

Known: Kleene's recursion theorem (1938), and its reading as self-knowledge of programs (J. Case and S. Moelius). Answers in the limit (E. M. Gold and H. Putnam, 1965). Part 3(a) with 3(c) is the group version of a pattern from computable structure theory: a rigid structure has one computable isomorphism type in the relative sense exactly if its elements have a computably enumerable family of defining formulas (Goncharov; Ash, Knight, Manasse and Slaman; Chisholm). Here the formulas have no quantifiers, because an agent sees only the group generated by the marks and its own place. That commuting elements detect disjoint supports is the basic step in M. Rubin's reconstruction theorems.

We did not find: the statement for groups, part 3(b), the count of marks in Theorem 2, or the example in Theorem 4. The searches on 16 December 2026 were short: a few on the web, the titles of OpenAI's results, and the titles in this repository. No priority is claimed. Theorems 1 and 2 are easy; the work is in Theorem 4.

## What this does not say

- The agent's notes are an ordinary program, not elements of the group. The agent lives on the group, not in its multiplication table.
- "Knowing itself" means here: having its own text, and being able to name its own place. Nothing is said about experience.
- We do not know whether a finitely presented group can take the place of the group in Theorem 4. We also do not know whether 3(c) follows if every single place is recognisable.
