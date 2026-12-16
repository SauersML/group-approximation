# A group in which no finite generating set has bounded retreat depth

Walk in a finitely generated group, one generator at a time, and measure how far you are from the start. In some groups there are places from which you cannot get away for good without first walking back a long way. How far you have to go back is the *retreat depth* of the place. It depends on the generators, and in the known examples a better choice of generators made it bounded or left the question open. Brieussel and Gournay asked in 2016 whether there is a group in which no choice helps. There is one. This package describes such a group and proves it in Lean, with nothing assumed.

## What this builds on

* **The question** is by Jérémie Brieussel and Antoine Gournay (2016). We use their definition of the retreat depth.
* **Dead ends.** Elements that have no longer neighbour were defined by O. V. Bogopol'skii (1997). The retreat depth was introduced by A. D. Warshall (2011), and the similar *strong depth* by J. Lehnert (2009); we take this from B. Gapinski, M. Horak and T. Weber (*Involve* 9, 2016). Many people studied how deep dead ends can be, among them S. Cleary, J. Taback, T. R. Riley, J. Lehnert and A. D. Warshall.
* **The dependence on generators.** Riley and Warshall (2006) found a group with unbounded usual depth for one generating set and no dead ends for another. Warshall (arXiv:0808.2789, 2008) showed this for the retreat depth. Warshall (*Israel J. Math.* 185, 2011) found that the Heisenberg group has unbounded usual depth for all finite generating sets. This is the nearest earlier result. The retreat depth is at most 2 in that example, according to Brieussel and Gournay.
* **Step 1, lamps.** A walker who switches lamps in a group is the classical source of deep dead ends (Cleary and Taback, 2005). Brieussel and Gournay named lamps on a tree as a likely candidate. Our group is made of lamps on a tree too, but some sets of lamps are declared equal.
* **Step 2, functions that satisfy the relations.** To study a module over a group ring by the functions that satisfy its relations is standard in algebraic dynamics; see K. Schmidt, *Dynamical systems of algebraic origin* (1995). Long relators whose ends have little in common are the idea of small cancellation theory (V. A. Tartakovskii, M. Greendlinger, R. C. Lyndon and others). Our recursion is a simple relative of it.
* **Step 3, arbitrary generators of a free group.** That short ways in a tree stay close to the straight line, for all generating sets, is the simplest case of the stability of quasi-geodesics (M. Gromov and others).
* **Lean 4 and Mathlib,** with the work of all their contributors. The Cayley graph is Mathlib's.

We opened the paper of Brieussel and Gournay and the one of Gapinski, Horak and Weber. The other works are cited after these two or from general knowledge. We claim no approval by anybody cited here.

## The question

J. Brieussel, A. Gournay, *Connectedness of spheres in Cayley graphs*, arXiv:1606.02506v1 (June 2016), Section 9, Question 9.2; the paper appeared in *Algebra and Discrete Mathematics* 26 (2018):

> Is there a group which never has connected spheres? never has bounded retreat depth?

**Only the second half is meant here.** Nothing is said about connected spheres. "Never" means "for no generating set": the sentence before the question asks "whether one can always choose a generating set with bounded retreat depth and connected spheres".

On 16 December 2026 we searched the web, DataCite and lists of titles of recent machine-made proofs. No earlier answer was found.

## The statement

[`NeverBoundedRetreatDepth/Challenge.lean`](NeverBoundedRetreatDepth/Challenge.lean) uses only Mathlib and the definitions in that file.

* `wordLength S g` is the distance from `1` to `g` in the Cayley graph of `S`.
* `ball S n` is the set of all `g` of length at most `n`. It is empty if `n` is negative.
* `InInfiniteComponent S A g`: the element `g` lies in the part `A` of the Cayley graph, and its component in `A` is infinite.
* `retreatDepth S g` is the least `d ≥ 0` such that `g` lies in an infinite component of the complement of `B(|g| - d - 1)`.
* `HasBoundedRetreatDepth S`: there is a bound for `retreatDepth S g` that holds for all `g`.
* `main_result`: there is an infinite finitely generated group such that `HasBoundedRetreatDepth S` is false for each finite generating set `S`.

Points to know:

* The supremum is taken over all elements, as in the paper. Taking dead ends only gives the same.
* The group is not claimed to be finitely presented. The question does not ask for this, nor for a group with one end.

## The proof

`F` is the free group on two letters. A *state* is a pair `(A, w)` of a finite set `A` of lamps, which are elements of `F`, and a position `w` in `F`.

1. **The group.** For each finite set `Y` of states and each state `(A, w)` in `Y` choose a point `p(A, w)` of `F` far behind `w`: the word `w` is followed by `c^{±1} b^q c b^{E-2q} c b^q`, where the numbers `q` are all different. Declare all the sets `A + {p(A, w)}`, for `(A, w)` in `Y`, to be equal, and also their translates. The group `G` consists of the sets of lamps up to these relations, together with a walker on `F`. It is generated by three elements: one lamp and the two letters.
2. **The relations do not collapse.** For each `Y` there is a function `F → ℤ/2` that satisfies all relations and has the value 1 on the common element `x` of `Y`. It is found by recursion on the length of words: in each relation at most one term is not determined by shorter ones. The function vanishes at all points that cannot be reached from the points `p(A, w)` by certain steps, which never lead much closer to the start.
3. **All generating sets.** Let `S` be a finite generating set of `G`, and let `N` be the word length on `F` for the image of `S`. Only two things are known about `N`: it is comparable to the usual length, and along a word it is additive up to a constant. This is enough to show that every set of lamps that represents `x` has a lamp `h` for which `N(h)` is at least `N(p(A, w))` up to a constant. So the length of `x` is at least `2 N(p)` up to a constant.
4. **The way out is short.** Let `R` be large, and let `Y` be the set of all states with `N(w) = R` that a walker can be in when they reach the distance `R` for the first time. Start at `x` and walk away. At the first moment with `N(w) = R` some lamps `A` have been changed. By the relation for the state with these lamps, the element is now a single lamp at `p` behind `w`, up to the lamps that are switched on a shortest way to `w`. Its length is at most `R + 2 N(w⁻¹ p)`, which is `2 N(p) - R` up to a constant.

So every way from `x` to infinity passes through an element that is shorter than `x` by `R` minus a constant. The constant depends on `S` only, and `R` is arbitrary. So the retreat depth is unbounded for `S`.

The files are `WordLength.lean` (words and walks), `Tree.lean` and `Words.lean` (words in `F`), `Config.lean` (step 2), `Metric.lean` (step 3), `Lamps.lean` (the group) and `Main.lean` (steps 3 and 4).

## Checking it

The package uses Lean and Mathlib 4.37.0. `comparator-never-bounded-retreat-depth.json` names the compared theorem. The workflow `Palomar package` builds the package, prints the axioms of the compared theorem (only `propext`, `Classical.choice` and `Quot.sound` are allowed) and, when the commit message asks for it, runs the complete Palomar preflight. `NeverBoundedRetreatDepth/ModelTests.lean` tries every definition on known examples and is not part of the statement.

## How it was made

AI agents, directed by Sauers, found the argument and wrote the Lean proof and all text. The AI systems used are not named here. No human expert has reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
