# An aperiodic random walk on a group without the strong ratio limit property

**In short.** Adam Dor-On wrote in 2021 that it is unknown whether aperiodic random walks on groups
automatically have the strong ratio limit property. They do not: this package proves in Lean 4 that
there is a counterexample in which one of the ratios swings by a factor of at least 2 for ever, even for a
symmetric walk with finitely many kinds of steps that may also stand still. Nothing is assumed from the literature. For graphs and surfaces such a failure was known; we
found no earlier answer for groups. No human expert has reviewed this work.

**State on 16 December 2026: the complete proof compiles under Lean and Mathlib 4.32.0; those files are in
[group-approximation](https://github.com/SauersML/group-approximation/tree/ed083c917bfc44bb4cd40e6332f9dc574f02b125/GroupApproximation/RandomWalk/RatioLimit).
This package, for 4.37.0, has not been compiled yet.**

Take `n` random steps on a group and compare the chance to stand at `x` with the chance to stand at
`z`. If the walk has the strong ratio limit property, then this ratio settles down as `n` grows, for
all `x` and `z`. In the example it does not: for some `x`, with `z` the starting point, and some number
`a > 0` the ratio is less than `a` for infinitely many `n` and greater than `2a` for infinitely many `n`. The group is a free product of two groups, so the walker at
home has two doors. Suppose that the walker comes home at time `n`. For infinitely many `n` the chance
that this was through the first door is less than three tenths, and for infinitely many other `n` the
chance that it was through the second door is less than three tenths.

## What this builds on

* **The question** is Adam Dor-On's (2021). It was printed again by Dor-On, Matthieu Dussaule and Ilya Gekhtman
  (2023) and by Dor-On, Gekhtman and Pavel Prudnikov (2026). The definitions in the Lean statement are those of
  Dor-On's paper. The strong ratio limit property itself is older. According to E. A. van Doorn (arXiv:1801.00506) it
  was introduced for Markov chains by S. Orey (1961) and W. E. Pruitt (1965); according to Dor-On it was first proved
  for integer lattices by K. L. Chung and P. Erdős (1951) and by H. Kesten (1963).
* **Two halves that take turns** in being the better place for a return, so that a ratio never settles: Gady Kozma
  (2014), for graphs with weights. He also describes an older example of F. J. Dyson (1960). Our proof follows this
  idea, with the two factors of a free product as the halves.
* **The recursion for a walk on a free product** (step 3 below) is of the kind that D. I. Cartwright and P. M. Soardi,
  W. Woess, D. Voiculescu and J. C. McLaughlin introduced independently of each other around 1986 (so L. Gilch,
  arXiv:0708.3763). We use it for finite sums only.
* **Large and small return probabilities** (step 1). By a theorem of H. Kesten (1959), the return probabilities of a
  symmetric walk that can reach the whole group decay exponentially exactly if the group is not amenable. We prove
  only the two cases that we need: one with almost invariant functions, the other with the ping-pong argument, which
  goes back to F. Klein (1883).
* **Limits of groups** (steps 2 and 4): normal subgroups of a free group as the points of a compact space, after
  C. Chabauty (1950), M. Gromov (1981) and R. I. Grigorchuk (1984). The theorem of R. Baire (1899) has been used in
  this space before, for example by D. Osin (2021).
* **Lean 4 and Mathlib,** with the work of all their contributors, in particular free products and their reduced
  words, and the theorem of Baire.

The works, where they are not named in full elsewhere in this text:

* S. Orey, *Strong ratio limit property*, Bull. Amer. Math. Soc. 67 (1961), 571-574. [not read]
* W. E. Pruitt, *Strong ratio limit property for R-recurrent Markov chains*, Proc. Amer. Math. Soc. 16 (1965),
  196-200. [not read]
* K. L. Chung and P. Erdős, *Probability limit theorems assuming only the first moment. I*, Mem. Amer. Math. Soc. 6
  (1951). [not read]
* H. Kesten, *Ratio theorems for random walks. II*, J. Analyse Math. 11 (1963), 323-379. [not read]
* H. Kesten, *Full Banach mean values on countable groups*, Math. Scand. 7 (1959), 146-156. [not read] He announces this
  theorem at the end of *Symmetric random walks on groups*, Trans. Amer. Math. Soc. 92 (1959), 336-354.
* D. I. Cartwright and P. M. Soardi, *Random walks on free products, quotients and amalgams*, Nagoya Math. J. 102
  (1986), 163-180. [not read]
* W. Woess, *Nearest neighbour random walks on free products of discrete groups*, Boll. Un. Mat. Ital. (6) 5-B (1986),
  961-982. [not read]
* D. Voiculescu, *Addition of certain non-commuting random variables*, J. Funct. Anal. 66 (1986), 323-346. [not read]
* J. C. McLaughlin, *Random walks and convolution operators on free products*, thesis, New York University. [not read] The year
  is given as 1986 by some and as 1988 by others.
* F. Klein, *Neue Beiträge zur Riemann'schen Functionentheorie*, Math. Ann. 21 (1883), 141-218. [not read] Credited after
  R. D. Canary, arXiv:2510.21334.
* C. Chabauty, *Limite d'ensembles et géométrie des nombres*, Bull. Soc. Math. France 78 (1950), 143-151. [not read]
  Credited after Y. Stalder, arXiv:0803.2592.
* M. Gromov, *Groups of polynomial growth and expanding maps*, Publ. Math. IHÉS 53 (1981), 53-78. [not read]
  Credited after Y. de Cornulier, L. Guyot and W. Pitsch, arXiv:math/0511714.
* R. I. Grigorchuk, *Degrees of growth of finitely generated groups, and the theory of invariant means*, Izv. Akad. Nauk
  SSSR Ser. Mat. 48 (1984), 939-985; in English in Math. USSR-Izv. 25 (1985), 259-300. [not read]
* R. Baire, *Sur les fonctions de variables réelles*, Ann. Mat. Pura Appl. (3) 3 (1899), 1-123. [not read]
* D. Osin, *A topological zero-one law and elementary equivalence of finitely generated groups*, Ann. Pure Appl. Logic
  172 (2021), 102915; arXiv:2004.07479.

[not read] means: not read by us; the credit rests on what later papers say. AI agents compared authors, titles, years and
pages with Crossref, arXiv or printed reference lists on 16 December 2026. The other works were looked at only in the
places that matter here. We claim no approval by anybody cited here.

## The question

Adam Dor-On, *Toeplitz quotient C\*-algebras and ratio limits for random walks*, Documenta Mathematica 26
(2021), arXiv:2104.11565v2, Section 1, page 2:

> In general, it is unknown whether or not aperiodic random walks automatically satisfy SRLP.

This is a remark in the text, not a numbered question. SRLP is the strong ratio limit property: for all
`x, y, z` in the group the limit of `P^(m)_{x,y} / P^(m)_{z,y}` for `m → ∞` exists. Two later papers print
the question again:

* A. Dor-On, M. Dussaule, I. Gekhtman, arXiv:2303.10769v4, page 3: "It is not known whether these limits
  exist in general".
* A. Dor-On, I. Gekhtman, P. Prudnikov, arXiv:2603.05967v2, page 15: "In general, we do not know if this
  limit exists".

**Where the property was known.** The walk in this package is symmetric and aperiodic, so by the first of these
results its group is not amenable.

* Symmetric aperiodic walks on amenable groups have it: A. Avez, *Limite de quotients pour des marches aléatoires sur
  des groupes*, C. R. Acad. Sci. Paris Sér. A-B 276 (1973), A317-A320. [not read]
  Credited after Dougall and Sharp, Remark 1.4.
* Without symmetry, aperiodic walks on finitely generated amenable groups have it: R. Dougall and R. Sharp, Int. Math.
  Res. Not. 2024, 6209-6223, arXiv:2309.01766, Theorem 1.3.
* Symmetric aperiodic walks on hyperbolic groups have it: S. Gouëzel, *Local limit theorem for symmetric random walks in
  Gromov-hyperbolic groups*, J. Amer. Math. Soc. 27 (2014), 893-928. [not read]
  Credited after arXiv:2303.10769v4, page 3.
* So do walks on nilpotent groups and certain large classes of walks on relatively hyperbolic groups; both are named in
  arXiv:2303.10769v4, page 3.

**Which ratio fails.** What fails is the ratio of two places at the same time. The ratio of one place at
two consecutive times, `p_{n+1}(x) / p_n(x)`, converges for every irreducible aperiodic walk on a group
(P. Gerl, *Wahrscheinlichkeitsmaße auf diskreten Gruppen*, Arch. Math. 31 (1978), 611-619 [not read];
W. Woess, arXiv:2209.00319v2, Theorem 1, who credits it to Gerl).

**Nearest earlier work.** Outside of random walks on groups such a failure was known.

* F. J. Dyson, in K. L. Chung's book on Markov chains (1960, Part I, Section 10): an aperiodic recurrent
  Markov chain, not reversible. We know it only from Kozma's paper.
* G. Kozma, *A graph counterexample to Davies' conjecture*, Rev. Mat. Iberoam. 30 (2014), 1-12,
  arXiv:1111.4593: a connected graph with bounded weights and two vertices `x, y` for which
  `p(x,x;t) / p(y,y;t)` does not converge. Two halves, joined by one edge, take turns for ever in being
  the better place for a return. So this idea is his. On a group his ratio is always 1.
* B. Li, *A two-ended warped product manifold does not satisfy the strong ratio limit property*,
  arXiv:2611.39394 (November 2026): the same failure for the heat kernel of a complete surface with two
  ends.
* P. Wu and Q. Peng, *Oscillating convolution ratios on a torsion-free group*,
  doi:10.5281/zenodo.24746416 (2 December 2026): on a finitely generated torsion-free solvable group,
  powers of an element `b* b` of the real group algebra whose normalized coefficient at a central element
  has every point of `[-1, 1]` as a limit point, already along even powers. Two lazy walks overtake each
  other for ever, as here. Their element has negative coefficients, so it is not the step law of a random
  walk. It could not be one: their group is amenable, and there symmetric aperiodic walks have the property
  (Avez).

**Search for earlier answers.** We found no earlier answer for groups. Two different AI agents searched, both
on 16 December 2026. The first searched the web for "strong ratio limit property" and for "ratio limit" with
random walks on groups, and later papers that cite the three papers above. The second searched again and
named most of the earlier work listed above. Not opened: Chung's book and Gerl's paper of 1978. The papers of
P. Gerl and of Y. Guivarc'h on such theorems in Astérisque 74 (1980), 7-14 and 15-28, were only searched by a
program for a counterexample or an open question of this kind; none was found.

## The statement

[`RatioLimit/Challenge.lean`](RatioLimit/Challenge.lean) states the result using only Mathlib and the
definitions in that file. In words, `exists_swinging_quotient` says: there are a group `G` and a
function `μ : G → ℝ` such that

* `μ` is nonnegative, vanishes outside a finite set, has sum 1, and its support generates `G` as a
  semigroup;
* `μ(g⁻¹) = μ(g)` for all `g`, and `μ(1) > 0`;
* the random walk with the matrix `P_{x,y} = μ(x⁻¹y)` is aperiodic: for each `x`, only 1 divides all times
  `n ≥ 1` with `P^n_{x,x} > 0`;
* there are an `x` in `G` and a real number `a > 0` such that `P^m_{x,1} / P^m_{1,1} < a` for infinitely many
  `m` and `P^m_{x,1} / P^m_{1,1} > 2a` for infinitely many `m`.

So the lower limit of this quotient is at most `a` and its upper limit is at least `2a`.

`not_forall_aperiodic_strongRatioLimitProperty` draws the conclusion in the form of the question: it is not
true that every aperiodic random walk has the strong ratio limit property.

Differences from the printed text:

* **More than asked:** the walk is also symmetric, it stands still with positive probability, and there is a
  gap between the lower and the upper limit of one quotient.
* **Countable groups.** The paper asks for a countable group. This is not written in Lean, but it follows:
  `G` is generated by a finite set.
* **Aperiodic.** The paper takes the greatest common divisor of the lengths of all cycles in the graph of
  `P`. A cycle of length `n` through `x` exists exactly if `P^n_{x,x} > 0`, and all points of a random walk
  on a group look alike, so this is the same.
* **Division by zero** gives 0 in Lean. For an aperiodic walk `P^m_{z,y} > 0` for all large `m`, so this
  touches only finitely many `m`.
* **A limit is a real number** here. The limit infinity cannot occur: by the remark after Definition 3.1 of
  the paper, the quotients of an aperiodic walk stay between two positive constants for large `m`.

**What is not claimed.** The theorem says nothing else about the set of limit points of the quotients, and
not that 2 is the best factor. It does not treat walks in which all steps are
equally likely, and not the question of arXiv:2303.10769 whether the ratio-limit boundary depends on the
choice of an ultrafilter.

## The proof

**The groups.** `F` is the free group on `t, a, b`. A walk on a quotient `F/N` stands still with probability
one half and otherwise multiplies by one of the six elements `t, a, b` and their inverses, all equally
likely. Together with each such step it makes a step of a lazy walk on `ℤ⁶`. Let `B_n(N)` be the chance
that this walk on `F/N × ℤ⁶` is back at time `n`. The group of the theorem is the free product of
`F/N₀ × ℤ⁶` and `F/N₁ × ℤ⁶` for a suitable pair of normal subgroups `N₀, N₁`. In each step the walk on it
chooses the factor `i` with probability `α_i` and then makes a step of the walk on that factor. The
weights are chosen such that `α₀ : α₁` is the ratio of the expected numbers of returns `∑ B_n(N₀)` and
`∑ B_n(N₁)`.

1. **Two kinds of subgroups.** For `k = 0, 1, 2, …` think of a row of lamps at the integers, each with a
   state in `SL₂(ℤ)`. The homomorphism `φ_k` sends `t` to the shift, `a` to a lamp at place `0` in a state
   `S` of order 4, and `b` to a lamp at place `-k` in a state `V` of order 3 (`Lamp.lean`, `Family.lean`).
   * Call a normal subgroup `N` *nice* if each of its elements lies in the kernel of `φ_k` for all large
     `k`, and if for each `r` the conjugates of `a` and `b` by `1, t, …, t^(r-1)` generate a finite subgroup
     of `F/N`. Then the walk returns often: `∑ B_n(N) y^n` diverges for every `y > 1`. The reason is an
     almost invariant function, built from these finite subgroups (`Amenable.lean`).
   * If `N` lies in the kernel of some `φ_k`, then the walk returns seldom: there is `σ > 0` with
     `∑ n B_n(N) (1 + σ)^n ≤ 1/4`. After a shift by `k` both lamps stand at the same place, and there `S`
     and `V` play ping-pong, so the return probabilities on `F/N` decay exponentially (`PingPong.lean`).
     The factor `ℤ⁶` makes the sum small (`Lattice.lean`).
2. **Both kinds are dense.** Let `X` be the closure of the set of nice subgroups in the compact space of
   all normal subgroups of `F`. It is not empty: the words that are trivial under `φ_k` for all large `k`
   form a nice subgroup, because lamps at different places commute and `S` and `V` have finite order. If
   `N` is nice, then so is its intersection with the kernel of `φ_k` modulo `n`, since `SL₂(ℤ/n)` is finite. For `n → ∞` these
   intersections tend to `N ∩ ker φ_k`, and for `k → ∞` these tend to `N`. So the subgroups of the second
   kind are dense in `X` too (`Family.lean`, `Main.lean`).
3. **One door is used seldom.** Let `p_n` be the chance to be home at time `n`, and `s_i(n)` the chance to be
   home at time `n` with a last step in the factor `i`. If `N₀` is nice and `N₁` is of the second kind, then
   `s₁(n) < 3 p_n / 10` for infinitely many `n`. To see this, let `R` be the largest number at which
   `∑ p_n z^n` converges. A walk on a free product satisfies a recursion (`FreeProduct.lean`), and together
   with the choice of the weights it shows that at `R` the series of the factor 1 is evaluated at a point
   which is at most 1. A little beyond 1 that series still has slope at most 1/4. If from some time on at
   least three tenths of all returns came through door 1, then `∑ p_n z^n` would converge beyond `R` as well,
   since 1/4 is less than 3/10. This part is about numbers only (`TwoDoors.lean`, `Door.lean`).
   With the roles exchanged it gives the same for the door 0.
4. **One pair for both doors.** At each time, `p_n` and `s_i(n)` depend continuously on the pair `(N₀, N₁)`
   (`Continuity.lean`). So for each `i` and `M` the pairs in `X × X` with `s_i(n) < 3 p_n / 10` for some
   `n ≥ M` form an open set, and it is dense by steps 2 and 3. By the theorem of Baire there is one pair
   that lies in all these sets (`Main.lean`).
5. **The end.** Let `p_n(x)` be the chance to be at `x` at time `n`. The number `s_i(n+1) / p_n` is a finite
   sum of quotients `p_n(x) / p_n` with fixed positive weights, where `x` runs through the inverses of the
   steps in the factor `i`. Suppose that for none of these `x` there is an `a > 0` such that the quotient is
   less than `a` infinitely often and greater than `2a` infinitely often.
   * No such quotient tends to 0 or to infinity. Otherwise the numbers `p_n` would at least double at each
     time from some time on, but they are at most 1.
   * So, from some time on, each quotient stays between two positive numbers `l` and `7l/3`, and then
     `s_i(n+1) / p_n` stays between two positive numbers `A_i` and `7A_i/3` (`Swing.lean`).
   * By step 4 there are infinitely many `n` with `s₀(n) < 3 p_n / 10`, that is, `s₀(n) < 3 s₁(n) / 7`. So
     `A₀ < A₁`. In the same way `A₁ < A₀`. That is impossible (`Main.lean`).

`Walk.lean`, `Quad.lean` and `Bridge.lean` contain the general facts on random walks that are used, and the
translation into the words of the statement. Step 4 shows that a pair exists; it does not name one.

**Written version.** This proof is written out in Section 8 of the
[proof page](https://github.com/SauersML/group-approximation/blob/main/research/strong-ratio-limit-property-can-fail-proof.md) in the notes of this
project, with two differences: the page has one third in place of three tenths, and it ends with the weaker
conclusion that some limit does not exist. The AI agent that wrote it out had not found it; it derived each step
again and found no gap. The first
proof in the notes is another one. It belongs to the page
([strong-ratio-limit-property-can-fail](https://github.com/SauersML/group-approximation/blob/main/research/strong-ratio-limit-property-can-fail.md)).
The theorem there says more, namely that the limit points of one of the quotients fill an interval, and that
proof uses Kesten's theorem and other groups. The stronger theorem is not proved in Lean and is not part of
this package.

## Checking it

`comparator-ratio-limit.json` names the compared theorems. The workflow `Palomar package` builds the package,
prints the axioms of the compared theorems (only `propext`, `Classical.choice` and `Quot.sound` are allowed),
checks every proof again in Lean's kernel and, when the commit message asks for it, runs the complete Palomar
preflight.
`RatioLimit/ModelTests.lean` tries every definition on known examples and is not part of the statement.

## How it was made

AI agents, directed by Sauers, found the argument and wrote the Lean proof and all text. The AI systems used
are not named here. A separate AI agent, which did not check the proof, compared the statement with the
printed text and the definitions of arXiv:2104.11565v2 and found them the same. It did not compare the
journal version. Later the same agent read `exists_swinging_quotient` and
found that the Lean text says what is written here. No human expert has reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
