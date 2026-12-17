# An aperiodic random walk on a group without the strong ratio limit property

## The question

Take `n` random steps on a group and compare the chance to stand at `x` with the chance to stand at `z`. Both tend to 0 in
general, but does their ratio settle down? If it does so for all `x` and `z`, the walk has the *strong ratio limit property*
(SRLP). An obvious obstacle is a walk that can be at `x` at even times only, so one asks this for aperiodic walks.

Adam Dor-On wrote ([*Toeplitz quotient C\*-algebras and ratio limits for random
walks*](https://arxiv.org/abs/2104.11565), Doc. Math. 26 (2021), Section 1):

> In general, it is unknown whether or not aperiodic random walks automatically satisfy SRLP.

The question returns in Dor-On, Matthieu Dussaule and Ilya Gekhtman ([2023](https://arxiv.org/abs/2303.10769)), "It is not
known whether these limits exist in general", and in Dor-On, Gekhtman and Pavel Prudnikov
([2026](https://arxiv.org/abs/2603.05967)).

## The answer

**No.** For every number `K` there is a group with a symmetric aperiodic random walk for which one of these ratios swings for
ever, by a factor of at least `K`. So the property, which holds for symmetric aperiodic walks on amenable and on hyperbolic
groups, is not a general fact about groups.

## The theorem

1. For every real number `K` there are a group `G` and a function `μ : G → ℝ` such that `μ` is a probability measure with
   finite support that generates `G` as a semigroup, `μ(g⁻¹) = μ(g)` for all `g`, `μ(1) > 0`, the walk with the matrix
   `P_{x,y} = μ(x⁻¹y)` is aperiodic, and for some `x` in `G` and some `a > 0` the quotient `P^m_{x,1} / P^m_{1,1}` is less
   than `a` for infinitely many `m` and greater than `Ka` for infinitely many `m`.
2. It is not true that every aperiodic random walk on a group has the strong ratio limit property.

Both are proved in Lean 4 with Mathlib. No theorem from the literature is assumed.

## The proof

**Idea.** In a free product of two groups the walker at home has two doors. Choose the two groups such that they take turns:
at some times nearly all returns come through the first door, at other times through the second, and so on for ever. Then the
ratios cannot settle.

It is enough to treat `K ≥ 1`. Let `θ = 1/(1 + 7K/6)`. Take `d` so large that a certain lazy symmetric walk on `ℤᵈ`, which
is back at time `n` with the chance `c_n`, has `Σ n c_n ≤ 5θ/6`. Let `F` be the free group on `t, a, b`. For a normal
subgroup `N` of `F` let `B_n(N)` be the chance that a certain lazy symmetric walk on `F/N × ℤᵈ` is back at time `n`. The
group of the theorem is the free product of `F/N₀ × ℤᵈ` and `F/N₁ × ℤᵈ`. The two factors are chosen with probabilities in
the ratio `Σ B_n(N₀) : Σ B_n(N₁)`.

1. **Two kinds of subgroups.** Let `φ_k` send `t` to the shift of a row of lamps with states in `SL₂(ℤ)`, `a` to a lamp in a
   state `S` of order 4 at place 0, and `b` to a lamp in a state `V` of order 3 at place `−k`. Call `N` *nice* if each of its
   elements lies in `ker φ_k` for all large `k`, and if in `F/N` the conjugates of `a` and `b` by `1, t, …, tʳ⁻¹` generate a
   finite group for every `r`. Then returns are frequent: `Σ B_n(N) yⁿ` diverges for every `y > 1`. If instead `N` lies in
   some `ker φ_k`, then returns are rare: there is `σ > 0` with `Σ n B_n(N) (1 + σ)ⁿ ≤ 5θ/6`. For after a shift both lamps
   stand at the same place, and there `S` and `V` play ping-pong.
2. **Both kinds are dense.** Let `X` be the closure of the set of nice subgroups in the compact space of all normal subgroups
   of `F`. If `N` is nice, so is its intersection with the kernel of `φ_k` modulo `n`. For `n → ∞` these tend to
   `N ∩ ker φ_k`, and for `k → ∞` those tend to `N`. So the subgroups of the second kind are dense in `X` as well.
3. **One door is used seldom.** If `N₀` is nice and `N₁` is of the second kind, then at infinitely many times door 1 has a
   share of less than `θ` in the returns. This is Lemma A below. With the roles exchanged the same holds for door 0.
4. **One pair for both doors.** At each single time these chances depend continuously on the pair `(N₀, N₁)`. So the pairs
   for which door `i` is used seldom at some time after `M` form an open set, which is dense in `X × X` by steps 2 and 3. By
   the theorem of Baire one pair lies in all these sets.
5. **The end.** Divided by the chance to be home, the chance to come home through door `i` is a sum of quotients
   `P^m_{x,1} / P^m_{1,1}` with fixed positive weights. If none of them swings by the factor `K`, then by Lemma B the share
   of door 0 divided by that of door 1 varies in the long run at most by the factor `(7K/6)²`. But by step 4 it is below
   `6/(7K)` infinitely often and above `7K/6` infinitely often, which is a contradiction.

The proof shows that such a pair exists; it does not name one.

## What this builds on

* The property holds for symmetric aperiodic walks on amenable groups (A. Avez, 1973), without symmetry too for finitely
  generated ones (Rhiannon Dougall and Richard Sharp, [2024](https://arxiv.org/abs/2309.01766)), and for symmetric aperiodic
  walks on hyperbolic groups (Sébastien Gouëzel, 2014). So the group here is not amenable.
* It is also known for large classes of symmetric aperiodic walks on relatively hyperbolic groups, among them walks on
  free products such as `ℤ⁵ * ℤ` (M. Dussaule, 2022; M. Dussaule, M. Peigné and S. Tapie, 2022; see Dor-On, Dussaule and
  Gekhtman, [2023](https://arxiv.org/abs/2303.10769), page 3 and Corollary 5.1). The group here is a free product too,
  so its walk must lie outside of these classes.
* For every symmetric aperiodic walk on a finitely generated group, the elements `x` for which `P^m_{x,1} / P^m_{1,1}`
  tends to 1 form an amenable subgroup, which is the whole group exactly if the group is amenable (Murray Elder and
  Cameron Rogers, [2019](https://arxiv.org/abs/1605.04065)).
* The ratio of the chances for one place at two consecutive times always converges, for irreducible aperiodic walks on groups
  (P. Gerl, 1978; see W. Woess, [2022](https://arxiv.org/abs/2209.00319)).
* Outside of groups such a failure was known: for a Markov chain (F. J. Dyson, 1960, in K. L. Chung's book), for a chain
  on the integers that can be stopped for good at 0 (an example of H. Kesten, 1995; that the property fails for it is
  shown in the thesis of Termeh Kousha, [2007](https://ruor.uottawa.ca/handle/10393/27467), Section 3.6), for a graph
  with weights (Gady Kozma, [2014](https://arxiv.org/abs/1111.4593)), and for the heat kernel of a surface with two ends
  (B. Li, [2026](https://arxiv.org/abs/2611.39394)). Kozma and Li both start from a conjecture of E. B. Davies (1997) on
  heat kernels of manifolds. The idea of two halves that take turns is in Kesten's example and in Kozma's graph.
* P. Wu and Q. Peng ([2026](https://doi.org/10.5281/zenodo.24746416)) found oscillating ratios for powers of an element of a
  real group algebra, with a negative coefficient, so not for a random walk.

What is added is an example on a group, with a gap as large as one likes. We found no earlier answer to Dor-On's question.

The construction of the groups `F/N` is a known one. J. Brieussel ([2015](https://arxiv.org/abs/1505.03294)) put the two
generators of a dihedral lamp group at places far apart, so that small balls do not see that they fail to commute, and
joined infinitely many such groups in one *diagonal product*. J. Brieussel and T. Zheng
([2021](https://arxiv.org/abs/1510.08040)) did this with many other lamp groups and prescribed in this way, within wide
limits, how fast the return probabilities decay. Both papers compare this with earlier work of A. Erschler (2006) and of
M. Kassabov and I. Pak ([2013](https://arxiv.org/abs/1108.0262)). In step 2 the passage from `N` to `N ∩ ker φ_k` is
such a diagonal product, with lamps in `SL₂(ℤ)`.

The space of normal subgroups goes back to C. Chabauty (1950), M. Gromov (1981) and R. I. Grigorchuk (1984). The pattern
of steps 2 to 4 is that of M. G. Benli, R. Grigorchuk and Y. Vorobets ([2014](https://arxiv.org/abs/1303.1560)): two
dense sets of groups with opposite behaviour, and then by Baire's theorem one group that shows both for ever. They found
groups with oscillating growth in this way, and they name A. M. Stepin (1996) for the use of Baire category in spaces of
groups. Here the pattern is used for pairs of groups.

The recursion for walks on free products is of the kind that D. I. Cartwright and P. M. Soardi, W. Woess, D. Voiculescu
and J. C. McLaughlin found around 1986. That a walk on a free product can inherit the decay of one factor was found by
D. I. Cartwright (1989) for `ℤᵈ * ℤᵈ` with `d ≥ 5`. E. Candellero and L. A. Gilch
([2012](https://arxiv.org/abs/0909.1893)) described how the weights of the factors decide which law holds. At a critical
weight still other laws can hold, as M. Dussaule, M. Peigné and S. Tapie ([2024](https://arxiv.org/abs/2303.05818))
showed. Here the weights are balanced too, in the ratio given above.

That exponential decay of the return probabilities separates amenable from non-amenable groups is a theorem of H. Kesten
(1959); we prove the two cases that we need. The ping-pong argument goes back to F. Klein (1883). The strong ratio limit
property itself is older than the question: K. L. Chung and P. Erdős (1951), S. Orey (1961), H. Kesten (1963), W. E.
Pruitt (1965).

The property is meant here as Dor-On defines it: for all `x, y, z` the quotient `P^m_{x,y} / P^m_{z,y}` converges, and
the limit may depend on `y`. The older definitions of Orey (1961) and Pruitt (1965), quoted by E. A. van Doorn
([2017](https://www.maths.dur.ac.uk/lms/108/talks/1256vdoo.pdf), slide 3), also ask that the limits are products of a
function of the starting point and one of the end point. A symmetric walk with finitely many kinds of steps on a
non-amenable group never satisfies that: the limits `h(x)` of `P^m_{1,x} / P^m_{1,1}` would satisfy `h(xy) = h(x)h(y)`
and `h(x) = h(x⁻¹)`, so all of them would be 1, and the return probabilities could not decay exponentially. So for these
walks only Dor-On's form is a question.

We opened the works that are linked here. The others we know only through later papers. We claim no approval by anybody cited
here.

## What can be reused

* **Lemma A** (`TwoDoors.exists_lt`). Consider a walk on a free product that makes with probability `α_i` a step in the
  factor `i`. Let `B_i(k)` be the return probabilities of the walks on the factors, with `Σ_k B_i(k)` finite and
  `α₀ : α₁ = Σ B₀(k) : Σ B₁(k)`. If `Σ B₀(k) yᵏ` diverges for all `y > 1`, and `Σ k B₁(k) (1 + σ)ᵏ ≤ 5θ/6` for some
  `σ > 0` and `θ > 0`, then at infinitely many times door 1 has a share of less than `θ` in the returns. In Lean this is a
  statement about sequences of numbers with certain recursions (`TwoDoors`); `FreeProduct.twoDoors` shows that a walk
  satisfies them.
* **Lemma B** (`Law.Symm.exists_bounds`). Let `s` be a step of a symmetric walk with finitely many kinds of steps whose
  return probabilities are all positive, and let `K > 0`. If there is no `a > 0` such that `P^m_{s,1} / P^m_{1,1}` is less
  than `a` infinitely often and greater than `Ka` infinitely often, then for some `l > 0` it stays between `l` and `7Kl/6`
  from some time on.
* **Lemma C** (`TwoDoors.continuous`). The chances to be home at time `n`, and to come home through a given door, are
  continuous functions of the weights and of the return probabilities of the two factors.

## Scope

The first statement has content for `K > 1`; the group, `x` and `a` may depend on `K`. The theorem says nothing else about
the limit points of the quotients, and it does not treat walks in which all steps are equally likely.

## How it was made

AI agents, directed by Sauers, found and formalized the proof and wrote this text. No human expert has checked it. The AI
systems used are not named here.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
