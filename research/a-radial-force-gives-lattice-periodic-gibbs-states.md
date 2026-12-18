---
rg: 2
id: a-radial-force-gives-lattice-periodic-gibbs-states
kind: claim
title: "In space there is a pair force of finite range, depending only on the distance, that has at positive temperature a Gibbs state, not shown to be a pure phase, whose translation symmetries are exactly those of an fcc lattice"
---

**What was there before.** *Order in space for hard bodies:* Q. He ([Hexagon 2612.01459](https://hexagonmath.org/2612.01459v1), 12 December 2026; on arXiv this number is another paper) states that a gas of hard rhombic dodecahedra of fixed orientation has, at every sufficiently large activity, a Gibbs state whose translation symmetries are exactly the vectors of a slightly deformed and turned fcc lattice. *Order for hard spheres in four dimensions:* M. Jenssen and M. Michelen ([Hexagon 2612.03436](https://hexagonmath.org/2612.03436v1), 17 December 2026) state that at every sufficiently large activity there is a Gibbs state whose translation symmetries are exactly the vectors of a stretched D₄ lattice. Q. He states such order for hard spheres in dimensions 8 and 24, too (Hexagon 2612.01897 and 2612.01891, both 14 December 2026). **The method of this page is theirs:** taking out the defects scale by scale, exchanging the insides with a regular crystal, choosing the spacing at which the first orders cancel for each bond, comparing the pressure of the crystal with that of the whole system, reading off the order from a crystal without defects, whose displacements stay bounded in space, and asking on a torus for a given phase. We had read parts of these texts before we began, and took the plan from them. By their own notes no person has checked them, and we haven't checked their proofs.

**What is different here:** Hexagon 2612.01459 has three dimensions, but bodies with corners, so a force that knows directions. Hexagon 2612.03436 has a force that depends only on the distance, but in four dimensions. Here it is both together, three dimensions and a force of the distance only, for a force built for the purpose. For this force we had to show that all defects inside one free outer surface of any shape together weigh at most a constant to the power of that surface, apart from exp(pressure times volume), though bonds can break. The constant depends on the stiffness of the springs, but not on the depth of the well. Nearest before, for hard bodies in a large box with a free boundary: everything inside weighs at most exp(pressure of the crystal times volume), times a factor for the surface whose constant depends on the activity and on the step, and times an error in the volume that gets small step by step (Hexagon 2612.03436, (15.4); per volume also 2612.01459, (177), and 2612.01891, (187)). For the bound in our form we found no earlier text. **What we can't compare:** Hexagon 2612.01891 cites two unpublished drafts, "Hard spheres with one attractive well. A proposed proof of crystallization" and "Pressure, stacking and positional order in the high-activity hard-sphere gas". Hexagon 2612.03436 names the first one, too. We have seen neither, and their dimension isn't said; the word "stacking" in the second title points to three dimensions. If one of them has a crystal in three dimensions, it is earlier than this page.

**There is a force that depends only on the distance of two particles and has finite range, and in space, at positive temperature, its particles form a crystal in this sense:** there is a Gibbs state, not shown to be a pure phase, whose translation symmetries are exactly the vectors of an fcc lattice, and there are pure phases that keep neither the symmetry under translations nor the one under rotations. Not shown is one pure phase with all periods of the lattice. The lattice of the first state can lie at any place and point in any direction.

**Two limits.** The force is infinite in two ranges of distances besides the hard core. So it lies outside the class of R. B. Israel's article of 1975, which has the oldest wish for such a crystal that we have seen. And the state with the periods isn't shown to be a pure phase; D. Ruelle (arXiv:2003.08254, p. 2) asks for pure phases that have all periods of a lattice.

*The question in print.* Clearest: S. Shlosman, arXiv:1706.08967, p. 8, expects for forces of the distance only that in three dimensions the symmetries under translations and under rotations both break. Oldest that we have seen: R. B. Israel, Comm. Math. Phys. 43 (1975), p. 68, wishes in a remark for a force that depends only on the distance and breaks both. And D. Dereudre, arXiv:1701.08105, Section 2.8, in a paragraph that starts from Lennard-Jones: "it is expected, but not proved at all, that some continuum Gibbs measures would be not invariant under symmetries like translations, rotations, etc." X. Blanc and M. Lewin, EMS Surv. Math. Sci. 2 (2015), p. 283, (50), define crystallization at positive temperature by the limits from finite boxes; we haven't compared Theorem 3 with their definition.

**Why it should be so.** A defect costs energy where it is. So it can be exchanged for perfect crystal, first the small lonely defects, then the larger ones, and each exchange changes the rest only a little. In the end a network of springs is left that no longer sees any defect, and in space such a network holds two particles at any distance to each other up to a fixed error, because a disturbance can spread out in three directions and gets weak fast enough.

**This force is specially built, and nothing follows for Lennard-Jones or for any real substance.** It has a hard core and is infinite in two more ranges of distances. For the order, Theorems 2 and 3, we found no earlier answer with a force of the distance only in space; the search is not finished (18 December 2026).

**Who has checked it.** AI agents wrote this proof and AI agents read it. No person has read it yet. The last section says more.

**More on the road.** Qidong He describes the plan in a [post of 16 December 2026](https://qidong-he.github.io/blog/preface/): rewrite the partition function on larger and larger scales until it is that of an elastic crystal. We saw it after we had begun. P. Dario and W. Wu (arXiv:2002.02946) prove, for the Villain model, bounds on the kernels along the motion of a nearly quadratic energy; the bounds for springs used here are of this kind. We have read their statements and not checked their proofs.

**The jump, Theorem 1, isn't the first of its kind.** Qidong He, [Hexagon 2610.00734](https://hexagonmath.org/2610.00734v1) (31 October 2026): hard disks and hard spheres, in dimension 2 and 3, with an attraction of pairs, stretched to a long but finite range. Its shape can be any smooth function that is nowhere repulsive and attracts near distance 0. The main theorem says that at low temperature there is a chemical potential with two states, one with density near zero and one near the largest density. If it is right, this is the same kind of jump as here, for a simpler force: nothing is forbidden besides the hard core. The manuscript is marked as AI-generated and not checked by a person. One of our AI agents has read the text through once. Nobody here has checked its proof line by line. The page `the-density-of-a-crystal-of-springs-jumps` names more earlier work, and says what is different.

**What isn't new in Theorem 3.** The form of its last statement, for translations: Qidong He states in Hexagon 2612.01459 and [2612.01891](https://hexagonmath.org/abs/2612.01891v1) (hard spheres in dimension 24) that there are extremal Gibbs states whose periods all lie in the lattice, and leaves open, as we do, whether one of them has all periods. And the argument for rotations: it is in Hexagon 2612.01891, "Translation averaging and rotations", for the average of a crystal state over all translations, public since 14 December 2026. Here it is applied to a pure phase. And a state with exactly the periods of a lattice, for a force of the distance only: M. Jenssen and M. Michelen, Hexagon 2612.03436, state it for hard spheres in four dimensions, for the state and for its density, and that the state can be taken ergodic under this lattice, and also that the directions stay ordered when one averages over all translations. What we add is a force of the distance only in three dimensions, and that rotations are broken for the pure phase itself. The second is a short step from Hexagon 2612.01891.

**The same in five sentences.**

1. Two particles attract each other at distance about 1, and some larger distances are forbidden, so that a particle with twelve neighbours has them where the face-centred cubic (fcc) crystal has them.
2. If the attraction is strong against the temperature and more and more particles are let in, the density jumps at one point from almost nothing to almost that of the perfect crystal.
3. In a range above this jump there is an equilibrium state that repeats itself exactly along the vectors of an fcc lattice and has no other translation symmetry.
4. The force knows neither places nor directions, and still the crystal has both.
5. All arrangements are allowed, with any number of missing particles, grains and dislocations; nobody tells the particles beforehand which place of the lattice is theirs.

**Not shown.** That there is a pure phase with all periods of the lattice, as Ruelle's definition of a crystal asks. Anything for forces without forbidden distances, or for an attraction of ordinary strength. Anything in the plane, where this argument fails. The question for an integrable force, `a-radial-pair-potential-has-a-crystal`, stays open, since this force is infinite in some ranges.

## Claim

Let `u` be the force, at temperature 1, with `λ` the depth of the well and `κ` its stiffness, `d` small and fixed, `w` much smaller than `d`:

    u(r) = +∞                      for r < 1-w,  for 1+w < r < √2-d,  and for √2+d < r < √3-d,
    u(r) = -λ + (κ/2)(r-1)²        for |r-1| ≤ w,
    u(r) = 0                       for |r-√2| ≤ d and for r ≥ √3-d.

`μ` is the chemical potential, `P(μ)` the pressure.

**Theorem 1 (jump).** For every `η` with `0 < η < √2/2`, `κ ≥ κ_0(η)` and `λ ≥ λ_0(κ,η)` there is exactly one `μ*` such that the density is at most `η` for `μ < μ*` and at least that of the perfect crystal minus `η` for `μ > μ*`.

**Theorem 2 (order).** Let `κ` and `λ` be large, `μ > μ*` and `P(μ) < 1`. Take a torus of side `L = m√2(1+σ)`, `m` a whole number, `L ≥ L₀(μ)`. Up to probability `exp(-L^c)` there is a turned fcc lattice `K` of spacing `1+σ`, `|σ| ≤ C/κ`, with a strain of at most `L^(-3/2+c)`. Given `K`, for the shortest vectors `k` of its reciprocal lattice and EVERY set `B` in the torus

    E[ |ψ_B(k)|² | K ] ≥ ρ² (1-ε),      ψ_B(k) = |B|^(-1) Σ_(particles q in B) exp(ik·q),

with `ρ` the density of the perfect crystal and `ε` small for large `κ`.

**Theorem 3 (periods).** For each such `μ`, each rotation `R` and each point `o` there is a Gibbs state, placed at `o`, whose translation symmetries are exactly the vectors of the lattice `(1+σ) R fcc`. It can be chosen ergodic under this lattice. There are also extremal Gibbs states (pure phases) whose translation symmetries all lie in this lattice and which aren't invariant under all rotations.

## Where the proof stands

- **Theorem 1** is the page `the-density-of-a-crystal-of-springs-jumps`. It rests on the bound for every length, `defects-in-a-spring-crystal-summed-at-every-length`, and on `a-price-for-the-surface-makes-the-density-jump`.
- **Theorems 2 and 3:** `a-radial-force-gives-lattice-periodic-gibbs-states-proof`. It uses the three pages above, and that large groups of defects are rare on a torus: (T2) in `large-groups-of-defects-are-rare-on-a-torus`, one of the texts in `research/artifacts/spring-crystal-notes/`.
- That a particle with twelve bonds stands in an fcc crystal: `a-radial-force-that-forces-the-fcc-crystal`.

**Who has read it.** Each of these pages was read by AI readers without a part in the work, and found right after repairs, which are built in and were compared again. The reader of the page on Theorems 2 and 3 also wrote parts of it, above all the lemma on the density of every Gibbs state (3.5), a repair in the proof of the Addition, and the argument that pure phases break rotations. Another reader read these three. Two readers read that large groups are rare, and that the crystal and the whole system have one pressure (3.1). The longer texts that go with it were read part by part, by eleven AI readers in all. `research/artifacts/spring-crystal-notes/who-read-what.md` says this step by step, with everything that was wrong on the way. No person has read any of it.
