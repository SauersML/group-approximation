---
rg: 2
id: relators-with-every-beginning-shorter-than-half-proof
kind: route
title: "Choose the ends by the local lemma so that no diagram relates more letters than a count allows, then count the classes of related letters"
target: relators-with-every-beginning-shorter-than-half
requires: []
---

**Notation.** `b = 2k - 1 ≥ 3`, `a = floor((1/2 - δ)ℓ)`, `n = ℓ - a`, `ε = δ/2`. So `ℓ - 2a ≥ 2δℓ = 4εℓ`. `K` is a number that depends on `δ` only and is fixed in Step 4; `ℓ` is large, depending on `k, δ, K`. For each reduced word `q` of length `a` let `U(q)` be the set of reduced words `u` of length `n` for which `qu` is cyclically reduced. There are at least `b^(n-1)(b-1) ≥ b^n/2` of them. We shall choose one `u_q` in each `U(q)` and put `r_q = q u_q` and `R = {r_q}`. This gives item 1 of the claim, since a shorter reduced word is the beginning of one of length `a`.

**Places, faces, sides.** A *place* is a pair `(q, x)` with `1 ≤ x ≤ ℓ`; it stands for the `x`-th letter of `r_q`. The places with `x ≤ a` form the *`q`-part*. Let `D` be a van Kampen diagram over `R` with `m` faces. Each face carries a label `q`, a base point and an orientation, and has `ℓ` *sides*, one for each place `(q, x)`. An edge of `D` with a face on both sides *glues* two sides. A side that is not glued lies on `∂D`, so

(1)  `|∂D| ≥` (number of sides that are not glued).

`D` is *reduced* if no two glued sides belong to the same place on two faces with opposite orientation. (Otherwise the two faces can be cancelled, in the well-known way, without changing the boundary word. This works for diagrams on the sphere too, and does not change the class in `π_2`.) Two sides of the same place on faces with the same orientation, or on the same face, are never glued, since a letter is not equal to its inverse. So in a reduced diagram glued sides belong to *different* places. If two sides are glued, the letters at the two places are equal or inverse to each other; we say that the places are *related*. Each word that is trivial in `F/<<R>>` is the boundary word of a reduced diagram.

## Step 1. The choice

A *system* `Θ` consists of a number `p ≤ K` and at most `6K` pairs of intervals of equal length in `p` words of length `ℓ`, each pair with a direction. It says that corresponding letters are equal (or, if the directions are opposite, inverse to each other). There are at most `(Cℓ)^C` systems, with `C = C(K)`. A system generates an equivalence relation on the `pℓ` places of the `p` words. A *solution* consists of different words `q_1, ..., q_p` of length `a` and `u_j` in `U(q_j)` such that the words `q_j u_j` satisfy `Θ`. Let `f_i(Θ)` be the number of classes that do not meet the `q`-part of word `i`.

*Counting.* For given `q_i = q` there are at most `(2k)^p b^(f_i(Θ))` solutions. To see this, fill in the letters of word `i` first and then those of the other words, each from left to right. A letter is determined if its class has occurred before. Otherwise there are at most `b` possibilities, or `2k` for the first letter of a word.

Call `Θ` *bad* if `f_i(Θ) < pn - εℓ` for all `i ≤ p`. Choose all `u_q` at random, independently and uniformly in `U(q)`. For each bad `Θ` and all different `q_1, ..., q_p` consider the event that `(q_j, u_(q_j))` is a solution. For a given word `q`, the sum of the probabilities of all events in which `q` occurs is at most

`Σ_Θ Σ_i (2k)^p b^(pn - εℓ) (2/b^n)^p ≤ (Cℓ)^C K (4k)^K b^(-εℓ)`,

which tends to 0 for `ℓ -> ∞`. An event depends on at most `K` of the `u_q`. So for large `ℓ`, for each event the sum of the probabilities of all events that share a word with it is at most 1/4. By the Lovász local lemma one can choose all `u_q` so that none of these events happens. We fix such a choice. Then:

> (∗) If the relators of different `q_1, ..., q_p`, `p ≤ K`, satisfy a system `Θ`, then `f_i(Θ) ≥ pn - εℓ` for some `i`.

*Diagrams give systems.* Let `D` be a diagram with `m ≤ K` faces. Its interior edges form at most `3m` arcs whose inner vertices have degree 2 (Euler's formula). If they are also cut at the `m` base points, where a face jumps from place `ℓ` to place 1, there are at most `4m`. So all gluings of `D`, and also the gluings between the faces of a chosen set of labels, are described by at most `4m` pairs of intervals.

## Step 2. A linear bound for diagrams with at most K faces

**Lemma 1.** Each reduced diagram `D` with `m` faces, `1 ≤ m ≤ K`, has `|∂D| ≥ δℓm`.

*Proof.* (This is the usual argument for random groups.) Let `q_1, ..., q_p` be the labels that occur, on `m_1 ≥ m_2 ≥ ... ≥ m_p ≥ 1` faces, and put `m_(p+1) = 0`. Order the places: first those of `q_1` from left to right, then those of `q_2`, and so on. A glued side is *late* if its place comes after the place of the side to which it is glued. So the number `I` of interior edges is the number of late sides. Let `c(j)` be a face with label `q_j` that has the largest number of late sides, `κ_j`. Then `I ≤ Σ m_j κ_j`.

Let `s ≤ p`. Consider for `q_1, ..., q_s` only the relations given by the late sides of `c(1), ..., c(s)`. These are at most `4m` pairs of intervals. For a relation `x -> t - x` between two faces with the same label the order changes once; then only one half of the pair is used, because at most one of the two faces is a chosen one. Each of the `κ_1 + ... + κ_s` late places is related in this way to one earlier place. So there are exactly `sℓ - (κ_1 + ... + κ_s)` classes, and (∗) gives

`κ_1 + ... + κ_s ≤ sℓ - sn + εℓ = sa + εℓ`.

Hence `I ≤ Σ_s (m_s - m_(s+1))(κ_1 + ... + κ_s) ≤ Σ_s (m_s - m_(s+1))(sa + εℓ) = am + εℓm_1 ≤ (a + εℓ)m`. By (1), `|∂D| ≥ ℓm - 2I ≥ (ℓ - 2a - 2εℓ)m ≥ δℓm`. ∎

## Step 3. No short boundary for diagrams with at most K faces

**Lemma 2.** In a reduced diagram `D` with `m` faces, `1 ≤ m ≤ K`, at least `ℓ` sides are not glued. The same is true for reduced spherical diagrams; so there are none with at most `K` faces.

*Proof.* We use induction on `m`. Let `J_1` be the set of labels that occur on exactly one face, `J_2` the set of the others, and `p_1, p_2` their numbers, `p = p_1 + p_2`. A place of a label in `J_1` has exactly one side in `D`; a place of a label in `J_2` has at least two. We speak of *`J_1`-places*, *`J_1`-sides* and so on. Note that `2n - ℓ = ℓ - 2a`.

**(a) Self-gluings.** *No face is glued to itself.* Suppose that two sides of a face `c` are glued, along an edge `e`. A closed curve inside `c` that crosses only `e` divides the plane (or sphere) into two regions. The boundary of `c` without the two sides consists of two paths, of total length `ℓ - 2`, one in each region, and each is closed. At least one region is bounded and contains no part outside `D`. The path in it is the boundary of a subdiagram `W`, which is reduced and does not contain `c`. If `W` has a face, then by induction its boundary has length at least `ℓ`, a contradiction. If not, `W` is a tree, and the path is a closed path in a tree whose label is a reduced word. So it is empty, and the two sides are neighbours on `c` with inverse letters. This is impossible, since `r_q` is cyclically reduced.

**(b) Places of `J_2`.** Let `J_2` be non-empty. Consider only gluings between `J_2`-sides, and let `~` be the equivalence relation on `J_2`-places that they generate. Let `s` be the number of `J_2`-places that form a `~`-class by themselves (*single* places); so none of their sides is glued to a `J_2`-side. Apply (∗) to `J_2` and these relations, let `i` be as there and `s' ≤ s` the number of single places outside the `q`-part of word `i`. There are `p_2ℓ - a` `J_2`-places outside this `q`-part, and at least `p_2n - εℓ` classes that do not meet it. Those that are not single have at least two elements. So `p_2n - εℓ ≤ s' + (p_2ℓ - a - s')/2`, that is,

(2)  `s ≥ s' ≥ a + p_2(ℓ - 2a) - 2εℓ`.

**(c) `J_1` is empty.** The at least `2s` sides of single places are not glued. By (2), `2s ≥ 2a + 2(ℓ - 2a) - 4εℓ ≥ ℓ`.

**(d) `J_2` is empty.** Then `p = m`. By (a) and since each place has only one side, each class has one or two elements. Let `I` be the number of glued pairs. Apply (∗) to all labels and all gluings, with `i` as there. By (a) the `q`-part of word `i` meets `a` different classes. So `pℓ - I - a ≥ pn - εℓ`, and at least

`pℓ - 2I ≥ 2a + 2pn - pℓ - 2εℓ = 2a + p(ℓ - 2a) - 2εℓ`

sides are not glued. For `p ≥ 2` this is at least `ℓ`. For `p = 1` there is one face, which is not glued to itself, and `ℓ` sides are not glued.

**(e) `J_1` and `J_2` are not empty.** Let `X` be the number of `J_2`-sides that are not glued to `J_2`-sides, `V` the number of gluings between a `J_1`-side and a `J_2`-side, and `Z` the number of gluings between `J_1`-sides. The number of sides that are not glued is

(3)  `(X - V) + (p_1ℓ - V - 2Z) = X + p_1ℓ - 2(V + Z)`.

Since a `J_1`-place has only one side, it is related to at most one other place. So the classes for all gluings of `D` are: the `~`-classes, each together with the `J_1`-places glued to it; the `Z` pairs of `J_1`-places; and `p_1ℓ - V - 2Z` single `J_1`-places. Apply (∗) to all labels and all gluings, with `i` as there, and let `Q` be the `q`-part of word `i`.

*Case `q_i` in `J_2`.* Let `s'` now be the number of single places outside this `Q`. At most `s' + (p_2ℓ - a - s')/2` of the `~`-classes do not meet `Q`. So (∗) gives `pn - εℓ ≤ (p_2ℓ - a + s')/2 + p_1ℓ - V - Z`. With `X ≥ 2s` and `s' ≤ s`, the number (3) is at least

`2s + p_1ℓ - (p_2ℓ - a + s') - 2p_1ℓ + 2pn - 2εℓ ≥ s + a + p(ℓ - 2a) - 2εℓ`.

*Case `q_i` in `J_1`.* Let `y` be the number of places in `Q` that are glued to `J_2`-sides, `t` the number of `~`-classes to which they are glued, and `t_1 ≤ t` the number of single places among these classes. By (a) no two places of `Q` are glued to each other. So `Q` meets `a - y + t` classes. The number of `~`-classes is at most `s + (p_2ℓ - s)/2`. So (∗) gives `pn - εℓ ≤ (p_2ℓ + s)/2 + p_1ℓ - V - Z - (a - y + t)`. Further `X ≥ 2(s - t_1) + y`: count two sides for each single place that is not among the `t_1`, and the `y` sides glued to `Q`. So the number (3) is at least

`2(s - t_1) + y + p_1ℓ - (p_2ℓ + s) - 2p_1ℓ + 2(a - y + t) + 2pn - 2εℓ ≥ s + 2a - y + p(ℓ - 2a) - 2εℓ ≥ s + a + p(ℓ - 2a) - 2εℓ`,

because `t ≥ t_1` and `y ≤ a`.

In both cases (2) and `p ≥ 2`, `p_2 ≥ 1` give at least `2a + (p + p_2)(ℓ - 2a) - 4εℓ ≥ 2a + 3(ℓ - 2a) - (ℓ - 2a) ≥ ℓ`. ∎

## Step 4. All diagrams, and the end of the proof

*From local to global.* We use Proposition 53 of Y. Ollivier, *Sharp phase transition theorems for hyperbolicity of random groups*, arXiv:math/0301187, which is a form of a theorem of Gromov and Papasoglu; no randomness enters. We apply it to the universal cover of the presentation complex, with one 2-cell for each group element and each `q`. Let `A(D) = ℓ²m` for a diagram with `m` faces. The proposition says for a property of discs that passes to subdiscs (here: to be reduced): if `T ≥ 10^10 ℓ` is an integer and all discs with `T²/4 ≤ A(D) ≤ 480T²` satisfy `|∂D|² ≥ 2·10^14 A(D)`, then all discs with `A(D) ≥ T²` satisfy `|∂D| ≥ A(D)/(10^4 T)`. The proof of the proposition triangulates the complex and also uses discs that cut through faces. For those we take the property "is contained in a reduced disc made of whole faces". The measures of area and length in that proof differ by factors up to 100, and we leave room for this in the constants.

Let `T` be the smallest integer with `T ≥ 10^10 ℓ/δ`, and `K` the smallest integer with `K ≥ 10^28/δ²`. If `T²/10^4 ≤ A(D) ≤ 10^5 T²`, then `m ≤ K`, and Lemma 1 gives `|∂D|² ≥ δ²ℓ²m² = δ²m A(D) ≥ δ² T² A(D)/(10^4 ℓ²) ≥ 10^16 A(D)`. So each reduced disc with `m ≥ K` faces satisfies

`|∂D| ≥ ℓ²m/(10^4 T) ≥ 10^(-15) δℓm ≥ 2ℓ`.

A reduced diagram is a union of discs and arcs that meet in cut points, and the lengths of the boundaries add up. So with Lemma 1 the bound `|∂D| ≥ 10^(-15) δℓm` holds for all reduced diagrams, and `G` is hyperbolic. If there is at least one face, take one of the discs. It has a boundary of length at least `ℓ`, by Lemma 2 or by the bound just shown. This proves item 2 of the claim.

*Cycles.* By item 2 each reduced word other than the empty one that is trivial in `G` has length at least `ℓ`. The words in `R` are trivial and have length `ℓ`. A path without backtracking is given by its starting point and a reduced word. So the path lies on a closed path of length `ℓ`, by item 1; it has no repeated vertices, since there are no shorter cycles.

*Asphericity.* There is no reduced spherical diagram. For at most `K` faces this is Lemma 2. If one has `m > K` faces, remove one face. The rest is a reduced diagram with `m - 1 ≥ K` faces and a boundary of length `ℓ`, but `10^(-15) δℓ(m-1) ≥ 2ℓ`. So the presentation complex is aspherical, and `G` is torsion-free of cohomological dimension at most 2. Its Euler characteristic is `1 - k + |R|`, where `|R| = 2k b^(a-1)` is larger than `k`. As `G` is not trivial, it is infinite. It is not cyclic, because the Euler characteristic of `Z` is 0, and it is not free, since a free group of rank `r ≥ 1` has Euler characteristic `1 - r ≤ 0`. So the dimension is 2, by Stallings' theorem that groups of dimension 1 are free. ∎

**Item 3.** Let each reduced word `q` of length `a > ℓ/2` be the beginning of a relator of length at most `ℓ`. Then in the group `q` is equal to the inverse of the rest of the relator, which has length at most `ℓ - a < a`. So no element has word length `a`, and the group is contained in the ball of radius `a - 1`. ∎
