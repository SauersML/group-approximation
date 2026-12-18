---
rg: 2
id: hard-spheres-with-a-pair-attraction-two-densities-proof
kind: route
title: "A wall between the two phases costs energy per volume; the chain rule of entropy gives the pressure of regions of every shape up to a small multiple of the surface; so walls are rare, by induction over their size"
target: hard-spheres-with-a-pair-attraction-have-two-densities
requires: []
---

**Why it works.** With range 1/g, a wall between the two phases costs order g^-d per volume. So the pressure in regions of odd shape has to be additive only up to a small multiple of g^-d times the surface. That much follows from the chain rule of entropy, for every shape at once, by an argument of Robinson and Ruelle (1967); Qidong He used it for this purpose before us (2026, see the claim page). (Cutting a region into dyadic cubes would lose a factor log(diameter), and this would ruin the induction over the size of walls. The chain rule loses nothing.) Nobody has to know how a dense fluid forgets.

The statement, who has read this proof, and what it does not give stand on the claim page. The range of the attraction is `1/g`; the claim page writes `γ` for `g`. Constants are not tracked.

## Page in front: constants and outside facts
**Constants, in the order of choice.** Each may depend on those above it and on none below it.

| constant | condition | used in |
|---|---|---|
| d, J, a | given; a outside a null set | Section 0 |
| ρ\_v, ρ\_l, μ0, P0, c, φ0 | determined by a: common tangent, wells, (0.2) | everywhere |
| M0 | so large that W ≥ 0 and (0.2) hold for fbar = min(f0, M), every M ≥ M0 | Section 0 |
| ζ | ζ \< b/4 with b = (ρ\_l - ρ\_v)/2, so labels v and l exclude each other; small against c φ0 | good cubes, (2.1) |
| θ | ≤ 1/√(d); ϖ(C θ) small against c φ0 | large cubes, (2.1) |
| η | ρ\_cp - η > ρ\_l; C η \< b/4; small against c φ0 | ρ\_cap, lower bound in Section 1 |
| M | ≥ M0 and larger than f0 on [0, ρ\_cp - η/2] | upper bound in Section 1 |
| K, κ' | from c, φ0, M, a, J: K is the ratio in the proof of Lemma 2, e^{-κ'} = K/(1+K) | Lemma 2 |
| κ | from ζ, θ, η, M0, a, J, by compactness; not explicit | Lemma 1 |
| r | ≥ 4; the parts of ε1, √(ε1), ε2 that stay as g → 0 fall exponentially in r and must be small against κ/r^d | walls, Lemma 2 |
| c0, c1, c2 | c0 about κ/r^d, c1 = c0/4, c2 from c1 and θ | cost of a wall, T(n), (4.1) |
| c', c3 | c' small against c0; c3 = c'/(4b) | Lemma 4, Proposition 5 |
| g | last. δ about g^α with a fixed 0 \< α \< 1, θ/δ an integer | small cells |

Small as g → 0, with everything else fixed: ε0 (depends on α, η, M, J; enlarged so that ε0 ≥ g^(d/2)) and e\_g = exp(-c2 g^-d). Mixed: ε1 ≤ C r^d (e^{-κ' r} + ε0); ε and ε2 are sums of terms C ε1, C √(ε1), C √(ε0) and r^d e\_g. C never depends on r or g unless r is written beside it. n (diameter of walls) has no upper bound, and no constant depends on it. μ∗ is found at the end, for given g.

**Outside facts used.**

1. *Free energy of hard spheres.* For cubes of side L → infinity and densities x\_L → x \< ρ\_cp the canonical free energy per volume converges to f0(x), f0 is convex and finite on [0, ρ\_cp), the convergence is uniform on [0, ρ\_cp - η/2]; for x\_L → ρ\_cp the lower limit is at least f0(ρ\_cp), which means the limit of f0 there and may be infinite; for x > ρ\_cp it is +infinity. Ruelle, Statistical Mechanics (1969), Theorem 3.4.4; read here as quoted in arXiv 2510.24825, Theorem A.1 and Corollary A.2. (ρ\_cp is the largest density of a packing: shrinking the spheres a little gives room below it.) Consequence: the pressure is p(μ) = sup\_x (μ x - f0(x)), because the number of particles in a cube takes at most C L^d values, so the sum over it equals its largest term up to a factor C L^d. Used in Sections 0 and 1.
2. *Limits are Gibbs states.* The proof is short here. Let laws P\_L in cubes of side L → infinity satisfy the Gibbs relation in every bounded box B, except near the edge. In each case below the partition function of B given the outside is at least exp(-C(B)), with C(B) independent of L; energies are bounded because of the hard cores. So P\_L restricted to B has a density with respect to the Poisson process that is bounded by a constant independent of L, and so have averages of P\_L over shifts. Hence along a subsequence these averages converge, tested with every bounded measurable function of the particles in a bounded box. The Gibbs relation in B says that the means of F and of F' agree, where F' is the average of F over the Gibbs kernel in B. If the kernel looks only at a bounded neighbourhood of B, F' is again such a function, and the relation passes to the limit. (Compare Dereudre, arXiv 1701.08105, Proposition 9 and Theorem 2.1.) Used in Section 0, Proposition 3 and Section 6.
3. *A monotone function is differentiable almost everywhere* (Lebesgue). Used in Section 0.
4. *Connected boundaries.* Let D be a set of cubes that is connected if touching at a corner counts, d ≥ 2, and I a component (through faces) of its complement. Then the cubes of I that touch D, also at a corner, are connected through faces. Timar, Proc. Amer. Math. Soc. 141 (2013), 475-480, arXiv 0711.1713, Theorem 4, with x a cube of I. Used for the labels in Section 2.
5. *Counting.* At most (3^d - 1)^(2k) connected sets of k cubes contain a given cube: walk once around a spanning tree. Used for (4.1) and Proposition 3.
6. *Compactness.* If f\_n is bounded in L^2 of a ball, the functions J∗f\_n are equicontinuous there, because J is in L^2 (Arzela and Ascoli). Used in Lemma 1.
7. *Entropy.* Chain rule; more conditions lower the entropy; S(V) ≤ -E log m for every probability density m. Used in Proposition 3.
8. *Convexity.* The logarithm of a partition function is convex in μ (Hoelder), and its derivative is the mean number of particles. Used in Sections 0 and 5.

Not used: cluster expansions, decay of correlations, reflection positivity, any numerical value for hard spheres, any computer calculation. The limit theorem of Lebowitz and Penrose is not quoted; what is needed of it is proved in Section 1.

**Notation that is easy to confuse.** μ0 is the slope of the common tangent; λ\_n is the zero of P\_l^(n) - P\_v^(n). κ is the cost in Lemma 1, κ' the rate in Lemma 2. In the proof of (0.1) the letters K, M, h, δ are local and have nothing to do with the table.

## 0. Choice of a
Fix y at which f0 - a1 x^2/2 lies above its convex envelope. For a > a1 let [ρ\_v(a), ρ\_l(a)] be the largest interval around y on which the envelope of g\_a = f0 - a x^2/2 is affine. It grows with a: a supporting line of g\_a' at x gives one of g\_a at x for a \< a'. So both ends are monotone, hence differentiable for almost every a. If the envelope touches g\_a at a point x strictly inside, then x is outside the open interval for every smaller a and inside for every larger a, so an end jumps at a. This happens for countably many a only. For all other a at which both ends are differentiable there is c > 0 with

`(0.1) g_a ≥ tangent, with equality only at ρ_v, ρ_l, and g_a(ρ_# + φ) ≥ tangent + c φ^2 near φ = 0, # = v, l.`

Proof of the second part, for ρ\_v (ρ\_l is the same). Let |ρ\_v(a±h) - ρ\_v(a)| ≤ K h for small h, and L\_a the tangent. Then L\_{a+h}(x) - L\_a(x) = -h[ ρ\_v^2/2 + (x - ρ\_v)(ρ\_v + ρ\_l)/2 ] + O(h^2). Suppose g\_a(ρ\_v + φ) ≤ L\_a + δ φ^2 with δ → 0 along some φ → 0. Then g\_{a+h} - L\_{a+h} at ρ\_v + φ is at most δ φ^2 + h φ (ρ\_l - ρ\_v)/2 - h φ^2/2 + O(h^2). Take h = |φ|/M if φ \< 0, and h = -φ/M if φ > 0. The second term is -M h^2 (ρ\_l - ρ\_v)/2, and the constant in O(h^2) does not depend on M. For M large and then φ small the sum is negative, but g ≥ L. Contradiction.

The ends are not extreme: ρ\_v > 0 because f0 has slope -infinity at 0. And ρ\_l \< ρ\_cp. Suppose ρ\_l = ρ\_cp, and let L be the tangent. Then f0(ρ\_cp) is finite and g\_a meets L there: otherwise g\_a - L ≥ m > 0 on [ρ\_v + s, ρ\_cp) for a small s > 0 (for our a there is no contact inside), and L + t (x - ρ\_v - s) with small t > 0 would lie below g\_a, but above its envelope for x > ρ\_v + s. Since g\_a ≥ L with equality at ρ\_cp, f0 has a finite slope at ρ\_cp. So for large μ the pressure sup\_x (μ x - f0(x)) is affine with slope ρ\_cp. The mean densities of hard spheres in finite cubes are the derivatives of the finite pressures, so they converge to ρ\_cp, and averages over shifts give a translation-invariant Gibbs state of density ρ\_cp for a finite activity (fact 2). In such a state a ball of radius 2 is empty with positive probability. Put one more sphere into the empty balls among a randomly shifted grid of disjoint balls: this is a translation-invariant packing with density above ρ\_cp, a contradiction.

Fix such a. Let μ0 be the slope and -P0 the value at 0 of the tangent. Replace f0 by fbar = min(f0, M), M large, continued beyond ρ\_cp by its value there (cells can have a density slightly above ρ\_cp). It is continuous. With W = fbar - a x^2/2 - μ0 x + P0: W ≥ 0, zeros only ρ\_v and ρ\_l, quadratic there.

Let D\_\#(φ) = fbar(ρ\_\#+φ) - fbar(ρ\_\#) - (μ0 + a ρ\_\#) φ. By (0.1) and convexity of f0, for some φ0:

`(0.2) D_#(φ) ≥ (a/2 + c) φ^2 for |φ| ≤ φ0,  D_#(φ) ≥ (a/2 + c) φ0 |φ| for |φ| ≥ φ0.`

## 1. Local thermodynamics
Lengths in units 1/g. Small cells: side δ = g^α, 0 \< α \< 1, so a cell has side g^(α-1) → infinity in the old units. Profile of a configuration: ρ(x) = density in the cell of x. For D a union of cells and any outside configuration, the integral over all configurations in D with a given profile is

`exp( -g^-d [ F_D(ρ | ρ_out) ± ε0 |D| ] ),   F_D = ∫_D (fbar(ρ) - μ ρ) - (a/2) ∫_DxD J ρ ρ' - a ∫_DxD^c J ρ ρ',`

where the upper bound holds for every profile and the lower bound for profiles ≤ ρ\_cp - η/2. ε0 → 0 as g → 0 (η fixed). A prescribed density in a cell, such as φ = 0 below, always means: up to rounding to a whole number of particles, an error of at most g^(d(1-α)) in the density, which goes into ε0.

Reasons: Let ϖ(t) = ∫ sup\_{|u| ≤ t} |J(x+u) - J(x)| dx; it tends to 0 with t, since J is bounded and continuous almost everywhere. Densities are bounded, so replacing positions by cells changes the energy by at most C ϖ(C δ) per volume, for every configuration. Upper bound: drop the hard cores between cells; for one cell, tile space with copies separated by layers of width 1; the density changes by a factor 1 - o(1), and min(f0, M) is uniformly continuous. Lower bound: empty layers along the cell walls, inside the cells, with the number of particles in each cell unchanged. So the lower bound also holds for configurations that have such layers and hence fit any outside. The number of profiles is exp(o(g^-d) |D|).

Identity, for μ = μ0:

`(1.1) F_D + P0|D| + (a/2) ∫_DxD^c J ρ_out^2 = ∫_D W(ρ) + (a/4) ∫_DxD J (ρ-ρ')^2 + (a/2) ∫_DxD^c J (ρ-ρ_out)^2  ≥ 0.`

For μ = μ0 + h with h^2 ≤ ε0 the extra term -h φ is absorbed in (c/4) φ^2 and ε0 (Section 3), apart from the constant -h ρ\_\# per volume.

Z\_\#(V) denotes partition functions with density ρ\_\# outside V, no hard cores outside, and the constant (a/2) ρ\_\#^2 ∫\_VxV^c J added to F. In φ = ρ - ρ\_\# the energy is then -(a/2) ∫\_VxV J φ φ' - a ρ\_\# ∫\_V φ - (a/2) ρ\_\#^2 |V|. So two regions V1, V2 with the same \# are coupled only by -a ∫\_V1xV2 J φ φ' and by the hard cores.

## 2. Good cubes and walls
Large cubes: side θ ≤ 1/√(d), fixed, multiple of δ. Let ρ\_cap = ρ\_cp - η > ρ\_l. A cube is \#-good if the mean of min(ρ, ρ\_cap) over it is within ζ of ρ\_\#. A cube is \#-correct if all cubes within distance 4r are \#-good. Wall: a connected component D of the union of incorrect cubes. Correct cubes that touch have the same label, so each component of the complement of D has one label along its boundary with D (fact 4; d ≥ 2). All cubes within distance 3r of the boundary of D, on both sides, are good. The diameter of a set of cubes means the largest side of its bounding box.

Order of choices (r ≥ 4 throughout): ζ, θ, η, then M (larger than f0 on [0, ρ\_cp - η/2]; W grows with M, so the κ found for M0 serves for every M ≥ M0), then r, then g. All implied constants C may depend on what was chosen before. r is chosen after κ, because the errors below fall like r^d e^{-κ' r} and must be small against the cost c0 of a wall per volume, which is about r^-d. ε0 may be enlarged so that ε0 ≥ g^(d/2).

A defect is a cube without label or with a neighbour within distance 1 of the other label. Every cube of a wall lies within 4r of a defect, and all cubes within 4r-2 of a defect belong to the wall (the neighbour with the other label can be θ √(d) + 1 ≤ 2 further away). The insides of a wall D are the bounded components of its complement.

A wall inside I\_j is smaller: if diam D ≤ n, its diameter is at most n-1. Proof: let z be a cube of I\_j with largest i-th coordinate, and \#\_j the label of I\_j at D. The next cube q in direction i belongs to D, so it is incorrect, while z, which touches D, is correct. So some cube q2 within 4r of q is not \#\_j-good and not within 4r of z. If the i-th coordinate of q2 were at most that of z, q2 would be at least as near to z as to q; so it is larger. Go from q (which is \#\_j-good) to q2 along a segment. The first cube p there that is not \#\_j-good has no label, or it has the other label and touches a cube with label \#\_j. So p is a defect. The cubes from q to p are incorrect, because they are \#\_j-good and p, within 4r of them, is not; and p is incorrect as a defect. So they all belong to D, and so do all cubes within 4r-2 of p. The i-th coordinate of p is larger than that of z. So D reaches at least 4r-2 further than I\_j, in each of the 2d directions.

If all cubes within distance 1 of x are \#-good and D is a union of cubes, then |J ∗ (φ 1\_D)(x)| ≤ C(ζ + η + ϖ(C θ)) =: ζ1.   (2.1)

(In each cube the mean of φ is at most ζ + C η in size, and replacing J by its means over cubes costs C ϖ(C θ).)

**Lemma 1 (cost).** There is κ = κ(ζ, θ, η) > 0: if a cube q has no label, or has a neighbour within distance 1 with the other label, then ∫\_B W + (a/4) ∫\_BxB J(ρ-ρ')^2 ≥ κ, B = ball of radius 5 around q.

Proof. Otherwise there are profiles ρ\_n with value → 0. Then ρ\_n - (ρ\_v + (ρ\_l-ρ\_v) χ\_n) → 0 in L^2(B) with indicator functions χ\_n, and χ\_n - J∗χ\_n → 0 in L^2 of the ball of radius 4. J∗χ\_n is bounded and equicontinuous, so a subsequence of χ\_n converges strongly to some χ with ∫ ∫ J(x-x') |χ(x) - χ(x')| = 0. Then the same holds with J∗J in place of J on a smaller ball. J∗J is continuous and positive near 0, because J is even; so χ is constant near q. Then q and its neighbours are good with one label for n large: contradiction.  []

Take a maximal family of defects of D whose balls B are disjoint. The balls lie in D, and there are at least |D|/(C r^d) of them. So D carries a total cost of at least c0|D| with c0 ≥ κ/(C r^d).

## 3. Small deviations near a surface
**Lemma 2.** Let S be a union of faces of cubes, and suppose that all cubes within distance 3r of S are \#-good. (The label \# may differ from one part of S to another, if cubes within distance 1 of each other have the same label; φ is then the deviation from the density of the label at that place. This is so for S = dD, D a wall, because no cube within 3r of dD is a defect.) Let ψ = min(φ^2, φ0 |φ|). In every ensemble below (finite volume or infinite, conditioned on this event), with probability at least 1/2

`∫_{dist(x,S) ≤ 2} ψ ≤ ε1 |S|,      ε1 ≤ C r^d ( e^{-κ' r} + ε0 ).`

Proof. For a union D of cubes in the 3r-neighbourhood, given everything outside D, the free energy of φ on D minus that of φ = 0 is

`∫_D D_#(φ) - (a/2) ∫_DxD J φ φ' - a ∫_DxD^c J φ φ' ± ε0 |D|.`

Split φ = φ\_s + φ\_b at |φ| = φ0. Then |J∗φ\_b| ≤ φ0 + ζ1 by (2.1). Products of small parts: use 2 φ φ' ≤ φ^2 + φ'^2. The rest is at most [ (a/2)(φ0 + ζ1) + C a ζ1 ] ∫\_D |φ\_b| + C a (φ0 + ζ1) ∫\_{edge} |φ\_b|. By (0.2) the total is at least

`(c/2) ∫_D ψ - C ∫_{edge of D} ψ - ε0 |D|     if ζ1 is small against c φ0.`

The edge is the part outside D within distance 1. The profile φ = 0 on D is good, so it is allowed and does not change any label. Hence, except with probability exp(-ε0 g^-d |D|),  ∫\_D ψ ≤ K ∫\_edge ψ + C ε0 |D|. Use this for D = D\_k, the union of the cubes that meet the 2k-neighbourhood of S, k = 1, ..., r (only the cubes in V, if the ensemble lives in V; outside V φ = 0). The edge of D\_k lies in D\_{k+1}, since θ √(d) ≤ 1, and D\_{r+1} lies within 2r+3 ≤ 3r-1 of S. With A\_k = ∫\_{D\_k} ψ,  A\_k ≤ (K/(1+K)) A\_{k+1} + C ε0 |D\_{r+1}|, and |D\_{r+1}| ≤ C r^d |S|, ψ bounded.  []

The same proof with S a single face gives the bound with probability at least 1 - C r exp(-ε0 g^-d) (volumes |D\_k| ≥ 1 up to constants, ε0 ≥ g^(d/2)), so also in mean, face by face, for every S.

**Consequence (cuts).** Let V = V1 ∪ V2, disjoint unions of cubes, and let S be the union of all faces of dV1 and dV2 within distance 1 of the other part. (S is more than the common boundary: V1 and V2 may be near each other across a gap that belongs to V^c, or touch only at a corner.) If in both the coupled and the uncoupled ensemble the event "no cube of the 4r-neighbourhood of S lies on or inside a wall" has probability at least p > 0, then

`log Z_#(V) = log Z_#(V1) + log Z_#(V2) + O( (ε0 + ε1) g^-d |S| + log(1/p) ).`

On this event all cubes within 4r of S are correct with label \#, so Lemma 2 applies. A wall together with its insides is connected and lies in V (Section 4), and it stays away from S; so it lies in V1 or in V2, insides included, and walls in V1 and V2 do not touch. (Two points of V1 and V2 within distance 1 of each other are within distance 1 of S.) Upper bound: on this event the coupled ensemble has a small cross term with probability p/2; drop the hard cores across S. Lower bound: on this event in the uncoupled ensemble ψ is small near S with probability p/2. Given this, set φ = 0 in all cubes that touch S, with empty layers along the cell walls. By the estimate in the proof of Lemma 2 this has conditional probability at least exp(-C(ε0 + ε1) g^-d |S|), and it changes no label. (Emptying a layer without this step could turn a cube whose mean is almost ζ away from ρ\_\# into a bad one.) Then the hard cores on both sides fit together. The cross term is at most C ∫ ψ near S. (The cubes that touch S and their edge lie within distance 1 + θ √(d) ≤ 2 of S.)

## 4. Ensembles with walls of bounded size
Regions V are finite unions of cubes of side θ; |V| is the volume and |dV| the surface. For a set Q of cubes let Z\_\#^(n)(V; Q) be the partition function with density ρ\_\# outside, where all cubes outside V count as \#-good, no cube outside V is incorrect (this is meant by "walls lie in V"; so all cubes of V within 4r of the complement V^c are \#-good), all walls have diameter ≤ n, the outermost label is \#, and no cube of Q lies on or inside a wall. Q may contain cubes outside V. If Q is not written, Q = V^c is meant: Z\_\#^(n)(V) = Z\_\#^(n)(V; V^c). Then no wall surrounds a cube outside V, so walls lie in V together with their insides, also if V has holes.

T(n), for a given μ: for both labels, every V, every Q that contains V^c, and every wall D of diameter ≤ n with outside label \#, the probability of D in Z\_\#^(n)(V; Q) is at most exp(-c1 g^-d |D|), c1 = c0/4. (Walls with outside label \# are enough: a cube on or inside a wall is on or inside an outermost one, and the label outside an outermost wall is \#.)

Assume T(n). The number of connected sets of volume m through a cube is at most C^m, and a wall that has a given cube on or inside it and volume m can lie in at most C m^d places. So given Q, one more cube q lies on or inside a wall with probability at most e\_g = exp(-c2 g^-d). Start from V^c and add the cubes of a set Q in V one at a time:

`(4.1) in Z_#^(n)(V) the probability that no cube of Q lies on or inside a wall is at least (1 - e_g)^{number of cubes in Q}.`

With Q the part in V of the 4r-neighbourhood of a surface S this gives the cut formula of Section 3 with log(1/p) ≤ C r^d e\_g |S|.

Without T(n) one has, for A in V a union of cubes and every Q,

`(4.2) Z_#(V; Q) ≥ Z_#(V \ A; Q) exp( g^-d (P0 - ε0 - C|μ - μ0|)|A| ),`

by the profile φ = 0 on A with empty layers along the cell walls in A: then all cubes of A are good, and no cross term is left.

**Proposition 3 (pressure in every shape).** Assume T(n). There is P\_\#^(n) with |log Z\_\#^(n)(V) - P\_\#^(n) |V|| ≤ ε2 g^-d |dV| for every V, and r^d ε2 → 0 when first g → 0 and then r → infinity.

Proof. The boxes in this proof are the cubes of side θ. Let ν be a limit of averages, over the translations by θ Z^d, of the laws Z\_\#^(n)(big cube). The rule "walls of diameter ≤ n, outermost label \#" is local. Let a configuration obey it, and change it in a bounded box B only. Outside the 4r-neighbourhood B' of B every cube stays correct or incorrect. So a new wall that does not meet B' is part of an old one and has diameter ≤ n, and for a wall that meets B' one sees within a bounded distance of B, at most 3n + 8r + 4 (distances coordinate by coordinate here, like the diameter), whether its diameter is ≤ n. If so, the outermost label is still \#: take a cube further than n from B' that was on or inside no wall (every box of side larger than n contains one). It is still on or inside no wall, and its label is the old one. So by fact 2 ν is a Gibbs state for this rule, and it is invariant under θ Z^d. T(n) and Lemma 2 pass to ν. Let π be the Poisson process, S(V) = - ∫ log(d ν\_V/d π\_V) d ν (finite: given the outside, the configurations with the cell profile of an allowed one, capped at ρ\_cap as below, have weight at least exp(-C g^-d |V|), so ν\_V has a bounded density; the same holds for conditional entropies), and s = S(cube at 0 | all cubes before it in lexicographic order), per volume. *Entropy lemma* (Robinson and Ruelle 1967, Proposition 2, as quoted by He; He 2026, Lemma 4.2): for EVERY finite V

`S(V|V^c) ≤ s|V| ≤ S(V).`

Proof: order the cubes of V lexicographically. S(V) is the sum over i in V of S(i | cubes of V before i), and S(V|V^c) the sum of S(i | cubes of V before i, and V^c). The first condition is contained in the past of i, the second contains it. More conditions lower the entropy, and S(i | past of i) is the same for all i. Energies are written in φ, as at the end of Section 1. The term -a ρ\_\# ∫\_{VxV^c} J φ\_out depends only on ω\_out; it is left out of H(ω\_V|ω\_out) and of log Z(V|ω\_out) below, and their sum does not change. Let H\_0(ω\_V) be the energy of ω\_V with density ρ\_\# outside, and X = a g^-d E\_ν ∫\_{VxV^c} J φ φ'. Let e be the mean energy per volume, products φ φ' between two cubes shared equally, and P = s - e. Then E\_ν H(ω\_V|ω\_out) = e|V| - X/2 and E\_ν H\_0(ω\_V) = e|V| + X/2. By Lemma 2 face by face, and T(n) for the places on or inside walls, |X| ≤ ε g^-d |dV|.

For a configuration let A be the union of all walls that TOGETHER WITH THEIR INSIDES meet the 4r-neighbourhood of dV, with their insides. (A wall that surrounds dV or a part of it without coming near belongs to A: its inner label may be the other one.) By T(n), E\_ν |A| ≤ C r^d e\_g |dV|, since a wall of volume m surrounds at most C m^d, and Σ\_m C^m m^(2d) e^{-c m g^-d} is small.

*Upper bound for log Z(V).* s|V| ≥ S(V|V^c) = E\_ν[H(ω\_V|ω\_out) + log Z(V|ω\_out)]. For every completion ω\_V of ω\_out,

`log Z(V|ω_out) ≥ log Z_#(V) - ε g^-d |dV| - C g^-d (|A| + 1_{A not empty}).`

Proof: in A ∩ V keep the cell profile of ω\_V, with values above ρ\_cap lowered to ρ\_cap and then rounded up to whole particles; this does not change min(ρ, ρ\_cap), so it changes no label, and by Section 1 it has weight ≥ exp(-C g^-d |A|). In V \ A take the ensemble with \# outside, restricted to "no cube of the 4r-neighbourhood of the boundary of V \ A lies on or inside a wall" (otherwise a wall there could touch a wall of A and join it; by (4.1) this costs at most a factor exp(-C r^d e\_g (|dV| + |A|))), with φ = 0 in the cubes that touch the boundary and empty layers along their cell walls, as in the cut formula. The deviation φ\_out of ω\_out need not be small near dV here, but it is bounded; so its cross term with φ inside V is at most C ∫ |φ| over the part of V within distance 1 of dV, which is at most C √(ε1) |dV| by Lemma 2; this ε contains √(ε1). Cubes u of V \ A within 4r of A are \#-good: otherwise u is on or inside a wall W that is not in A, and the segment from u to A leaves W and its insides through a correct cube with label \#, which is within 4r of u. All this is allowed: walls in V \ A lie there together with their insides and do not touch A, and the walls in A stay as they were. By the cut formula for V \ A and A ∩ V, where |S| ≤ C|A| and (4.1) is used for V \ A with its holes, Z\_\#(V\A) ≥ Z\_\#(V) exp(-C g^-d |A|), because Z\_\# of a region of volume |A| is at most exp(C g^-d |A|). Average over ω\_V. So P|V| ≥ log Z\_\#(V) - ε2 g^-d |dV|.

*Lower bound.* For every probability density m, S(V) ≤ -E\_ν log m(ω\_V). Take m = N^-1 Σ\_A exp(-g^-d |A|) (Poisson law in A) x (law Z\_\#(V\A)), the sum over all unions of cubes that arise as A ∩ V, called A again. The configuration ω\_{V\A} is allowed in Z\_\#(V\A): a wall W that is not in A avoids, together with its insides, the 4r-neighbourhood of dV; so it lies in V or in V^c, and it surrounds no part of A, because otherwise W itself would belong to A. For configurations with set A the density is at least N^-1 exp(-C g^-d |A| - H\_0(ω\_{V\A})) / Z\_\#(V\A), and Z\_\#(V\A) ≤ Z\_\#(V\A; V^c) ≤ Z\_\#(V) exp(C g^-d|A|): the first because walls around parts of A are forbidden on the left only, the second by (4.2). Each component of A ∩ V meets the 4r-neighbourhood of dV (if a component of A leaves V, each of its pieces in V touches dV), so N is at most the product over the cubes there of 1 + Σ\_m C^m exp(-g^-d m) (connected sets of volume m through a cube), which is at most exp(C r^d e\_g |dV|). So s|V| ≤ E\_ν H\_0 + log Z\_\#(V) + ε2 g^-d |dV|, that is P|V| ≤ log Z\_\#(V) + ε2 g^-d |dV|.  []

No decay of correlations was used, neither for the hard spheres nor for the whole system.

## 5. Walls are rare
**Lemma 4.** Let |μ - μ0| ≤ √(ε0), assume T(n-1) and |P\_v^(n-1) - P\_l^(n-1)| ≤ c' g^-d / n with c' small against c1 = c0/4. Then T(n).

Proof. Let D be a wall of diameter ≤ n with outside label \#, insides I\_j with labels \#\_j, outside part Ext = V minus D and its insides. Q contains V^c. If D occurs, no cube of Q lies in D or in the I\_j. So the I\_j lie in V, also if V has holes, and the walls in them are not restricted by Q: the complement of I\_j is connected, so a wall in I\_j has its insides in I\_j. For Ext the same Q is kept; it need not contain D or the I\_j. Z\_\#^(n)(Ext; Q) stands above and below and cancels, and nothing else is used about it.

*Numerator.* All cubes within 3r of dD are good. By Lemma 2 along dD the weight of all configurations with the wall D is at most

`2 exp(ε g^-d |D|) Z_#^(n)(Ext; Q) Π_j Z_{#_j}^(n-1)(I_j) X(D),   X(D) ≤ exp( g^-d [ P0|D| - c0|D| + (ε0 + C √(ε0))|D| ] ),`

by (1.1) and Lemma 1. The term √(ε0) comes from μ - μ0. This includes thin necks of D, where Ext and an inside, or two insides, are closer than 1. (Such parts have the same label: two parts with different labels within distance 1 of each other would contain a defect, and its cube would belong to D.) There the terms (a/2) J (ρ-ρ')^2 between different parts are ≥ 0 and are dropped, and replacing them by (a/2) J (ρ-ρ\_\#)^2, with the label \# of the place of ρ, as Z\_\#(Ext) and Z\_{\#\_j}(I\_j) require, costs at most C ∫ ψ within distance 1 of dD, which is small by Lemma 2.

*Denominator.* Because of thin necks, Ext and the insides may be closer than 1 to each other. Let s\_j be the union of the cubes of I\_j within distance 1 of Ext or of another inside. Then |s\_j| ≤ C |dI\_j| and |d(I\_j \ s\_j)| ≤ C |dI\_j|. Take A = D ∪ s\_1 ∪ s\_2 ∪ ... out of V. The parts that remain, Ext and the I\_j \ s\_j, are more than 1 apart; so J does not couple them, walls in different parts do not touch, and Z\_\# of their union is at least the product. By (4.2)

`Z_#^(n)(V; Q) ≥ Z_#^(n)(Ext; Q) Π_j Z_#^(n-1)(I_j \ s_j) exp( g^-d (P0 - ε0 - C √(ε0)) (|D| + Σ_j |s_j|) ).`

(In I\_j \ s\_j the set Q puts no restriction on walls. In Z\_\#^(n-1)(I\_j \ s\_j) walls must not surround cubes outside I\_j \ s\_j; this only makes it smaller.)

*Ratio.* Use Proposition 3 for n-1 twice: for I\_j with label \#\_j, and for I\_j \ s\_j with label \#. With |P\_v - P\_l| = |P\_v^(n-1) - P\_l^(n-1)|,

`Z_{#_j}^(n-1)(I_j) / Z_#^(n-1)(I_j \ s_j) ≤ exp( |P_v - P_l| |I_j| + P_#^(n-1) |s_j| + C ε2 g^-d |dI_j| ).`

By (1.1), Z\_\#^(n-1)(V') ≤ exp( g^-d (P0 + ε0 + C √(ε0)) |V'| ) for every V', so P\_\#^(n-1) ≤ g^-d (P0 + ε0 + C √(ε0)). Hence the factor for s\_j in the denominator pays for P\_\#^(n-1) |s\_j| up to C √(ε0) g^-d |dI\_j|. With |I\_j| ≤ C n |dI\_j| and Σ\_j |dI\_j| ≤ C|D| the probability of D is at most

`2 exp( -g^-d |D| [ c0 - C (ε + ε2 + √(ε0) + c') ] ).`

Here C does not depend on r, and c0 is about r^-d. Take first r so large that the parts of ε and ε2 that stay as g → 0, which fall exponentially in r, are small against c0; then c' small against c0; then g small. So the bracket is at least c0/2; the factor 2 is absorbed because g^-d |D| c0 is large.  []

**Proposition 5 (one μ for all sizes).** There is μ∗ with |μ∗ - μ0| ≤ C ε0 such that T(n) holds for all n at μ∗, for both labels.

Proof. T(0) (no walls) is empty; W\_0 = { |μ - μ0| ≤ √(ε0) }. Where T(n) holds, P\_\#^(n) is convex in μ, and its derivative is the mean number of particles per volume, g^-d (ρ\_\# + error): a cube that is not on or inside a wall is \#-good, so the error is at most ζ + C η + C e\_g \< b/2, by T(n). So P\_l^(n) - P\_v^(n) has a slope between b g^-d and 4b g^-d, with b = (ρ\_l - ρ\_v)/2. Let c3 = c'/(4b),

`w_n = min( c3/n, (√(ε0)/4)(1 + 1/n) ),   W_n = { |μ - λ_{n-1}| ≤ w_n }  for n ≥ 1,`

where λ\_n is the zero of P\_l^(n) - P\_v^(n). Claim: T(n) holds on W\_n, λ\_n exists and lies in W\_n, and W\_{n+1} is contained in W\_n.

Start: at μ0 both pressures P\_\#^(0) are g^-d (P0 ± C ε0), so |λ\_0 - μ0| ≤ C ε0, and w\_1 ≤ √(ε0)/2; so W\_1 lies in W\_0.

Step: on W\_n, which lies in W\_{n-1}, |P\_l^(n-1) - P\_v^(n-1)| ≤ 4b g^-d c3/n, so Lemma 4 gives T(n) from T(n-1). Next, Z\_\#^(n)(V)/Z\_\#^(n-1)(V) is 1/(probability in Z\_\#^(n)(V) that no wall has diameter in (n-1, n]). Such a wall is an outermost one, by Section 2, so its outside label is \#. Add the condition "q is not on or inside a wall with diameter in (n-1, n]" cube by cube, as for (4.1): the insides of such a wall again contain no forbidden cube, so the bound of Lemma 4 holds for these ensembles too, and each cube costs a factor of at least 1 - exp(-c2 n g^-d). Hence 0 ≤ P\_\#^(n) - P\_\#^(n-1) ≤ C exp(-c2 n g^-d) on W\_n. With the slope at least b g^-d this gives λ\_n with |λ\_n - λ\_{n-1}| ≤ C exp(-c2 n g^-d). And w\_n - w\_{n+1} ≥ min(c3, √(ε0)/4)/(n(n+1)), which is larger for all n if g is small, because ε0 is at least a power of g. So λ\_n lies in W\_n and W\_{n+1} in W\_n.

The windows are closed and nested, so some μ∗ lies in all of them.  []

## 6. End
At μ∗ let V be a big cube with density ρ\_\# outside, and n ≥ diam V. Then all rules on walls together say only: all cubes of V within 4r of V^c are \#-good. This concerns the edge alone. So for a bounded box B away from the edge, the law in B given the rest is exactly the Gibbs kernel of the original system, hard spheres with pair energy -a g^d J(g(x-y)) at activity e^{μ∗}. Average over all shifts in R^d in a growing cube and take a limit (fact 2). The limit is a Gibbs state of the original system, invariant under all translations. By T(n) for all n, a given cube lies on or inside a wall with probability at most e\_g, and otherwise it is \#-good. So the density of the limit is within ζ + C η + C e\_g of ρ\_\#. For \# = v and l this gives two states with different densities. For the last statement of the theorem let ζ and η tend to 0 slowly with g (g0 depends on them).  []
