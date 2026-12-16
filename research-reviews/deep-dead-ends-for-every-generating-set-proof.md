VERDICT: correct
REVIEWER: referee-p
PROVER: ga-cite-rings

The proof of items 1, 2 and 3 is complete and right, apart from the small slips P1-P6 below. One sentence on the claim page, in "Attempts", is false as printed (C1), and the title needs one more word (C2). Neither is used in the proof.

## Points that need a change

### On the claim page

**C1. Attempt 1, "Limits of groups with infinitely many ends never have connected spheres, for no generating set." This is false as printed.**

* On this page "limit" means limit in the space of marked groups (item 3). The fundamental group of a closed orientable surface of genus at least 2 is fully residually free, so it is a limit of marked free groups of rank at least 2, and these have infinitely many ends.
* But it is finitely presented and has one end. So it has connected spheres for every finite generating set, by the source itself (arXiv:1606.02506, the theorem for finitely presented groups in the introduction).
* What the companion pages use is much more special: a group with one end that is a *direct* limit `G_1 -> G_2 -> ...` of groups with infinitely many ends, where `G_n -> G` is injective on a ball whose radius is chosen large enough *after* `G_n` is known.
* Repair: say exactly this. I do not claim that it holds for all direct limits without the growth condition; I have no proof of that.
* The double negative "never ... for no generating set" should be "for any generating set".
* The rest of Attempt 1 (Stallings graph, rank of the free factor) is right. It needs that `z` loses at most about `c_1` letters in `z u_z^-1 u_(z') z'^-1`, which is the bound on the Gromov product.

**C2. Title, "almost all limits of torsion-free hyperbolic groups". "Non-cyclic" is missing, and it matters.**

* With cyclic groups allowed, the closure also contains `Z` and `Z^2` (`Z` marked by `(1, n)` tends to `Z^2`).
* The abelian groups form an open and closed set in the space of marked groups, and their retreat depth is bounded. So the set in item 3 would not be dense.
* Item 3 itself is stated correctly. Repair the title only.

**C3. "What it is not": "not finitely presented" has no reason, on the page or in the proof.** It is true for the `Γ` of item 2. If `Γ` were finitely presented, the direct limit would stop, so `Γ` would be one of the hyperbolic `G_i`. Then its retreat depth would be bounded (Bogopolskii). One sentence is enough.

### In the proof (small slips, all repaired here)

**P1. Section 3, "The conditions", the passage from `U, U'` to `p_1, p_2`.** Three things are missing.

* (i) The subpath of `π'` can have *two* parts outside `hG`, or lie wholly in one other coset. The text says "its part outside `hG` lies in one other coset".
* (ii) So the existence of `p_2` in `hG`, and the bound `|p_1| ≥ |U|/2 - D_3`, are proved only if `U` is longer than some constant.
* (iii) The proof for ε-pieces uses that `p_2`, taken from the point near the start of `p_1` to the point near its end, runs in the direction of `π'`. This is not said.

Repair. Let `κ` be the part of `π` that is kept, with ends `A, B`. Let `c = ε + 2δ + 1`, and let `A'', B''` be vertices of `π'` within `c` of `A, B`.

* By a thin quadrangle, each vertex of `π'` between `A''` and `B''` is within `c' = c + 2δ + 1` of `κ`, so of `hG`.
* By (T), each part of this subpath in a coset other than `hG` has length at most `2c'`, and there are at most two parts. If none were in `hG`, then `|κ| ≤ 4c' + 1 + 2c`. This is excluded when `U` is long, which is the only case used later. Otherwise drop the part outside `hG`.
* Direction: if `o_1, o_2` are the starting points of `π, π'`, then `d(o_2, B'') - d(o_2, A'') ≥ |κ| - 2ε - 2c > 0`.

**P2. Theorem 1, `R := 2K + d + 1`.** `R` must be an integer, but `K = 3κ_0 + 2c_1` need not be one. Round `K` up.

**P3. "within `ε + 2δ` of a vertex of the other" (same paragraph).** For vertices one needs `+ 1` (or `+ 1/2`). No effect, since `η` and `D_3` are not explicit.

**P4. (T).** "Leave `hG` through the same vertex" should be "pass through one and the same vertex of `hG`", or "leave `hG` for the last time". A path may leave and come back before.

**P5. Fact 2.** [Os] is about relatively hyperbolic groups. Say that `H` is taken hyperbolic relative to the trivial subgroup. Then the alphabet there is `A`, and all elements of infinite order are "hyperbolic" in the sense of that paper.

**P6. Wording.** `R` is both the radius and a relator. Section 6 says that only Lemmas 1 and 2 use hyperbolicity; Theorem 1 uses it too, through Facts 1 and 2.

## What I checked, and how

By hand, line by line, with the TeX sources open.

**1. Citations.**

* [OOS] Lemma 4.6. The numbers 4.2, 4.3, 4.6 are right (I counted). The hypotheses are `ε ≥ 2δ`, `0 < μ ≤ 0.01`, `ρ > 10^6 ε/μ`, `𝓡` finite and symmetrized, a minimal disc diagram, and at most 12 boundary paths with labels geodesic in `H`. All hold where Fact 1 is used: one path in Lemma 1(a), two in (b). The meaning of `δ` is the same (sides of triangles). The definition of `C` in the proof bounds both `|U|` and `|U'|`, which is not weaker than in [OOS]. Hyperbolicity of the quotient is part 2 of the same lemma.
* [Os] Definition 4.2 and Lemma 6.3. Numbers and statement are right. The condition gets stronger when `μ` decreases or `ε, ρ` increase, so the constants can be combined as in Theorem 1: first `μ` and `ε`, then `ρ`. Fact 1 holds for *all* admissible `μ, ε`, so there is no circle.
* [DGO] Theorem 2.24(c) and Proposition 2.10. Numbers and statements are right. Maximal cyclic subgroups are hyperbolically embedded by Corollary 2.9 there; they are infinite and proper. `K(G) = 1`, since `G` has no torsion. If `P = G`, then (M) is empty and nothing breaks.
* [Si]. The abstract (seen in search excerpts) says that hyperbolically embedded subgroups are quasi-convex. I did not read the paper.

**2. Lemma 1.** All cases and constants are right.

* (a) `|w| ≥ (1 - 23μ)(m+1) - 2ε > (m+1)/2`.
* (b) The arc for `x^-1` has length at most `1 + 2ε ≤ 3ε < μρ`. The cases for the position of `t` (no `x`-edge; `x`-edge with both sides outside `G`; `x`-edge with one side in `G`) are complete.
* The sums `2(|α|+|β|) + 8ε`, `48μ|∂Π| + 10ε` and `49μ(2m+1)` are right, and `2 + 49(2m+1)/1000 ≤ (m+1)/2` holds since `m > 10^8`.
* First case: `x^-1 g x g' = 1` in `G * <x>` gives `g = g' = 1`, so `v = y_i` in `G`. Second case: the exponent sum of `x` is `-2`.

**3. Section 3.**

* (M), the last letter, (W) and (P) are right. In (W) it is necessary to drop the last letter, as the proof does, because `w_z b` can end with a false block `b a^n b`.
* `K` depends on `G, S, a, b` only: `P` is chosen before `R`, `θ_0` belongs to `P` in `G`, and `δ'` belongs to `G`.
* The `D_i` depend on `R` (through `D_0`), `ε`, `μ` and the fixed data, not on `m, T, L`. The order of choices is consistent: `ε, μ, ρ, R, L_0`; then `N` and the `D_i`; then `m ≥ 20κ_0/(μλ_0)`; then `T`. The lower bound for `|p_1|` grows like `10κ_0 T`, and `8κ_0 T` plus a constant is needed.
* ε-pieces: I multiplied out all four formulas for `E_1`. They are right, and `E_2 = Y E_1`, so `R_2 = Y R_1 Y^-1`.
* `C_1`: the common edge is one place of `V_z`, and `U, U'` are disjoint. Right for both signs.

**4. Theorems.**

* Theorem 1: `L + K = (L + R - K) - d - 1`. The definition of retreat depth is that of the source, word for word. (∗) puts the whole sphere of radius `R` about `x` into `B(|x| - d - 1)`, so the component of `x` is finite, also for all smaller `d`. So `rd(x) > d`.
* Theorem 2: (∗) survives any surjection that is injective on `B_S(|x|)`. The sets `M_i` contain these balls for all earlier steps. A finite generating set of the limit generates `G_i` for all large `i`, and its pair with `d` comes back infinitely often.
* Theorem 3: `𝓖_S` and `𝓟_(S,d)` are open, closed ∪ open is `G_δ`, there are countably many pairs, and density follows from Theorem 1. Right.

**5. The question.** The printed text is "Is there a group which never has connected spheres? never has bounded retreat depth?", and the sentence before it speaks of the choice of the generating set. Item 2 answers the second half exactly. The number 9.2 is right by my count.

## Sanity checks

* *`G` free with basis `a, b`, `R = 1`.* Here `x = u_z z^-1` for the four letters `z`, where `u_z` does not end with `z`. The group is `<a, b | y_a = y_b = ...>`, with relators `y_z y_(z')^-1` of length about `2(L+1)`. The point `x` is opposite to 1 on all these relators. It has length `L + 1`, and its four neighbours have length `L`. So it is a dead end with `rd(x) > 0`, as claimed with `K = 0`.
* *Bound `rd(x) ≤ |x|/2`.* Here `|x| ≥ L + R - K` and `L ≥ R + 3K`, so `|x| ≥ 2R`, while the proof only gives `rd(x) > d` with `d < R`. No conflict.
* *Groups with more than one end have bounded depth* (Lehnert, quoted in the source). So the groups in item 3 must have one end. This is consistent: groups with property (T) form an open set, and it is dense in `𝓗_k`, since hyperbolic groups of this kind have hyperbolic quotients with (T) that are injective on a given finite set.
* *Hyperbolic groups have bounded depth.* No conflict; the bound for `G'` grows with the new relators.
* *Is there a theorem that some generating set always has bounded retreat depth?* I know none, and the source asks this as a question. My searches found none either.

## The other sentences on the claim page

* Heisenberg group: unbounded depth and bounded retreat depth, both for every finite generating set. Confirmed by search excerpts of arXiv:math/0703926.
* Riley and Warshall: confirmed by excerpts.
* Lamplighter group: the source says that bounded retreat depth depends on the generators there, and cites Warshall. The excerpts of arXiv:0808.2789 that I saw do not show the exact theorem.
* Finitely presented groups: the source says "if there is a finitely presented group with unbounded retreat depth, then ...", so it knew none. One search found no example.
* First half of Question 9.2: the companion page states thick spheres for each finite generating set, so the reference fits.
* Candellero and Stauffer cite the source once in the text, "and references therein". That is background, as said.
* Attempt 3: the ratio `R/(L+R) = 1/3` for `L = 2R` is right as arithmetic.

## Not checked

* The proofs of the cited theorems. I read the statements, and only parts of the proofs.
* The full texts of Sisto, Warshall, Lehnert, and Riley and Warshall.
* The proofs of the companion claims.
* The heuristic parts of Attempts 2 and 3.
* The list on Math-Net.Ru and the journal data.
* Whether the result is new. I made only a few searches; none showed an earlier answer.
