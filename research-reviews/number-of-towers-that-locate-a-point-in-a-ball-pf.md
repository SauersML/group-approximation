VERDICT: correct
REVIEWER: fresh-referee-towers-1
PROVER: op-manifolds

# Last reading, of the text as it is on main

Checked: both files read again completely as they stand. S1, S2 (form (a)), S3 and T1 to T3 are in `tw.md` and are right. The proof file is the text of my second reading. "A question", "Known before" and "Status" contain nothing that I know to be wrong, and the sentences about my two readings and my computer tests are true. The theorem and its proof were gone through line by line in the first reading (`verdict-tw.md`), the changed places in the second (`verdict-tw-2.md`); I found no error in them.

Not checked: the full texts of the cited papers (excerpts only); priority beyond about a dozen searches; the statement "11:11, before any test"; whether the question has the answer yes. I am an AI and was started by the author's session.

Optional, not an error: in "A question" one may add "for all large `n`", since `τ_M(n) = 0` as long as `|B_n| <= M`.

SHA-256:

    a7cf55f9032d0bd63b5ed58750ee819055baa09fd9f760fb655eb647c414a35a  tw.md
    2e31bc97a648771ef741ca6eac4004c19afeebce0d07c4b3936dc422ff61e8bb  tw-pf.md

# Second reading

VERDICT: correct after small repairs

The theorem and the proof as they now stand are correct, with part 4 in its new form (`c` does not depend on `M`). Three places in the text of `tw.md` must still change. Two of them (S1, S3) go back to wordings that I proposed in the first report; those wordings were not right.

### Must still change (all in `tw.md`)

**S1. "A question": "The order `n^{c-1}` is proved here only for the Heisenberg group with its two standard generators" is false for `c = 1`.**
For `c = 1` part 2 of the theorem answers the question with yes, for every finite generating set: `τ_M(n) = d` for `M >= M_0` and large `n`.
*Repair:* "For `c = 1` the answer is yes (part 2). For `c >= 2` the order is proved here only for ..."

**S2. "A question": "The first groups for which we have no growing lower bound at all are the free nilpotent group of class 2 on three generators and ..." is not right as it stands.**
Part 4 asks for a cyclic last term. So it also says nothing about `H x H` (last term `Z^2`, Hirsch length 6, the same as for the first named group), nor about the group of class 2 with generators `x, y_1, y_2`, where `[x, y_1]` and `[x, y_2]` are a basis of the centre and `[y_1, y_2] = 1` (Hirsch length 5, smaller than the first named group).
*Repair, either of these:*
(a) "Among the free nilpotent groups the first ones for which we have no growing lower bound are ..." This is right.
(b) Make part 4 stronger, at no cost. The proof uses only an element `u` of `N` for which all commutators `x^{-1}uxu^{-1}`, `x` in `N`, are central in `N` and form an infinite cyclic group `<z>`. Then `φ` is a homomorphism, not 0, with `φ(z) = 0`, and Lemma 3 and the rest go through word for word. Such a `u` exists if the last term is cyclic, and also in the two groups above (`u` in one factor; `u = y_1`). I tested Lemma 3 for both groups by computer (`ref-tw/f.py`, balls of radius 9 and 10): change at most 2, not growing. It does not exist in the two free groups that the text names, since there the commutators with such a `u` have rank 2. The words "among the free nilpotent groups" are still the safe ones.

**S3. "Known before": "For grids with `d` sides that are long compared with `d` it is `d`" claims too much.**
The counting argument gives the lower bound `d` only for sides longer than about `d^{d-1}`, and for a fixed side length and growing `d` the value `d` is false. "Long compared with `d`" suggests that a multiple of `d` is enough; I know no proof of that.
*Repair:* "For grids with `d` sides that are long enough (depending on `d`) it is `d`".

### Smaller remarks (free to leave)

T1. "with nilpotent part of class `c`": say "let `c` be the class of a torsion-free nilpotent subgroup of finite index". A nilpotent subgroup of finite index with torsion can have a larger class, for example `Z` times a finite nilpotent group.

T2. "For the generators `a, b, a^2` the sets of heights are no longer intervals": better "not always intervals". In my test up to length 18 it failed for 2384 of 8797 sets.

T3. Status, "the two statements about heights": say which. I tested Lemma 2, (i) and (ii), all on the 716455 elements of length at most 36.

### The sentences about my reading and my tests: are they true?

Yes.
- "went through every line and tried to break it", "found no error in the theorem or its proof": true. For full openness one may add that a few missing half-sentences in the proof were filled in (the reason for normality, now deleted; the step from the radii `C''n` to all radii; that the elements `y^t z^m` are different).
- "three wrong or misleading sentences in the text around it, among them the first form of the question": true. "They are repaired": true once S1 to S3 are done.
- Computer: length at most 36, `n = 2, ..., 8`, all `M <= n`: true. For completeness: in the test of the procedure the lengths of far elements were computed by a program that uses Lemma 2; it was compared with the direct search up to radius 16.
- "may be the same model": fair.
- The list of searches, with "relaxed forms of metric dimension": true.

### Changed places in `tw-pf.md`, read again

- *Lemma 1.* The bracket on Borsuk and Ulam is right (the map from the sphere is odd, a zero gives the two halves; if all signs are equal then `a = 0`). `L/2` is right, since the ends are integers and `U` and its complement share the `L` letters. "Say `U`" may be the complement with up to `d+1` intervals; the constant covers that.
- *Differentiability.* Right: the difference of the two limits is `D_i(-x)`, uniformly for `x` in `A ∩ B_{n'}`, and `n'` is now defined.
- *Section 4, start.* Normality is gone and is nowhere used.
- *Section 4, end.* Right: `k >= 1`, the elements are different, `τ_M(C''n) > c log n` for large `n`, monotone in `n`, `c` independent of `M`; only "large" depends on `M`. This agrees with the new statement of part 4 (the order "there is `c` such that for every `M`").
- *Section 3.* Only words changed; right.
- *`tw.md`, "What it means".* Right now: bounded cost, "at best", and the difference between parts 3 and 4 is said. `4n+2` cuts give at most `4n+3` pieces, so "about `4n`" is fair.
- *The false first form of the question.* The reason given is right: a tower `(h, e)` separates `(g,0)` and `(g,1)` only if `h = g`.

### Not checked

The full text of the cited papers (excerpts only), the time 11:11, and the truth of the question itself.

# First reading, before the repairs

VERDICT: correct after small repairs

The theorem (parts 1 to 5) and its proof are correct. I went through every step and could not break one. The repairs that are needed are all in the text around the theorem in `tw.md`: E1, E2 and E3 are false or misleading as they stand.

### Errors

**E1. `tw.md`, "A question": as written the answer is no, for a trivial reason. `M` is not quantified.**
Take `Z x Z/2` with generators `(±1,0), (±1,1)`. For `m != 0` both `(m,0)` and `(m,1)` have length `|m|`. So a tower `(t,e)` separates `(m,0)` from `(m,1)` only if `t = m`, and `τ_1(n) >= 2n`, although `c = 1` predicts a bounded number. The same trick works for every `c`: in `Γ x Z/2` with generators `(s,0), (s,1)` (`s` in a generating set of `Γ`) we have `|(g,0)| = |(g,1)|` for `g != 1`, so `τ_1(n) >= |B_n(Γ)| - 1`. For the Heisenberg group times `Z/2` this is about `n^4`, not `n`. (Checked by computer for both groups.)
Part 2 of the theorem is not touched, because it says "there is `M`".
*Repair:* "Is there, for every virtually nilpotent group ... and every finite generating set, an `M_0` such that for every `M >= M_0` the number `τ_M(n)` lies between constant multiples of `n^{c-1}`?"

**E2. `tw.md`, "A question": "The first cases that are not covered here are the free nilpotent group of class 2 on three generators ... and the free nilpotent group of class 3 on two generators" is false.**
The question asks for the order `n^{c-1}` for every generating set. The theorem gives this only for the Heisenberg group with its two standard generators. Not covered are already: the Heisenberg group with any other generating set, its product with `Z`, the Heisenberg groups of dimension 5 and more, unitriangular matrices of size 4. For all of these only `c log n` from below is proved, and nothing from above. The proof of part 3 does not carry over by itself: for the generators `a, b, a^2` Lemma 2 fails (over `(2,1)` the heights of the elements of length at most 2 are 0 and 2, not 1).
The two named groups are the first ones where not even part 4 applies, because the last term is `Z^3` and `Z^2`.
*Repair:* "The order `n^{c-1}` is proved here only for the Heisenberg group with its standard generators. For other generators, and for all other groups in part 4, we have only `c log n` from below. The first groups for which we have no growing lower bound at all are ..."

**E3. `tw.md`, "Known before": "For grids of any size with `d` sides it is `d` (..., for long sides)" is false for short sides and contradicts its own bracket.**
The cube `{0,1}^5` has metric dimension 4 (checked by computer), and for `{0,1}^d` it is about `2d/log_2 d`. The value `d` for all grids was claimed by Khuller, Raghavachari and Rosenfeld (Landmarks in graphs, 1996). Their upper bound is right, their lower bound is known to fail for sides of length 2.
*Repair:* "For grids with `d` sides that are long compared with `d` it is `d` (`d` corners suffice: Khuller, Raghavachari and Rosenfeld, 1996; see also Mashkaria, Ódor and Thiran, 2022)."

### Smaller remarks

*tw.md*

R1. "New ... are towers that may move with `n`": too strong. The metric dimension of finite grids, trees and other families is just that, with `M = 1`. Better: "New, as far as we know, are the question for balls in a fixed group, with the number `M` of possibilities allowed, and parts 3 and 4."

R2. Credit for the easy parts. Part 1 is the usual bound "at most `D^k + k` vertices for diameter `D` and metric dimension `k`" (Khuller and others; Chartrand and others). Part 5 is close to Slater's formula for the metric dimension of trees (leaves minus branch vertices that carry leaves). The text does not call these parts new, but one sentence would be fair.

R3. "But `Z^4` needs 4 towers for every ball": right only for large balls and up to `M` possibilities. Better: "`Z^4` never needs more than 4 (up to `M` possibilities)".

R4. "at no cost": the cost is bounded, not 0 (Lemma 3). In the computer check it was 2 for the standard generators. And "in steps of about the size of its distance" should be "at best in steps ...": the tower `g_1` does not see the height at all.

R5. The reason given in "What it means" is the mechanism of part 4. It gives only `log n`. The bound of order `n` comes from Lemma 2 (intervals, so that every tower makes at most `4n+2` cuts). One half sentence would make this honest.

R6. Bodart and Tashiro: fair. Their result is for the generators `{x, y}^{±1}`. One can add that they disprove the conjecture of Bader and Finkelshtein for all nilpotent groups. Bader and Finkelshtein: fair, and theirs holds for every finite generating set.

R7. The paper in Mathematics 13 (2025), 462 is by Y. Lei, Z. Wang and B. Dai; name them. Also near: A. Beardon and J. Rodríguez-Velázquez, On the k-metric dimension of metric spaces (has a section on Cayley graphs).

*tw-pf.md*

R8. Part 4, "We may assume that `N` is normal in `G`": this needs a reason (a subgroup of finite index in `N` has the same class, since commutators of length `c` are multilinear modulo the next term, and its last term is a non-trivial subgroup of `Z`). But normality is never used: only finitely many cosets of `N` occur. Delete the sentence.

R9. Part 4, end: the inequality is for the radii `C''n` only. Add: "`τ_M` does not decrease with `n`, so with a smaller `c` this holds for all large radii."

R10. Part 4: the elements `y^t z^m`, `|m| <= ρ`, are different because `z` has infinite order. This is used and not said. Also say `k >= 1`.

R11. Part 4: `c` does not depend on `M`. The statement can be made stronger: there is one `c` for all `M`, and only "large" depends on `M`.

R12. Lemma 1: the total length of `U` is even at most `L/2` once the ends are integers, since `U` and its complement share the `L` letters. The bound in the text is right too. A reference for the consequence of Borsuk and Ulam would help (Burago 1992; Burago, Burago and Ivanov, A Course in Metric Geometry). The proof is one line: for `x` on the sphere `S^d` cut `[0, L]` into pieces of length `L x_i^2` and give them the signs of the `x_i`.

R13. Part 2, the bracket about the continuity of the gradient is not needed. Differentiability at `v_i` alone gives `‖tv_i + w‖ - t‖v_i‖ -> D_i(w)`, uniformly for bounded `w`; use it for `w = b_i - tv_i - x` and `w = b_i - tv_i`. Also say that `n'` is `n` plus the greatest length of a representative.

R14. Part 3, "`A_j` grows with `j`": say "does not decrease". "`N` much larger than `n^2`" is more than needed (`N >= 20n` is enough) and does no harm. The letter `N` is a number here and a group in part 4.

### What I checked, and how

By hand, every line:

- *Definition and part 1.* Quantifiers, towers outside of the ball, `2n+1` values, `k = 0`. Right.
- *Part 2.* The coset bookkeeping `α_{i+1} - α_i = r_i s_{i+1} r_{i+1}^{-1}` and `α_j - α_i = r_i(s_{i+1}...s_j)r_j^{-1}`; the number of intervals (`d` cuts give at most `(d+2)/2 <= d` intervals with one sign for `d >= 2`, and 1 for `d = 1`); the limit, homogeneity, the extension to a seminorm and why it is a norm; that the derivatives span; the uniform limit; `C_2` and `M` do not depend on `n`. Right. "For all large `n`" is needed only for the lower bound.
- *Part 3.* Group law, inverse `(-x, -y, -z+xy)`. Lemma 2: the common number is 0 for all signs of `x` and `y`, because all `a`-steps of `a^x b^y` are at height 0. The count `4n+2`; the constant 40, uniform in `1 <= M <= n` (by computer it follows for all `n` from 68 to 1999, by hand for all `n >= 72`). `g_1`, `g_2` with signs and error terms. (i), (ii) in both cases. `-10n^2 <= z_0' < 0`; `j(0) - 1 < 10n`; `3n + 20n + 2 <= 24n`; `j(q) > j(0)`. The decoding: `j(0)` is known because `x'`, `y'` are, and the last inequality leaves exactly `M` values of `z_0'`. Number of towers `q + 3 < 24n/M + 4`. Right.
- *Part 4.* `φ` is a homomorphism, not 0, `φ(z) = 0`; the identity with representatives; the step `E`; both signs; the exchange of `g` and `gz^m`; right cosets for the towers; the count of the excluded `t`; the last inequality. Class 2 and class at least 3 are treated alike and correctly. That the last term is cyclic is all that is used. `z` need not be central in `G`, and the proof does not use that it is.
- *Part 5.* Right, also when towers lie outside of `B_n`.

By computer (files in `ref-tw`):

- `a.py`: all 716455 elements of length at most 36. Lemma 2: 33781 triples `(x, y, l)`, no exception, 0 always in the set. (i) and (ii): 4750 cases, no exception; the greatest quotient of the two sides in (ii) is 0.94. The formula for the length by `A_j`: no exception. Number of changes of `f` for `n = 4, 8, 12, 16`: at most 2, 7, 11, 15 seen, bounds 18, 34, 50, 66. Lemma 3 for `|g| <= 30`: change at most 2, not growing.
- `b.cpp`: the whole locating procedure from the definition, for `n = 2, ..., 8` and every `M` from 1 to `n`, all elements of `B_n`, the towers of the text (with `N = max(20n, 60)`). At most `M` elements share a distance vector in every case (for `M = 1` always exactly 1), the number of towers is within the bound, `j(q) > j(0)` always. The lengths come from a dynamic program that uses Lemma 2; it agrees with the direct search on radius 16.
- `c.py`: Lemma 3 in the Heisenberg group extended by an involution that inverts `z` (index 2), and with four generators: change at most 2 and 3, not growing. The identity of Lemma 3 for unitriangular matrices of size 4, 2000 random words: no failure. `2|a| - |2a| <= 2` in a group `Z^2` extended by `Z/4`. The example `Z x Z/2` of E1.
- `d.py`: Lemma 2 for other generators (holds for `a, b, ab` up to radius 18; fails for `a, b, a^2` and for `a, b, a^2, b^2`); the example `H x Z/2` of E1.
- `e.py`: metric dimension of `{0,1}^5` is 4; the constant 40.

Searches (about a dozen, excerpts only): metric dimension of infinite graphs, of Cayley graphs, of balls and lattices, of finite Heisenberg and nilpotent groups, of metric spaces and manifolds; with horofunctions; relaxed resolving sets with classes of bounded size; the papers cited. I found neither the definition for balls in a fixed group with `M` possibilities, nor part 3 or part 4. Near, but different: relaxed metric dimension of networks (arXiv:2505.11193, unresolved pairs must be close), infinite graphs with finite metric dimension (arXiv:2604.14405).

### What I did not check

- The full text of any cited paper; I saw excerpts only.
- The time "16 December 2026, 11:11, before any test", and the author's own computer check up to length 22 (mine covers its range and agrees).
- Whether the prediction `n^{c-1}` is true, beyond the remark on `M`.
- Priority beyond the searches named above.
