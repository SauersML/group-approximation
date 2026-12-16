VERDICT: correct
REVIEWER: fresh-referee-free-products-1
PROVER: op-manifolds

# Last reading, of the text as it is on main

Third reading, of the text with these SHA-256 sums:

- `le.md` cb8ed402165bb430d26abc99c41b76db9cdd814badd1ef0504668273ca84206a
- `le-pf.md` bda5446fa3a4edbf03f26f19def5dab8719fe9b9f37052991b0b958ab470a81d

**Checked.** O1 to O6 are worked in correctly.

- *"Larger groups do not help" (end of Step 7).* I went through all cases of the closed path of length 2. One edge and back, not a loop: the vertex groups are `Z^2` and an infinite cyclic group, and `g` is `x v^r`. One loop and back: `g` is `x v y v^{-1}`. The same loop twice in one direction: excluded for the reason given. Two different edges between two vertices: one circuit, `g = x v`, exponent sum 1 or -1. Two different loops at one vertex: the graph would have rank 2, which is impossible. The two added explanations are right.
- *le.md.* `g = a t^2` is covered by Corollary 5.20, and the group is measure equivalent to `F_2` by the theorems named there. The new wording of "New here are ..." and of the sentence on `[a,b]` is right. The changed sentence about me in "Status" is true.
- Everything else I compared by reading with the text of my second report and saw no change. I had no copy of the old files for a mechanical comparison.

**Two optional half-sentences.**

- In "Larger groups do not help", "`Z^2` is one of the vertex groups": a vertex group that contains `Z^2` could also be all of `Γ`. This is excluded because `g` has translation length 2 and fixes no vertex.
- "the reader named on the claim page": the page describes the reader but gives no name; "described" would be exact.

**Not checked.** The idea of the paragraph on larger groups is mine, so my check of it is not independent, as "Status" says. The quoted theorems and Lemma 5.17 were not proved again. No new search and no new simulation. arXiv:2607.22303 was not opened.

# Second reading

VERDICT: correct

Second reading, of the text with these SHA-256 sums:

- `le.md` bfb51f98116359ba8eb5c63d2a6b08aa7be9497cec9cfc5adb01772765da1589
- `le-pf.md` 0ba53c4235e6c13969b975fca9be88e12d8a122616f193f5970f9fd20a06f81a

I read both files again from the first line to the last. E1 to E4 and R1 to R10 of my first report are repaired. I found no new error. Nothing has to change. The points below are optional.

## Optional points

- **O1. le.md, "Known before", the example `g = a t`.** The sentence is true but shows little. The automorphism `t -> a^{-1} t` maps `a t` to `t`, so `<a t>` is a free factor in the ordinary sense and the group is simply `Z^2 * Z^2`. Take `g = a t^2` instead. (My first report had the same weak example, `g = ab`.)
- **O2. le.md, "Known before", "New here are, as far as we know, the other elements `g`".** The elements of Alonso come only in a later sentence, and the case of free groups is on the other page. "Apart from these, the free groups and the elements of Alonso below" would be exact.
- **O3. le.md, "shown at the end of the proof page".** It is at the end of Step 7; Step 8 comes after it.
- **O4. le.md, Attempts.** "`F_2` is not a free product in which `[a,b]` lies in a factor": insert "nontrivial" before "free product".
- **O5. le-pf.md, the example.** Three half-sentences would close small gaps for a reader: both factors are nontrivial, because they contain elements of infinite order; for `Γ = Γ_0 * <u>` only the order `Γ_0 ≅ Z^2` occurs; and the list `x_1, ..., x_r` is determined by the conjugacy class up to rotation (conjugacy in free products).
- **O6. le-pf.md, the example: one can say more.** The paper of Conley, Gaboriau, Marks and Tucker-Drob also has Lemma 5.17: if `A <= B <= C` and `A` is a measure strong free factor of `C`, then it is one of `B`. A critical reader will ask whether `a t b t^2` gets one of the two forms in a *larger* group. It does not. Let `Γ = Z^2 * <t>` lie in `Δ = Γ_0 * Γ_1` or `Δ = Γ_0 * <u>`, and let `g` have one of the two forms in `Δ`. Then `g` has translation length 2 on the Bass-Serre tree of `Δ`, and `Γ` acts on this tree with trivial edge stabilizers. In the quotient graph of groups of `Γ` one vertex group is `Z^2`, and what remains is free of rank 1. The axis of `g` gives a closed path of length 2. If it goes through one edge and back, both turns need a nontrivial vertex group. So `g` is `x t^r` or `x t y t^{-1}` for a free product decomposition of `Γ` itself. If it goes through two different edges, it runs once around the only loop, and `g` is primitive, with exponent sum `1` or `-1`. The page excludes all of this. So the two corollaries together with Lemma 5.17 do not give the example.

## What I checked in the new parts

1. **(1b)** with `m+2` consecutive orbits: correct. There are `m+1` transition points and `m` letters, for both directions.
2. **Step 3.** The second, fourth, ... points are `2^{l(k+1)}` in number for every `l`, also for `l = 1` with the odd `N_1`. Between two candidates of `c`, in one interval or in two, there is always another point of `c ∩ K`, so `n >= 2` and (1c) applies. The estimate for `β_l` is right for all `l >= 1` and `k >= 0`. The independence used in (4a) is now true.
3. **Freeness in Corollary 1.** Correct. `X_B` has no atoms because `B` is infinite and acts freely.
4. **The example `a t b t^2`.**
   - *Decompositions.* `Z^2` is freely indecomposable and `Γ` has free rank 1 beside it. So two nontrivial factors are a conjugate of `Z^2` and an infinite cyclic group (Kurosh), and isomorphisms of the factors give an automorphism of `Γ`.
   - *Automorphisms.* The list is complete. The conjugation of `Z^2` alone by `t` is the inner automorphism of `t`, since `t` commutes with itself.
   - *Invariant.* The exponent sum of `t` changes at most its sign. `t -> v t w` adds `v + w` to every `x_i`. Automorphisms of `Z^2` are injective, inner ones rotate the list, and `t -> t^{-1}` gives words with negative exponents, for which the same argument works. For `g` the three elements are different; for `x t^{±3}` two are equal. So the claim holds.
   - *Not a proper power.* `g = h^k` with `k >= 2` forces `k = 3`, and then all three `x_i` are equal. Correct.
   - *By machine.* 20000 random products of the listed automorphisms, applied to `g` and to `x t^3`: the invariant was never violated.
   - *Quotation.* Corollaries 5.19 and 5.20 are quoted correctly, also "for every free action" and "arbitrary countable groups".
5. **The Proposition and Step 8.** Correct. After removing finitely many edges the Cayley graph has finitely many components, so `V` and `V'` each contain an infinite one. The second statement needs only that almost every edge has a finite side, and that is what is assumed there. The third follows.
6. **le.md.** Corollary 2 now has the condition on the basis. The sentences about Bridson, Tweedale and Wilton are right. The reason why `F_2 *_{<[a,b]>} Z^2` is one-ended is right (O4 is only wording). The thesis has the title and year given, and Proposition 9.2.4 says what is claimed. The sentence quoted from arXiv:2507.03195v1 is on page 5, word for word.
7. **"Status".** The sentences about my reading are true, including "it read the repaired text". I am a separate agent, started from the same session.

## Simulation of the new rule

- *Exchange step*, small runs with `k = 1` for `Z/2 * Z/3`, `Z/3 * Z/3`, `Z/2 * Z` and `Z^2 * Z` (as before: levels above 2 taken as good, bounded look backwards). (P) and the order of the levels held for all 140 final intervals that were followed, and all 88 removed edges from which a run started were reconnected. For `Z^2 * Z` these are 9 intervals and 6 edges.
- *Independence.* In two short runs 75 of 960 intervals of level 1 were bad, a little more than the bound 1/16 (60 expected at most, about two standard deviations). So I tested the claim directly with four candidates and 24025 samples (`Z/2 * Z/3` and `Z/3 * Z/3`). No other line was used twice, each candidate failed in about half of the cases, and all four failed in 5.8 per cent, below the bound of 6.25 per cent. The excess was chance.
- Only level 1 was tested in this way. The bounds for higher levels rest on the proof.

## Not checked

- The quoted theorems, now including Fouxe-Rabinovitch, Grushko and Kurosh.
- The estimate in "Attempts" on how often long detours occur. The page itself calls it an estimate and not a proof.
- Novelty beyond the searches of my first report. I made no new search.
- arXiv:2607.22303 was not opened. I did not read the other verdict files.

# First reading, before the repairs

VERDICT: correct after small repairs

The Theorem, both corollaries and the Proposition hold. One sentence in the proof of the Theorem (Step 3) is false as printed. It is repaired in one line, and nothing after it changes. One statement needs a missing condition, one credit is missing, and one sentence about another paper has no support in that paper.

## Errors

### E1. le-pf.md, Step 3: "By (1c) no other line contains two candidates of `c`" is false

*Place.* Step 3, second paragraph, with its consequences "independently for all candidates of `c`" and "the intervals of `c` are bad independently of each other". The last one is used in (4a).

*Why.* `N_1 = 2·2^{k+1} + 1` is odd. So the first, third, fifth, ... points of an interval of level 1 include its last point `x`. The first point of the next interval is a candidate too, and it can be `gx`. For these two, (1c) says nothing: it needs `n >= 2`. With `n = 1` the two edges span `m + 1` sets `T_a`, and (1b) allows exactly that many. (In the text for free groups all `N_l` were even, so the problem is new.)

*It really happens.* Let `Γ = Z/2 * Z/3 = <a> * <b>`, `s_1 = b`, `s_2 = a`, `g = ab`. This `g` satisfies all conditions of the Theorem. Let `c = <g>x` and `c' = <g>b^{-1}gx`; `c' ≠ c`. The line of `c'` runs `b^{-1}gx -> gx -> bx -> b^2x`. If the tree on `{x, bx, b^2x}` has centre `x`, and the tree on the `b`-orbit of `gx` has centre `bgx` or `b^2gx`, then `ℓ_{c'}` contains `e(x)` and `e(gx)`. In my simulation another line contained both edges in 88 of 300 samples for this group, in 40 of 300 for `Z/2 * Z`, and in 59 of 300 for a word with `m = 6` in `Z/4 * Z/5`.

*Repair (one line).* Take as candidates the edges `e(x)` for the second, fourth, sixth, ... point `x` of `I` (or: first, third, ..., but never the last point). Then two candidates of `c`, in the same or in different intervals, are always `e(x)`, `e(g^n x)` with `n >= 2`. Their number is exactly `2^{l(k+1)}` for every `l >= 1`, and

`β_l = (1 - 2^{-lk})^{2^{l(k+1)}} <= exp(-2^l) <= 1/2`

holds as before, also for `l = 1` and for `k = 0`. The words "There are at least `N_l/2`" and the exponent `N_l/2` must be changed.

*How much depends on it.* Little. (4c) uses only the bound for one interval, given the partition of `c`, and inside one interval the candidates are fine. (4a) needs independence, but only for infinitely many intervals, and one can choose them pairwise not adjacent. So the Theorem is not in danger even without the repair.

*When it happens.* Only if `m` is even and some `s_i` has order 2. Suppose `m - 1` consecutive letters agree. In the same direction the last letter then agrees too, so `g` is a proper power. In the opposite direction there is a reflection `ρ` of `Z/m` with `s_{ρ(p)} = s_p^{-1}` for all `p` except one, and the exception is a fixed point of `ρ`. If `m` is odd, `ρ` exchanges two neighbours, which then lie in the same factor; this is impossible. If `m` is even, `ρ` has a second fixed point, and that letter is its own inverse. So for torsion-free factors, in particular for Corollary 2, the printed sentence is true (but not proved by (1c)).

### E2. le.md, Corollary 2: a condition is missing

"the limit groups `Γ *_{<g>} Z^n`" does not say how `<g>` lies in `Z^n`. The proof takes `g` as a member of a basis. Without this, measure equivalence to `F_2` is still true (Corollary 1), but the group need not be a limit group. For example, for `n = 1` and `g = t^2` one adjoins a square root of `g`. Bridson, Tweedale and Wilton write "`Z` is a direct factor of `Z^n`". *Repair:* add "where `g` is identified with a member of a basis of `Z^n`". The double should be said to be along the identity of `<g>`.

### E3. le.md, "Known before": an earlier result on exactly this kind of group is missing

C. Conley, D. Gaboriau, A. Marks and R. Tucker-Drob, arXiv:2104.07431v3, Section 5.5:

- Corollary 5.19: for a countable group `Γ` and `γ, δ` in `Γ` of infinite order, `γ t δ t^{-1}` generates a measure strong free factor of `Γ * <t>`.
- Corollary 5.20: for countable groups `Γ_0, Γ_1` and `γ_i` in `Γ_i` of infinite order, `γ_0 γ_1` generates a measure strong free factor of `Γ_0 * Γ_1`.

The factors are arbitrary countable groups there, and the splitting holds for *every* free action. le.md names only Alonso for free products, and cites this paper only for surfaces. For torsion-free factors Corollary 5.20 covers every `g` with `m = 2` (also with more than two factors: put the other factors into `Γ_1`). With Gaboriau's theorem on amalgams, the example `(Z^2 * Z) *_{<g>} Z^2` was therefore already known for `g = ab` and for `g = a t a' t^{-1}`. *Repair:* credit both corollaries, say that the Theorem is new for the other elements, and choose an example `g` that is not of these forms up to automorphisms. The Theorem itself is not contained in these results.

### E4. le.md, Attempts: "for surfaces such trees are known (Conley, Gaboriau, Marks, Tucker-Drob)"

"Such trees" are trees with shorter (much rarer long) detours. I searched the full text of v3 for "detour", "length" and "integrab": the paper proves treeability by a one-ended forest in the dual graph and gives no bound on the length of a path from `x` to `sx`. By the Proposition of le.md itself this length is not integrable for surface groups either. *Repair:* delete the clause, or say "for surfaces treeings of another kind are known; we do not know how long their detours are".

## Smaller remarks

- **R1. What the Proposition shows about the method.** It does not prove that the method must fail after one step. It speaks of pairs `(y, s)` whose path crosses `e`, and of *some* edges. The method needs finitely many *axes of g* through `e(x)` for a set of `x` of positive measure only. A path from `y` to `sy` can cross `e` while the axis turns back and does not. The text says "need not be so any more", which is fair, but one sentence should say that this is a strong hint and not a proof. The proof gives more than is stated and fits the purpose better: *every* edge with two infinite sides is crossed by infinitely many pairs, because `G` has one end, and every edge of a bi-infinite geodesic has two infinite sides.
- **R2. "The groups of the second step".** The example `F_2 *_{<[a,b]>} Z^2` is the group *after the first* step. Say so.
- **R3. The example is one-ended; a reason would help.** Let the group act on a tree with trivial edge stabilizers. `Z^2` fixes a vertex, so `[a,b]` does. `F_2` is freely indecomposable relative to `[a,b]`, so `F_2` fixes a vertex. `[a,b]` fixes only one vertex, so it is the same one.
- **R4. Proper powers.** The statement for treeable groups is Proposition 9.2.4 of Alonso's thesis, not in arXiv:1202.0571, which is the only work of Alonso cited on the page. For free groups the remark is due to Gaboriau.
- **R5. "A yes to both".** In Bridson, Tweedale and Wilton a yes to the question for towers alone gives all limit groups.
- **R6. The second question for free products of free abelian groups.** A maximal abelian cyclic subgroup can also be conjugate to a factor `Z`. That case is trivial (a free factor), but the Theorem does not contain it. Half a sentence is enough.
- **R7. (1b).** The common part can a priori be infinite. Say: "if there are more than `m+1` such sets, take `m+2` consecutive ones `a_0, ..., a_{m+1}`".
- **R8. (4a).** "larger than all levels from `I` on" should be "larger than the levels of `I` and of all intervals between `I` and it".
- **R9. Step 7, "This is a free pmp action".** True, but give the reason. If `h ≠ 1` fixes a coset, it acts on that coordinate as a non-trivial element of a free action. Otherwise a fixed point has two coordinates of which one determines the other, and this has measure 0 because `X` has no atoms.
- **R10. Open status.** I. Goldbring, B. Seward and R. Tucker-Drob, arXiv:2507.03195 (July 2025), are reported in a search excerpt to list the treeability of limit groups in general as open. This would be a more recent source than the paper of 2005. I did not open that paper.

## What I checked, and how

By hand, each step in the new setting and not by comparison with the older text:

1. *Statement.* The remark "`<g>` is a maximal amenable subgroup and lies in no conjugate of a factor" is equivalent to the conditions. An amenable group that contains a hyperbolic `g` preserves the axis of `g`, or fixes an end; in the second case it is cyclic, because edge stabilizers are trivial. So the largest amenable subgroup that contains `g` is `E`, and `E = <g>` exactly under the conditions. Torsion, finite factors and infinitely many factors make no difference. `Z/2 * Z/2` is excluded by the conditions.
2. *(0), the reduction, Lemma 1* (finite and infinite `A`, the finite side, connectedness, no cycle).
3. *Lines, (1a), (1b), (1c)*: both directions, `m = 2`, the count `nm + 1`. (1b) and (1c) are right as stated, and the bound `m + 1` in (1b) is attained.
4. *Step 2*: the probabilities `q_l`; aperiodicity; the action is well defined, pmp and free; independence given the point of `X_0`; first return map; product of ergodic and mixing; the argument with `𝔅_Φ`. All correct.
5. *Steps 3 and 4*: E1; the bound for `p_{l+1}`; the sum; (4a) to (4c) with the conditioning; finite blocks. In (4c) the condition depends only on the partition of the class, so the law of the other classes given the point of `X_0` does not change. Correct.
6. *Steps 5 and 6*: (P), the induction, no cycle, `f(Î)` not in `T` (here `m >= 2` is used), `θ`, `φ`, ergodicity of the relation on `X' ∪ X''`, `ψ` in `[R]`. Correct.
7. *Step 7*: lifting, `(S * R_C) *_{R_C} R_B = S * R_B`, non-amenability, limit groups, the double inside `Γ *_{<g>} Z^2`, no `Z^2` in elementarily free groups. Correct apart from E2.
8. *Step 8*: correct, also the last sentence.

By computer (scripts in `ref-le`):

- *Step 1*, 8 examples with 300 random samples each (`Z/2 * Z/3`, `Z/3 * Z/3`, `Z/2 * Z`, `Z/2 * Z/5`, `Z/4 * Z/5`, `Z^2 * Z` with two words, `Z * Z`; `m` from 2 to 6): each line meets an edge in one piece; common parts are connected and lie in at most `m + 1` sets `T_a`; no other line contains `e(x)` and `e(g^2 x)`. The case `n = 1` fails as described in E1, and only in the three examples with a suitable letter of order 2.
- *Steps 2 to 5*, small runs with `k = 1`, intervals of level above 2 taken as good, and a bounded look backwards: `Z/3 * Z/3`, `Z/2 * Z/3` (with the printed and with the repaired candidates) and three samples of `Z^2 * Z`. (P) and the order of the levels held for every final interval that was followed (146 in all). All 93 removed edges from which a run started were reconnected in `T'`. For `Z^2 * Z` this is only 6 intervals, and no other removed edge was met there. Larger runs for `Z^2 * Z`, one with `k = 0`, were too slow and were stopped. The runs are too small to test the probability bounds.

In the sources: Bridson, Tweedale and Wilton (Sections 2 to 4), Alonso arXiv:1202.0571 (Sections 1, 2, 5, 6), Proposition 9.2.4 in the copy of the thesis in the work folder, Section 5.5 of arXiv:2104.07431v3, and a keyword search in Gaboriau math/0503181. Apart from E3, E4, R4 and R5 the sentences about these papers are right.

Seven web searches found no earlier proof of the Theorem and no answer for all limit groups.

## What I did not check

- The theorems that are quoted: Ornstein and Weiss; Dougherty, Jackson and Kechris; Gaboriau; Hjorth; closure of limit groups under extension of centralizers.
- The older page `maximal-cyclic-subgroups-are-measure-free-factors` and its credits, beyond reading it for comparison.
- The report in "Attempts" on the failed continuation ("a detour of length about `N_l` occurs about as often as intervals of level `l`"). It is a heuristic without proof.
- arXiv:2610.32038 beyond a search excerpt. arXiv:2607.22303 was not opened.
- The other verdict files in the folder; I did not read them.
