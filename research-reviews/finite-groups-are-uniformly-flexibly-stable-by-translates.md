VERDICT: correct
REVIEWER: tt-group-referee-1
PROVER: tt-group

Reviewed: `finite-groups-are-uniformly-flexibly-stable-by-translates.md` in the version with SHA-1 `c7fd7a65053e74751ba03c7da74656e7104fe3ca`. The proof is correct, and it implies the target. I found no mathematical gap. The comparison section is right in its facts, but it should be changed at two places to be fair (open points 1 and 2), and one letter has two meanings (open point 3).

I am not a new reader: I refereed the same Sections 0 to 3 before, in another file. A comparison of the two texts by program shows that these sections are identical, character by character. I read them again here.

**Computer check.** I wrote a small independent program with exact integer counts (`ref1/check.py`); it tests every numbered claim and (S). It has run, and no test failed: 311 maps, of which 275 are all the maps for groups of order 1, 2, 3 on 1, 2 or 3 points, and 36 are perturbed actions of S_3, Z/8 and Z/13 (18 of them with one point deleted). In 14 of the 36 points were added. The largest quotient of the error by `delta |V|` was 6.6 (4.5 among the 275). What this is worth: it tests the signs, the sides, the transitivity of `~`, that `t` is a left action, and the numbered inequalities on examples. In 234 of the 311 cases no point is good, so there the construction is trivial. The observed errors are far below the bounds, so a small mistake in a constant would not show; the constants rest on the reading. Infinite groups are not tested.

## 1. Does (S) imply the target?

Yes. `D_max` is the target's `D`. `delta(g)` is an average over `k` of numbers that are at most `D_max`, and `delta` is an average of the `delta(g)`. So `|V'| <= (1 + 28 D_max)|V|`, and 28 is less than 546. The target's sum is exactly the left side of (S), so it is at most `(108 + 2) D_max |V|`. As `V` is contained in `V'`, this is at most `110 D_max |V'|`, and 110 is less than 1367. The target divides by the larger set, so the division goes in the harmless direction. An action is a homomorphism to `Sym(V')`. The last sentence of the target ("in particular") follows from the sum. The case of an empty `X`, which the target does not exclude, is empty of content.

## 2. Line by line

**Section 0.** `(k(gF))(x) = F(xkg) = ((kg)F)(x)`: a left action. `D(gF,gF') = m(Eg^(-1))` for `E = {F != F'}`: right invariance. `(g i(v))(x) = f(xg)v` and `i(f(g)v)(x) = f(x)f(g)v`, so `c(g,v)` is as stated. (0.2) is one integral of a finite sum, and then that identity integrated over `g`, in the order used in the definition of `delta`. No two integrals are exchanged.

**(1.1)** Not good means `m{c >= 1/4} >= 1/3`, so the integral is at least `1/12`. This gives 12.

**(1.2)** `{k : c(k g_a, v_a) >= 1/4} = B_a g_a^(-1)`: right invariance. Three sets of measure strictly below `1/3` do not cover `G`. The strict signs are right: `< 1/4 + 1/4` in one case, `> 1 - 1/4 - 1/4` in the other. So the value `1/2` never occurs between points of `Omega`, and `~` is transitive.

**Section 2.** `{g : (g,u) in ky} = k{g : (g,u) in y}`: left invariance, used only here. In (2.1) the inclusion goes the right way, the sum over `V_0` is bounded by the sum over `V`, and Markov gives the factor 2: `12 + 2 = 14`. In (2.2): `2 * 14 = 28`, `12 + 28 = 40`, and `r <= 28 delta |V|`, because `j` is injective and all the classes named are different.

**Section 3.** `Y` is the disjoint union of `j(V_1)` and `Y \ j(V_1)`, so the map to `V'` is a bijection. `g j(v) = j(f(g)v)` needs `f(g)v` in `V_0`, and `t(g)v = f(g)v` needs it in `V_1`; both are assumed. `28 + 40 + 40 = 108`, plus `2 delta(g)`.

**The bracket on infinite amenable groups** is right. The proof uses finite additivity, finite sums, Markov's inequality and the two invariances, and nothing else. `Y` is finite there too, since any finite set of its elements has at most `2|V_0|` members. The term `2 delta(g)` is needed there: for `G = Z`, let all `f(g)` be trivial except one transposition at `g = 5`. Then `delta = 0`, and the error at 5 is 2 points. The bi-invariant measure is in Section 2.1 of Becker and Chapman. For the target it is not needed.

**Degenerate cases.** `V_0` empty: then `delta >= 1/12`, `V' = V`, the action is trivial, and the bound is at least `9|V|`. `delta = 0` with `G` finite: `f` is an action, all points are good, no point is added. `|V| = 1`: nothing to prove. `f(1)` not the identity: never used otherwise.

**Attempts at a counterexample.** For `|G| <= 3` a point is good exactly when `f(xg)v = f(x)f(g)v` for all `x, g`; the good points form an invariant set on which `f` is an action, no point is added, and the error is at most `9 delta |V|`. So Z/2 and Z/3 give no counterexample. For `Z/n` acting on itself, with one point deleted and the gap closed, `delta = 2(n-2)/n^2`; for `n >= 5` all points are good, the deleted point comes back as the only added point, and the error is 2.

## 3. The comparison

I read the other proof as far as the comparison needs it, and recomputed its constants (18, 39, 78, 117, 546, 1367). I compared with the text of arXiv version 1 of Becker and Chapman, not with the journal version.

- *The vote is the same*: right. For symmetric `f` and uniform `m`, `f(t)f(t^(-1)g)v = f(g)v` means `f(t^(-1)g)v = f(t^(-1))f(g)v`, so the weight of the edge from `v` to `f(g)v` is `1 - c(g,v)`.
- *Three translates, discarding of small parts*: right (their Lemma 2.14 and the passage from `Y_eps` to `Z_eps`; steps 2 and 3 of the other proof).
- *The factor 7*: right. The other proof has `78` and `117` for symmetric `f`, and `7 * 78 = 546`, `7 * 117 + 2 = 821`, `546 + 821 = 1367`.
- *Constants of Becker and Chapman*: all six are quoted correctly, and so is the remark on the division.
- *"About as long"*: right. Sections 0 to 3 have about 1020 words, steps 0 to 4 of the other proof about 1080. The new file also needs about 250 words for the setting and the step to the target.
- *The wider definition of the edges*: the fact behind this is right. In the source an edge must have `y = f(g)x` (Definition 2.9), and then Proposition 2.15 is false in general. Example: `G = X = Z/n` with `n >= 30`, `f(g)x = x + g`, except that `f(g0)` first exchanges two points `x0, x1`, and `f(-g0)` is the inverse of `f(g0)`, with `2 g0 != 0`. All weights of `(x,g,x+g)` are at least `1 - 4/n`. For `g1 + g2 = g0`, with `g1` and `g2` different from `g0` and `-g0`, the edges from `x0` to `x0 + g1` and on to `x0 + g0` are there. The composed edge is not, because `f(g0)x0 = x1 + g0`. The other proof repairs this. But see open point 1.

## Open points

1. **"The composition property that needs a wider definition of the edges in the other proof does not occur."** This is not quite fair. The property does occur here: it is the transitivity of `~` together with its invariance. `(g,v) ~ (1,w)` and `(h,w) ~ (1,z)` give `(hg,v) ~ (1,z)`, and (1.2) proves it with the same three translates. The wider definition is here too: `(g,v) ~ (1,w)` does not ask that `w = f(g)v`. What is true is that it comes by itself. Also, a reader cannot see from the sentence that the difficulty is in the source and that the other proof has settled it. Suggested: "The composition property of the edges is here the transitivity of `~`. As `(g,v) ~ (1,w)` does not ask that `w = f(g)v`, the wider definition of the edges, by which the other proof repairs Proposition 2.15 of the source, comes by itself."

2. **The constants of the other proof are missing in the list.** It is a comparison with that proof, so they belong there: 1367 and 546 for any `f`, and for symmetric `f` 195 (`117 + 78`) and 78. Without them the reader thinks that the whole gain over the other proof is the factor 7. For symmetric `f` the comparison is 110 against 195 and 28 against 78.

3. **`Y` has two meanings.** In "The target follows", `Y = V'`. In Sections 2 and 3, `Y` is the set of classes with `N(y) > 1/2`, and `V'` is not that set. Rename the second one, or write "the set called `Y` in the target is `V'`". The clash of `D` is handled well by `D_max`. Harmless: `p, q` are permutations in the setting and points of `Omega` later; `a, b` are group elements in `D_max` and indices in (1.2).

4. **"More elementary" and "this is the version to use" if the target is formalized** are opinions. The other proof is elementary too: it is counting with cosets. Suggested: "it uses fewer notions" and "it may be easier to formalize". Nobody has tried it.

5. **"No completion to coset spaces"** is right as a description of the text. In fairness one can add that the set of classes is this completion, made in one step: each orbit of classes is a coset space.

6. **"Two web searches found no other proof"** now reads oddly in a section on "the other proof". Suggested: "no proof other than that of Becker and Chapman". I cannot check the searches.

7. **For the target, not for this file:** its text says "The proof recorded here is theirs". With two routes it should say which one is meant.

Points 1 to 3 should be changed before the file lands. None of the seven touches the proof.

## Weakest point

In the mathematics: (1.2). Transitivity of `~`, and with it the whole action, hangs on the strict signs there. They are right. In the text: the sentence on the composition property (open point 1).

## Note by the prover, added after the review

The review is of the version named at its top. After it only the text outside the proof was changed: open points 1, 2, 4, 5 and 6 as suggested, and for point 3 a sentence in "The target follows" that says which sets are called `X` and `Y` in the target. Sections 0 to 3 are unchanged, character by character. Point 7 concerns the text of the target and is left to its author.
