VERDICT: correct
REVIEWER: tile-ref-1
PROVER: op-fluids

sha256 of the files that were reviewed:

- claim `op-small-tiles-in-groups-containing-v.md`: `2310bd03763460703599b59585f70ab97157e1aef7fe43a9288cbb5588a0de7c`
- proof `op-small-tiles-in-groups-containing-v-proof.md`: `1ae0db36f1383aedab7d9af7f253641f3001f721134998aaa17a7ec4ae54ba09`

Both statements are proved. I read the two files as a new text, proved every step again, and found no gap. After that three sentences were added (the definition of a cone, the comparison with the other proof, and the reason for `U ≠ W` in Step 4). I compared the two versions: there is no other difference, and the three sentences are right.

# What I checked

**Sides.** `T` is a tile for right translates `Td` if and only if `T^{-1}` is one for left translates. The size does not change, and `{1,g}^{-1} = {1,g^{-1}}` with `g^{-1}` of the same order. So both statements hold for left translates too.

**Preliminaries.** An element of `G_W` is a bijection of `X` that fixes `X∖W` pointwise, so it maps `W` onto itself.

**Lemma 1.** For `y ∈ Y` each `gy` lies in exactly one piece `g_jU`, and `gy ∈ g_jU` means `g_j^{-1}g ∈ P`. So `G = ⊔ g_jP`. `L` is a group and `hU = U` for `h ∈ L`, so `LP = P`, and `P` is a disjoint union of right cosets `Lr`. With `L = ⊔ T_0c` this gives `P = ⊔ T_0cr`, and `G = ⊔_{c,r} (⋃_j g_jT_0)cr`. The factor `cr` does not depend on `j`; this is what makes the union a translate of one set. `P ≠ ∅`, because `G` is a union of the `g_jP`; so at least one pair `(c,r)` exists, and the disjointness of the `g_jT_0` follows. The action need not be faithful or transitive: only the position of the one point `gy` is used. For `k = 1` (`U = Y`) the lemma says that a translate of a tile of a subgroup is a tile, which is true.

**Step 2.** `A`, `B`, `W∖A`, `W∖B` are all nonempty, so each is a finite disjoint union of at least one cone, and division makes the numbers equal. The map is a homeomorphism that maps the cones of one partition of `X` to those of another by replacing prefixes, so it is in `V`. If `W = X`, the part outside `W` is empty and nothing changes. `A` and `B` may overlap or be equal.

**Lemma 2.** `E` is closed, so `E∖int E` is nowhere dense, and `(W∖E) ∪ int E` is open and dense in `W`. Finitely many such sets and the nonempty open set `{f_1 ≠ f_2}` have a common point `x`. All conditions on `U` are of the form "`U` lies in a small enough neighbourhood of this one point `x`": one condition for each pair `f, f'`, and one for each `f` to have `y ∉ fU`. There are finitely many, so one `U` satisfies all of them. For `f_1, f_2` the second case occurs since `f_1x ≠ f_2x`. A nonempty clopen set is infinite, so `y` exists. Only continuity and the Hausdorff property are used, and nothing on what the elements do to cones.

**`U ≠ W`.** If `U = W`, then `fU = W` would cover `W`. So this follows from the second property of Lemma 2.

**Step 4.**

- Different sets among the `fU` belong to elements that do not agree on `U`, so they are disjoint. `c ≥ 2`, because the second case occurs and `U ≠ ∅`.
- *`g_{c+1}`.* `U_{c+1}` is clopen (elements of `G` are homeomorphisms), nonempty (the `fU` do not cover `W`), and not `W` (`c ≥ 1`). So Step 2 applies to `A = U` and `B = U_{c+1}` and gives an element of `V` that is the identity outside `W`, hence an element of `G_W`. This is the only place where `V` is used. For `W = X` it holds as well.
- *`F'`.* If `fU = U_j = g_jU` with `f, g_j ∈ F`, the two sets are not disjoint, so `f = g_j` on `U`. So `g_j^{-1}f` fixes `U` and `X∖W` pointwise and is in `L = G_{W∖U}`. If `m_1, …, m_c` are the sizes of the classes, `|F'| ≤ 1 + Σ(m_j − 1) = 1 + m − c ≤ m − 1`. `F'` contains the identity, so it is not empty. It is not used that `F` contains the identity.
- *Induction.* The statement for a number `m` is for all nonempty clopen `W` at once. It is used for the smaller number `|F'|` and the nonempty clopen set `W∖U`, and all smaller numbers are assumed. This is correct.
- *Size.* `|T_0| ≤ 3^{|F'|−1} ≤ 3^{m−c}`, and `c + 1 ≤ 3^{c−1}` for `c ≥ 2`, with equality for `c = 2`.
- Lemma 1 is applied to `G_W` acting on `W`. The pieces `g_jU` partition `W`, and every element of `L` fixes `U`. For `W ≠ X` and for elements that act trivially on parts of `W` nothing changes.

**Step 5.** If `G = ⊔ {d, gd}`, each pair lies in one coset `⟨g⟩d`, so a coset with `q` elements is a disjoint union of pairs and `q` is even. The example of order 3 permutes three disjoint cones by replacing prefixes and is the identity on the fourth, so it is in `V`, and thus in every `G` of the statement. A tile that contains `{1,g}` then has at least 3 elements, so 3 is best possible for `m = 2`.

**Computation with my own code (exact, small).**

- *Lemma 1:* 5190 configurations in subgroups of `S_3, S_4, S_5` with random actions, among them intransitive ones (2 and 3 orbits), random `U`, `L`, `T_0`. In each case `T` times the set of the `cr` gives every group element exactly once.
- *Steps 2 to 4:* 7121 random sets of 2 to 5 elements, with random `W`. The group was that of all homeomorphisms that map the cones of a partition to cones by `pw ↦ qw` or `pw ↦ qw̄`, where `w̄` is `w` with every letter changed. It contains `V` properly, and 5933 of the sets had elements outside `V`. All properties above were checked, and also `|F'| ≤ 1+m−c` and `|T| ≤ 3^{m−1}`; the values 3, 9, 27, 81 occur. For three random `g` in each case the rule of Lemma 1 gave `g = td`, and then `(t',d)` for the product `t'd` with up to 27 elements `t'` of `T`. No failure. Elements that map cones to more complicated clopen sets were not tested; the proof uses only that images are clopen.

# Required corrections

None.

# The section "What is new here and what is not"

It is fair. The other theorem, `micro-supported-groups-are-monotileable`, is on the graph, and it applies to these groups: they act faithfully, and `V` already has nontrivial elements supported in every cone. I compared the proofs and did not referee the other one.

**Its proof does not give a bound as good as `3^{m−1}`.** Its tile has exactly `|𝒫| = ∏_i |P_i|^{|V_i|}` elements. There `V_i` is the set of classes of `F` at the `i`-th point, and the points separate the elements of `F`.

- *As written* it takes one point for each of the `m(m−1)/2` pairs, for every `F`, also if fewer points would separate `F`. It has `|P_i| ≥ m`, and `|V_i| ≥ 2` because the `i`-th point separates the `i`-th pair. So the tile has at least `m^{m(m−1)}` elements for every `m ≥ 2` and every `F`, which is 4 for `m = 2`. The sentence on this in the claim is true as it stands.
- *With fewer points and smaller `P_i`* the argument still needs `∏|P_i| ≥ m`, since the `π_f` are different. If the elements of `F` differ from each other at every point (for example the powers of an element of order `m` that acts freely), then `|V_i| = m` for all `i`, and the tile has at least `m^m > 3^{m−1}` elements.
- *For `m = 2`* it has at least 4 elements for every `F`, and not 3.
- For special `F` it can be smaller: if `r` points with two classes each separate `F`, sets `P_i` with two elements give `4^r`, which can be as small as `m²`.

So the size bound is an addition, and neither argument contains the other.

# Optional remarks

1. For comparison: in a countable acylindrically hyperbolic group without nontrivial finite normal subgroups, every `m` elements lie in a tile with at most `m + 1` elements (MacManus and Mineh, arXiv:2401.09545v2, Propositions 4.5 and 5.4). So the open question in the last lines, whether an exponential bound is needed here, is a natural one.
2. In the present proof the bound is much better for many `F`: if there is a point at which all elements of `F` differ, then `c = m` and `|T| = m + 1`.

No new search for earlier size bounds was made for this review. In the searches for the earlier version of this work (2026-12-16, web and arXiv) I saw none for groups that contain `V`.
