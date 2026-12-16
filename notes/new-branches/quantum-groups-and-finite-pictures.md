# Quantum groups and finite pictures

**A finite group can always act on a finite set: on itself. A finite quantum group cannot.** There is one with 504 "elements" that moves no point of any finite set. This page is a door for people who know operator algebras or quantum groups and want to know what the theory of finite pictures of infinite groups (sofic, hyperlinear, MF) looks like on their side. It has a map, four constructions, and the open questions. State of 2026-12-16.

A discrete quantum group `𝚪` is given by its group algebra `C[𝚪]`, a Hopf *-algebra; all are of Kac type here, so that there is a Haar trace. Irreducible representations play the part of the elements: those of dimension 1 multiply like elements of a group, one of dimension `d` is a `d × d` block of elements that cannot be told apart. An ordinary group has only dimension 1.

## The map

| Finite picture | For groups | For quantum groups | Who, where |
|---|---|---|---|
| residually finite | enough finite quotients | `C[𝚪]` has enough finite-dimensional representations, `𝚪` finitely generated | Bhattacharya–Brannan–Chirvasitu–Wang, arXiv:1712.08682, Def. `def.rf`; five stronger candidates in the remark after it |
| Kirchberg's factorisation property | the trace is a limit of finite-dimensional ones that are nearly multiplicative | the same for the Haar trace | same paper; residually finite ⇒ this ⇒ hyperlinear; with property (T) the first arrow can be reversed |
| hyperlinear | approximate unitary matrices | `L(𝚪)` embeds into an ultraproduct of matrices | Brannan–Collins–Vergnioux, arXiv:1412.7788, §3.2 |
| sofic | approximate permutations | approximate maps to `S_n^+`; an element of dimension `d` becomes a `d`-regular network | [defined here](../../research/sofic-discrete-quantum-groups.md); we found no earlier definition |
| acts faithfully on a probability space | always (Bernoulli shift) | **not always**, even for finite `𝚪` | [here](../../research/twisted-symmetric-groups-not-quantum-permutation.md) |

*Who has pictures.* The duals of the free quantum groups `O_N^+`, `U_N^+` (Chirvasitu, arXiv:1904.03974) and `S_N^+` (Brannan–Chirvasitu–Freslon, arXiv:1808.08611) are residually finite, and they are sofic. Bicrossed products of a discrete with a compact group have a clean criterion for residual finiteness (arXiv:1712.08682, Theorem `th.bicr-rf`). Free wreath products `\hat H ≀_* S_N^+` are hyperlinear exactly when `H` is (Fima–Troupel, arXiv:2504.00596, Theorem A).

*Who has none.* Some finite graph has a quantum automorphism group that is not Connes embeddable ([page](../../research/non-ce-quantum-automorphism-group-of-finite-graph-exists.md)).

## From a group without finite models to a quantum group without them

Let `H` be a group that is not hyperlinear, for example Brin's group `2V`. "Genuine" means neither a group nor the dual of a group.

1. **Two copies and a mirror: five lines.** Let `Γ = H * H` and let `θ` exchange the two factors. On the algebra `C[Γ] ⊗ C(Z/2)` put `Δ(γδ_s) = Σ_{t} γδ_{t} ⊗ θ_t(γ)δ_{t^{-1}s}`, with `θ_1 = id`, `θ_t = θ` for the other element. This is a bicrossed product (Fima–Mukherjee–Patri, arXiv:1504.00092). Its von Neumann algebra is `L(Γ) ⊗ C²`, so it is not hyperlinear. The irreducible representations are the orbits of `θ` on `Γ∖{1}`, all of dimension 2, and two of dimension 1. These are the smallest possible dimensions, as a quantum group with all dimensions 1 is a group. Its only ordinary quantum subgroups are 1 and `Z/2`. But `Γ` is a quotient.
2. **Free wreath products.** `\hat H ≀_* S_N^+`, `N >= 4`: no work, by the theorem of Fima and Troupel.
3. **A finite graph.** The infinite input is hidden in a finite list of linear equations modulo 2.
4. **Hide the group completely.** [There is a quantum group](../../research/minimal-nonhyperlinear-quantum-group-exists.md) that is not hyperlinear, has no quotients, and whose only proper quantum subgroups are six ordinary groups with at most nine elements. (Put `H` and `(Z/3)²` into one of Obraztsov's simple groups and twist the coproduct.) For ordinary groups we do not know whether anything like this exists.

## A failure that groups do not have

Take the alternating group `A_n`, `n >= 7`, and twist the coproduct of its group algebra by the Klein four-group `{1, (12)(34), (13)(24), (14)(23)}`; Nikshych did this in 1998. The algebra stays the same. The result [cannot act on any finite set](../../research/twisted-symmetric-groups-not-quantum-permutation.md), or on any probability space, except trivially. The reason is a count. After twisting back, the stabiliser of a point must contain a double transposition on each set of four of the `n` letters. For `n = 5` and `n = 6` there are groups that do this economically, the affine group of five points and `PGL_2(5)`. From `n = 7` on there is not enough room: two of the double transpositions share a transposition, their product is a 3-cycle, and then the stabiliser is everything. This answers, in the negative, a question of Banica, Bichon and Collins: whether all twists of `S_n` are quantum permutation groups.

So for quantum groups "hyperlinear" and "sofic" are different, which for groups nobody can show. The twist of the group `PSL_7(Q)` is an infinite, non-amenable example whose only permutation model is the trivial one.

**What about rooms?** Our [short proofs](../short-proof/README.md) for groups use many commuting copies of one group, the rooms. The quantum analogue would be free copies, moved around by `S_N^+` instead of `S_N`. That gives nothing: free wreath products preserve hyperlinearity. Rooms work because they commute.

## Open questions

- **A failure with no group inside.** Is there a `𝚪` that is not hyperlinear, although every group `K` with `L(K) ⊂ L(𝚪)` (with traces) is hyperlinear? All constructions above hide a group in the von Neumann algebra.
- **A better "sofic".** Our definition says that some finite quantum groups are not sofic. That is honest, since Cayley's theorem fails for them, but one may want more. Is there a notion that agrees with "sofic" for groups, passes to quantum subgroups, implies the Connes embedding, contains all finite quantum groups, and does not change under twisting?
- **The smallest one.** What is the least dimension of a finite quantum group without nontrivial actions on finite sets? We know 504, the twist of `PSL_2(8)`. Below dimension 24 all finite quantum groups are quantum permutation groups (Banica–Bichon–Natale, arXiv:1104.1400).
- **Unions.** Is an increasing union of sofic quantum groups sofic?
- **Printed questions of others.** Which of the five stronger forms of residual finiteness hold for the universal quantum groups? ("it would be interesting to determine", arXiv:1712.08682, the remark after Def. `def.rf`.) Is `S_n` maximal in `S_n^+` for all `n`? (Conjecture at the end of Banica–Bichon, arXiv:math/0703118; true for `n = 4`, and for `n = 5` by a theorem of Banica quoted in arXiv:1808.08611.) What lies between `O_N` and `O_N^+`? (arXiv:1412.7788, §`section:maximality`.) We did not check whether these three have been answered since.

**How sure is this?** The three result pages linked above ("here", "defined here", "There is a quantum group") have complete proofs, each read once by an AI agent who had not written it. No human expert has read them. Construction 1 is proved in the five lines above and has not been reviewed separately. The other statements are quoted from the papers named.
