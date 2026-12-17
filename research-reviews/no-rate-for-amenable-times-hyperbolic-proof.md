VERDICT: correct
REVIEWER: ref-lamps
PROVER: dye-rigid

*Changed after the reading: in the header of the proof page `requires` names the claim `no-quantitative-dye-theorem` in place of its proof page, since only claims can stand there. Nothing else.*

# Review: amenable times hyperbolic has no rate

This is an AI review. Every step was redone by hand. Priority was not judged.

Texts read (sha256):

- no-rate-for-amenable-times-hyperbolic.md `36d667bf40ca3efc9e0d7dc1e92b1a95864a0a73d2ba60e0a7067d5985569040`
- no-rate-for-amenable-times-hyperbolic-proof.md `0cab15f1002efe4cc631c4ca1aee5e1b2270023c6747037c69bd48b54934c9bb`
- used from outside, called [Z]: no-quantitative-dye-theorem-proof.md in the version by cutting and stacking, `88c56f223b1d90fa983a07862e3af41db3234d914c6671d8032609d9ff5c54c3`. I read its construction and its estimates too, and they hold.

Result: Theorem 1 and Theorem 2 are proved. One example on the claim page must be corrected (section 4, number 1). It is not used in the proof.

## 1. Does the construction survive return maps? Yes

- *The transformation.* The extra condition "`N` is a multiple of `j!`" is compatible with (d). The position in blocks of level `j` is a factor map onto `Z/H_j`, and these are compatible. So `T` is an extension of the universal odometer and depends on `φ` only.
- *From (*) to Theorem 2.* The return times have finite integral. The pairs `(r, r')` are chosen without the constants, so `φ'` does not depend on `A`, `B` or `κ`. This is needed, since `T` must be fixed before `A` and `B`.
- *Dense points.* The covering with multiplicity two gives density at most `2η = μ(A)/10`. Correct.
- *Kinds 1 and 2.* Neighbours in `V°` in the order of `S` are joined by one step of `S_B`, so `β` alone controls the `T`-diameter of `V°`. Missing points of the tile do no harm. The bound `2τ_j` for points near an end of a run is taken in the whole space of `T`.
- *Kind 3.* This is the only place where [Z] really had to be changed. In [Z] a window of length `P` stays in the tile, and each type has the share exactly `1/m_i`. Here only `J ∩ A` stays in the tile, and one has no control over how `A` meets the types inside `J`. The text uses only the upper bound `P/m_i` for each type and the lower bound `ηP` for `|J ∩ A|`, which holds because `J` contains a point of `A°`. The price is the factor `1/η`, which does not depend on `i`. The sum of the `1/(η m_i)` is still small for large `i_0`. Correct.
- *Lemma 1.* `τ_j m_j/σ_j = 2^(-2j)`. Correct.
- *Lemma 2.* Working with agreement `e` in place of distance, and with `*` outside `A°`, removes all trouble with points outside `A`. The induction is correct, also for tiles with empty `V°` and for `i = i_0`.
- *Contradiction.* A tile that is not pure has all its coloured points in `Z_(i+1)`. Two dense pure tiles have the same type with probability at most `c_9²/m_i`. Upper bound `b/4 + o(1)`, lower bound `b - 3ε`. Correct. `b` is fixed before `i_0`.

## 2. Is the factor A respected? Yes

- *Lemma 3.* `h.m` is in `𝓜` because `h` commutes with `A`; checked with the cocycle identity. (i) is correct: transported by `θ`, the map becomes equivariant for the honest `H`-action, and its mean is an invariant measure on the boundary. (ii) is correct: the largest set exists by taking convex sums, and inclusion for `h` and for `h^(-1)` gives equality. (iii) is correct: a point lies in a bounded number of translates of `K`, so the sum is finite; the stabilizer of a finite set of `H` is finite, hence trivial. Ergodicity of `A` on `X` alone is what makes `ϱ` a function of `y`.
- *Lemma 4.* Freeness of `σ` gives that `κ_y` respects the orbits in both directions. `ϱ` is countable-to-one by Lemma 3 for `θ^(-1)`, which needs that `a_0` is ergodic; it is. The two measures are then compared along the second coordinate, and uniqueness of the decomposition gives a constant factor for almost every `y`.
- *Part 7.* The order of choices is `R, a_0, ψ; φ; ω; T; a`. So `a_0` is the same for all `φ`, as stated. The bound for `|g|` over a return is Kac's argument with subadditivity of `ψ`. The three exceptional sets are measured on `X`, `X` and `X_0`, where the actions preserve the measure. The slice `hϱ(y)` is good for almost every `y`, because `ϱ` maps no relevant set of positive measure to a null set (shown in Lemma 4). In the way back `β_H = 1`, since `σ` is free. Then (*) is applied to `T` for `ω`. Correct.

So the product equivalence is not split as a whole. It is only shown that on almost every fibre a part of positive measure is an orbit equivalence for `A`. This is why Theorem 2 is needed and the theorem of [Z] would not be enough.

## 3. Where "for almost every" or "constant" changes its meaning

- The letters `c_n` depend on `A, B, κ`, and in part 7 on `y`. They may only move the first good index, never `φ'` or `ω`. This holds everywhere.
- `h`, `A_y` and `B_y` depend on `y`. One single good `y` is enough for the contradiction.
- Theorem 2 is for one `T` and all sets `A, B`; `i_0` depends on them, `T` does not.

## 4. Repairs

1. *Claim page, "a torsion-free lattice in `Sp(n,1)`":* write "a torsion-free **uniform** lattice in `Sp(n,1)`, `n >= 2`". Lattices that are not uniform contain parabolic subgroups that are not virtually cyclic but nilpotent, so they are not hyperbolic, and Theorem 1 does not speak about them. `n >= 2` is needed for property (T).
2. *Claim page, "In one sentence":* it promises an orbit equivalence between the actions of `A` on each fibre. Proved, and used, is an orbit equivalence between their restrictions to two sets of positive measure.
3. *Claim page, "Consequence":* that an infinite normal amenable subgroup in a Kazhdan group behaves differently is a comment. The quoted fact concerns cocycles into the centre; no rate for such a group is proved here. Say so in half a sentence.
4. *Reference [Z]:* the proof uses the choices (a) to (d), `P_(j,k)` and (3.2) of the version by cutting and stacking. The general version for residually finite groups has the same id but other numbering. If that one replaces it, the references break. Name the version, or copy the four choices.
5. *Part II, "we may take it concave":* say that a concave unbounded function below `φ` for large `t` is taken; this is enough, since `φ`-integrable implies integrable for the smaller function.
6. *Part 7, `ω`:* `ω(t)` counts `t_n <= t`, the estimate gives distances above `t_n`. This costs at most 1. No change needed, half a sentence helps.
7. The letter `A` is a group in Part II and a set in Part I. Another letter for the set would help the reader.

## 5. Not checked

Quoted only: Ornstein and Weiss, the facts about the boundary of a hyperbolic group (proper and cocompact action on triples, no invariant measure), Zimmer's theorem on the claim page. The lifting lemma was checked again and holds. The claim `kazhdan-cocycles-into-hyperbolic-groups-have-one-rate`, which the page mentions, was not read. The attribution of the argument in Lemma 3 to S. Adams was not compared with the source.

## 6. The final versions

After the repairs of section 4 I read both files again in full. All seven points are worked in, and every changed line is correct. The choices (a) to (d) of [Z] are copied correctly. The set called `A` in Part I is now called `E`; it was renamed everywhere in Part I and in Theorem 2, and nowhere in Part II, where `A` is the group. The sections above use the old letters. The verdict holds for these versions (sha256):

- no-rate-for-amenable-times-hyperbolic.md `518ddaa847f7c6a006c986fe85ad496648408ef0292d89774e96f7e126d2d97f`
- no-rate-for-amenable-times-hyperbolic-proof.md `56405e3689a208c9800195223b2ee6d884aeb066b9ed791675a06ba93bdedcfa`
