VERDICT: correct
REVIEWER: harvest-ref-am
PROVER: ga-harvest

This verdict is for the final text in this folder, after my repairs:

- `cz.claim.md`, md5 4c8563413dfc9311726566ee4844447c
- `cz.proof.md`, md5 79c10fbef3887af239907022ed6e1534

The text as I received it is kept in `cz.claim.orig.md` and `cz.proof.orig.md`. All its theorems were right with the intended reading of Definition 4.4. But that reading was only partly stated, one statement in the title was too strong, one theorem was quoted in a slightly wrong form, and an easy answer to one of the questions was missing.

## What I derived myself

**Section 1.** The set of translation-invariant means on `P = Z[1/2]/Z` is convex, compact and not empty. Pushing forward by doubling maps it to itself, because every element of `P` has a half in `P`. So there is a fixed point `λ`. The elements of `N` are `d^n` and `r d^n`, and two different ones agree at finitely many points at most. So `N` is (4)-sofic, also with the weaker meaning of "essentially free" (only fixed points). In a group `dr = d` gives `r = 1`. I did not want to depend on the proof of Theorem 3.3 in the paper, which is only sketched there. I proved the needed direction in two other ways: directly for `N` (now in the text), and in general, since maps that nearly preserve the uniform measure are close to permutations, so that a (3)-sofic monoid embeds in an ultraproduct of symmetric groups. From the other page I checked the measure `λ`, and also the formulas, the invariance and the use of the lemma in its Section 3. I found no error there.

**Section 2.** Right cancellation, the passage to weights (weak limit, convexity, closure in norm) and the model are correct, also if the maps form an action only up to measure 0. The layer count is correct, including fibres with several heavy points. A shorter argument gives a better bound: if `k ≥ 1` points over `y` are heavy, their contribution is at most `T_y - kν(y) ≤ T_y - ν(y)`. So the share of bad points is at most the sum of `(T_y - ν(y))^+`, which is `|s_*ν - ν|/2`. No case distinction is needed. I left the text as it is, since it is correct.

**Section 3.** I checked these points one by one: the sets `E_k` are null; `X_0` and `X_1` are invariant; the level is unique; `T_* p_j = p_{j-1}` by uniqueness of the conditional measures; the bound `2s/(n+1)`; the relation `T^m z = T^{m'}x` with `m, m' ≤ ρR` for undirected balls; the equality of the balls in `D(y)` and in `X` at levels `ρR < j ≤ n - ρR`, for vertices and for edges, in both directions; the count `2ρR + 1` of bad levels; the law of large numbers; the added cycle. One point needs care: images of null sets under `T` need not be null, so one cannot simply delete a null set from `X`. The models keep all preimages, also those of conditional measure 0, so this does no harm.

**Section 4.** First statement: immediate from the definition. Second statement: the good points, the injectivity, the layers, and the embedding of the crossed product are correct. The target is exactly Definition 2.2 of arXiv:2608.06222 (Paunescu's definition), and Corollary 3.2 there gives the free action.

**Section 5.** Both directions, with and without identity. The condition on `S^1` is really stronger than right cancellation in `S`: two elements with `st = s` form a right cancellative semigroup, but `S^1` is not right cancellative, and in every action both elements are the identity almost everywhere.

**Section 6.** Associativity, right cancellation, and the argument with finite orbits.

## What I tested

`ref_tests.py` (about one second): the layer count for 20,000 random weights and maps (the worst share of bad points was exactly half of `|s_*ν - ν|`); 2,326 balls at good levels of `D(y)` and 117 balls about periodic points in random finite maps, all equal to the balls in the whole space, while 2,966 balls at other levels were different, so the condition on the level is needed; the multiplication of Section 6 for the symmetric group on three letters; the monoid of Section 1 and the action formula of Section 5.

## The quotations and the definitions

The two quotations (Remark 3.6 on p. 9, questions on p. 13) agree with the paper word for word, apart from the letter ℕ for the bold N. The answers address these sentences with the definitions of the paper, in the following readings, all now stated on the page.

1. "Essentially free" is not defined for monoids in the paper.
2. "For any bounded continuous function" with one `ε` cannot be meant word for word. This was already on the page.
3. The measure `ν'` is left arbitrary by the paper on balls that do not occur in the model. Taken literally this makes the condition empty for bad models, and then the last sentence of part 4 would not follow. The page did not say this.
4. The graph on `X'` has only the edges of `K`. The page did not say this.
5. The condition that different elements differ at most points is for the uniform measure. The proof said so, the claim did not. The added cycle uses exactly this.

So part 3 is not a statement about the definition "exactly as printed", because the printed definition cannot be used word for word. It is a statement about the definition in this reading, and the page now says so.

## What I changed

In `cz.claim.md`:

1. Title: "every measure-preserving map" is now "every finite-to-one measure-preserving map", and "by measure-preserving maps" was added for faithful actions.
2. Answer 3 points to the reading of the definition.
3. Answer 4: the trivial action of the bicyclic monoid already answers the question, and the paper itself says that this monoid is not sofic. So the theorem on nonsofic groups is not needed for a plain "no". The sentence on residually finite groups now says "there is a free action of a residually finite group", because the old one could be read as a statement on all such groups.
4. Answer 5: the meaning of "faithful".
5. Klawe's theorem is on semigroups. I looked at her paper: Counterexample 3.5 has no identity, but her Lemma 3.2 and Proposition 3.4 also apply after identities are added to the two factors.
6. The remarks on what is known and what follows in a few lines were adapted to part 4.
7. "The definitions" now has the five readings above.

In `cz.proof.md`:

1. Section 1: a direct proof that `N` is not (3)-sofic.
2. Section 3: `T` is a Borel map; for almost every root all balls are finite (before, countability was stated without leaving out a null set); a wrong sentence on "two points in a ball" was corrected; the distribution for the models of the first kind; what happens with the points whose ball does not occur in `X`.
3. Section 4: the bicyclic monoid; the choice of the finite set and of the radius in the second statement; the translated function written out, and the order of the extension to `L^∞(X)`.

## What I did not check

- The theorems of others that are used: the existence of nonsofic groups, Corollary 3.2 of Kun and Thom, Proposition 4.4 of Elek and Szabó, Thom's example. I only compared the statements with the texts.
- Sections 1 and 2 of the page on Malcev's monoid, apart from the lemma that its Section 3 uses.
- The searches of 2026-12-16 and whether the results are new. I only confirmed that arXiv:2410.17688 does not contain the name of the author.
- The case that `T` is only measurable for the completed measure and not a Borel map. The paper needs a standard Borel setting itself in order to define `ν`.
