VERDICT: correct
REVIEWER: op-dynamics-referee-4
PROVER: op-dynamics

# Review of `op-deligne-tower-rokhlin-zero-or-infinite` and its proof

## Final state

- **The claim and its proof are correct**, given the required nodes and the imported theorems. I found no sentence of the claim that says more
  than is proved.
- **The new entry in `rokhlin-maximality-ascends-finite-normal-extensions` is correct.** In that file I reviewed only this entry, "All or nothing
  for Deligne's extensions". The rest is identical to main.
- **Who wrote the last changes.** All seven problems below were repaired by the replacements listed there. Their wording is mine. The prover
  checked and adopted it. No third person has checked those sentences.

SHA-256 checksums of the final files, as I computed them:
- `op-deligne-tower-rokhlin-zero-or-infinite.md`: `4d509312af95f2b3ab7c219e32002d64ffb74c4d27aca269ec68be537be28057`
- `op-deligne-tower-rokhlin-zero-or-infinite-proof.md`: `118a12e6a058ff3375219b428d016791eb0357fd919385531155d04785e3baa6`
- `rokhlin-maximality-ascends-finite-normal-extensions.md` (new entry only): `9a109276025389b3319f66827b7f04652a837d326d749a0872467abb8d1fc42e`

**The new entry in detail.**
- *The alternative.* If some `E_(g_0)(m)` is not maximal, then by item 3 neither is any `E_g(m)` with `g >= g_0`, and the quotients `Sp(2g,Z)` are
  maximal. So the ascent fails for the groups `E_g(m)` for all large `g`, and `h_sup(E_∞(m)) = 0`.
- *The general sentence.* If the ascent fails for `W` with `W/N` sofic, then `W` is countably infinite and not maximal, and item 2 gives
  `h_sup(W × (C_2 wr Z)) = 0`.
- *The heading.* "All or nothing" is a slogan. On the second side only the limit group is known to have supremum zero. The groups `E_g(m)` may
  have positive suprema, and `E_1(m)` is maximal for every `m`. The entry itself states this correctly, so no change is needed.

**Does the text favour one side?** No sentence of the claim, the proof or the new entry says or suggests which side is expected. The words "failure" and "fails" name the
second side only as the negation of maximality. The claim and the new entry both say that neither side is proved for `m >= 3`.

The rest of this review is about the first version. It is kept as a record.

## First version: summary

- **Items 1 to 4 of the Statement are correct, and their proofs hold.** Three small facts used in the proof need a reason or a citation
  (problems 3, 4 and 7).
- **The verdict on this version was `gap`, because of sentences outside the numbered items.** The title was false as it was worded, one bullet spoke of item 3
  failing although item 3 is a theorem, and one bullet claimed more fields than the proof covers.
- All the repairs were changes of wording or one added line. None touched the argument.

## Problems, in order of importance

### 1. The title says "the limit group has only zero entropy", which is false for actions that are not free

*Place:* title of the claim.

Item 3 is about free ergodic actions. Let `E_∞(m)` act on the Bernoulli shift `{0,1}^(Sp(∞,Z))` through `Sp(∞,Z)`. A partition generates for
one group exactly when it generates for the other. So the Rokhlin entropy is the same over both groups, and it is `log 2`, since `Sp(∞,Z)` is
sofic. The action is ergodic. So `E_∞(m)` always has ergodic actions of positive Rokhlin entropy, whichever side of the dichotomy holds.

*Repair.* "... or their Rokhlin suprema tend to zero and every free ergodic action of the limit group has zero Rokhlin entropy".

### 2. "The same holds for `Sp(∞,Z)` if item 3 fails"

*Place:* third bullet of "What it means".

Item 3 is an equivalence that has been proved, so it does not fail. What is meant is that (a), (b) and (c) fail for some `m`. The bullet also
does not say which section action it means, and it uses item 2 (`h_sup(W × P) = 0`) without naming it. With these three points repaired it is
correct: item 3 of `op-section-action-direct-product-entropy` gives relative entropy `n min{H(K), 0} = 0`. The group `Q × P` is sofic, so
the entropy of the shift itself is `n H(K)`. `N` is not trivial, because `Q` is maximal and `W` is not, so the conjecture does apply.

*Repair.* See the list of replacements.

### 3. Linear automata over an infinite field

*Place:* fifth bullet of "What it means", and the last sentence of the proof.

The bullet says "over a field of characteristic `p`". The proof only says that a strict linear automaton "would give a one-sided inverse". On
main this is recorded for finite fields, among the consequences in `finite-normal-p-subgroups-preserve-modular-stable-finiteness`. The
statement for every field is a known theorem of Ceccherini-Silberstein and Coornaert (Israel J. Math. 161, 2007), but it is not cited, and I
did not read it.

*Repair.* "over a finite field of characteristic `p`", with the citation of the node. Or cite the theorem for every field.

### 4. Residual finiteness of `E_g(2)` is not cited

*Place:* "What is known about (a)", and the proof of item 4 for `m = 2p^a`.

It is true for every `g >= 1`, but neither file gives a reason or a citation. The required node
`deligne-cover-hyperlinearity-is-monotone-in-genus` says it in a remark ("Model test"), by reference to the finite residual. The node that
computes the finite residual assumes `g >= 2`, so `g = 1` needs its own line.

*Repair.* For `g >= 2`, `E_g(2)` is the quotient of `E_g(4)` by its finite residual `<z^2>`
(`deligne-covers-of-sp2g-z-have-finite-residual-2z`), and the quotient of a group by its finite residual is residually finite. For `g = 1`,
`E_1(2)` is an extension of the virtually free group `SL(2,Z)` by a finite group, so it is virtually free.

### 5. "Finite extension of a sofic group" has two meanings

*Place:* "What it means", first, second and fourth bullets.

Here the kernel is finite. Elsewhere, also on main, the same words mean that the sofic group has finite index, and such groups are always
sofic. A reader who takes the second meaning will find the first bullet absurd. The second bullet also speaks of "all" finite extensions,
while maximality is defined for infinite groups only.

*Repair.* Define the phrase once, by reference to item 2.

### 6. Overlap with main that should be named

`amenable-by-maximal-groups-have-positive-rokhlin-entropy` and its route `amenable-kernel-ascent-from-positive-entropy-on-products` contain
the argument of item 2 and of the second and third bullets for amenable kernels: the class is closed under products with `P`, positive entropy
for the class is equivalent to maximality, and a failure gives a product with supremum zero. A finite kernel with sofic quotient is a special
case. Name the first of them under `distinct_from`.

### 7. Order of the automorphism

*Place:* proof of item 3, second construction of `F`.

"Contains an element `A` of order `l`" needs the action on homology to be nontrivial. It is, because the automorphism multiplies the
holomorphic form `dx/y` by `e^(2πi/l)`. One clause is enough.

## Replacements, all adopted

In the claim:
1. Title: replace "the limit group has only zero entropy" by "every free ergodic action of the limit group has zero Rokhlin entropy".
2. `distinct_from`: add "amenable-by-maximal-groups-have-positive-rokhlin-entropy: that records, for amenable kernels and maximal quotients, that
   positive entropy for the whole class is equivalent to maximality, and that a failure gives a product with supremum zero; item 2 here is the
   same argument for finite kernels and sofic quotients."
3. After "**What it means.**" add: "Below, a *finite extension of a sofic group* is a group `W` as in item 2: the kernel `N` is finite and the
   quotient is sofic."
4. Second bullet: replace "each infinite one has" by "each of them has".
5. Third bullet: replace "then by `op-section-action-direct-product-entropy`" by "then by item 2 and `op-section-action-direct-product-entropy`";
   replace "relative to the section action" by "relative to the section action attached to `W × P -> Q × P`"; and replace the last sentence by
   "If (a), (b) and (c) of item 3 fail for some `m`, the same holds for the Bernoulli shifts of `Sp(∞,Z)` and the section action attached to
   `E_∞(m) -> Sp(∞,Z)`."
6. Fifth bullet: replace "over a field" by "over a finite field".
7. "What is known about (a)": after "are residually finite" add "(for `E_g(2)`, see the proof of item 4)".

In the proof:
1. `requires`: add `deligne-covers-of-sp2g-z-have-finite-residual-2z`.
2. Second construction of `F`: replace "and it preserves the intersection form" by a new sentence, "It preserves the intersection form, and it
   acts nontrivially, because it multiplies the holomorphic form `dx/y` by `e^(2πi/l)`."
3. Item 4: after "both are residually finite" add "For `g >= 2`, `E_g(2)` is the quotient of `E_g(4)` by its finite residual `<z^2>`
   (`deligne-covers-of-sp2g-z-have-finite-residual-2z`). `E_1(2)` is an extension of the virtually free group `SL(2,Z)` by a finite group, so
   it is virtually free." In the last sentence say "over a finite field `k`" and cite the consequences listed in
   `finite-normal-p-subgroups-preserve-modular-stable-finiteness`.

This wording is mine.

## What I checked, and how

**Step 0 and item 1.** Correct.
- The inequality uses item 3 of `op-section-action-direct-product-entropy` as it stands on main, and Seward's formula for `Q` with the base
  `K^N`, whose entropy is `n H(K)`. Both limits `H(K) -> ∞` are legitimate, also when a supremum is infinite.
- For `W = Q × N`: the action on `t` is as stated, `Ω/N` is a factor of `N^Q`, and the weak containment theorem applies because `(K^N)^Q` is
  free. If `K` is a point both sides are `0`.

**Item 2.** Correct. The torsion-product claim is used within its hypotheses: `W` is countably infinite, and `P` is countable and amenable with
finite subgroups of unbounded order. Soficity of `Q` is used only to say what kind of group `W × P` is.

**Item 3.** Correct.
- *Commuting lifts.* The second block is conjugate to the first by an element of a connected group. Conjugation acts trivially on the
  fundamental group, so the generator goes to the generator and not to its inverse. The commutator argument is correct, and the two images
  meet exactly in `<z>`.
- *Embeddings.* `F^j` is injective already in `Sp(2jk,Z)`, so it avoids `<z>`. The map from `E_(g_0)(m) × F^j` is injective.
- *`C_4` for odd `m`.* `s` has order `4m`, `t = s^m` has order `4`, and `<t> ∩ <z> = 1` because `m` is odd.
- *Order `l`.* The curve has genus `(l-1)/2`, also for `l = 3`. The correction by `z^r` works because `l` does not divide `m`. This covers
  even `m`.
- *Rate.* (1) follows from Step 0 and item 1 with `W = E_(g_0)(m) × F^j` and `N = F^j`. If the right side is infinite it says nothing, and
  that is consistent.
- *Implications.* All three hold. The last one is proved by contraposition, and it also gives the sentences after the equivalence.

**Item 4.** Correct. The case `p = 2`, `m = 2p^a` uses all of `<z>`, as the proof says.

**By computer**, exact and small.
- `E_1` as the group `<x, y | x^2 = y^3>` with `z = x^4`: for all `m < 40`, the subgroup of order `4` for odd `m`, and the subgroup of order `3`
  for `m` not divisible by `3`, have the stated order and meet `<z>` trivially.
- For `l = 3, 5, 7, 11, 13`: the companion matrix of the `l`-th cyclotomic polynomial has order `l` and preserves an alternating integral form of
  determinant `1`. So `Sp(l-1,Z)` contains an element of order `l`.

**Test cases.**
- **`m = 1` and `m = 2`.** The first side of the dichotomy holds.
- **Genus 1.** `E_1(m)` is virtually free, so it is maximal for every `m`. A failure must start at genus at least `2`. This is consistent with item 3.
- **Seward's products.** Item 1 for `Q × N` agrees with his vanishing theorem.
- **`rokhlin-maximality-descends-along-finite-normal-quotients`.** Item 1 implies it and gives the constant.

**Required nodes.** I read each one on main and compared it with its use. All are used within their hypotheses.

**The other sentences.** "What does not follow", the credit, the statement about Thom's preprint, and the bullet on `G_p` are correct. `G_p` is
torsion-free and not sofic, so by item 4 it does not embed.

## Overlap

- **Main.** I did not find item 1 with its constant, the tower, or the rate. Item 2 is close to the nodes in problem 6. The second part of item 4
  is an immediate use of a node on main, and its case `m = 3`, `g = 2` is `deligne-triple-cover-ternary-group-algebras-are-stably-finite`.
- **Literature.** One more search in public terms, and the searches for my review of `op-section-action-direct-product-entropy`, found no
  statement of item 1 or item 3. This is a short search and does not support a claim of novelty.

## What I did not check

- The proofs of the required nodes and of the imported theorems, and Thom's preprint.
- That an infinite field is allowed in problem 3. I know this only from a search result.

## Weakest point

The step that carries item 3 is item 1, and through it item 3 of `op-section-action-direct-product-entropy`, which I reviewed earlier. So this
review is not independent of that one. In the text of the first version, the weakest point was the title.

## Checksums (SHA-256) of the first version

- `op-deligne-tower-rokhlin-zero-or-infinite.md`: `f47d4d7f82b5230d8ba050f77946a9da4824bd685d7fccbc1364bf4152b080f3`
- `op-deligne-tower-rokhlin-zero-or-infinite-proof.md`: `6d5dd196827264dbbc976c0fb6de557417baf2e0992ef6070f897bf981e4a9df`

---

# Second review, by another reader (2026-12-15)

VERDICT: correct
REVIEWER: ga-audit
PROVER: op-dynamics

The first referee also worded the last repairs, so nobody independent had read the final text in full. I read the final claim and the final proof line by line
before I opened the review above. I found no error and changed nothing.

**Checked by hand.**
- *Step 0 and item 1.* For finite `h_sup(H)` take `q` with `log q > h_sup(H)`. In item 1 `Q` is infinite because `W` is. For `W = Q × N` the section action is a factor of the Bernoulli shift
  `N^Q`, so equality holds.
- *Item 2, the step that makes the entropy zero.* `W × P` is an extension of the sofic group `Q × P` by `N`, and `P = C_2 wr Z` is amenable with finite subgroups of unbounded order. If
  `h_sup(W)` is finite, Seward's Theorem 1.11 gives `0`: it asks that `P` is countable with arbitrarily large finite subgroups and that the other factor is countably infinite with finite
  supremum. Item 1 with step 0 gives the same without that theorem: `h_sup(W × P) <= h_sup(W × C_2^i) = 2^(-i) h_sup(W)` for every `i`. If `h_sup(W) = ∞`, the ascent from `W` to `W × P`
  is `rokhlin-maximality-ascends-co-amenable-subgroups`; I read its proof in full, and it is correct.
- *Item 3, commuting blocks and the rate.* The lifts of the two blocks commute, and they meet exactly in `<z>`. `F^j` meets `<z>` trivially, so
  `E_(g_0)(m) × F^j` embeds in genus `g_0 + jk`. For odd `m` the element `t = s^m` has order `4` and no nontrivial power in `<z>`, so genus grows by one per factor `C_4`. That gives the
  stated `4^(-j)`. For every `m` a prime `l` that does not divide `m` gives a block of genus `(l-1)/2` and the factor `1/l`; together with monotonicity in `g` this is exponential decay.
- *Item 3, the three implications.* (a) ⇒ (b): I read the proof for directed unions, Theorem 3 and Corollary 3.1 of `research/artifacts/gottschalk-rokhlin-entropy-route-2026-09-12.md`, in full, and it is
  correct. (b) ⇒ (c) is Theorem 1.10. (c) ⇒ (a) uses that positive entropy, finite or infinite, forces a positive supremum. That is Corollary 7.7 of Seward with the first paragraph of the proof of his
  Theorem 7.6, for free ergodic actions, as used here.
- *Item 4.* Both parts. `ω k[W]` is a nilpotent ideal because `N` is a normal `p`-group. For `m = 2p^a` with `p` odd the quotient by the subgroup of order `p^a` is `E_g(2)`.
- *What it means.* Every sentence follows. The sentence on all finite extensions of sofic groups uses that `W × P` is again one.

**Compared with the sources.** Seward, arXiv:1501.03367v4: Theorems 1.10, 1.11 and 1.12, Theorem 7.3, the proof of Theorem 7.6 and Corollary 7.7. Seward, arXiv:1602.06680v2: Theorem 1.2. The hypotheses are met
wherever the proof uses them.

**One remark, no change needed.** Item 4 uses that `E_g(2)` is residually finite for `g >= 2`. This comes from the exact finite residual of `E_g(4)`, which this graph takes from a survey that quotes Deligne. It is also
well known from the finite Weil representations, which detect the central element of order two.

**Not checked.** The proofs of the imported theorems of Seward, Abért and Weiss, Deligne, and Elek and Szabó; Thom's preprint, on which no item depends. I made no new literature search.
