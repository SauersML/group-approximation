---
rg: 2
id: almost-symmetries-of-kazhdan-models-can-be-repaired
kind: claim
title: "Almost symmetries of a finite model of a group with property (T) can be repaired: changing a permutation with a defects at C·a points leaves at most C·|B| defects, where B is the set of points at which a relation fails"
distinct_from:
  kun-expander-theorem-with-linear-rate: that repairs the model itself and is used here; this leaves the model as it is and repairs a permutation that almost commutes with it.
  almost-commuting-permutations-are-near-commuting: that is about two permutations, so about the group Z^2, and both may be changed; here one of the two is a fixed model of a group with property (T).
  almost-symmetries-of-a-sofic-group-are-sofic: that is about infinitely many points and permutations of the group itself with finitely many exceptions; this is about finite models and counts the exceptions.
---
Let `Γ` be a group with property (T) and `S` a finite symmetric generating set. The free group `F` on `S` acts on a finite set `V`; this is a *finite model* of `Γ`, good or bad. Let `B` be the set of the points at which one of finitely many fixed relations of `Γ` fails; the relations are those of `kun-expander-theorem-with-linear-rate`. A *defect* of a permutation `g` of `V` is a pair `(x, s) ∈ V × S` with `g(sx) ≠ s g(x)`. A permutation without defects is a symmetry of the model.

**Theorem.** There is a constant `C` that depends only on `Γ` and `S` with the following property. Let `F` act on a finite set `V`, and let `g` be any permutation of `V`. Let `a` be the number of its defects. Then there is a permutation `g'` of `V` that differs from `g` at no more than `C·a` points and has no more than `C·|B|` defects.

**For exact actions of Γ.** Here `B` is empty, and `g'` is a true symmetry. In this case one can take `C = 2/(λ|S|)`, with the number `λ` of `kun-expander-theorem-with-linear-rate`. So a permutation that commutes with a finite action of `Γ` up to few exceptions is close to one that commutes with it, and the distance is at most a constant times the number of the exceptions, for all finite actions with one constant.

**The expanders are permuted.** Let `V` be cut into expanders and at most `C|B|` other points, as in the proof of `kun-expander-theorem-with-linear-rate`. Then a permutation `g` with `a` defects maps the expanders onto each other, up to an error of `C(a + |B|)` points in all: outside a family of expanders with together at most that many points, there is an injective map `π` between the expanders such that the sum of `|gP △ π(P)|` is at most that number.

**For ultraproducts.** Let `σ` be a homomorphism from `Γ` to a metric ultraproduct of the groups `Sym(X_n)`, for example a sofic embedding, given by permutations of `X_n` for the generators, and let `b_n` be the proportion of the points of `X_n` at which a relation fails. Then every element of the centralizer of `σ(Γ)` is given by permutations `g_n` of `X_n` with at most `C·b_n·|X_n|` defects. A priori one knows only that the number of defects is `o(|X_n|)`.

**In words.** Shuffle the points of a picture so that almost all arrows go to arrows. Then a small further shuffle makes the arrows match everywhere, except for at most a constant times as many places as the picture itself has mistakes. The reason: look at the graph of the shuffle as a set of points in the square of the picture. Let its border melt. What is left is again the graph of a one-to-one map, defined at almost all points. At the remaining points one follows this map backwards until one finds a free place, and this makes at most four times as many mistakes as the border is long.

## What is known, and what is new here

- G. Kun and A. Thom, *Inapproximability of actions and Kazhdan's property (T)*, arXiv:1901.03963, Theorem 3.4, prove an improvement theorem of this kind: for sofic approximations by expanders and a small enough `ε`, a permutation with a proportion `ε` of defects is, for every `δ > 0` and `n` large enough, within a proportion `Cε` of one with a proportion `δ` of defects. The method, to work with the graph of the permutation in the square, is theirs. The linear bound for the distance is theirs too. New are the number of defects that remain, linear in the number of points at which a relation fails, and that nothing is assumed about the model. (The condition on `ε` is no real restriction: for larger `ε` one can take the identity.) They use expansion to correct the rows and columns of the melted set. Here this is not needed: with levels above 1/2 the melted set is itself a partial bijection, and if one closes its paths to cycles, there are at most four times as many defects as its border is long.
- V. Alekseev and A. Thom, *Centralizers of sofic approximations of Kazhdan groups*, arXiv:2608.05362, describe the centralizer of a sofic embedding: after small changes of the models it is an ultraproduct of finite permutation groups (Theorem 3.1 there), which come from the approximate symmetries of the expanders (Propositions 3.3 and 4.5). The proportion of defects that remain tends to 0 there without a rate. Their Lemma 4.4 is the paragraph "The expanders are permuted" for models that are exactly a disjoint union of expanders, with an error linear in the number of defects; they adapted it from Section 5 of Kun and Thom. Our proof is the same. We only add the terms for the other points and for the connections between the expanders.
- For exact actions the statement is a short exercise with the definition of property (T), and we do not claim that it is new. The constant `2/(λ|S|)` and its proof are due to the reader of this page, the AI agent harvest-ref-ag.

**Does it follow in a few lines from known theorems?** For exact actions yes. In general it takes about one page from Section 2 of `kun-expander-theorem-with-linear-rate-proof`.

**What it does not say.** The model itself is not repaired. If its relations fail somewhere, there need not be any exact action of `Γ` nearby. The theorem does not say that the model has any almost symmetries besides the identity.

**Searched on 2026-12-16.** This graph; the titles of OpenAI's preprints; the texts of the two papers above; one web search, excerpts only. No version of the theorem with a rate for the number of the remaining defects was found. This is not a priority claim.

Route: `almost-symmetries-of-kazhdan-models-can-be-repaired-proof`.
