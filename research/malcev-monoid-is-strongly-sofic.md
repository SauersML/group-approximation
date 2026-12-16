---
rg: 2
id: malcev-monoid-is-strongly-sofic
kind: claim
title: "Malcev's cancellative monoid that lies in no group acts on finite sets so that any finitely many different elements move every point differently and every generator is at most two-to-one; so it is strongly sofic"
distinct_from:
  soficity-of-monoids-depends-on-nonunit-products: that compares two monoids with the same units, one sofic and one not; here one cancellative monoid outside groups satisfies the stronger condition with bounded fibres.
  sofic-units-do-not-make-a-monoid-sofic: that gives a monoid that is not sofic; this one is strongly sofic.
---
A monoid is a set with an associative multiplication and an identity. It is *cancellative* if `pq = pr` implies `q = r` and `qp = rp` implies `q = r`. Every monoid inside a group is cancellative. Malcev showed in 1937 that the converse is false. His example, with an identity added, is the monoid

```text
M = < a, b, c, d, x, y, u, v | ax = by,  cx = dy,  au = bv >.
```

In a group the three relations would give `cu = dv`, since `c^{-1}d = xy^{-1} = a^{-1}b = uv^{-1}`. In `M` they do not.

T. Ceccherini-Silberstein, M. Coornaert and X. K. Phung, *Strongly sofic monoids, sofic topological entropy, and surjunctivity*, arXiv:2410.17688v2 (J. Anal. Math. 159 (2026), 705-745), call a monoid *strongly sofic* if each finite part of it can be imitated by maps of a finite set, up to a small share `ε` of the points, such that each of these maps sends at most `Δ` points to the same point, where `Δ` depends on the finite part but not on `ε` (Definition 3.1). Submonoids of sofic groups are strongly sofic. The paper has a strongly sofic monoid that lies in no group (Example 3.19), but that one is cancellative on one side only. It ends with (p. 32):

> "Question 1. Does there exist a cancellative strongly sofic monoid which is not embeddable in a group?"

**Theorem.** Yes. Malcev's monoid `M` is one.

1. For every finite `K ⊂ M` there is a non-empty finite set `D` and an action of `M` on `D`, without any error, such that `pz ≠ qz` for all different `p, q ∈ K` and **all** points `z ∈ D`. Each of the eight generators sends at most two points to the same point. So a product of `n` generators sends at most `2^n` points to the same point.
2. `M` also acts on a set `X` with an invariant finitely additive probability measure `μ` that is defined on all subsets of `X`, such that `μ{z : pz = qz} = 0` for all `p ≠ q` in `M`.

**The action.** Let `Q` be a finite group, choose six elements `α, g, y, v, γ_+, γ_-` in it, and let `D = Q × {+, -}`. The relations hold for every choice; for part 1 the choice depends on `K`. A point is a pair `(q, s)`.

```text
a(q, s) = (α q,       +)         c(q, s) = (γ_s q,    s)
b(q, s) = (α g q,     +)         d(q, s) = (γ_s g q,  s)
x(q, s) = (g y q,     s)         u(q, s) = (g v q,   -s)
y(q, s) = (y q,       s)         v(q, s) = (v q,      s)
```

**In words.** Each point carries a sign. The map `u` turns the sign round. The maps `a` and `b` forget the sign, so they do not notice what `u` did, and `au = bv`. The maps `c` and `d` look at the sign and do different things for plus and minus, so they notice it, and `cu ≠ dv`. Inside a group nothing can be forgotten, and this is why a group cannot contain `M`.

## What is known, and what is new here

- That `M` is cancellative and lies in no group is Malcev's theorem (Math. Ann. 113 (1937), 686-691); the proof page has a short proof. M. Edwardes and D. Heath, arXiv:2405.20197v2, study `M` and an infinite family of similar monoids.
- That `M` is sofic in the usual, weaker sense was known. It follows from M. Kambites, arXiv:1401.7248 (cancellative monoids with amenable unit group are sofic), and also from residual finiteness: the relations preserve the length of words, so one can identify all words longer than `n`. These finite quotients have a zero, to which very many elements are sent, so they do not show the strong form.
- New, as far as we found: the action above, and with it the answer to Question 1.
- **Does it follow in a few lines from known theorems?** The proof of part 1 is short, about half a page, and uses only that free groups are residually finite. We found no published theorem from which it follows.
- **Consequences by theorems of the paper.** `M` is surjunctive, and its monoid algebra over every field is stably finite (Theorem 1.1 and Corollary 1.3 there). Surjunctivity of `M` also follows from residual finiteness, by an older theorem that is quoted in Example 3.19 there. So what the answer adds is a separation: a cancellative strongly sofic monoid need not embed in a group. We do not claim a new case of these two conclusions.

**What it does not say.** It does not say that every cancellative monoid is strongly sofic; that is false, since there are groups that are not sofic (OpenAI, *Nonsofic groups exist*, 2026; see also F. Fournier-Facio, arXiv:2608.02025), and a group is strongly sofic only if it is sofic (Proposition 3.3 of the paper). We do not know whether every cancellative sofic monoid is strongly sofic, and we have not looked at the other monoids of Malcev or of Edwardes and Heath.

**Searched on 2026-12-16.** This graph and the titles of OpenAI's preprints; the papers that cite arXiv:2410.17688 (Semantic Scholar lists none); Zenodo by title; the web (three searches, excerpts only). This is not a priority claim.

**Computer test.** A script went through all 30,903 normal words of length at most 5 and found their images different at both signs, with the group `Q` replaced by the free group. It also checked the relations and the size of the fibres in one finite model, and one-letter cancellation for words of length at most 3. The proof does not use this.

Route: `malcev-monoid-is-strongly-sofic-proof`.
