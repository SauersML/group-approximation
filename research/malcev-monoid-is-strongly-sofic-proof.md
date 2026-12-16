---
rg: 2
id: malcev-monoid-is-strongly-sofic-proof
kind: route
title: "Let each point carry a sign that some generators flip, some forget and some read; then the three relations of Malcev hold and the fourth fails at every point"
target: malcev-monoid-is-strongly-sofic
requires: []
artifacts:
  - GroupApproximation/Sofic/MalcevMonoid.lean
---
Notation as in the claim. Products of maps are read from right to left: `(pq)z = p(qz)`.

## 1. The monoid M

**Normal words.** Replace in a word `by` by `ax`, `dy` by `cx`, and `bv` by `au`. Each step lowers the number of letters `b` and `d`, so the process ends. The left sides `by, dy, bv` begin with `b` or `d` and end with `y` or `v`, so two of them never overlap in a word. So by Newman's lemma every element of `M` is given by exactly one *normal word*, that is, a word without `by`, `dy`, `bv`. The words `cu` and `dv` are normal, so `cu ≠ dv` in `M`. In a group the relations would give `c^{-1}d = xy^{-1} = a^{-1}b = uv^{-1}` and hence `cu = dv`. So `M` does not embed in a group.

**Cancellation.** It is enough to cancel one generator `p`. Let `w` be a normal word.

*From the left.* If `p` is not `b` or `d`, then `pw` is normal, and `w` can be read off. The normal form of `bw` is `axw'` if `w = yw'`, it is `auw'` if `w = vw'`, and it is `bw` otherwise. (The words `axw'` and `auw'` are normal, since no left side begins with `a`, `x` or `u`.) So `w` can be read off from the normal form. In the same way the normal form of `dw` is `cxw'` if `w = yw'`, and `dw` otherwise.

*From the right.* If `p` is not `y` or `v`, then `wp` is normal. The normal form of `wy` is `w'ax` if `w = w'b`, it is `w'cx` if `w = w'd`, and it is `wy` otherwise. The normal form of `wv` is `w'au` if `w = w'b`, and `wv` otherwise. (Here `w'a` and `w'c` are normal, since no left side ends with `a` or `c`.) Again `w` can be read off.

So `M` is cancellative. All this is due to Malcev.

## 2. The action

Let `F` be the free group on the six letters `α, g, y, v, γ_+, γ_-`, and let `Q` be a group with a homomorphism `F -> Q`. We write the images of the letters in the same way. The formulas of the claim define eight maps of `Q × {+, -}` to itself. The relations hold:

```text
ax(q, s) = (α g y q, +)       = by(q, s)
cx(q, s) = (γ_s g y q, s)     = dy(q, s)
au(q, s) = (α g v q, +)       = bv(q, s)
```

So `M` acts on `Q × {+, -}`. On the other hand `cu(q, s) = (γ_{-s} g v q, -s)` and `dv(q, s) = (γ_s g v q, s)`. The maps `c, d, x, y, u, v` are bijective, and `a` and `b` send exactly two points `(q, +), (q, -)` to the same point.

**Lemma.** *For a normal word `w` and a sign `s` let `f_w(s)` be the positive word in the letters of `F` with `w(q, s) = (f_w(s) q, s')`. If `w ≠ w'` are normal words, then `f_w(s) ≠ f_{w'}(s)` for both signs `s`.*

*Proof.* The word `f_w(s)` is obtained from `w` if we replace each letter by its block:

```text
a -> α     b -> α g     c -> γ_±     d -> γ_± g     x -> g y     y -> y     u -> g v     v -> v
```

First forget the signs of the letters `γ_±` in `f_w(s)`. We show that the remaining word determines `w` up to replacing some pieces `cu` by `dv` or back. A letter `α` comes from `a` or `b`, a letter `γ` from `c` or `d`, a letter `y` from `x` or `y`, and a letter `v` from `u` or `v`. We have to find out to which block each letter `g` belongs.

- If the letter before `g` is not `α` or `γ`, or if there is none, then `g` begins the block of `x` or of `u`. The next letter, `y` or `v`, says which.
- If the letter after `g` is not `y` or `v`, or if there is none, then `g` ends the block of `b` or of `d`. The letter before says which.
- The piece `α g y` comes from `ax` or `by`. Since `w` is normal, it is `ax`. In the same way `γ g y` comes from `cx`, and `α g v` from `au`.
- The piece `γ g v` comes from `cu` or `dv`, and both are normal.

So if `f_w(s) = f_{w'}(s)` for different normal words `w, w'`, then `w` and `w'` are equal except at some places where one has `cu` and the other has `dv`. Take the last of these places. So up to exchanging the two words, `w = w_1 cu t` and `w' = w_1' dv t` with the same `t`. Let `s'` be the sign of the point `t(q, s)`. It is the same for both words. Then the letter `γ` at this place is `γ_{-s'}` in `f_w(s)` and `γ_{s'}` in `f_{w'}(s)`. The parts of the two words to the right of this letter are equal, so it stands at the same position, counted from the end. So `f_w(s) ≠ f_{w'}(s)`, a contradiction. ∎

**Part 1.** Let `K ⊂ M` be finite. The words `f_w(s)` with `w ∈ K` and `s = ±` are finitely many elements of the free group `F`; different positive words are different elements. Free groups are residually finite, so there is a homomorphism of `F` to a finite group `Q` that is injective on this set. For different `p, q ∈ K` and every point `z = (r, s)` the first coordinates of `pz` and `qz` are `f_p(s) r` and `f_q(s) r`, and they are different by the lemma. So `pz ≠ qz` for all `z`.

Each generator sends at most two points to the same point, so a product of `n` generators sends at most `2^n` points to the same point. This holds for every `Q`. So Definition 3.1 of arXiv:2410.17688v2 is satisfied, with `Δ_K = 2^n`, where `n` is the largest length of an element of `K`. Conditions (SM1) and (SM2) hold without error, and the distance in (SM3) is 1. ∎

## 3. An invariant measure on all subsets

**Part 2.** Let `P = Z[1/2]/Z`, the dyadic rational numbers modulo 1. Write `s(t) = +` if `t ∈ [0, 1/2)` modulo 1, and `s(t) = -` otherwise. Then `s(t + 1/2) = -s(t)` and `2(t + 1/2) = 2t`.

*A measure on P.* The finitely additive probability measures on all subsets of `P` that are invariant under all translations form a convex set `C`. It is compact in the weak topology, and it is not empty since `P` is abelian. For `λ ∈ C` let `(δλ)(E) = λ{t : 2t ∈ E}`. This is again in `C`: for `r ∈ P` choose `r' ∈ P` with `2r' = r`; then `{t : 2t ∈ E + r} = {t : 2t ∈ E} + r'`. The map `δ` is affine and continuous, so by the theorem of Markov and Kakutani it has a fixed point `λ ∈ C`.

*The space.* Let `Q_1, Q_2, ...` be finite quotients of `F` such that every nontrivial element of `F` is nontrivial in `Q_j` for all large `j`. Let `X` be the disjoint union of the sets `Q_j × P`. For `E ⊆ X`, `j ∈ N` and `q ∈ Q_j` let `E_q = {t ∈ P : (q, t) ∈ E}`, let `μ_j(E)` be the average of `λ(E_q)` over all `q ∈ Q_j`, and let `μ(E)` be the limit of `μ_j(E)` along a nonprincipal ultrafilter on `N`. The generators act by

```text
a(q, t) = (α q, 2t)       c(q, t) = (γ_{s(t)} q, t)        x(q, t) = (g y q, t)      u(q, t) = (g v q, t + 1/2)
b(q, t) = (α g q, 2t)     d(q, t) = (γ_{s(t)} g q, t)      y(q, t) = (y q, t)        v(q, t) = (v q, t)
```

The three relations hold as before. In place of the second coordinate `+` after `a` and `b` we now have `2t`, which is the same for `t` and `t + 1/2`.

*Invariance.* We show `μ_j(p^{-1}E) = μ_j(E)` for each generator `p`. For `a` we have `λ{t : (αq, 2t) ∈ E} = λ(E_{αq})`, since `δλ = λ`, and the average over `q` is `μ_j(E)`. The same holds for `b`. For `u, v, x, y` one uses the invariance under translations in place of `δλ = λ`. For `c` let `P_±` be the set of all `t` with `s(t) = ±`. Then `λ{t : c(q, t) ∈ E} = λ(E_{γ_+ q} ∩ P_+) + λ(E_{γ_- q} ∩ P_-)`, and the average over `q` is again `μ_j(E)`. The same holds for `d`.

*Different elements are different almost everywhere.* Let `w ≠ w'` be normal words. For a point `(q, t)` let `f_w(t)` be the positive word with `w(q, t) = (f_w(t) q, t')`. The proof of the lemma applies without change, with `t` in place of the first sign: at the last place where `w` and `w'` differ, both words read the signs of the same number, up to the shift by `1/2` from `u`. So `f_w(t) ≠ f_{w'}(t)` for all `t`. For fixed `w` and `w'` only finitely many words `f_w(t)` and `f_{w'}(t)` occur. So for all large `j` they stay different in `Q_j`, and then `w(q, t) ≠ w'(q, t)` for all `(q, t) ∈ Q_j × P`. So `{z ∈ X : wz = w'z}` lies in the union of finitely many sets `Q_j × P`, and its measure is 0. ∎

**A remark on part 1.** With uniform measure on a finite set part 2 is impossible: a map of a finite set that preserves the uniform measure is bijective, so `M` would act through a group of permutations, and then `cu` and `dv` would agree at every point. On the infinite group `P` the two-to-one map `t ↦ 2t` preserves the measure `λ`.
