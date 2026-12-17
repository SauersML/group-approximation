---
rg: 2
id: rokhlin-maximality-is-an-exact-pigeonhole-principle-proof
kind: route
title: "A cheap generator gives a code with exponentially rare errors on many copies; a colouring lets the sites choose their letters one after another so that no error happens"
target: rokhlin-maximality-is-an-exact-pigeonhole-principle
requires:
  - seward-per-group-rokhlin-entropy-of-bernoulli-shifts
  - seward-weak-containment-relative-entropy-equality
  - abert-weiss-free-actions-weakly-contain-bernoulli
---

`H` is Shannon entropy, `(gx)(k) = x(g^-1 k)`, and `R(X)` is the Rokhlin entropy of an action `X`, `R(X | F)` relative to a factor `F`.

`Col(S,q)` is not empty: the graph on `G` with edges `g, gs` for `s != 1` in `S` has no loops and has degree `|S| - 1 < q`, so it can be coloured greedily. For the same reason every proper colouring of a finite set of sites extends to a point of `Col(S,q)`.

## (b) => (a)

Give the sites independent uniform labels in `U = [0,1]`, and let every site take the smallest colour that no neighbour with a smaller label has taken. Almost surely there is no infinite path of falling labels, because the degree is bounded. So this defines an equivariant measurable map `U^G -> Col(S,q)`.

Let `x` be uniform on `A^G` and independent of the labels. Pull the map of (b) back to `A^G x U^G -> B^G x U^G`. It is injective almost everywhere. So the letter in `B` at the site 1 is a partition that generates `A^G x U^G` together with the labels, and `R(A^G x U^G | U^G) <= log|B|`. The shift `A^G` is free, since `|A| >= 2`, and `U^G` is weakly contained in all free actions. So `R(A^G) = R(A^G x U^G | U^G) <= log|B| < log|A|`. But `R(A^G) = min(log|A|, h_sup(G))`. So `h_sup(G) <= log|B| < ∞`.

## (a) => (b)

**A finite code.** Let `L` be a finite set with `h = log|L| > h_sup(G)`, and put independent uniform letters `l(g)` in `L` at the sites. Since `R(L^G) = h_sup(G) < h`, there are `d > 0` and a generating partition `b` with `H(b) < h - 6d`. There is a finite nonempty `E` in `G` such that the translates of `b` by `E` determine `l(1)` up to a conditional entropy less than `d`. Finite partitions that depend on finitely many letters are dense, so there is one, called `p`, with `H(p | b) + H(b | p) < d/|E|`. Let `F` be a finite set such that `p` depends on the letters in `F`, and let `p(g)` be the value of `p` for the letters at `gF`. Then `H(p(1)) < h - 5d` and `H(l(1) | p(e), e in E) < 2d`. So

    H(p(1)) + H( l(1) | p(e), e in E ) < h - 3d.                                         (1)

If we choose `b` with `H(b)` close to `h_sup(G)` and `d` small, the left side of (1) is as close to `h_sup(G)` as we like.

**Many copies.** Let `n` be a number, to be chosen last. Take `n` independent copies: the letters are `l^n(g)` in `L^n`, and `p^n(g)` is the word of the `n` values of `p`. Let `T` be the set of words that are values of `p^n(1)` with probability at least `exp(-n(H(p(1)) + d))`. For a possible value `v` of `(p^n(e))`, `e` in `E`, let `J(v)` be the set of the letters in `L^n` that have, given `v`, conditional probability at least `exp(-n(H(l(1) | p(e), e in E) + d))`. So `|T| <= exp(n(H(p(1)) + d))` and `|J(v)| <= exp(n(H(l(1) | p(e), e in E) + d))`.

Call a site `g` *bad* if `p^n(g)` is not in `T` or `l^n(g)` is not in `J` of the words at `gE`. This depends on the letters at `gQ`, where `Q = {1} ∪ F ∪ EF`. The logarithms of the two probabilities are sums of `n` independent bounded terms. So by Hoeffding's inequality a site is bad with probability at most `τ = exp(-cn)`, where `c > 0` does not depend on `n`.

At a site that is not bad let `c(g)` be the pair of the word `p^n(g)` and the number of `l^n(g)` in a fixed list of `J` at `gE`. At a bad site let `c(g)` be any fixed pair. By (1) there are at most `exp(-dn) |L|^n` pairs. Let `B` be the set of these pairs.

*(2) On the configurations without any bad site the map `l^n -> c` is injective, and its inverse is a local rule:* the first entries give `p^n` everywhere, and then the number gives `l^n(g)`.

**The choice of the letters.** Let `m = |Q|`, `S = Q^-1 Q` and `q = |S|`. *None of these depends on `n`.* A *cluster* is a set `kQ` with `k` in `G`. Every site lies in exactly `m` clusters. Two different sites of a cluster differ by an element of `S`, so for `y` in `Col(S,q)` they have different colours.

Let `y` in `Col(S,q)` be given. The sites choose their letters in `L^n` in the order of the colours, first all sites of colour 1, and so on. When it is the turn of `g`, let `kQ` be a cluster with `g` in `kQ`, and let `j` be the number of its sites that have chosen before. A letter is *allowed* at `g` if after this choice, for each of the `m` clusters,

    P( k is bad | the letters chosen so far in kQ ) <= τ^(1 - (j+1)/(2m)).                    (3)

Here `P` belongs to independent uniform letters. *At every time each cluster with `j` chosen letters satisfies (3) with `j` in place of `j+1`:* for `j = 0` the left side is at most `τ`, and later this is the condition for the last letter that was chosen in the cluster. Sites of the same colour are in different clusters, so they do not disturb each other. The mean of the left side of (3) over the new letter is the value before the choice. So by Markov's inequality each cluster forbids at most the fraction `τ^(1/(2m))` of all letters. As `m` is fixed, at least `|L|^n / 2` letters are allowed if `n` is large.

Let `A` be a set with `ceil(|L|^n / 2)` elements, numbered from 1. The message at `g` is an element `x(g)` of `A`, and `g` takes the allowed letter with this number, in a fixed order of `L^n`. The set of allowed letters at `g` depends only on letters of smaller colour in the clusters of `g`, and the rule is the same at all sites. So the letter at `g` depends on finitely many messages and colours, and `(x, y) -> l^n` is continuous and equivariant.

*(4) There is no bad site.* At the end all `m` letters of each cluster are chosen. So the conditional probability in (3) is 0 or 1, and it is at most `τ^(1/2) < 1`. So it is 0.

*(5) `y` and `l^n` determine the messages:* from them one knows the letters that were allowed at `g`, and `x(g)` is the number of `l^n(g)` among them.

**Together.** The map `(x, y) -> (c, y)` is continuous and equivariant, and by (2), (4) and (5) it is injective, for all messages and all colourings. For large `n` we have `|B| <= exp(-dn) |L|^n < |L|^n / 2 <= |A|`. This is (b).

*The ratio.* By the remark after (1), `log|B|` is at most `n (h_sup(G) + 1)` if `d` is small, and `log|A| >= n log|L| - log 2`, where `log|L|` can be as large as we like. ∎

*Torsion and symmetric colourings do no harm.* `Q`, `S` and `q` are used only for the sites of one cluster, and these always have different colours, also if `y` has a period.

## The corollary

Suppose that `h_sup(G) < ∞`. Take the map of (b) and regard `B` as a subset of `A`. Over each `y` it is an injective map from `A^G` into `B^G`, so it is injective and not surjective. This is a strict automaton controlled by `Col(S,q)`. It remains to find an invariant probability of full support on `Col(S,q)`. Colour greedily as above, but let each site have its own random order of the colours, uniform and independent, and let it take the first colour in this order that no neighbour with a smaller label has taken. Let `y` be in `Col(S,q)` and `K` a finite set of sites. With positive probability all sites in `K` have smaller labels than their neighbours outside `K` and have their colour in `y` as the first in their order. Then the colouring agrees with `y` on `K`. So `G` is not measured-controlled surjunctive. ∎
