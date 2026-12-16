---
rg: 2
id: op-finite-extension-sofic-iff-section-action-sofic-proof
kind: route
title: Twist models of the quotient action by the lifting cocycle to get models of W, and conversely choose random orbit representatives in models of W to get models of the section action
target: op-finite-extension-sofic-iff-section-action-sofic
requires: []
---

Notation is that of the target claim. "Most `v`" means a proportion tending to `1` as the model improves.

## Step 0. The section action is free and lifts

`(w.s)(π(w)q) = w s(q)` lies in `π^(-1)(π(w)q)`, and `w` maps the coset `π^(-1)(q)` bijectively onto `π^(-1)(π(w)q)`, so
the action preserves the product measure.

- If `m ∈ N \ {1}`, then `(m.s)(q) = m s(q) ≠ s(q)` for every `q`. So `N` acts freely.
- If `π(w) ≠ 1` and `m ∈ N`, then `w.s = m.s` requires `w s(q) = m s(π(w)q)` for all `q`. `Q` is infinite and left
  translation by `π(w)` has no fixed point, so there are infinitely many disjoint pairs `{q, π(w)q}`. The events for
  these pairs are independent, each of probability `1/n <= 1/2`. So `w.s ∈ N.s` has measure `0`.

Hence `W` acts freely on `Ω`, `Q` acts freely on `Ω/N`, and `Ω/N` lifts to `Ω`. In particular (b) ⇒ (c).

## Step 1. (c) ⇒ (a)

Let `X` be a free `W`-action with `Y = X/N` a sofic `Q`-action. Drop an invariant null set, so that `W` acts freely at
every point of `X`. As `N` is finite, there is a Borel section
`r : Y -> X`. For `w ∈ W` and `y ∈ Y` let `b(w, y) ∈ N` be the unique element with

    w r(y) = b(w, y) r(π(w)y).

Then `b(m, y) = m` for `m ∈ N`. Computing `w w' r(y)` in two ways gives

    b(ww', y) = (w b(w', y) w^(-1)) · b(w, π(w')y).                         (1)

Let `E ⊆ W` be finite with `1 ∈ E`, and `ε > 0`. Put `E' = E ∪ EE`, `F = π(E')`, and let `P : Y -> N^(E')` be
`P(y) = (b(w, y))_(w ∈ E')`. Take a model `(V, σ, p)` of `Y` for `F`, `P` and `ε`. Write `β(w, v) ∈ N` for the
`w`-coordinate of `p(v)`. For `w ∈ E'` define on `V × N`

    τ(w)(v, t) = (σ(π(w))v, w t w^(-1) β(w, v)).

- **Bijection.** `σ(π(w))` is a bijection of `V`, and for fixed `v` the map `t ↦ w t w^(-1) β(w, v)` is a bijection of
  `N`.
- **Multiplicativity.** For `w, w' ∈ E`,

      τ(w)τ(w')(v, t) = (σ(π(w))σ(π(w'))v, ww' t (ww')^(-1) · w β(w', v) w^(-1) · β(w, σ(π(w'))v)).

  This equals `τ(ww')(v, t)` for all `t` as soon as `σ(π(w))σ(π(w'))v = σ(π(ww'))v` and
  `β(ww', v) = w β(w', v) w^(-1) β(w, σ(π(w'))v)`. The first holds for a proportion at least `1 - ε` of the `v`. The
  second is a condition on `(p(v), p(σ(π(w'))v))` that holds almost surely for `(P(y), P(π(w')y))` by (1). So it fails
  for a proportion at most `ε`.
- **Freeness.** Let `1 ≠ w ∈ E`. If `π(w) ≠ 1`, then `σ(π(w))v ≠ v` for a proportion at least `1 - ε` of the `v`. If
  `w = m ∈ N`, then `b(m, ·) = m`, so `β(m, v) = m` for a proportion at least `1 - ε` of the `v`. There
  `τ(m)(v, t) = (v, m t m^(-1) m) = (v, mt) ≠ (v, t)`.

As `E` and `ε` are arbitrary, `W` is sofic.

## Step 2. (a) ⇒ (b)

Let `τ_k : W -> Sym(V_k)` be a sofic approximation of `W`: for all `w, w'`, `τ_k(w)τ_k(w')v = τ_k(ww')v` for most `v`,
and `τ_k(w)v ≠ v` for most `v` if `w ≠ 1`. Since `W` is infinite, `|V_k| -> ∞`. Drop the index `k`.

**Orbits of `N`.** Let `V'` be the set of `v` with `τ(1)v = v`, `τ(m)τ(m')v = τ(mm')v` for all `m, m' ∈ N`, and
`τ(m)v ≠ v` for `m ∈ N \ {1}`. Let `V'' = {v ∈ V' : τ(m)v ∈ V' for all m ∈ N}`. If `v ∈ V''`, then
`τ(m')τ(m)v = τ(m'm)v ∈ V'`, so `τ(m)v ∈ V''`. Hence `τ` restricts to a free action of `N` on `V''`, and `V''` contains
most of `V`. Put `V̄ = V''/N`. A set of `v` of proportion `δ` meets at most a proportion about `nδ` of the orbits. So a
property that holds for most `v` holds for most orbits at all of their points.

**A model of `Q`.** Choose a lift `q̃ ∈ W` of each `q ∈ Q`, with `1̃ = 1`. Call an orbit *`q`-good* if all its points `v`
satisfy `τ(q̃)v ∈ V''` and `τ(q̃)τ(m)v = τ(q̃ m q̃^(-1))τ(q̃)v` for all `m ∈ N`. Most orbits are `q`-good. On `q`-good
orbits put `σ̄(q)(Nv) = N τ(q̃)v`.
- It is well defined, by the displayed relation.
- It is injective. If `τ(q̃)v' = τ(m)τ(q̃)v` with both orbits `q`-good, then `τ(q̃)v' = τ(q̃)τ(q̃^(-1) m q̃)v`, so
  `v' = τ(q̃^(-1) m q̃)v`.

Extend `σ̄(q)` to a bijection of `V̄`, with `σ̄(1) = id`. For fixed `q, q'`, write `q̃ q̃' = m (qq')~` with `m ∈ N`. As
`σ̄(q')` is a bijection, `σ̄(q')Nv` is `q`-good for most orbits `Nv`. So for most orbits
`σ̄(q)σ̄(q')Nv = Nτ(q̃)τ(q̃')v = Nτ(m)τ((qq')~)v = σ̄(qq')Nv`.

If `q ≠ 1` and `σ̄(q)Nv = Nv` at a
`q`-good orbit, then `τ(q̃)v = τ(m)v` for some `m`. For most orbits this gives `τ(m^(-1)q̃)v = v`, with `m^(-1)q̃ ≠ 1`, which holds
only for few `v`. So `σ̄(q)` moves most orbits.

**Coordinates on `Ω/N`.** For `q ∈ Q` the element `κ_q(Ns) = s(1)^(-1)s(q) ∈ π^(-1)(q)` depends only on `Ns`. The
`κ_q` together determine `Ns`. If `w` lifts `h`, then `(w.s)(q) = w s(h^(-1)q)`, so

    κ_q(h.Ns) = s(h^(-1))^(-1) s(h^(-1)q).                                  (2)

Every finite partition of `Ω/N` is approximated in measure by one measurable with respect to finitely many `κ_q`. So it
suffices to model `P = (κ_q)_(q ∈ F')` over `F`, for finite `F, F' ⊆ Q` containing `1`.

**Random representatives.** Choose a point `r(O) ∈ O` for each orbit `O ∈ V̄`, independently and uniformly. For an orbit
`O` let `κ̄_q(O)` be the element `w ∈ π^(-1)(q)` with `τ(w^(-1))r(O) = r(σ̄(q^(-1))O)`. For most `O` it exists and is
unique: `w^(-1)` runs over `N(q^(-1))~`, so `τ(w^(-1))r(O)` runs once over the orbit `σ̄(q^(-1))O`. Elsewhere let
`κ̄_q(O)` be a fixed element of `π^(-1)(q)` that does not depend on `r`. Put `p = (κ̄_q)_(q ∈ F')`.

**The law at one orbit.** Let `G = {h^(-1), h^(-1)q : h ∈ F, q ∈ F'}`, a finite set. Fix an orbit `O` at all of whose
points `v` the following finitely many relations hold (most orbits), and fix `v ∈ O`:
- `τ(u)v ∈ V''` and `Nτ(u)v = σ̄(π(u))O` for `u ∈ π^(-1)(G^(-1))`, and `τ(mu)v = τ(m)τ(u)v` for these `u` and `m ∈ N`;
- `τ(u)τ(u')v = τ(uu')v` for `u ∈ π^(-1)(q^(-1))`, `u' ∈ π^(-1)(h)`, with `q ∈ F'` and `h ∈ F`;
- `σ̄(q^(-1))σ̄(h)O = σ̄(q^(-1)h)O` for these `q, h`, and `κ̄_q(σ̄(h)O)` exists and is unique;
- `σ̄(g^(-1))O ≠ σ̄(g'^(-1))O` for distinct `g, g' ∈ G`.

The last one holds for most `O` because `σ̄` approximates `Q`.

For `g ∈ G` let `s(g)` (now a random element depending on `r`, playing the role of a point of `Ω`) be the `w ∈ π^(-1)(g)` with
`τ(w^(-1))v = r(σ̄(g^(-1))O)`.
- For distinct `g ∈ G` the orbits `σ̄(g^(-1))O` are distinct. So the points `r(σ̄(g^(-1))O)` are independent
  and uniform, and the `s(g)` are independent and uniform in the cosets `π^(-1)(g)`.
- Let `h ∈ F` and `q ∈ F'`, and put `w_0 = s(h^(-1))`, so `r(σ̄(h)O) = τ(w_0^(-1))v`. Then `w = κ̄_q(σ̄(h)O)` satisfies
  `τ(w^(-1))τ(w_0^(-1))v = r(σ̄(q^(-1))σ̄(h)O) = r(σ̄((h^(-1)q)^(-1))O) = τ(s(h^(-1)q)^(-1))v`. Both
  `(w_0 w)^(-1)` and `s(h^(-1)q)^(-1)` lie in `π^(-1)(q^(-1)h)`, and `N` acts freely on `V''`, so `w_0 w = s(h^(-1)q)`,
  that is, `κ̄_q(σ̄(h)O) = s(h^(-1))^(-1)s(h^(-1)q)`.

Comparing with (2), for most `O` the law of `(p(σ̄(h)O))_(h ∈ F)` over the random choice of `r` is exactly the law of
`(P(h.Ns))_(h ∈ F)`.

**Concentration.** For a pattern `c`, let `Z_c` be the proportion of `O` with `(p(σ̄(h)O))_(h ∈ F) = c`. By the last
paragraph, `E Z_c` tends to the probability of `c` for `Ω/N`. The indicator at `O` depends only on `r` at the points
`σ̄(h)O` and `σ̄(q^(-1))σ̄(h)O`, a set of bounded size. Each orbit lies in the sets of a bounded number of `O`, because the
maps `σ̄` are bijections. So only `O(|V̄|)` pairs of indicators are dependent, and `Var Z_c = O(1/|V̄|) -> 0`. There are
finitely many `c`, so for large `k` some choice of `r` gives an empirical law within `ε` of the law for `Ω/N`. Hence
`Ω/N` is sofic.

With (b) ⇒ (c) from Step 0 and (c) ⇒ (a) from Step 1, item 1 is proved.

## Step 3. Item 2

- **Bernoulli shifts of a sofic group are sofic actions.** Let `σ_k : Q -> Sym(V_k)` be a sofic approximation, with
  `|V_k| -> ∞` and, after a change at few points, `σ_k(1) = id`, and let `(L, λ)` be the base, not one point. A finite partition of `L^Q` is approximated in measure by one depending on
  finitely many coordinates `q ∈ F'` through a finite partition of `L`. So assume `L` is finite and `P(x)` is a function
  of `(x(q))_(q ∈ F')`, where `(hx)(q) = x(h^(-1)q)`. Give the points of `V_k` independent `λ`-labels `ω`, and let `p(v)`
  be that function of `(ω(σ_k(q^(-1))v))_(q ∈ F')`. For most `v`, `σ_k(q^(-1))σ_k(h)v = σ_k((h^(-1)q)^(-1))v`, and these
  points are distinct for distinct `h^(-1)q`. So the law at `v` is the law on `L^Q`, and the variance bound of Step 2
  applies.
- **Weak containment.** Let `Y` be a free action weakly contained in a sofic free action `Z`. Given `F`, `P` and `ε`, some
  partition `P'` of `Z` has the law of `(P'(qz))_(q ∈ F)` within `ε/2` of that of `(P(qy))_(q ∈ F)`. A model of `Z` for
  `F`, `P'` and `ε/2` is a model of `Y` for `F`, `P` and `ε`. So `Y` is sofic.
- **Conclusion.** Under the hypotheses of item 2, the lifting action is sofic, and (c) ⇒ (a) gives that `W` is sofic. If
  the lifting action is weakly contained in every free action, it is weakly contained in the Bernoulli shift `[0,1]^Q`,
  which is free because `Q` is infinite. A free action is not weakly contained in the shift over a one-point base, so
  that base does not occur in item 2. ∎
