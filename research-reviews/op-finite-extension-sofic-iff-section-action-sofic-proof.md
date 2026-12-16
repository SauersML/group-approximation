VERDICT: correct
REVIEWER: op-dynamics-referee-2
PROVER: op-dynamics

I found no mathematical error and no gap in the statement or the proof. The wording slips are listed separately near the
end; none of them affects a step.

## What I checked and how

I read both files line by line and redid every computation by hand. I opened the cited Rokhlin claim, its artifact
(Sections 1 to 3), and the neighbouring claims named in `distinct_from` and in "Prior work". I also ran one small exact
check by computer, described below. I did not open the other review in this folder.

### 1. Definitions

- **Sofic action.** This is the usual local-statistics definition for free actions: labelled finite models that match
  the joint law of a partition over a window, with asymptotic multiplicativity and freeness. `σ` and `V` may depend on
  `(F, P, ε)`. Diagonalizing over a countable dense family of partitions gives one sequence, so nothing is lost. The
  condition `σ(1) = id` costs a change at few points. Null sets do not matter.
- **Lift.** Standard. If `W` acts freely at `x`, then `Q` acts freely at `Nx`, because `w x = m x` gives `w = m`. So
  freeness of `Y` is automatic from freeness of `X`.
- **Weak containment.** The Kechris form, with the same finite label set on both sides. The order of quantifiers is right.
- **Section action.** `(w'.(w.s))(π(w'w)q) = w'w s(q)`, so it is an action, and `π((w.s)(π(w)q)) = π(w)q`, so `w.s` is a
  section.
- **Degenerate cases.**
  - For `n = 1`, `Ω` is a point and (b) fails to make sense, as the file says. `n >= 2` is used only for freeness of `Ω/N`.
  - `Q` is infinite because `W` is infinite and `N` is finite.
  - `W` need not be finitely generated: only finite windows are used, and `W` is countable, so sequences exist by
    diagonalization.
  - A Bernoulli shift over a one-point base cannot weakly contain a free `Q`-action. Take `q ≠ 1` and `A` of positive
    measure with `qA ∩ A = ∅`. The law of `(1_A(y), 1_A(qy))` gives mass `ν(A) > 0` to `(1, 0)`, and one point gives it `0`.
    So item 2 is vacuous there, not false.

### 2. Step 0

- Invariance: `w` permutes coordinates and maps cosets bijectively, so the product of uniform measures is preserved.
- `w.s = m.s` evaluated at `π(w)q` is `w s(q) = m s(π(w)q)`, as written. Given `s(q)`, this fixes `s(π(w)q)`, so it has
  probability `1/n`. Translation by `π(w)` has no fixed point and `Q` is infinite, so infinitely many disjoint pairs exist
  and the events are independent. The case `m = 1` gives freeness of `W`, and general `m` gives freeness of `Q` on `Ω/N`.

### 3. Step 1

- Identity (1), recomputed without assuming that `N` is central or abelian:
  `ww' r(y) = w b(w',y) r(π(w')y) = (w b(w',y) w^(-1)) b(w, π(w')y) r(π(ww')y)`. This is (1), in the stated order.
- `τ(w)τ(w')(v,t)` has second coordinate `w (w' t w'^(-1) β(w',v)) w^(-1) β(w, σ(π(w'))v)`, which equals
  `ww' t (ww')^(-1) · w β(w',v) w^(-1) · β(w, σ(π(w'))v)`. This matches the text. It is the formula `w · t r(y)` read in
  the coordinates `(y, t) ↔ t r(y)`.
- Window: the coordinates used are `w`, `w'` and `ww'`, all in `E' = E ∪ EE`. The points used are `v` and `σ(π(w'))v`, with
  `1, π(w') ∈ F`. The sofic conditions are used only for `π(w), π(w') ∈ F`. So everything lies in the window.
- The bad event for the cocycle relation is a set of patterns of probability `0` for `Y`, so its proportion in the model
  is at most `ε`. The same holds for `β(m, v) = m`.
- Bijectivity and freeness are right: `τ(m)(v,t) = (v, m t m^(-1) m) = (v, mt)`.
- Soficity of `Q` is not assumed in (c) ⇒ (a), and it is not needed.

### 4. Step 2

- **`V''`.** For `v ∈ V''`, `τ(m)v ∈ V'` and `τ(m')τ(m)v = τ(m'm)v ∈ V'`, so `τ(m)v ∈ V''`. `N` acts freely there. `V''`
  contains most of `V`, since each `τ(m)` is a bijection and `τ(1)v = v` for most `v` (from `τ(1)τ(1)v = τ(1)v`).
- **`σ̄(q)`.** The relation `τ(q̃)τ(m)v = τ(q̃ m q̃^(-1))τ(q̃)v` holds for most `v`, since both sides equal `τ(q̃m)v`. It gives
  well-definedness. For injectivity, `m = q̃(q̃^(-1) m q̃)q̃^(-1)` gives `τ(m)τ(q̃)v = τ(q̃)τ(q̃^(-1)mq̃)v`, and `τ(q̃)` is
  injective. A partial injection of a finite set extends to a bijection, and `σ̄(1) = id` holds on every orbit.
- **`σ̄` approximates `Q`.** `σ̄(q)σ̄(q')Nv = Nτ(q̃q̃')v = Nτ(m)τ((qq')~)v = σ̄(qq')Nv` for most orbits. If
  `τ(q̃)v = τ(m)v`, applying `τ(m^(-1))` gives `τ(m^(-1)q̃)v = v`, and `m^(-1)q̃ ∉ N`.
- **Identity (2).** `(w.s)(q) = w s(h^(-1)q)`, so `κ_q(h.Ns) = s(h^(-1))^(-1) w^(-1) w s(h^(-1)q)`. This is (2). Also
  `s = s(1)·(κ_q)_q`, so the `κ_q` determine `Ns` and generate the Borel sets.
- **Reduction of partitions.** If `ν(P_0 ≠ f∘P) < η`, the two laws over `F` differ by at most `|F|η`, and applying `f` to a
  model does not increase total variation. So the reduction is valid.
- **`κ̄_q`.** For a true free action, `s_v(g) =` the `w ∈ π^(-1)(g)` with `w^(-1)v = r(g^(-1)Nv)` satisfies `s_(uv) = u.s_v`,
  and `s_v(1) = 1` for `v = r(O)`. So `κ̄_q(O) = s_(r(O))(q)` is the right definition. Existence and uniqueness hold at
  most orbits for every choice of `r`, because the relations are required at all points of the orbit.
- **The listed relations.** Each concerns finitely many group elements and follows from the sofic conditions at most `v`,
  hence at most orbits (a set of proportion `δ` meets a proportion of about `nδ` of the orbits). For the last one, apply
  `σ̄(g')` to `σ̄(g^(-1))O = σ̄(g'^(-1))O` to get `σ̄(g'g^(-1))O = O`, which is rare. The condition at `σ̄(h)O` is fine because
  `σ̄(h)` is a bijection. The list is complete: I traced each equality in the next paragraph of the proof to an item of it.
- **Independence.** `v` is fixed before `r` is chosen. The orbits `σ̄(g^(-1))O`, `g ∈ G`, are distinct, and `w ↦ τ(w^(-1))v`
  is a bijection from `π^(-1)(g)` to `σ̄(g^(-1))O`. So the `s(g)` are independent and uniform.
- **Main identity.** With `w_0 = s(h^(-1))` and `w = κ̄_q(σ̄(h)O)`,
  `τ((w_0w)^(-1))v = τ(w^(-1))τ(w_0^(-1))v = r(σ̄(q^(-1)h)O) = τ(s(h^(-1)q)^(-1))v`. Both elements lie over `q^(-1)h ∈ G^(-1)`,
  so they are equal by the first relation. The joint law over all `(h, q)` is therefore exact at good orbits.
- **Variance.** The indicator at `O` depends on at most `|F|(1+|F'|)` values of `r`. Each orbit is used by at most
  `|F|(1+|F'|)` orbits `O`. So `O(|V̄|)` pairs are dependent and `Var Z_c = O(1/|V̄|)`. `|V̄| -> ∞` because `W` is infinite.

### 5. Step 3

- Bernoulli: `P(hx)` reads `x(h^(-1)q)`, and `p(σ(h)v)` reads `ω(σ(q^(-1))σ(h)v) = ω(σ((h^(-1)q)^(-1))v)`. These agree.
- Weak containment: a model of `Z` for `(F, P', ε/2)` is a model of `Y` for `(F, P, ε)`, by the triangle inequality.
- The conclusion follows. `[0,1]^Q` is free because `Q` is infinite.

### 6. Attempts at a counterexample

- **`W` amenable.** Then `Q` is amenable and all its free actions are sofic. Consistent.
- **`W = Q × N`.** Here `Ω/N` is `N^Q/N`, a factor of a Bernoulli shift, so it is sofic when `Q` is. If `Q` is not sofic, no
  free action of it is sofic. Consistent.
- **`W = Q × S_3` with a nonconstant section `r(y) = (c(y), y)`.** `b((m,q),y) = m c(y) c(qy)^(-1)`, and both sides of (1)
  equal `mm' c(y) c(qq'y)^(-1)`. Consistent.
- **`Q` with torsion.** The freeness arguments use only fixed-point-free translation on an infinite set, so torsion does no
  harm.
- **`W` not finitely generated.** No generating set is used anywhere.
- **Exact finite test.** `W = GL(2,3)`, `N = Q_8` (non-abelian, not central), `Q = S_3`, on two copies of the regular
  action, with random `r`. Identity (1), multiplicativity (on sampled pairs) and freeness of `τ`, and
  `κ̄_q(σ̄(h)O) = s(h^(-1))^(-1)s(h^(-1)q)` for all orbits, all base points `v` and all `h, q`, held in three trials. This
  tests the algebra and the order of the factors, not the asymptotic part.
- **Independent argument for item 1.** The orbit relation of `Q ↷ X/N` is isomorphic to the restriction of the orbit
  relation of `W ↷ X` to the section `r(X/N)`, which has measure `1/n`. Soficity of a p.m.p. relation passes to and from
  such a restriction. So `X/N` is sofic exactly when `X` is, and `X` sofic gives `W` sofic. Conversely `Ω` is a factor of
  `[0,1]^W` (argmax in each coset), which is sofic when `W` is. This gives the same equivalences by another route, using
  recalled facts on sofic relations that I did not look up.

### 7. "What it means"

- **First bullet: supported.** Case (i) is weak containment in every free action. Case (ii) is a lifting Bernoulli shift,
  whose base is not one point because a free `W`-action cannot have a one-point quotient. Both fall under item 2. The
  cited claim also allows `N = {1}` or `W` finite, which item 2 excludes, but there `W` is sofic trivially. The
  disclaimer about case (iii) and the constant `c` is accurate.
- **Second bullet: supported.** It is (a) ⇔ (b), and Step 0 gives freeness. `E_3` is a central extension of `Sp_4(Z)` with
  kernel `C_3`, so `n = 3` and the statement applies.
- **"Prior work".** The remark that Lemma 1.1(2) of the artifact omits `n >= 2` is right. The description of the central,
  finitely presented case is right. I could not check the sentence about the web queries.

## Mathematical problems

None.

## Wording and notation slips

1. Proof, Step 2, "Elsewhere give `κ̄_q(O)` any value": say "a fixed value not depending on `r`". The variance bound needs
   the indicator at `O` to depend only on the listed values of `r`.
2. Proof, Step 2, "at a good orbit": "good" is defined only as "`q`-good". Say "`q`-good".
3. Proof, Step 2, first listed relation: it presupposes `τ(u)v ∈ V''`. This is implicit in the equality with an element
   of `V̄`, but worth saying, since freeness of `N` at `τ(u)v` is used.
4. Proof, Step 2: `s(g)` is reused for the random elements after `s` was a point of `Ω`. The clash is deliberate but
   unannounced.
5. Proof, Step 3: the Bernoulli bullet excludes a one-point base, while item 2 says "a Bernoulli shift". One line should
   say that a free action is never weakly contained in the one-point shift.
6. Statement, Setting: the measure on `X/N` (push-forward) and the action `π(w)(Ns) = N(w.s)` are not written out.
7. Statement, "What it means": `E_3` is not defined in the file.
8. Statement, "Prior work", "As recorded there": the comparison with Gohla and Thom's Remark 3.5 is not in the claim
   `weakly-bernoulli-liftable-action-makes-extension-sofic`. It is in Section 8 of its artifact,
   `research/artifacts/weakly-bernoulli-lifts-sofic-transfer-and-sp4-2026-09-13.md`.
9. Statement, "Two known sufficient conditions": the cited claim is marked "ESTABLISHED (unreviewed)", so "known" is a
   little strong.

## Weakest point

The paragraph "The law at one orbit" in Step 2. The exact law rests on a finite list of relations that must hold at every
point of most orbits, for every choice of `r`, and the reader has to supply why each does. I supplied those reasons above
and they hold. Slip 1 is in the same place: read literally, "any value" would allow a choice that breaks the independence
used for the variance.
