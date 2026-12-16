---
rg: 2
id: op-section-action-direct-product-entropy
kind: claim
title: A finite extension W of Q is Rokhlin-maximal exactly when Bernoulli shifts of Q with finite base entropy keep all of it relative to the section action
distinct_from:
  rokhlin-finite-kernel-ascent-iff-liftable-entropy-unbounded: that characterizes maximality of W by unbounded absolute entropy of the products, for finitely generated Q and up to a bounded error; this computes the entropy relative to the section action exactly, for every Q.
  rokhlin-entropy-quotient-formula-for-finite-normal-subgroups: that compares absolute entropies over W and W/N with an error r log n; this is the relative formula over a factor on which N acts freely, and it has no error term.
  finite-kernel-rokhlin-ascent-from-weakly-minimal-lift: that gives sufficient conditions for maximality of W; this shows that the condition on the section action is also necessary.
  bernoulli-rokhlin-entropy-is-an-orbit-relation-invariant: that shows that the relative entropy of a Bernoulli extension depends only on the orbit relation; this compares W and W/N, whose relations differ by restriction to a set of measure 1/n.
  bernoulli-extension-entropy-anti-monotone-in-subrelations: that compares a relation with its subrelations on the same space; this compares it with its restriction to a set of measure 1/n, and the value is multiplied by n.
  op-finite-extension-sofic-iff-section-action-sofic: that is the corresponding equivalence for soficity; this one is for Rokhlin entropy.
---

**Setting.** `W` is a countably infinite group, `N` a finite normal subgroup, `n = |N|`, `Q = W/N` and `π : W -> Q`. For a
p.m.p. `W`-action `V`, `V/N` is the `Q`-action on the space of `N`-orbits. `Ω` is the space of random sections `s : Q -> W`,
with `s(q)` independent and uniform in `π^(-1)(q)`, and `(w.s)(π(w)q) = w s(q)`; the *section action* is `Ω/N`. `h_G(X | F)` is
relative Rokhlin entropy as in `seward-weak-containment-relative-entropy-equality`, and `h_sup(W)` is the supremum of the finite
Rokhlin entropies of free ergodic `W`-actions. `W` is *Rokhlin-maximal* if `h_sup(W) = ∞`. `(K,κ)` is a standard probability space.

**Statement.**

1. **Exact relative quotient formula.** Let `Z -> V` be a factor map of p.m.p. `W`-actions such that `N` acts freely on `V` and
   every `W`-invariant set of `Z` comes from `V`. Then `h_Q(Z/N | B(V/N)) = n h_W(Z | B(V))` in `[0,∞]`.
2. **Every action that lifts.** If `N` acts freely on the p.m.p. `W`-action `V`, then

       h_Q(V/N × (K^N)^Q | B(V/N)) = n h_W(V × K^W | B(V)) <= n h_W(K^W).

3. **The section action attains the bound.** `h_Q(Ω/N × (K^N)^Q | B(Ω/N)) = n h_W(K^W)`. If `H(K) < ∞`, this is
   `n min{H(K), h_sup(W)}`.
4. **Equivalence.** The following are equivalent.
   - (a) `W` is Rokhlin-maximal.
   - (b) `h_Q(Ω/N × L^Q | B(Ω/N)) = H(L)` for every `L` with `H(L) < ∞`.
   - (c) There are a p.m.p. `W`-action `V` on which `N` acts freely, a constant `c`, and spaces `K` with finite and arbitrarily
     large `H(K)` such that `h_Q(V/N × (K^N)^Q | B(V/N)) >= n H(K) - c`.

**What it means.**
- Let `Q` be Rokhlin-maximal and `n >= 2`. Then `h_Q(L^Q) = H(L)`, and `Ω/N` is a free action
  (`op-finite-extension-sofic-iff-section-action-sofic`, item 1). So (b) is
  `seward-direct-product-relative-rokhlin-entropy-conjecture` for the pairs `(L^Q, Ω/N)`, where `L` has finite entropy and is not
  a point. This is what case (iii) of `finite-kernel-rokhlin-ascent-from-weakly-minimal-lift` uses of the conjecture. So that
  case is not a step towards maximality of `W`: it is the same statement. If `Q` is not maximal,
  (b) fails for some `L`, because its left side is at most `h_Q(L^Q)`; this says nothing about the conjecture.
- For bases of the form `K^N`, items 2 and 3 show that no other `V/N` does better than `Ω/N`. If the inequality in (c) holds for
  one of them, the equality in (b) holds for `Ω/N`.
- If `Q` is maximal, `W` is not and `H(K) < ∞`, the deficit is explicit: `(K^N)^Q` has entropy `n H(K)`, and relative to `Ω/N` exactly the part
  above `n h_sup(W)` is lost.
- **An instance, if an unrefereed preprint holds.** By Thom, https://arxiv.org/abs/2612.24298 (15 December 2026),
  `W = E_g/mZ` is not sofic for `g >= 5` and `m >= 3` (`thom-deligne-extensions-nonsofic-in-genus-at-least-5`).
  `Sp(2g,Z)` is residually finite, hence sofic and Rokhlin-maximal. So `W` is Rokhlin-maximal exactly when Seward's equality holds
  for the Bernoulli shifts of `Sp(2g,Z)` of finite base entropy against the section action. This equivalence does not need the
  preprint; that `W` is not sofic does.

**What does not follow.** Whether any nonsofic `W` is maximal. Seward's equality for actions `X` that are not Bernoulli shifts is not
treated, and (c) is stated only for bases `K^N`.

**Credit.** For `V = Ω` and finite `K`, the splitting used in item 2 is Lemma 1.2 of
`research/artifacts/rokhlin-finite-kernel-ascent-equivalence-2026-09-13.md`. For a subgroup `Γ` of
finite index in `G`, the analogue of item 1 is Lemma 8.3 of Seward, https://arxiv.org/abs/1602.06680v2. It is proved there for aperiodic
actions in which almost every `G`-ergodic component splits into `|G : Γ|` ergodic components of `Γ`. Without that condition the
formula is recorded there as unknown for free actions of nonamenable groups. No priority is claimed.
