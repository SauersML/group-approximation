---
rg: 2
id: nonsofic-finite-extension-gives-mixing-action
kind: claim
title: If W is nonsofic with a nontrivial finite normal subgroup N, then W/N and every countable group containing it have a free mixing nonsofic action with Koopman representation inside a multiple of the regular one
distinct_from:
  op-finite-extension-sofic-iff-section-action-sofic: that is the equivalence between soficity of W and of the section action, which is the main input here; this adds that the section action is mixing with regular Koopman representation, and passes to overgroups.
  howe-moore-lattice-nonsofic-action-transfers-to-mixing: that makes a mixing action from a nonsofic action of a lattice in a Howe-Moore group; here no envelope is used and the action is mixing by independence of coordinates.
  sofic-action-class-closed-under-commensurability: that passes nonsoficity to overgroups without control of mixing.
---

**Setting.** `W` is a countably infinite group, `N` a finite normal subgroup, `N != 1`, `Q = W/N` and `pi : W -> Q` the quotient map. `Omega` is the space of maps `s : Q -> W` with `pi s = id`; the `s(q)` are independent and uniform in the cosets `pi^(-1)(q)`, and `W` acts by `(w.s)(pi(w)q) = w s(q)`. The *section action* is the action of `Q` on `Omega/N`. *Sofic action* is meant for free p.m.p. actions as in
`op-finite-extension-sofic-iff-section-action-sofic`. For a p.m.p. action on `(Y,nu)`, `L^2_0(Y)` is the space of square integrable functions with integral `0`, and `lambda_G` is the left regular representation.

**Statement.**

1. The section action of `Q` is essentially free, and the representation of `Q` on `L^2_0(Omega/N)` is isomorphic to a subrepresentation of a multiple of `lambda_Q`. It is mixing of all orders. More precisely, if `A_1, ..., A_k` are events of `Omega/N` that depend on finitely many values of `s`, there is a finite set `S` in `Q` such that `h_1 A_1, ..., h_k A_k` are independent whenever `h_i^(-1) h_j` is outside `S` for all `i != j`.
2. If `W` is not sofic, the section action is not sofic.
3. If `W` is not sofic, then every countable group `G` that contains `Q` as a subgroup has an essentially free p.m.p. action on a space `X` that is not sofic and for which `L^2_0(X)` is isomorphic to a subrepresentation of a multiple of `lambda_G`. In particular the action is mixing.
4. An action that is not sofic in the present sense is not sofic in the sense of Paunescu, https://arxiv.org/abs/1002.0605, Definition 1.4.

**What it means.** Interesting is the case where `Q` is sofic. Then the action in item 3 is not weakly contained in a Bernoulli shift of `G`: restricted to `Q`, such a shift is a Bernoulli shift of `Q`, which is sofic, and soficity passes to weakly contained free actions and to factors on which `Q` acts freely. The representation on `L^2_0` does not show this: it lies in a multiple of the regular representation, as for a Bernoulli shift.

**What does not follow.** Existence of such a `W` with `Q` sofic is not proved here; see `sp10z-overgroups-have-mixing-nonsofic-actions`. Nothing is said about hyperlinearity of these actions.

**Credit.** Item 2 is from `op-finite-extension-sofic-iff-section-action-sofic`.
