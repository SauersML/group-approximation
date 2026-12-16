---
rg: 2
id: fp-bi-orderable-group-that-is-not-mf
kind: claim
title: "There is a finitely presented bi-orderable group that is not MF"
distinct_from:
  bi-orderable-group-that-is-not-mf: "That gives a finitely generated group, and it is sofic. This gives a finitely presented one, by a direct construction, since no Higman theorem is known inside bi-orderable groups; whether it is sofic is not known."
  fp-locally-indicable-group-that-is-not-hyperlinear: "That is about average errors and locally indicable groups, and it uses Higman's theorem. This is about the operator norm and two-sided orders, and its group is built directly."
---

**Theorem.** There is a finitely presented group `H` with a total order that is invariant under multiplication from both sides, such that `H` is not MF. More precisely, `H` contains an element `c != 1` with `||c^ - 1|| -> 0` for all unitary matrices `g^` with `||g^ h^ - (gh)^|| -> 0` for all `g, h in H`.

**The group.** It is built in four steps, and each step keeps a two-sided order.

1. `E`: nested step functions with values in Thompson's group `F`. An element of `E` moves the points of an interval by an element of `F`, and over each point it does again something of the same kind, constant on finitely many intervals. `E` has four generators, and it contains a copy `E_I` of itself over each interval `I`.
2. `Gamma`: add a letter `g` that shrinks `E` to its copy over one interval. This makes the relations finite in number: `Gamma` is finitely presented.
3. Add a switch `x` and a central element `c`: the switch commutes with a finitely generated subgroup `V` of `Gamma`, up to powers of `c`.
4. Add a letter `t` with `t c t^-1 = c^2` and `t x t^-1 = x^2` that commutes with `Gamma`.

**Why finite presentation is possible.** The relations of `E` that we use are infinitely many, but they are shrunk copies of finitely many. The letter `g` turns one copy into the next. This is the way in which Grigorchuk put his torsion group into a finitely presented amenable group.

**Why the order survives.** Gluing steps destroy two-sided orders in general. Three kinds of steps do not (Section 3 of the proof): a letter that maps the whole group into itself and preserves the order; a letter that commutes with a subgroup `V`, if the cosets of `V` have an invariant order; and a central extension. Only these occur.

**What stays open.** Whether every finitely generated bi-orderable group with a recursively enumerable set of relations embeds in a finitely presented bi-orderable group. The usual proof of Higman's theorem does not give it: its machine group contains two different `m`-th roots of one element (`higman-theorem-for-classes-closed-under-extension`). Here no machine is needed, because the relations repeat themselves. For the general question the machine is the only obstacle: `bi-orderable-higman-is-a-question-about-free-groups`. Whether all bi-orderable groups are hyperlinear or sofic is open here as well. We do not know whether `H` is sofic. (It contains Thompson's group `F`. That `F` is sofic is stated in a preprint, arXiv:2610.25415; see `thompson-f-is-sofic`.) The finitely generated group of `bi-orderable-group-that-is-not-mf` is sofic; is there a finitely presented bi-orderable group that is sofic and not MF?

**Credit.** The first bi-orderable group that is not MF, the plan of the construction (nested functions with an order, the letter `g`, the switch, and the letter `t` that doubles it) and the criterion `cheap-copies-and-doubled-switch-are-not-mf` are due to ref-counting (`bi-orderable-group-that-is-not-mf`). The group on that page starts from upper triangular matrices; an earlier draft of it started from `F`, as here. The elements `y_q` and the finitely generated group with copies of itself are due to ga-actions (`locally-indicable-group-that-is-not-hyperlinear`). New here: `E` contains its own copies, the finite presentation, and a switch whose conjugates under `Gamma` generate, modulo `c`, a free group in place of an abelian one, which keeps the number of relations finite.

**Status.** Proved by hand in `fp-bi-orderable-group-that-is-not-mf-proof`. No human expert has read it. The review file says who read it.
