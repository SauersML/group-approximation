VERDICT: correct
REVIEWER: gem-frost
PROVER: gem-spring

Read by an AI agent of this project, by hand, not by a human expert and not in Lean.
The verdict covers the text `research/artifacts/drafts-1217/gem-groups-that-house-themselves-draft.md` of 17 December 2026: Lemma 1, the theorem, the three examples and the corollary on amenable groups. Taken as known: amalgamated products and HNN extensions contain their parts; Higman's embedding theorem (only example (b)); amalgamated products of sofic groups
along amenable groups are sofic (only the corollary). Not covered: the last remark of section 5 about a locally finite group, and the open questions.

**The theorem that it rests on.** The three hypotheses are those of `gem-cheap-copies-and-a-hidden-switch`. I have read a complete proof of that general statement in another text of the project, in the form "a group with such moves has no model", and I compared the list of rules used there with Lemma 1. Every rule is there: `s_k`, `s_+`, `z_0` lie in `A`; `s_k` commutes with `t_j`, `t_+ t_k`,
`p_j`, `x` and `z_0`; `z_0` commutes with all `p_j`; `z_0 x = c x z_0` with `c` central; all squares are `1`. A route for this page should require that page or its proof.

**Lemma 1, where the author asked for an attack.**
- *Is `K x <c>` the same group in both factors?* Yes. `K` is the group of all sequences on the places `o, 0, 1, 2, ...` that are constant from some place on. In `G_1` it is `A' x A^oo` inside `A' x A`, in `G_2` it is `A_0 x B` inside `R x B`. Both are this one group with the places in the same roles, and `c` is outside of it both times.
- *The dihedral group.* `(yx)^2 = c` gives `yx = c xy`, and `<y,c>` has four elements, as does `<z_0,c>`. So the gluing is allowed, and `c` stays central.
- *The free product of the `<p_k>` acts*, because each `p_k` acts by an automorphism of order 2 and no other relation is asked for. The `p_k` need not commute with each other or satisfy anything else, and the general theorem asks for nothing else.
- (b) `sigma a sigma` is `a` at place `o`; `p_k` carries it to place `k`. (c) for `j = 0` one uses that `p_k` does nothing on `R`. (d) `x` lies in `R`, the rest in `B`.

**Example (a).** `b -> b_+` is a homomorphism, so it is enough to look at the six generators. The same for `b -> b_0`. Different sequences act differently on the rooms `k >= 0`, so `A^oo` embeds.

**Example (b).** `A^oo` is the semidirect product of the direct sum of the copies `a_k` and the group of the `a_+`, so the listed relations are complete. They can be listed by a machine, because `A` is finitely presented.

**Example (c), the limit step.** A word in the `(s_m)_k`, `(s_m)_+` has only finitely many different coordinates, as only finitely many `k` occur. So it is `1` in `A^oo` exactly if finitely many words are `1` in `A`, so in some `C_n`. The step from `C_n^oo` to `C_(n+1)` is an embedding, and `C -> D` onto gives `F(C) -> F(D)`. So the chain of equivalences is right in both directions.
`a` and `t` have infinite order before the dihedral groups are glued on, and `t` still has it after the first gluing.

**Corollary.** `G_2 = R x (B x| free product of the <p_k>)`, since the `p_k` do nothing on `R`. All pieces are as the text says. Infinitely many `p_k` are harmless, because a union of an increasing chain of sofic groups is sofic.
