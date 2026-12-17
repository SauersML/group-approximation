---
rg: 2
id: outer-symmetries-fixing-an-irreducible-piece-kill-z
kind: claim
title: "If outer symmetries of N fix one irreducible representation of N, of any dimension, then the central element that measures their failure to be a group action acts as 1 there"
---

**ESTABLISHED.** Proof: `outer-symmetries-fixing-an-irreducible-piece-kill-z-proof`.

**Setting.** `Q = <X | R>` is a group, `F` the free group on `X`, and `N` any group. For each `x` in `X` there is an automorphism `a_x` of `N`, and for each relator `r` an element `n_r` of `N` such that `a_r` is conjugation by `n_r`. Here `a_w` is the product of the `a_x` along the word `w`. Let

    ∏_j w_j r_j^(e_j) w_j^(-1) = 1    in F

be an identity in which every relator has total exponent 0, and put `z = ∏_j a_(w_j)(n_(r_j))^(e_j)`. Then `z` lies in the centre of `N`.

**Theorem.** Let `π` be an irreducible unitary representation of `N` on a Hilbert space of any dimension, such that `π ∘ a_x` is equivalent to `π` for every `x` in `X`. Then `π(z) = 1`.

**What it closes.** `outer-class-of-degree-three-excludes-mf` proves with a spectral gap that certain groups built from such data are not MF. The idea here was to do without the gap: let relations force, in every model, an eigenvector that spans an irreducible piece known in advance, so that `Q` cannot move it. That is impossible in the group itself. If `z` acts as a number other than 1, then `Q` has no fixed point on the irreducible representations of `N` with this value of `z`, so no rule can pick one of them in a natural way. So a proof along these lines needs another source of finiteness, for instance counting the pieces inside one matrix model. This is a remark about one idea, not a theorem about all proofs without a gap.

**Status.** Proof by an AI agent, read line by line by a second one, who found no error. No human expert has read it. The argument is the last step of the proof of `outer-class-of-degree-three-excludes-mf`; what is added here is only that the dimension of `π` plays no role. It is probably well known. The literature was not searched.
