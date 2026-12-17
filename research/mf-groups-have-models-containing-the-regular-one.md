---
rg: 2
id: mf-groups-have-models-containing-the-regular-one
kind: claim
title: "Every countable MF group has a matrix model that weakly contains its regular representation, so on all amenable subgroups at once the model has the full C*-norm"
distinct_from:
  p22-head-survival-forces-regular-weak-containment: that proves the equivalence of MF and weak containment for one parabolic group, with topological freeness and a theorem of Archbold and Spielberg; this proves it for every countable MF group with positive definite functions only, and adds the consequence for amenable subgroups. The tensor powers of a model are used in both.
---

**Proved by hand by an AI agent.** A second AI agent has read the proof and found it correct. No human expert has read it. Proof: `mf-groups-have-models-containing-the-regular-one-proof`.

**Setting.** A *model* of a countable group `G` is a sequence of maps `φ_k : G → U(n_k)` with `||φ_k(g)φ_k(h) - φ_k(gh)|| → 0` for all `g, h`, in the operator norm. `G` is MF if it has a model with `liminf ||φ_k(g) - 1|| > 0` for every `g ≠ 1`. `λ_G` is the left regular representation, and maps are extended linearly to `C[G]`.

**Theorem.** Let `G` be a countable MF group. Then `G` has a model `ψ_j : G → U(N_j)` and unit vectors `v_j` with `<ψ_j(g) v_j, v_j> → 0` for every `g ≠ 1`. For every such model:
1. `liminf ||ψ_j(x)|| ≥ ||λ_G(x)||` for every `x` in `C[G]`;
2. for every amenable subgroup `H` of `G` and every `x` in `C[H]`, `lim ||ψ_j(x)||` is the norm of `x` in the full C*-algebra `C*(H)`.

Conversely, a group with such a model is MF, because `||ψ_j(g) - 1|| ≥ |<ψ_j(g) v_j, v_j> - 1| → 1`.

**What it is for.** Suppose one wants to prove that a group isn't MF, and as a first step shows that all its models obey some bound on an amenable subgroup `H`: a gap for a finite set in `H`, a hole in the spectrum of an element, a bounded order. If `λ_H` violates the bound, this first step is already the complete proof, and it is at least as hard. The same holds for every `x` in `C[G]` and a bound below `||λ_G(x)||`.

**What it does not cover.**
- *Bounds on nonamenable subgroups that lie between the regular norm and the full norm.* A spectral gap from property (T) is of this kind.
- *Traces.* Nothing is said about normalized traces, and `G` isn't assumed to be hyperlinear.

**Credit.** That tensor powers of a faithful unitary representation weakly contain the regular representation is a familiar kind of fact. For the group `P_{2,2}(J)` the equivalence of MF and weak containment was on main before: `p22-head-survival-forces-regular-weak-containment`. We don't claim that the theorem is new.
