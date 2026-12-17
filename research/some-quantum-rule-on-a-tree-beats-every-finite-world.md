---
rg: 2
id: some-quantum-rule-on-a-tree-beats-every-finite-world
kind: claim
root: true
title: Some quantum spin system on the Bethe lattice has an energy per site that no finite closed system looking like the tree comes near
distinct_from:
  spins-on-two-trees-beat-every-finite-world: that is proved, for classical spins on a product of two trees; on a single tree classical spins never have such a gap, so this one would be a pure quantum effect
  f2xf2-lacks-kechris-property-md: that is about classical actions of a product of two free groups; this is about quantum states over one free group
---

**OPEN.** Let `F` be the free group of rank 2; its Cayley graph is the 4-regular tree. Put a matrix algebra `M_d` at every site and let `A` be the infinite tensor
product. `F` acts by translation. A *rule* is a self-adjoint `h` in the matrices over a finite set `D` of sites.

- `e(h)` is the minimum of `phi(h)` over the translation-invariant states `phi` of `A`.
- A finite closed world is a finite right `F`-set `V`. For a finite set `E` of sites let `V_E` be the set of `v` for which the points `vu`, `u` in `E`, are different. For `v` in `V_D` there
  is a copy `h_v` of `h` on the sites `vu`. Let `E_V(h)` be the lowest eigenvalue of `(1/|V|) sum of h_v over V_D`.
- `e_fin(h)` is the limit of the infimum of `E_V(h)` over all `V` with `|V_E| >= (1-eps)|V|`, as `E` grows to all of `F` and `eps -> 0`. So only worlds count that look like the tree from almost
  every site. This is needed: a small world with short loops is another space, and a quantum rule may have lower energy there.
  Example: `d = 2`, `D = {1,a}`, `h` = minus the projection on the singlet. On two points exchanged by `a`, with `b` trivial, the energy per site is `-1`; on the tree it is
  larger than `-1`, because a spin cannot be in a singlet with two neighbours.

The limit exists, because the infimum grows with the conditions and is at most `|h|`; such `V` exist, because `F` is residually finite. Always `e(h) <= e_fin(h)`: take a ground state on `V`, pick `v`
uniformly in `V_E` and read the sites `vu`, `u` in `E`. As `v -> vg` is a bijection of `V`, limits for growing `E` and `eps -> 0` are translation-invariant states. **Claim:** for some `d` and `h` the inequality is strict.

Equivalently: some translation-invariant state on the tree is not a limit of states of finite closed worlds, seen from a random site of `V_E`, as `E` grows and `eps -> 0`. (These limits form a compact convex set, so a
state outside is separated from it by a rule.)

**Who asked.** The question in this form was put here on 16 December 2026. A limited search of the web and of this graph found no earlier source.

## Why it matters

- **Either answer says something about space.** A gap on one tree gives a gap for every residually finite group that contains a free group of rank 2. Spread the state over the cosets as in
  `spins-on-two-trees-beat-every-finite-world-proof`, complement 3; product states exist for matrices too. So it gives a gap for the lattices of the hyperbolic plane and of
  hyperbolic 3-space: matter in three dimensions that no finite universe imitates, if that universe looks like hyperbolic space out to a large distance from almost every site.
- **Computing the energy.** Local consistency conditions give computable lower bounds that converge to `e(h)`. If translation-invariant tensor networks of finite bond dimension on the tree come
  arbitrarily near `e(h)`, they give upper bounds, and `e(h)` can be computed to any precision. A gap for finite worlds alone does not decide this.
- Work on Bethe and hyperbolic lattices uses finite clusters with closed boundary, or tensor networks, and often takes for granted that they converge.

## What is known around it

- Flat space, and every residually finite amenable group: no gap, because suitable finite quotients are themselves blocks with small boundary (Weiss). Put the restricted state on the block.
- Classical spins on the tree: no gap, because free groups have Kechris' property MD (Kechris; Bowen). The same is known for the groups of closed hyperbolic
  3-manifolds (Bowen and Tucker-Drob, with Agol's theorem; https://arxiv.org/abs/1705.03528).
- Classical spins on a product of two trees: a gap, `spins-on-two-trees-beat-every-finite-world`. In substance this was known: it is a short step from the failure of property MD for `F_2 x F_2`, which rests on MIP* = RE (Ji, Natarajan, Vidick, Wright and Yuen, 2020, https://arxiv.org/abs/2001.04383). That page takes the infimum over all `V`. For classical rules both definitions of `e_fin` agree: pull `x` back to
  `V x Q`, `Q` a finite quotient of the group in which `E` stays injective.
- A limited web search did not find the quantum question for a tree in print.

## The wall

Classically one builds the finite world from samples: many independent copies of the pattern around a site are drawn, and copies that agree on their overlap are joined. Quantum mechanically the
patterns of neighbouring sites share the same spins, a spin cannot be copied, and entanglement with one neighbour limits entanglement with the others. So the overlap cannot be compared and joined.

## Attempts

- **Take the classical proof upwards along coverings (2026-12-16).** Dead as it stands. For classical spins a pattern on `V` can be pulled back to every covering of `V`; that is how one passes from a group `N` to an extension of
  `N` by the integers. A quantum state cannot be pulled back to a covering. So even if the claim is false for the tree, it does not follow that three-dimensional hyperbolic space has no gap.
  *What would revive it:* good states on all deep finite quotients, not only on some.
- **Glue half-trees to their mirror images (2026-12-16).** Live. It shows that all translation-invariant states with half-tree duality are limits of tensor networks on the tree (`half-tree-dual-states-are-limits-of-networks`). So a gap below all networks needs a failure of
  duality in every translation-invariant state of lowest energy and in every invariant extension of it with finitely many degrees of freedom at each site. For pure states this needs infinite Schmidt rank across edges. *Missing for a full negative answer:* duality for pure invariant states on the tree; an extension with duality, exact or approximate, for states of lowest energy that are not pure; and finite worlds for a given network.
  The first of these is at least as hard as the same question for the chain, which is open (next attempt). Let `psi` be a pure invariant state of a chain without half-chain duality, and put independent copies of `psi` on the lines `g<a>`, `g` in `F`. The product is a pure translation-invariant state on the tree. An `a`-edge cuts one line and leaves every other line on one side.
  So duality at that edge would give half-chain duality of `psi`. A negative answer should therefore look for a way that needs less than duality.
- **Take duality from the chain (2026-12-16).** Dead as a formality. Even for pure invariant states of a chain with finite-dimensional sites duality is an open conjecture, equivalent to zero entropy density (Liu and van Luijk, https://arxiv.org/abs/2609.13550). The tree is a chain along the powers of `a`, but each slab has infinitely many spins, and for infinitely many spins per site duality fails already on the chain. Example (checked by an independent referee agent): for each `n` in `Z` take spins `q_1, q_2, ...`,
  `q_(2k)` at the site `n - k` and `q_(2k+1)` at `n + k`, in the half-line cluster state with stabilizers `g_1 = X_1 Z_2`, `g_j = Z_(j-1) X_j Z_(j+1)`. The product over `n` is pure and invariant. For `n = 0` cut between the sites `0` and `1`. The products `g_2 g_4 ... g_(2m)` converge strongly to a unitary
  `V`, and `g_3 g_5 ... g_(2m+1)` to `W`: each `g_j` fixes the vector of the state and commutes with any fixed local operator for large `j`, so the unitary partial products are eventually constant on a dense set. Then `x = Z_1 V` commutes with the right half, `y = Z_2 W` commutes with the left half, and `xy = -yx`. So `x` commutes with the right half but is not in the algebra of the left half.
  *What would revive it:* a proof that uses that the tree has finitely many spins per site, for example by transport of mass.
- **Look among stabilizer states (2026-12-17).** Dead for pure ones. Every pure translation-invariant stabilizer state on the tree, with finitely many particles of prime dimension at each site, is reproduced exactly on every window by stabilizer states of finite closed worlds, around every site from which the world looks like the tree far enough (`pure-stabilizer-states-on-a-tree-have-finite-range`).
  The reason is that the group algebra of a free group is a free ideal ring. *What would revive it:* mixed stabilizer states, for which nothing is proved here.
- **Read off a gap from the two-tree theorem (2026-12-16).** Dead. That gap needs two commuting free groups. On one tree the classical part of every state is approximated by finite worlds.
