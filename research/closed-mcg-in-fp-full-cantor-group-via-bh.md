---
rg: 2
id: closed-mcg-in-fp-full-cantor-group-via-bh
kind: route
title: Embed the mapping class group in a type (A) actor and take its twisted Brin-Thompson group
target: closed-mcg-virtually-embeds-in-fp-full-cantor-group
requires:
  - countable-decidable-groups-lie-in-b-a
  - twisted-btb-clopen-action-is-type-a
---

Let `g ≥ 3`. We prove the claim with `L = Mod(Σ)` itself.

1. **An actor.** `Mod(Σ)` is finitely presented (McCool; Hatcher--Thurston) and residually finite (Grossman), so its word
   problem is solvable (McKinsey). By OpenAI's theorem, in the form `countable-decidable-groups-lie-in-b-a`, it embeds in a
   group `Λ` with an action of type (A) on a set `S`. The action is faithful and `Λ` is infinite, so `S` is infinite. `Λ` is countable and has finitely many
   orbits of two-element subsets of `S`, so `S` is countable.
2. **The host.** Let `Y = {0,1}^S`, a Cantor space, and `D = SV_Λ`, the twisted Brin--Thompson group of
   `twisted-btb-clopen-action-is-type-a`, whose notation (bricks, `h_u`, `τ_g`, branches) we use. `Λ` embeds in `D` by
   `g ↦ τ_g`, which is injective because the action on `S` is faithful. So `L` embeds in `D`.
3. **`D` is finitely presented:** item 1 of that claim.
4. **`D` is full.** Let `f` be a homeomorphism of `Y` that agrees near every point with some element of `D`. A branch
   restricted to a smaller brick is again a branch. By compactness there is a partition of `Y` into finitely many bricks
   `B(u_i)` on each of which `f` is a branch `h_(v_i) τ_(g_i) h_(u_i)^(-1)`. The images `B(v_i)` form a partition, since `f` is
   a bijection. So `f ∈ D`.
5. **`D` is clopen transitive.** Let `U, U'` be nonempty and clopen. Each is a disjoint union of `m` bricks for every large
   `m`, since a brick splits into two. Take a common `m`, say `U = ⊔ B(u_i)` and `U' = ⊔ B(v_i)`, and let `f : U -> U'` be
   `h_(v_i) h_(u_i)^(-1)` on `B(u_i)`. It is a homeomorphism. It is `D`-local: every point of `B(u_i)` lies in a brick
   `B ⊊ B(u_i)` with `B ≠ Y` that `f` maps onto a brick `B' ≠ Y` by a branch. The complements of `B` and `B'` are nonempty
   and clopen, hence unions of a common number of bricks, so this branch extends to an element of `D`.

So `D <= Homeo(Y)` satisfies hypotheses 1--3 of `fp-clopen-transitive-full-cantor-groups-have-type-a-actions`. ∎

The argument uses nothing about surfaces except the word problem. It gives such a host for every infinite countable
group with solvable word problem. It says nothing about explicit hosts such as `nV`.
