---
rg: 2
id: consequences-of-nonamenability-of-thompson-f
kind: route
title: Put the nonamenability of F into the eight equivalences and implications that were waiting for it
target: what-follows-from-nonamenability-of-thompson-f
requires:
  - thompson-f-is-not-amenable
  - monod-h-z-is-amenable-iff-thompson-f-is
  - jones-subgroup-coamenable-iff-thompson-f-amenable
  - thompson-f-amenable-iff-group-ring-is-ore
  - thompson-f-nonamenable-iff-some-monomial-set-doubles
  - thompson-f-is-lea-only-if-amenable
  - f-vn-rigidity-invariants-cannot-decide-amenability
  - thompson-f-relations-not-finite-hyperfinite-amalgam-trees
  - thompson-t-bernoulli-euler-splittings-need-amenable-f
---

`F` is not amenable by the first premise. The parts of the claim follow in order.

1. `H(Z)` is amenable if and only if `F` is, by part 2 of `monod-h-z-is-amenable-iff-thompson-f-is`.
2. Weak containment of the trivial representation in `l2(F/J)` means that `J` is co-amenable in `F`. This holds if and only
   if `F` is amenable, by `jones-subgroup-coamenable-iff-thompson-f-amenable`.
3. `K[F]` is an Ore domain if and only if `F` is amenable, by `thompson-f-amenable-iff-group-ring-is-ore`, for each field
   `K`. It is a domain because `F` is left-orderable. A domain that is not Ore on one side has nonzero `a, b` with
   `aK[F]` and `bK[F]` meeting only in `0`; for a group ring the two sides are exchanged by `g -> g^-1`. If `au = bv` with
   `u != 0`, then `au` is a nonzero common multiple, because there are no zero divisors. The same holds for `v`. So
   `u = v = 0`.
4. This is part 2 of `thompson-f-nonamenable-iff-some-monomial-set-doubles`.
5. This is the contrapositive of `thompson-f-is-lea-only-if-amenable`. Not being locally embeddable means that some finite
   subset has no injective map into an amenable group that respects the products inside the subset.
6. Take an element `c != 1` of `F` with support in `[0,1/2]`. The algebra `L(<c>)` is diffuse and commutes with
   `L(F_[1/2,1])`, a copy of `L(F)`. Since `F` is not amenable, `L(F)` is not injective, and injectivity passes to
   subalgebras of a finite von Neumann algebra. So the commutant of `L(<c>)` in `L(F)` is not injective. This is part (A1)
   of `f-vn-rigidity-invariants-cannot-decide-amenability`.
7. This is part 3 of `thompson-f-relations-not-finite-hyperfinite-amalgam-trees`. The relation of a free action of a
   finitely generated free group is a finite free product of hyperfinite relations over the trivial relation.
8. This is `thompson-t-bernoulli-euler-splittings-need-amenable-f` with `I = T`. All stabilizers are trivial and all
   orbits of the subgroups `F_J` on `T` are infinite, so its hypotheses hold.
