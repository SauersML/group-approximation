---
rg: 2
id: special-fourfold-pairs-virtually-abelian-groups
kind: claim
title: "If a smooth projective complex fourfold with a smooth connected divisor of multiplicity two is special as an orbifold, its orbifold fundamental group has an abelian subgroup of finite index (OpenAI)"
distinct_from:
  special-kahler-groups-are-virtually-abelian: "That page is about the fundamental groups of manifolds. This one is about the orbifold group of a fourfold with a divisor of multiplicity two."
---

**ESTABLISHED (literature import)** by `special-fourfold-pairs-virtually-abelian-groups-citation`. The result is OpenAI's, not ours.

Let `X` be a connected smooth projective complex variety of dimension 4 and `D` a nonempty smooth connected divisor in it. Let `V` be the orbifold with underlying space `X` that near `D` is the quotient of a chart by the reflection `w -> -w`, with `w^2` a local equation of `D`. `V` is special if for no `p` with `1 <= p <= 4` there is a holomorphic line bundle `L` on `V` of Iitaka dimension `p` with a nonzero map of sheaves from `L` to the holomorphic `p`-forms of `V`.

**Theorem.** If `V` is special, then the group

    G  =  pi_1(X - D) / (normal closure of the square of a loop once around D)

has an abelian subgroup of finite index.

The paper states this under the assumption that the same holds for special compact Kaehler manifolds of every dimension. That is OpenAI's theorem `special-kahler-groups-are-virtually-abelian`.

**What it gives us.**

- *`G` is residually finite and amenable.* `X - D` is a smooth quasi-projective variety, so its fundamental group is finitely presented and `G` is finitely generated; a finitely generated group with an abelian subgroup of finite index has both properties.

**What it does not say.** No bound for the index is given, and `G` may have torsion. Divisors with several components, other multiplicities and other dimensions are not in the theorem.

Source: OpenAI, *A conditional abelianity theorem for special fourfold pairs with a half-weight divisor*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/A-conditional-abelianity-theorem-for-special-fourfold-pairs-with-a-half-weight-divisor-October-5-2026
