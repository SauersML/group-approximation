---
rg: 2
id: no-sofic-radical-and-no-hyperlinear-radical-proof
kind: route
title: Apply the theorem on normal free subgroups to Brin's group 2V
target: no-sofic-radical-and-no-hyperlinear-radical
requires:
  - every-group-in-product-of-two-normal-free-subgroups
  - brin-2v-is-fp-simple-with-trivial-tracial-models
---
`2V` is finitely presented, infinite and simple, and all its homomorphisms to tracial matrix ultraproducts are trivial, so it is not hyperlinear and hence not sofic. By the first prerequisite, for any `s ≠ 1` in `2V` the group `P = 2V * Z` is the product of two normal free subgroups `N_1` and `N_2`. It is finitely presented, and it contains `2V`, so it is neither sofic nor hyperlinear.

**No largest one.** Free groups are residually finite, hence sofic and hyperlinear. A normal sofic subgroup of `P` that contains all normal sofic subgroups contains `N_1` and `N_2`, so it is `P`, which is not sofic. The same holds for "hyperlinear".

**Two maximal ones.** The union of a chain of normal sofic subgroups is normal, and it is sofic, because soficity is a condition on finite subsets. By Zorn's lemma `N_1` and `N_2` lie in maximal normal sofic subgroups `M_1` and `M_2`. If `M_1 = M_2`, then this group contains `N_1 N_2 = P`, a contradiction. The same holds for "hyperlinear". ∎

**Search, 2026-12-16.** Web: "every group embeds in a product of two normal free subgroups"; "sofic radical of a group, product of two normal sofic subgroups sofic, de la Harpe question Pestov, hyperlinear radical". The second search found the survey and copies of it, but no answer. The first found nothing; the theorem of Hall and Hartley was found later by the reviewer `ga-harvest`. Earlier searches are listed in `normal-rf-subgroups-product-can-be-nonhyperlinear-proof`.
