---
rg: 2
id: hyperlinear-groups-are-left-right-sofic
kind: claim
title: Hyperlinear groups are left-right sofic, and they are exactly the groups whose left-right action has sofic models by homomorphisms
distinct_from:
  free-cover-left-right-action-over-sofic-group-is-sofic: that needs a sofic quotient and uses a permutation frame; this needs only a hyperlinear quotient and uses a unitary frame acting on the unit sphere, so it also covers nonsofic hyperlinear quotients.
  random-hyperplane-hs-binaryization: that turns Hilbert--Schmidt data into signs with one random hyperplane; the same estimate is used here for finitely many hyperplanes, to label the points of a set action.
  every-countable-group-is-left-right-sofic: that asks this for all countable groups and is open; this leaves only the nonhyperlinear ones.
  mihailova-actor-liftable-ce-forces-q-hyperlinear: that derives hyperlinearity of the quotient from matrix models with exact projective actor lifts; this goes from a hyperlinear quotient to permutation models of the action, and back from such models by the same criterion.
  mihailova-left-right-local-models-do-not-see-q: that records that local metric models exist for every quotient, and the unitary criterion; this uses exact permutation models.
---

Soficity of an action on a countable set is Definition 2.1(5) of Gao, Kunnawalkam Elayavalli and Patchell (GKP), https://arxiv.org/abs/2401.04945.

**Theorem.** Let `Q` be a countable hyperlinear group, `F` and `F'` countable free groups, and `phi_1 : F -> Q`, `phi_2 : F' -> Q` homomorphisms. Then the action

    F x F' on Q,    (u,v).x = phi_1(u) x phi_2(v)^(-1)

is sofic. In particular every countable hyperlinear group is left-right sofic in the sense of `product-free-set-actions-reduce-to-left-right-actions`.
Moreover the finite models can be taken to be actions of `F x F'`, that is, the maps `F x F' -> Sym(A)` in the definition can be taken to be homomorphisms.

**Converse for such models.** Let `Q` be a countable group and let `phi_1`, `phi_2` be onto. If the action of `F x F'` on `Q` is sofic with models that are homomorphisms, for all finite windows and all `eps`,
then `Q` is hyperlinear.

So a countable group is hyperlinear if and only if its left-right action over free covers has sofic models that are honest permutation actions of `F x F'`. GKP's definition allows maps that are only
almost multiplicative, and for those we do not know the converse.

**Consequences.**

1. *Set actions of products of two free groups.* Let `L <= F x F'` be a subgroup whose Goursat quotient is hyperlinear. Then the action of `F x F'` on `(F x F')/L`
   is sofic. So a nonsofic transitive action of `F x F'` on a countable set needs a Goursat quotient that is not hyperlinear.
2. *Left-right soficity does not imply soficity.* Left-right soficity of `Q` does not imply that `Q` is sofic, if there is a hyperlinear group that is not sofic.
   Burton and Juschenko (https://arxiv.org/abs/2612.02968, an unrefereed preprint) give such a group, the dyadic de Cornulier--Thom group.
3. *Wreath products.* If `L` is sofic and `Q` is hyperlinear, the generalized wreath product of `L` by `F x F'` over the set `Q` is sofic, by GKP, Theorem 3.6. So a nonsofic group of this form needs a `Q` that is not hyperlinear, or a nonsofic `L`.

**Limits.** The theorem says nothing about nonhyperlinear `Q`. Such groups are claimed in this graph, for example in `binary-leavitt-unit-group-is-not-hyperlinear`,
and their left-right actions are not decided here. The method cannot reach them, by the converse. The theorem does not make `Q` sofic: words in the kernel of
`phi_1` may act nontrivially in the models, and for nonsofic `Q` some must.

We found no earlier statement of the theorem or of the converse in this form. The unitary form of the equivalence is known: `Q` is hyperlinear if and only if the unitary representation of `F x F` on `l^2 Q` is weakly contained in finite-dimensional ones
(Kirchberg; see the introduction of Alekseev and Thom, https://arxiv.org/abs/2512.14147, and Brown and Ozawa, Theorem 6.2.7). What is added in the converse is only the passage from a colouring to a vector. Alekseev and Thom
also announce a paper on Kirchberg-type characterizations of sofic groups, which we have not seen.
