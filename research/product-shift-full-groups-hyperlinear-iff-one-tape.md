---
rg: 2
id: product-shift-full-groups-hyperlinear-iff-one-tape
kind: claim
title: "Number of tapes: given that V is sofic, the alternating full group of a product of k irreducible one-sided shifts of finite type and l minimal integer actions is hyperlinear exactly when k is at most 1"
distinct_from:
  input-encoded-sft-groupoid-hosts-are-not-universal: "That excludes Kazhdan subgroups and hard word problems for one shift of finite type. This decides hyperlinearity and soficity for all products, for one shift of finite type by means of the soficity of V."
  amenable-orbit-full-group-subgroups-are-sofic: "That treats measure preserving actions of amenable groups, the case k = 0. This allows paradoxical factors."
  brin-higher-tapes-three-exclusions: "That is about the groups nV. They are the case of n full shifts and no integer action."
---

## Setting

- `G_E` is the groupoid of the one-sided shift of finite type of a finite directed graph `E` that has an edge, is strongly connected and is not a single cycle. Its units are the infinite paths, and its elements are the germs of prefix replacements `(pz) -> (qz)` for finite paths `p, q` with the same end vertex. For one vertex with two loops, `[[G_E]]` is Thompson's group V.
- `Z x X` is the action groupoid of a minimal homeomorphism of a Cantor set `X`.
- `G = G_{E_1} x ... x G_{E_k} x (Z x X_1) x ... x (Z x X_l)` with `k + l >= 1`. `A(G)` is its alternating full group. It is infinite and simple.

## Theorem

1. If `k >= 2`, every homomorphism from `A(G)` to the unitary group of `A/J` is trivial, for every product `A` of matrix algebras (bounded families) and every proper *-ideal `J`, closed or not.
2. If `k = 1`, `A(G)` contains V and embeds locally in V. So `A(G)`, and also `[[G]]`, is hyperlinear if and only if V is, and sofic if and only if V is.
3. If `k = 0`, `[[G]]` embeds locally in finite groups.

**Corollary.** `A(G)` is hyperlinear if and only if `k <= 1`, and sofic if and only if `k <= 1`. For `k = 1` this uses the theorem of Chaudkhari, Juschenko and Muliarchyk that V is sofic (arXiv:2610.25415, a preprint). The other cases do not use it. The case `k >= 2` uses that 2V is not hyperlinear (`brin-2v-tracial-collapse`), a research proof with a review by an AI agent. (Added 2026-12-16, after the review: a second and separate support is `brin-2v-trivial-maps-to-matrix-ideal-quotients`, with three reviews by AI agents. It says directly that 2V has only trivial homomorphisms to every `U(A/J)`. Since `A(G)` is simple and contains 2V, this gives part 1.)

Granting the preprint, within this class the only obstruction to hyperlinearity and to soficity is the presence of two paradoxical directions. One paradoxical direction, with any number of integer directions, is harmless. The two-tape argument is not only sufficient here: where there is at most one tape, permutation models exist (for `k = 1` by the preprint). For `k = 1` nothing is said about MF.

## What was known

- `k = 0`, `l = 1`: Grigorchuk and Medynets.
- `k >= 2` with enough tapes to contain `nV` for a large `n`: Fournier-Facio, Sauer and Schesler, arXiv:2610.09524.
- `k = 1`, `l = 0`, one vertex: the theorem on V above, which its authors also apply to several groups that embed in V.
- We found no source that states the theorem for products (searches on 2026-12-15).

## Attempts

- **Other measure preserving factors.** For `k = 1` and a further factor that preserves a measure but is not a product of integer actions, this proof gives no periodic models in general. (An increasing union of compact open finite relations is no problem, since each element of the full group lies in one of them.) For the groupoid of a general free minimal action of `Z^2` one would cut the space into large boxes, but the elements may vary along the boundary of a box. The proof for the integers needs that the boundary of a tower is two points, near which nothing varies. A version with errors would need approximate models of V that tolerate changes on a small set of labels.
- **Higher rank graphs.** A strongly connected graph of rank 2 has two shift directions, but the construction of 2V here uses that the groupoid is a product. We do not know whether 2V embeds in general.
