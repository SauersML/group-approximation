---
rg: 2
id: finitary-alternating-group-is-a-whole-hidden-part
kind: claim
title: The finitary alternating group of a countably infinite set is the whole sofic radical of a finitely generated group with residually finite quotient (given the theorem of Kun and Thom)
distinct_from:
  dyadic-perturbation-group-mf-radical-is-finitary-alternating: "That is about approximation in operator norm, and the group there is sofic. This is about sofic groups as targets."
  rf-groups-that-are-whole-hidden-parts: "That is about radicals that are finitely generated and residually finite; they are abelian. The radical here is simple, locally finite and not finitely generated."
  free-lamp-radical-is-free: "That is a radical that is a free group of infinite rank."
---

**Status (2026-12-16).** Written proof, checked by one AI reviewer, given Theorems A and E of Kun and Thom (`kun-thom-nonsofic-wreath`), a preprint.

**Theorem.** Let `(Q, Gamma)` be a pair as in Theorem E of Kun and Thom: `Q` is finitely generated and residually finite, and `(Z/2) wr_(Q/Gamma) Q` is not sofic. Let `Y = (Q/Gamma) x {1,2,3,4,5}`, with `Q` acting on the first factor, and let `Alt_f(Y)` be the group of even permutations of `Y` with finite support. Then

    G = Alt_f(Y) x| Q

is finitely generated, and the set of elements that every homomorphism from `G` to a sofic group kills is exactly `Alt_f(Y)`.

**Lemma behind it.** Let a sofic group `Q` act by automorphisms on a simple group `S`, and let `V <= S` be a `Q`-invariant subgroup such that `V x| Q` is not sofic. Then the hidden part of `S x| Q` is `S`.

**Meaning.** The hidden part of a group can be infinite, simple, amenable and even locally finite, with trivial center, while everything outside it is seen by finite quotients. For *finitely generated* sofic groups without center we do not know whether they can be a whole hidden part. By the lemma it would be enough to embed such a `V` in a finitely generated simple sofic group `S` so that the action of `Q` extends.

**Earlier work.** The nonsoficity of `G` is immediate from Kun and Thom. Two web searches on 2026-12-16 (topic words: finitary alternating group, residually finite quotient, nonsofic, alternating enrichment, coset action) found no statement of this. V. Alekseev and H. Bradford, https://arxiv.org/abs/2601.18742, study when such groups `Alt_f(X) x| Q` are sofic. No priority is claimed.
