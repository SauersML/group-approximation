---
rg: 2
id: donovan-finiteness-over-witt-vectors
kind: claim
title: "Blocks of finite groups with defect groups of bounded order fall into finitely many Morita classes, over the Witt vectors (OpenAI)"
---
**ESTABLISHED (literature import)** by `donovan-finiteness-over-witt-vectors-via-openai`. The theorem is due to
OpenAI, [*Integral Donovan Finiteness over Witt Vectors*](https://github.com/openai/math/tree/main/preprints/Integral-Donovan-Finiteness-over-Witt-Vectors-September-25-2026), 25 September 2026.

**In plain words.** The group ring of a finite group, over a ring that knows a prime `p`, splits into blocks. Each block has a
`p`-group attached, its defect group, that measures how complicated it is. If the size of the defect group is bounded, only
finitely many kinds of module theory occur, no matter how large the finite groups are.

**Statement.**

1. Let `p` be a prime, `O = W(k)` the Witt vectors of an algebraic closure `k` of the field with `p` elements, and `M >= 1`. As
   `G` ranges over all finite groups and `b` over all blocks of `O[G]` with defect groups of order at most `M`, the algebras
   `O[G]b` belong to only finitely many classes under `O`-linear Morita equivalence.
2. The same holds over every fixed complete discrete valuation ring of characteristic zero whose residue field is algebraically
   closed of characteristic `p`; the ring may be ramified.

The prime `2` and nonabelian defect groups are included. This is the integral form of Donovan's conjecture. The form over the
field came one day earlier, in a companion paper that this one uses: OpenAI, [*Donovan's Conjecture over Algebraically Closed Fields*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Donovans-Conjecture-over-Algebraic-Closures-of-Prime-Fields-September-24-2026/main.pdf),
24 September 2026, Theorem 1.1: for every algebraically closed field `K` of characteristic `p` and every `M >= 1` the blocks of `K[G]` with defect groups of order at most `M`, for all finite groups `G`, belong to finitely many
`K`-linear Morita classes. It also follows from part 2 here, applied to the Witt vectors of `K`: an equivalence over the ring gives one over `K` by reduction, and blocks lift with the same defect groups. (This is no second proof, since the paper on the integral form uses the one over the field.)

**History, as told in the paper.** The paper names two cases known before in the integral form: abelian `2`-groups (Eaton, Eisele, Livesey) and quaternion
defect groups (Eaton, Eisele, Kessar, Linckelmann, Schaeffer Fry).

**What it gives us.** No page here depends on it yet. It is a finiteness statement for all finite quotients at once: if `G` runs
through the finite quotients of an infinite group, the blocks of bounded defect are of finitely many kinds.

**Not said.** No bound on the number of classes is part of the statement, and the ring is fixed before the groups vary.
