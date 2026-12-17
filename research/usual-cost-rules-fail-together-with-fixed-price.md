---
rg: 2
id: usual-cost-rules-fail-together-with-fixed-price
kind: claim
title: "OpenAI's group without fixed price also breaks six other rules for cost: compact and weakly mixing extensions, lower semicontinuity at the Bernoulli shift, cost and Betti number, relative cost of free groups, normal subgroups of bounded cost"
distinct_from:
  fpbs-rank-100-amalgam-has-no-fixed-price: that is the theorem of OpenAI on the group itself; this is what follows from it for other statements about cost, with short proofs.
  one-action-has-cost-one-and-bernoulli-has-infinite-cost: that is about a group that is not finitely generated, glued from infinitely many copies; here everything happens in the one finitely generated group.
---

**ESTABLISHED (2026-12-16)** by `usual-cost-rules-fail-together-with-fixed-price-proof`. The deep part is the theorem of OpenAI,
[*A group without fixed price*](https://github.com/openai/math/tree/main/preprints/A-group-without-fixed-price-October-5-2026), 5 October 2026 (not refereed).
What is added here are short consequences.

**In plain words.** The cost of an action says how many connections per point are needed to join all points of every orbit. For a long time
it was possible that this number depends only on the group. OpenAI found a group where it does not. Several other rules for the cost had been
proposed. Some of them would follow if the cost depended only on the group, others are conjectures of their own. Six of them fail for the same group.

**The group.** `A` is the free group on `a, b_1, ..., b_99`, `w = a b_1 a b_2 ... a b_99 a`, `J = <b_1, ..., b_99, w>`, and

```text
Γ = A *_J (J x <t>),      <t> infinite cyclic.
```

`χ : Γ -> Z` is the homomorphism with `χ(a) = 1`, `χ(b_i) = χ(t) = 0`; so `χ(w) = 100`. OpenAI: there is `η > 0` such that the Bernoulli shift `X = [0,1]^Γ` has cost
at least `1 + η`, and `X x Z/M`, where `Γ` moves `Z/M` through `χ`, has cost at most `1 + 99/M` for every `M > 100`.

**Statement.**
1. **Compact extensions can lower the cost.** For `M > 100` with `99/M < η`, the map `X x Z/M -> X` is an `M`-to-one factor map of free actions, and the source is cheaper.
2. **Weakly mixing extensions can lower the cost.** Let `W` be a Bernoulli shift of `Z` over a base that is not one point, moved by `Γ` through `χ`. Then `X x W -> X` is a relatively weakly mixing
   extension of free actions, `X x W` has cost exactly 1, and `X` has cost at least `1 + η`.
3. **Cost can jump at the Bernoulli shift.** Let `L` be a finite set with at least two elements and `λ` the uniform measure on it. There are free ergodic invariant measures
   `ν_n` on `L^Γ` that converge to `λ^Γ` in the weak* topology, all with the same cost, which is below `1 + η`, while `λ^Γ` has cost at least `1 + η`.
4. **Cost and Betti number.** `Γ` is finitely presented, with 101 generators and 100 relators. Its first L2-Betti number is 0, and every Bernoulli shift of `Γ` over a base that
   is not one point has cost at least `1 + η`. So "cost of the Bernoulli shift = 1 + first L2-Betti number" fails for a finitely presented group.
5. **Relative cost of free groups.** `J` and `A` are both free of rank 100. In the free action of `A` on `X`, at least `η` has to be added to the orbits of `J` to get the orbits of `A`.
   The conjectured value was the difference of the ranks, 0.
6. **Normal subgroups.** Let `N` be the kernel of `χ`. It is an infinite normal subgroup, `Γ/N = Z`, and every free action of `N` has cost at most 100. But `Γ` does not have
   fixed price one. The automorphism of `N` given by conjugation with `a` has infinite order in `Out(N)`.

**Claims that this decides.** All of these are false as they were stated:
`fpbs-compact-extensions-preserve-cost` (1), `fpbs-relatively-weakly-mixing-extensions-preserve-cost` (2), `fpbs-cost-lsc-at-bernoulli-shift-measures` (3),
`fpbs-cost-betti-for-finitely-presented-groups` and `fpbs-morse-deficit-vanishes-for-full-presentations` (4), `fpbs-relative-fixed-price-free-pairs` and `fpbs-relative-fixed-price-fg-pairs` (5),
`fpbs-normal-subgroup-bounded-cost-fixed-price-one` and `fpbs-bounded-cost-outer-cyclic-extension-price-one` (6).

**What stays open.**
- *Item 6 for the groups of closed surfaces.* Our `N` is not finitely generated. That it can also be free of rank 199, for another map of `Γ` to `Z`, is shown in `openai-group-without-fixed-price-is-free-by-cyclic` (added on 17 December 2026). For the group of a closed surface as `N` the question
  stays open. The groups of closed hyperbolic 3-manifolds are of this kind, up to finite index. (Gaboriau's theorem, that *some* free action then has cost one, is not touched.)
- *Item 3 for weak equivalence classes in place of measures on `L^Γ`:* `fpbs-bernoulli-weak-class-cost-lsc`.
- *Item 5 for other malnormal pairs*, for example `<a, b a b^-2>` in the free group on `a, b`.
- *Items 1 and 2 for groups with property (T).* `Γ` maps onto `Z`, so it does not have this property.

**What is known and what is new.** Items 1, 3 and 5 are the theorem of OpenAI read in another language; for 3 one also needs Seward's models, and the inequality of item 5 is proved in
Section 8 of their paper. That item 2 fails for some extension follows from their theorem and `fpbs-weakly-mixing-half-is-fixed-price-without-t`; here the extension is explicit and has cost exactly 1, because a tower in an action of `Z` takes the place of `Z/M`. For item 6 we found no source. We did not search the literature for each item.
