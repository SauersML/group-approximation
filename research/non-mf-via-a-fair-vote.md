---
rg: 2
id: non-mf-via-a-fair-vote
kind: route
title: "Dead. Let a group carry a symmetric and unanimous vote, which no unitary group can carry continuously"
target: nonhyperlinear-property-t-free-explicit-mf-witness
requires:
  - some-nonabelian-group-has-a-fair-vote
---

**This road is closed**, in the form where the group itself carries the vote. The obstacle is a theorem: `groups-with-a-fair-vote-are-abelian`.

**The idea.** For `n ≥ 1` there is no continuous `f : U(n) × U(n) → U(n)` with `f(x,y) = f(y,x)` and `f(x,x) = x`. For on the fundamental group, the integers, `f` would send `(1,0)` and `(0,1)` to the same number `h`, and `(1,1)` to `1`, so `2h = 1`. This holds for every `n` at once. A group that forces such a rule on its near-representations by unitary matrices would not be MF.

**How far it got.** The simplest source of such a rule is a homomorphism `m : G × G → G` that is symmetric up to one conjugation and unanimous. How `m` would then give a continuous rule on matrices was not worked out, because the road ends before that.

**Where it dies.** The element that relabels the two voters lies in `G`, so it has to obey the vote itself. That forces `G` to be abelian. Abelian groups are MF.

**What is not closed.**
- *The relabelling lies outside `G`.* Then every element of `G` is a product of two commuting copies of one element, and repeating this gives `2^k` commuting copies. This is close to a reason that is known already (many copies moved by one move).
- *Only an infinite subgroup votes, up to an error with one bound for all its elements.* No group is known that does this. If the bound comes from counting relators, `cheap-tables-have-virtually-cyclic-centralizers` restricts such subgroups strongly.
