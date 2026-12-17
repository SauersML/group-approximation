---
rg: 2
id: gem-all-imitations-die-when-two-do
kind: route
title: Put a group that is not hyperlinear and a group that is not weakly sofic inside one simple group, and no compact ruler is left
target: gem-one-group-defeats-all-imitation
requires: [gem-every-compact-imitation-is-one-of-two, non-weakly-sofic-group-exists, non-hyperlinear-group, countable-group-embeds-in-two-generator-simple-group]
---
**Status of the inputs.** `non-weakly-sofic-group-exists` is open. `gem-every-compact-imitation-is-one-of-two` has a written proof that nobody but its author has read. So this route proves nothing yet; it shows what is enough.

**Argument.** Let `A` be a countable group that is not hyperlinear and `B` a countable group that is not weakly sofic. Embed `A x B` in a two-generator nonabelian simple group `S`. Hyperlinearity and weak soficity pass to subgroups, so `S` has neither property. The only nontrivial quotient of `S` is `S` itself, so `S` has no nontrivial hyperlinear quotient and no nontrivial weakly sofic quotient. By 1 => 3 of `gem-every-compact-imitation-is-one-of-two`, every imitation of `S` by compact groups with bi-invariant metrics kills every element of `S`. Take `G = S` and any `c != 1` in `S`.

**Converse.** If one group `G` satisfies the target, then `G` is not weakly sofic, because finite groups with bi-invariant metrics of diameter at most 1 are compact groups of the kind in question. So, given the first input, the target holds if and only if `non-weakly-sofic-group-exists` holds.

**What this means for the search.** One need not look for one construction that defeats matrices and finite groups together. By `non-weakly-sofic-iff-no-large-char-rank-models`, what is missing is one group without rank models over finite fields of growing characteristic. The price is that `S` comes from an embedding theorem and is not a group one can draw.
