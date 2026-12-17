---
rg: 2
id: non-mf-via-a-cheap-multiplication-table
kind: route
title: "Dead. Let an infinite locally finite subgroup without finite-dimensional representations have a multiplication table that is cheap everywhere, so that matrices must be honest on it"
target: nonhyperlinear-property-t-free-explicit-mf-witness
requires:
  - infinite-locally-finite-subgroup-with-a-cheap-table
---

**This road is closed.** The obstacle is a theorem: `cheap-tables-have-virtually-cyclic-centralizers`.

**The idea.** Let `H` be an infinite locally finite subgroup of `G` without nontrivial finite-dimensional unitary representations. If all products in `H` can be checked with a bounded number `C` of relators, then a near-representation of `G` by matrices with errors `e` is multiplicative on all of `H` at once, up to `Ce`. `H` is amenable. By a theorem of Kazhdan (*On ε-representations*, 1982; we know it from later papers that quote it) such a map is uniformly close to a true unitary representation on the same space, with constants that do not depend on the dimension. That representation is trivial, so all of `H` is close to 1 in every near-representation. No property (T) is used, and no infinitely many copies of one thing.

**How far it got.** Three forms were tried, on 17 December 2026.
1. *Fixed words, plain area.*
2. *Random words.* A single path cannot be nearly invariant under an element of finite order, but a random path can be, so only averages were asked to be multiplicative.
3. *Commutators of relators for free.* Near 1, commutators of matrices are smaller than their factors, so words of unbounded area can still have a bounded price.

**Where it dies.** Two words for `gh = hg` give a cheap commutator. A cheap commutator with `h` keeps an element close to the powers of `h`, so in `H` every centralizer is virtually cyclic. An infinite locally finite group has an infinite abelian subgroup, so this fails there. Commutators of relators do not help, because they vanish in the homology of the Cayley graph, where the obstacle lives. Random words do not help if more than half of the random words for 1 are cheap.

**The same for countable groups that are not finitely presented.** A near-representation controls only finitely many relators `R_0`, and `R_0` uses only finitely many letters `S_0`. A table that is cheap over `R_0` makes `H` a subgroup of `<S | R_0>`, which is the free product of `<S_0 | R_0>` and a free group. Sending the other letters to 1 has a free kernel, which meets `H` only in 1, and keeps the table cheap. So `H` would be a subgroup of the finitely presented group `<S_0 | R_0>` with a cheap table.

**What is not closed.**
- An infinite amenable `H` without nontrivial finite-dimensional unitary representations in which every centralizer is virtually cyclic. We know no example.
- Random words of which at most half are cheap for 1. There the averages are close to a projection and not to 1, and what follows is a statement about traces, not about the operator norm.
- A uniform estimate on `H` that does not come from rewriting words: from the spectrum, from an average, or from a fixed point.
