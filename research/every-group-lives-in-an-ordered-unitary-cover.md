---
rg: 2
id: every-group-lives-in-an-ordered-unitary-cover
kind: claim
title: "Every countable group embeds in the universal cover of the unitary group of some II_1 factor, which has the same invariant order, central flow and order-unit norm as the cover of U(n)"
---

**ESTABLISHED**, from a quoted theorem of Araki, Smith and Smith. Proof: `every-group-lives-in-an-ordered-unitary-cover-proof`.

**The order.** Let `U~` be the universal cover of `U(n)`, or of the unitary group of a II_1 factor in the norm topology. Write `g ≤ h` if a path `u` leads from `g` to `h` with `-i u' u^(-1) ≥ 0` at every time. This is a partial order, and multiplication from both sides preserves it. If `c_t` is the lift of `exp(it)`, then the distance of a small `g` from 1, measured as an angle, is the least `t` with `c_(-t) ≤ g ≤ c_t`.

**Theorem.** For every countable group `G` there is a II_1 factor `N` and an injective homomorphism from `G` into the universal cover of the unitary group of `N`.

**What it closes.** In `U(n)` "nearly 1 in operator norm" is a statement about this order alone. That suggests looking for a group whose relations push an element upwards for ever. By the theorem, an argument that uses only the order, the central flow and the monotone functions of the proof (smoothed counts of the eigenvalues that pass an angle) also holds in a place where every countable group lives with exact relations. So it cannot show that a group is not MF.

**What it leaves open.** In the cover of `U(n)` a bounded rising chain converges in norm. In the cover of the unitary group of a II_1 factor it converges only strongly. In `n x n` matrices a chain between 0 and 1 has at most `n/d` steps of norm at least `d`. An argument that really uses this is not covered.

**Status.** Proof by an AI agent, read line by line by a second one, who found no error. No human expert has read it. Of the quoted theorem the abstract was seen, the proof was not read. No web search was made for the statement of this page.
