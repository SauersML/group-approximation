---
rg: 2
id: simple-nonhyperlinear-group-with-finite-asdim
kind: claim
title: "There is a 2-generator torsion-free simple group that is not hyperlinear, has finite asymptotic dimension, and satisfies Baum-Connes with coefficients"
distinct_from:
  fp-torsion-free-nonhyperlinear-bcc-group-exists: "That group is finitely presented and not simple; this one is simple with two generators and contains it. This one is not finitely presented."
  binary-leavitt-is-fp-simple-kazhdan-nonhyperlinear: "That simple group is finitely presented and has torsion; this one is torsion-free of cohomological dimension at most three."
  every-group-glues-freely-into-a-simple-group: "That is the general theorem; this is what it gives for one strange group."
---

**Theorem.** There is an infinite simple group `S` with two generators such that

1. `S` is not hyperlinear, so it is not sofic. Every homomorphism from `S` to a hyperlinear group is trivial;
2. `S` is torsion-free, and `cd S <= 3`;
3. `S` has finite asymptotic dimension, so it is exact and embeds coarsely into Hilbert space;
4. `S` satisfies the Baum-Connes conjecture with coefficients, and its reduced C*-algebra has no projections except 0 and 1.

**In plain words.** A group is hyperlinear if finite matrices can imitate each finite piece of it. The group `S` cannot be imitated, and since it is simple, matrices see nothing of it at all. Seen from far away, and seen by K-theory, it is a tame group. So none of the properties 2 to 4, and not all of them together with simplicity, give finite models.

**How it is made.** Take the group `P` of `fp-torsion-free-nonhyperlinear-bcc-group-exists` and glue `P * F_2` and `F_2` along a free group, as in `every-group-glues-freely-into-a-simple-group`. The strange part is all in `P`. The gluing keeps the good properties, and makes the group simple.

**What was known.** The sources for the group `P` are on its page. A 2-generator torsion-free simple group that is not hyperlinear also follows from `P` and a theorem of Ol'shanskii (1989, Theorem O on the page of the general theorem), and one with a bound for its dimension from Theorem H of F. Fournier-Facio and B. Sun (https://arxiv.org/abs/2503.01987), for a group `P` of finite geometric dimension. The parts 3 and 4 for a simple group are what the free gluing adds. We found no earlier example in the searches listed on the page of the general theorem. This is not a claim of priority.

**What it does not give.** `S` is not finitely presented. We do not know a finitely presented simple group with all these properties.

**Status.** Proved in `simple-nonhyperlinear-group-with-finite-asdim-proof` from the two pages above. No human expert has read it.
