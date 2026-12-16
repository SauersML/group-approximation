---
rg: 2
id: some-group-is-not-dual-surjunctive
kind: claim
title: Some torsion-free hyperbolic group carries a post-surjective automaton that is not pre-injective, so dual surjunctivity fails (Doucha–Gismatullin with Mghirbi–Douglas)
distinct_from:
  some-group-is-not-surjunctive: that is about injective automata that are not onto; this is about the decoders of the same linear pairs, which are post-surjective and not pre-injective.
  every-group-is-dual-surjunctive: that is the conjecture; this is its failure.
  strict-pairs-give-dual-failures-on-bounded-defect-domains: that gives failures on proper subshifts from any strict pair; this is a failure on the full shift, from a linear pair.
---
**ESTABLISHED** by `some-group-is-not-dual-surjunctive-proof`.

For every prime `p` there are a finitely presented torsion-free hyperbolic group `G` and a linear cellular automaton on
`F_p^G` that is surjective and post-surjective but not pre-injective.

*Post-surjective*: if `F(x) = y` and `y'` differs from `y` at finitely many sites, then `F(x') = y'` for some `x'` that differs
from `x` at finitely many sites. *Pre-injective*: two different configurations that differ at finitely many sites have
different images.

That dual surjunctivity of `G` implies direct finiteness of `K[G]` in positive characteristic is a theorem of Doucha and
Gismatullin (arXiv:2008.10565), quoted in `capobianco-kari-taati-dual-surjunctivity-toolkit`. The new input is the failure of
direct finiteness.
