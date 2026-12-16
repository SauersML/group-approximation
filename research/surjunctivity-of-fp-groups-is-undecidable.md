---
rg: 2
id: surjunctivity-of-fp-groups-is-undecidable
kind: claim
title: No algorithm decides whether a finite presentation gives a surjunctive group, and for countably generated recursively enumerated presentations the problem is Pi^0_2-complete
distinct_from:
  surjunctivity-recognition-dichotomy: that proves that recognition is either trivial or this hard, depending on Gottschalk's conjecture; this says which side holds.
  surjunctivity-recognition-has-a-pi2-upper-bound: that is the upper bound on the complexity; this adds the lower bounds.
  gottschalk-surjunctivity-conjecture: that is the conjecture whose failure makes the problem nontrivial.
---
**ESTABLISHED** by `surjunctivity-of-fp-groups-is-undecidable-proof`.

In the notation of `surjunctivity-recognition-dichotomy`:

1. Whether a finitely presented group is surjunctive is undecidable. The set of finite presentations of surjunctive groups is
   `Sigma^0_1`-hard, and lies in `Pi^0_2` but not in `Pi^0_1`.
2. The finite presentations of groups that are *not* surjunctive are not recursively enumerable. So no sound format of
   finite, effectively checkable certificates covers all finitely presented counterexamples to Gottschalk's conjecture.
3. For countably generated groups given by recursively enumerated presentations, surjunctivity is `Pi^0_2`-complete.

Whether `Pi^0_2`-completeness also holds for finite presentations, or for finitely generated recursive ones, is not claimed.
