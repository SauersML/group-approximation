---
rg: 2
id: sofic-weak-mf-group-that-is-not-mf-with-traces
kind: claim
title: A finitely generated sofic group is MF in the weak sense but not MF with traces
distinct_from:
  agent-mf-hyperlinear-shadow-refutes-corner-route: that shows that integer compression lamps are MF and trace-blind, and leaves their hyperlinearity open in general; this adds that for a monomial compressor the group is sofic.
  sofic-non-mf-witness: that group is sofic and not MF even in the weak sense; this one has faithful operator-norm models, but none with the right traces.
  mf-vs-tracial-radical-strict-gap: that compares two radicals of the integer lamp group; this is a statement about classes of groups.
---

Let `Gamma = EL_3(F_2[x,y])`, let `alpha` be its injective endomorphism given by `x -> x`, `y -> xy`, and let `V = <Gamma, t>` be the ascending HNN extension with
`t g t^-1 = alpha(g)`. Let `A` be an abelian group and

`W_A = (directsum over V/Gamma of A) x| V`.

- For `A = Z/2` the group `W_A` is sofic, and it is not MF in the weak sense. The second half is due to Eckhardt.
- For `A = Z` the group `W_A` is sofic and MF in the weak sense, and it is not MF with traces. In every sequence of operator-norm asymptotic
  representations of it, the normalized trace of one fixed element `w != 1` tends to `1`.

So both facts occur for one action, with two different lamp groups. In particular the two MF conventions differ inside the class of sofic groups. *MF with traces* is defined in
`fc-central-quotients-of-rf-groups-are-mf-with-traces`. A finitely presented group with the properties of `W_Z` is in `finitely-presented-sofic-mf-group-without-traces`;
that one uses a preprint of Shulman, and `W_Z` does not.

DERIVATION
sofic-weak-mf-group-that-is-not-mf-with-traces-proof
