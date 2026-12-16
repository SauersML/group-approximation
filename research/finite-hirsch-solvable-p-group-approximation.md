---
rg: 2
id: finite-hirsch-solvable-p-group-approximation
kind: claim
title: A virtually solvable group of finite Hirsch length is approximable by finite p-groups iff each finitely generated nonabelian subgroup maps onto Z/p
distinct_from:
  finite-groups-approximable-by-p-or-nilpotent-groups: that gives the obstruction for all groups and the exact answer for finite groups; this gives the exact answer for infinite groups in a large solvable class, and for the Hamming length.
  approximation-by-extension-closed-finite-classes: that describes the approximable groups for every extension-closed class of finite groups through quotients of pro-V groups; this is a test on finitely generated subgroups, for finite Hirsch length.
  simple-group-sofic-by-finite-p-groups: that builds one infinitely generated simple group with such approximations; this is a criterion for a class of groups.
  fp-nil-approximated-group-is-not-residually-finite: that treats one quotient of Abels' group and primes q dividing p - 1; the criterion here gives every prime for that group.
---

Let `p` be a prime. `A_p` is the class of countable groups approximable by finite `p`-groups with arbitrary conjugation-invariant
lengths, as defined in `finite-groups-approximable-by-p-or-nilpotent-groups`. `S_p` is the smaller class of groups with sofic
approximations in finite `p`-groups of permutations, with the normalized Hamming metric, as defined in `simple-group-sofic-by-finite-p-groups`.

**Theorem.** Let `G` be a countable virtually solvable group of finite Hirsch length, for example a virtually polycyclic group.

1. `G` is in `A_p` iff every finitely generated nonabelian subgroup of `G` maps onto `Z/p`.
2. `G` is in `S_p` iff every finitely generated nontrivial subgroup of `G` maps onto `Z/p`.

**Examples.**
- If `G` has finite Hirsch length and a finite subnormal series with torsion-free abelian factors, then `G` is in `S_p` for every `p`. This covers
  `BS(1,m)`, all torsion-free nilpotent groups of finite rank, and `Z^n x| Z`.
- The infinite dihedral group is in `A_2` and in no other `A_p`. The same holds for the Hantzsche--Wendt group, a torsion-free group
  with abelianization `(Z/4)^2`.
- Let `Gamma` be the quotient of Abels' group over `Z[1/p]`, with diagonal entries `(1, p^m, p^n, 1)`, by the integers in its centre, a finitely presented group that is not residually
  finite. It is in `S_p`, and it is in `A_q` for every prime `q`, without the condition that `q` divides `p - 1`.

**Open.** The same question for solvable groups of infinite Hirsch length, and for elementary amenable groups. The obstruction is available there.

## Attempts

- **Induction on the derived length.** The property "every finitely generated nonabelian subgroup maps onto `Z/p`" passes to subgroups but
  not to quotients. The quotient by the last derived group can lose it (the review of the route
  gives an example for `p = 3`), so this induction does not start. The proof uses Hirsch length instead,
  which is why it is assumed finite.
