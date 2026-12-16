---
rg: 2
id: burton-group-has-all-bernoulli-shifts-isomorphic
kind: claim
title: Over one countable group, and so over one finitely presented group, all nontrivial Bernoulli shifts are isomorphic, whatever their base entropies (Burton)
distinct_from:
  some-group-has-isomorphic-bernoulli-shifts-of-different-entropy: that asks for one group and one pair of bases; this names a group and covers all pairs of bases.
  tester-host-has-zero-rokhlin-entropy: that computes an invariant, which is zero for all Bernoulli shifts over the host; this gives actual isomorphisms between them.
  zero-rokhlin-supremum-forces-bernoulli-collapse: that asks whether zero Rokhlin supremum is enough for a collapse on every group; this is a collapse on particular groups, from algebraic data.
---
**ESTABLISHED (literature import)** by `burton-group-has-all-bernoulli-shifts-isomorphic-citation`.
Item 1 is due to Peter Burton, working with AI models (October and November 2026). It uses OpenAI's counterexample to
direct finiteness in characteristic two.

**For a stranger.** Put an independent coin toss, or an independent roll of a die, at every element of a group. Over the integers
the two systems are different, because the die carries more information (Kolmogorov). Over the group below they are the same system.

**Statement.** Let `N` be the finitely presented group of OpenAI's construction in characteristic two, and `G = N x (Z/2 wr Z)`.
`G` is finitely generated and recursively presented.

1. For all standard probability spaces `(L, lambda)` and `(K, kappa)` that are not one point mass, the Bernoulli shifts
   `G ↷ (L^G, lambda^G)` and `G ↷ (K^G, kappa^G)` are isomorphic. The entropies may differ and may be infinite.
2. The same holds over every countable group that contains `G`. In particular it holds over the two-generator finitely presented
   host `U` of `whitehead-universal-finitely-presented-container`, and over some two-generator simple group.

So `D(G') = R` for all these groups `G'`, in the notation of `bernoulli-isomorphism-collapse-set-is-a-subgroup`, and base entropy is
not an isomorphism invariant of Bernoulli shifts over every countable group. For sofic groups it is one (Bowen, Kerr and Li).

**Proof of 2 from 1.** Let `G <= G'`. An isomorphism over `G` gives one over `G'` by co-induction
(`bernoulli-entropy-counterexample-constraints`, part (d)). `N` is finitely presented and `Z/2 wr Z` is recursively presented, so
`G` is recursively presented and embeds in `U`. Every countable group embeds in a two-generator simple group
(`countable-group-embeds-in-two-generator-simple-group`).

**How the proof works, in five sentences** (finite alphabets, Theorem 1.4 of Burton's note).

- The algebra gives subgroups `J_1, …, J_d` of `N` of odd order `κ`, and matrices over `K[N]` that split the functions constant on
  `J_v`-cosets, `v = 1, …, d`, into `m` free coordinates and a remainder `Y`, although `d < κm`.
- With an independent marker that orders finite cosets at random, this turns `d` coordinates into `κm > d` coordinates and a remainder,
  reversibly.
- The step is repeated along growing finite subgroups `H_n` of the lamp group, and at stage `n` only one of `[H_(n+1) : H_n]` packets
  is kept as input.
- The index is chosen after the number of terms on which an old coordinate can depend. So each old coordinate depends on the kept
  input at stage `n` with probability at most `2^(-n)`, and almost surely it is recovered after finitely many stages.
- The remainders are not removed one by one. They are absorbed at the end by the infinite Bernoulli factor
  that has been extracted: `B x Y^∞ ≅ B` gives `B x Y ≅ B`.

**What this does not say.**

- Nothing about `N` itself, the hyperbolic groups `G_p` of Mghirbi and Douglas, the Leavitt unit groups, or the Kun–Thom groups.
- Whether a collapse happens over every nonsofic group, or over every group with zero Rokhlin supremum
  (`zero-rokhlin-supremum-forces-bernoulli-collapse`).
- Burton's note also claims isomorphisms in which each output letter reads finitely many input letters. That part is not in Lean, was
  not checked here, and is not used here.

Source: https://zenodo.org/records/24150766 and https://hexagonmath.org/2611.01333v1
