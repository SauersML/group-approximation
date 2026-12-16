---
rg: 2
id: long-power-quotients-have-random-sections
kind: claim
title: Killing a long power in a hyperbolic group gives a quotient that lifts back by a random section with few errors
---
**Setting.** Let H be a hyperbolic group that is not virtually cyclic, with a finite symmetric generating set A. Let v in H have infinite order, let E = E(v) be the maximal virtually cyclic subgroup that contains v, and let x in E generate an infinite cyclic normal subgroup of E. (Some power of v is such an x.) For n ≥ 1 let N_n be the normal closure of xⁿ in H.

**Statement.** There are constants C and n_0 such that for all n ≥ n_0:

1. The projection H → H/N_n has a random section with error C/n, in the sense of `peelable-tiles-survive-random-sections`.
2. H/N_n is hyperbolic and not virtually cyclic. If H has no nontrivial finite normal subgroup, then H/N_n has none.

**The section is explicit.** N_n has a transversal that is described by inequalities. Let T be the length of xⁿ. Each coset gE is a line, and the difference between the projections of u and of 1 to it is an integer D. The transversal is the set of all u in H with −T/2 < D ≤ T/2 for every coset. Here one has to use the modified projections of Bestvina, Bromberg, Fujiwara and Sisto; with nearest points the exact rule behind the proof fails. Other windows (c − T, c] of the same width give other transversals. A random integer c between T/3 and 2T/3, the same for all cosets, gives the random section.

**Credits.** That H/N_n is hyperbolic is well known (Gromov, Ol'shanskii, Delzant; here we use Osin's theorem on peripheral fillings). The exact projections are due to Bestvina, Bromberg, Fujiwara and Sisto. That N_n is a free product of conjugates of ⟨xⁿ⟩ is known (Dahmani, Guirardel and Osin); it is not used. We found no earlier statement on random sections, after a short search only.
