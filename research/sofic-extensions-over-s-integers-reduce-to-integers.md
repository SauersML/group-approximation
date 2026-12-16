---
rg: 2
id: sofic-extensions-over-s-integers-reduce-to-integers
kind: claim
title: For split groups that contain SL_6 on long roots, over a number field with a real place, if sofic finite extensions are residually finite over the ring of integers, then also over every ring of S-integers (given Section 2 of Thom's preprint)
distinct_from:
  finite-by-sl6-s-integer-lattice-sofic-iff-rf: that is the theorem for SL_d itself, used here; this transfers a theorem over O to O_S for other groups.
---

**Status.** This is a conditional transfer and stands as it is. The types D and E are not continued.

**Setting.** `K` is a number field with at least one real place, `O` its ring of integers, `S` a finite set of finite places. `G` is a simply connected, absolutely almost simple group that is split over `K`, with a homomorphism `phi : SL_6 -> G` over `K` with finite kernel that maps the root subgroups of `SL_6` onto subgroups of long roots of `G` (all roots are long if they have the same length). This exists for the types `A_n`, `n >= 5`; `B_n` and `D_n`, `n >= 6`; `E_6`, `E_7`, `E_8`. It does not exist for `C_n`, where the long roots are pairwise orthogonal or opposite.

For a subgroup `Gamma` of `G(K)` commensurable with `G(O)` or `G(O_S)` let (R) be the statement: every sofic group with a finite normal subgroup and quotient `Gamma` is residually finite.

**Statement** (given `thom-uniform-lifts-along-kazhdan-subgroups`, from an unrefereed preprint). If (R) holds for all subgroups of finite index in `G(O)`, then it holds for all subgroups of finite index in `G(O_S)`.

**Use.** So in the search for all lattices with (R) the primes in `S` cause no extra gap for these groups. The extensions that are new over `O_S`, those that come from topological covers of the groups `G(K_v)`, `v in S`, are seen on `SL_6`. This is a conditional transfer. For type `A_n` it says nothing new, and for the other types (R) over `O` is not proved here.

**Trust.** `finite-by-sl6-s-integer-lattice-sofic-iff-rf`, and so Section 2 of Thom, https://arxiv.org/abs/2612.24298 (not refereed); the congruence subgroup theorem for split groups of rank at least 2 over number fields with a real place (Bass, Milnor and Serre; Matsumoto); strong approximation and the simplicity of `G(K_v)` modulo its centre; and the theorem of Moore and Matsumoto that topological central extensions of `G(K_v)`, `v` finite, by finite groups are determined by their restriction to the subgroup `SL_2(K_v)` of a long root.
