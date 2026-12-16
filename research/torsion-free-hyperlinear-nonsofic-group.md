---
rg: 2
id: torsion-free-hyperlinear-nonsofic-group
kind: claim
title: "Some torsion-free group is hyperlinear and not sofic"
distinct_from:
  hyperlinear-nonsofic-group: "that has been answered with groups that contain central elements of finite order; this asks for a group without elements of finite order"
  fournier-facio-group-hyperlinear: "that asks about one torsion-free nonsofic group; this asks for any"
  torsion-free-corner-quotients-are-lef: "that excludes torsion-free examples in the family of the known ones; this is the open question"
---

OPEN. Find a torsion-free group that is hyperlinear, or better MF with traces (`fc-central-quotients-of-rf-groups-are-mf-with-traces`), and not sofic, or show that there is none.

**Why it matters here.** It is the first step for a finitely generated torsion-free *simple* group of this kind, the open question in `fg-simple-mf-with-traces-nonsofic-group`. A simple group in which such a group embeds is not sofic either. Without a torsion-free input there is nothing to embed.

**What is known.**

- Hyperlinear and not sofic, with torsion: Burton and Juschenko, arXiv:2612.02968. Their groups are central quotients, and in this family torsion in the center is necessary: `torsion-free-corner-quotients-are-lef`.
- Torsion-free and not sofic, hyperlinearity not known: for example Fournier-Facio, arXiv:2608.02025, and the hyperbolic group of Sandhu and Thom, arXiv:2610.24836.
- Torsion-free subgroups of finite index in Deligne's central extension of `Sp(2g,Z)` by `Z`, `g >= 5`, are not sofic, given Thom, arXiv:2612.24298 (`central-extensions-sofic-iff-virtually-split`). That preprint announces work of Dogon by which the extension for `g = 8` is not hyperlinear. So this is probably not a source.
- Amalgams and HNN extensions of sofic groups over amenable subgroups are sofic. So one cannot get an example by gluing residually finite groups along cyclic groups.

We searched this repository and made two web searches on 16 December 2026. We found no example and no text that states the question.

## Attempts

All of this is heuristic, 16 December 2026.

- **Counting orders without torsion.** The proof of Burton and Juschenko looks at the order of central elements `a, b, c, j` on the pieces of a finite model and at the power of 2 in it. The relations force odd orders for `a, b, c`, while `j = abc` has order 2. If the central elements span a torsion-free group, all their relations also hold for random homomorphisms to `Z/q` with a large prime `q`, and there is no contradiction. For the matrix groups above this is the content of the theorem.
- **Two centers whose orders never agree.** Let `E_1, E_2` be torsion-free, residually finite groups with central elements `z_1, z_2` of infinite order. The central product `E_1 x E_2 / <(z_1, z_2^-1)>` is MF with traces, and it is torsion-free if `E_1/<z_1>` is torsion-free. In a finite model the common element would have an order that is possible for `z_1` and for `z_2`. If only powers of 2 were possible for `z_1` and only odd numbers for `z_2`, robustly for approximate models, the product would not be sofic. It breaks at large primes: in all examples that we know, all large primes are possible orders for both.
  *What would revive it:* a finitely generated torsion-free group with a central element whose order in every approximate finite model is a power of 2 and unbounded.
- **A new element that commutes with a smaller group with property (T).** Let `E` be a torsion-free subgroup of finite index in `K_0(Z[1/2])` and `L` its subgroup of integral matrices. Add an element `c` that commutes with `L` only. The result is torsion-free, and a sketch says that it is not sofic: if `N` is odd and `z(N)` is in `E`, then `z(N/2)` is in `E` and not in `L`, but in a finite model it is a power of `z(N)`, which is in `L`. So it would commute with `c`. It breaks at hyperlinearity: the same rigidity of `L` applies to the unitary models that we know, and there too `c` commutes with `z(N/2)`.
- **Making the simple group torsion-free.** The finitely generated simple group of `fg-simple-mf-with-traces-nonsofic-group` moves pieces of a space by group elements. Two moves of order 2 modulo local changes, whose supports meet in one piece, have a commutator that permutes three pieces cyclically, up to local changes. If the local groups are large enough to correct these changes, an element of order 3 appears. If the moves respect an order on a line there are no such cycles, but then Thompson's group `F` tends to appear, and we know no proof that `F` is hyperlinear.
- **Small cancellation** keeps groups torsion-free and gives finitely generated simple groups. But one needs matrix models of quotients whose relations contain elements that die in every finite quotient, and we have no method for this.
