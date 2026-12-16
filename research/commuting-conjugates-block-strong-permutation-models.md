---
rg: 2
id: commuting-conjugates-block-strong-permutation-models
kind: claim
title: "A group with a nonamenable subgroup that commutes with a conjugate of itself has no strongly convergent permutation representations, not even by maps that are only nearly homomorphisms; this excludes F_2 wr Z/2, Out(F_3), mapping class groups of genus at least 2 and braid groups on at least 6 strands"
distinct_from:
  minimally-almost-periodic-groups-are-not-pmf: "That excludes groups without finite-dimensional representations. Most of the groups named here are residually finite, and some of them do have strongly convergent representations by finite groups of unitary matrices."
  sl4z-representations-have-sl2-invariant-vectors: "That is about unitary representations of one arithmetic group. This is about permutations, and uses only which subgroups commute."
---

**Definition.** Finite sets `X_n` with at least two points and maps `s_n` from a countable group `G` to the permutations of `X_n` *hear `G` exactly* if for each noncommutative polynomial `p` in group elements and their adjoints the norm of `p(s_n)` on the functions with sum 0 tends to the norm of `p` in the regular representation. If the `s_n` are homomorphisms, `G` is *purely permutation field* (PPermF, PPF).

**Theorem.** Let `G` be heard exactly by finite permutations, let `H` be a nonamenable subgroup and `t` in `G`. Then `H` and `tHt^(-1)` do not commute.

For `t^2 = 1` the proof is elementary. For general `t` it uses Rowley's theorem that a finite group with an automorphism fixing only 1 is solvable (this depends on the classification of the finite simple groups).

**Consequences.**
1. Not heard exactly: `H wr K` for `H` nonamenable and `K` nontrivial, both countable; `Out(F_n)` and `Aut(F_n)` for `n >= 3`; mapping class groups of closed orientable surfaces of genus at least 2, and of surfaces of genus 0 with at least 6 or genus 1 with at least 4 punctures that may be permuted; braid groups on at least 6 strands; `SL_n(Z)` for `n >= 4` (here more is known: Magee and de la Salle, arXiv:2312.03220, exclude unitary representations too). Except for `H wr K` with `K` infinite or `H` not residually finite, these groups are residually finite, hence sofic.
2. `F_2 x F_2` has index 2 in `F_2 wr Z/2`. So if `F_2 x F_2` is PPermF, then PPermF does not pass to overgroups of index 2. Whether `F_2 x F_2` is PPermF is open (Magee, Question 2.8), and nothing is said about it here.
3. A finite form: in every action of `F_2 wr Z/2 = <a, b, t>` on a finite set with at least two points, one of three norms is wrong by a fixed amount: the average of `a, b` and inverses (1 instead of `sqrt(3)/2`), the average of `a tat, b tbt` and inverses (1 instead of `sqrt(3)/2`), or `1 - [a,b]` (0 instead of 2).

**Known before.** Magee (arXiv:2503.21619, Proposition 2.7): `F_2 x F_2 x F_2` is not PPermF. Gao, Kunnawalkam Elayavalli, Manzoor, Patchell (arXiv:2603.24502): the same argument excludes `G x H x K` with `G`, `H` nonamenable and `K` nonabelian; hearing by finite groups of matrices (PFF) passes to overgroups of finite index, and for permutations this "seems open". As `F_2 x F_2` is PFF, so is `F_2 wr Z/2`; by the theorem above it is not PPermF. We found no earlier statement of the theorem above (16 December 2026: five short searches; the passages on permutations and on larger groups in both papers were read, and the full texts of seven papers on strong convergence were searched for these groups). A table of known and open cases is in `notes/who-is-heard.md`.

**Status.** Proof in `commuting-conjugates-block-strong-permutation-models-proof`; a page for students with all details and a picture is `notes/heard-exactly.md`. Two AI agents besides the author read that page line by line, the second after the last changes; both found the theorem and its proof correct. No human expert has checked it.
