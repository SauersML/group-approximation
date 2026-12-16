---
rg: 2
id: symmetric-groups-have-universal-tensor-squares
kind: claim
title: "Except in degrees 2, 4 and 9, some irreducible representation of the symmetric group has a tensor square that contains all irreducible ones (OpenAI)"
---
**ESTABLISHED (literature import)** by `symmetric-groups-universal-tensor-squares-via-openai`. The theorem is due to
OpenAI, [*Universal Tensor Squares for Symmetric Groups*](https://github.com/openai/math/tree/main/preprints/Universal-Tensor-Squares-for-Symmetric-Groups-September-24-2026), 24 September 2026.

Part 2 is due to OpenAI, [*A Cyclic Polytabloid Proof of Saxl's Conjecture*](https://github.com/openai/math/tree/main/preprints/A-Cyclic-Polytabloid-Proof-of-Saxls-Conjecture-September-24-2026), 24 September 2026.

**In plain words.** The irreducible representations are the atoms of all ways in which a group acts linearly. For the group of all
permutations of `n` things one single atom, multiplied with itself, already produces all atoms.

**Statement.** Representations are complex and finite-dimensional.
1. *Tensor square conjecture.* For every `n >= 1` other than `2`, `4`, `9` there is an irreducible representation `V` of `S_n` such
   that every irreducible representation of `S_n` occurs in `V (x) V`.
2. *Saxl's conjecture.* If `n = m(m+1)/2`, one can take for `V` the representation of the staircase partition
   `(m, m-1, ..., 2, 1)`.

**History, as told in the papers.** Saxl proposed part 2 in 2012; the tensor square conjecture is stated by Pak, Panova and Vallejo.
Heide, Saxl, Tiep and Zalesski proved the analogous statement for the Steinberg representation of most finite simple groups of Lie
type. For staircases, Ikenmeyer proved that every partition comparable with the staircase in the dominance order
occurs in the square, and the proof of part 2 uses Ikenmeyer's arrangement of tensors. Luo and Sellke showed that almost all partitions
occur in the square, and Harman and Ryba that all occur in the third power.

**What it gives us.** No page here depends on it yet. Since the sign representation occurs, `V` is isomorphic to its twist by
the sign; so for `n >= 2` it splits into two parts over the alternating group. (That the trivial representation occurs says nothing
about `V`: every irreducible representation of `S_n` is self-dual.) A consequence in the paper: the unipotent character of
`GL_n(F_q)` that belongs to the same partition has a square containing all unipotent characters. The Steinberg character was known to
do this in every degree (Letellier), and the staircase partition in the degrees `m(m+1)/2` (Letellier and Nam); new are the
partitions found for `S_n` in the other degrees.
