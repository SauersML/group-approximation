---
rg: 2
id: no-decidable-group-hosts-all-polytime-groups-proof
kind: route
title: "A machine that starts from scratch in every round forgets all nonsense in linear time, so its machine group hides one bit only"
target: no-decidable-group-hosts-all-polytime-groups
requires:
  - kms-minsky-machine-groups-simulate-their-machines
  - kms-group-with-stop-relations-simulates-all-words
---

"KMS" is O. Kharlampovich, A. Myasnikov, M. Sapir, *Algorithmically complex residually finite groups*, arXiv:1204.6506v5. A Minsky machine has finitely many glasses with coins and commands of three kinds, with numbers for the commands: put one coin in each of some glasses; if some glasses are nonempty, take one coin from each of them; if some glasses are empty, go on. Each command names the number of the next one. The number 0 means stop. A machine is *deterministic* if at most one command applies to each configuration. In the machine below each number has either one command of the first kind, or a pair "glass `g` is nonempty, take a coin" and "glass `g` is empty".

## 1. The machine

Let `e` be a program without input. By Minsky one can compute from `e` a deterministic machine `P_e` with two glasses `m, n` and command numbers `0, 1, ..., k` that, started at command 1 with empty glasses, stops if and only if `e` halts. Each command of `P_e` puts a coin in one glass, or tests one glass and takes a coin from it if there is one.

The machine `M_e` has five glasses `s, r, t, m, n` and these commands (`i = 1, ..., k`).

| at | if | do | go to |
|---|---|---|---|
| `A` | | put a coin in `s` | `B1` |
| `B1` | `r > 0` / `r = 0` | take one from `r` / nothing | `B1` / `B2` |
| `B2` | `t > 0` / `t = 0` | take one from `t` / nothing | `B2` / `B3` |
| `B3` | `m > 0` / `m = 0` | take one from `m` / nothing | `B3` / `B4` |
| `B4` | `n > 0` / `n = 0` | take one from `n` / nothing | `B4` / `C` |
| `C` | `s > 0` / `s = 0` | take one from `s` / nothing | `C'` / `D` |
| `C'` | | put a coin in `r` and one in `t` | `C` |
| `D` | `t > 0` / `t = 0` | take one from `t` / nothing | `D'` / `E_1` |
| `D'` | | put a coin in `s` | `D` |
| `E_i` | `r > 0` / `r = 0` | take one from `r` / nothing | `F_i` / `A` |
| `F_i` | as command `i` of `P_e` | as command `i` of `P_e` | `E_j` instead of `j`; stop if `j = 0` |

Let `C(s)` be the configuration at `C` with `s` coins in the glass `s` and all other glasses empty. The *size* of a configuration is the total number of coins.

**Lemma 1.** There is an absolute constant `c` with the following properties.

* (a) From every configuration of size `l` the machine `M_e` does one of the following within `c(l+1)` steps: it stops, or it reaches first some `C(s)` and then `C(s+1)`. In the second case, between `C(s)` and `C(s+1)` each of the five glasses has been tested and found empty.
* (b) If `e` halts, then `M_e` stops from every configuration. If `e` does not halt, then the run from `C(0)` never stops, and it passes through `C(0), C(1), C(2), ...`.

*Proof.* (a) No command leads back to an earlier line of the table except inside the loops `B1`, `B2`, `B3`, `B4`, `C C'`, `D D'`, the simulation `E F`, and the step from `E_i` to `A`. Each pass through a loop takes a coin from `r, t, m, n, s, t` or `r`, in this order, from a glass that is not filled in the same loop. So each loop ends after at most as many passes as this glass has coins, and in one round, from `A` to `A`, the number of coins grows at most by a constant factor and a constant. Hence, starting anywhere, after linearly many steps the machine has stopped or it has reached `A`, then emptied `r, t, m, n`, and so reached some `C(s)`, with `s` at most linear in `l`. From `C(s)` it finds `s` empty at `C`, `t` empty at `D`, and, unless it stops, `r` empty at some `E_i`; then it goes to `A` and finds `r, t, m, n` empty at `B1` to `B4`. At `D` all coins of `s` are back, and at `A` one is added. So it reaches `C(s+1)`.

(b) From `C(s)` the machine reaches `E_1` with `s` coins in `s` and in `r`, and `t, m, n` empty. Then it carries out `P_e` from its start for `s` steps, one coin of `r` for each step. If `P_e` stops within `s` steps, `M_e` stops; otherwise it reaches `C(s+1)`. So if `e` does not halt, the run from `C(0)` passes through all `C(s)`. If `e` halts, the run from every `C(s)` stops, and by (a) so does the run from every configuration. ∎

## 2. Words of the machine semigroup

Number the glasses `1, ..., 5`. The semigroup `S = S(M_e)` of KMS, Section 3.1, has generators `q_i` (one for each command number), `a_1, ..., a_5` (coins) and `A_1, ..., A_5` (markers), and a zero, with `q_0 = 0`. We need its elements

    V = q_i a_1^(l_1) ... a_5^(l_5) A_1^(al_1) ... A_5^(al_5),      al_j in {0,1}.

Call this a *q-word* of size `l_1 + ... + l_5`. It is a configuration in which some glasses may have no marker. A command that puts or takes coins applies to `V` as to a configuration. A command that tests whether glass `j` is empty applies to `V` only if `l_j = 0` and the marker `A_j` is present, since its relation is `q_i A_j = q_(i') A_j`. As `M_e` is deterministic, at most one command applies to `V`. This gives the *run* of `V`. It stops at a word with `q_0`, or it gets stuck, or it is infinite. The run of `V` is the run of the configuration with the same coins, up to the first moment at which a glass without marker is tested and found empty; there it gets stuck.

**(2.1)** *`V = 0` in `S` if and only if its run reaches a word with `q_0`. Two q-words that are not 0 are equal in `S` if and only if their runs meet.* Indeed, up to commutativity (letters with different numbers commute), each use of a command relation on a q-word is one step of the run, forward or backward. These relations change only letters next to `q` and never put a coin behind its own marker, so the relations `xy = 0` for forbidden pairs of letters never apply along such a chain. So `V` and `V'` are joined by a chain if and only if they lie in the same component of the graph with edges `V -> next(V)`. Every vertex has at most one next vertex, so this means that the runs meet. A word with `q_0` has no next vertex.

**Lemma 2.** Given the bit whether `e` halts, one can decide for q-words `V, V'` of size at most `l` whether `V = 0` and whether `V = V'` in `S`, by following their runs for at most `c(l+1)` steps.

*Proof.* The set of markers does not change along a run. So nonzero words with different sets of markers are different.

*All five markers are present.* If `e` halts, then `V = 0` by Lemma 1(b) and (2.1). If `e` does not halt, follow the run for `c(l+1)` steps. If it stops, `V = 0`. If not, it reaches some `C(s)` by Lemma 1(a), and `C(s)` lies on the run from `C(0)`. So `V` is equal to the word of `C(0)`, which is not 0. Hence all these `V` that are not 0 are equal to each other.

*A marker is missing.* By Lemma 1(a) the configuration with the same coins stops within `c(l+1)` steps, or it finds each glass empty within this time. So the run of `V` ends within `c(l+1)` steps: at a word with `q_0`, or stuck. By (2.1), `V = 0` in the first case, and two words that get stuck are equal if and only if they get stuck at the same word. In this case the bit is not needed. ∎

## 3. The group

Let `G_e = G_0(M_e)` be the KMS group for the prime 2 with the stop relations (`kms-group-with-stop-relations-simulates-all-words`). It is finitely presented, and its presentation can be computed from `e`. Generators: `x_u`, where `u` is a product of one letter `q_i` and some of `A_0, A_1, ..., A_5`, each at most once; the letters `A_0, ..., A_5`; and `a_j, a_j', ã_j, ã_j'` for `j = 1, ..., 5`. We write `g^h = h^(-1) g h`.

**The shape of the group.** Let `T` be the normal subgroup generated by the `x_u`, and `H` the subgroup generated by the other letters. If one puts all `x_u = 1`, the relations of `G_e` that contain an `x` disappear, and the others are relations between the generators of `H`. So `G_e` is the semidirect product of `T` and `H`, and `H` is presented by the relations of KMS without `x` (parts of G1, and G2, G3, G4). `T` is an elementary abelian 2-group, and `H` is metabelian (KMS, Lemmas 4.4 and 4.5). This gives part 1 of the theorem.

**(3.1) The word problem of `H` is polynomial.** The letters `a_j, a_j', ã_j, ã_j'` generate a free abelian group `Q` of rank 20. By KMS, Lemma 4.4 and its proof, `H` is the direct product of six groups, each of them a semidirect product of an elementary abelian 2-group with a free abelian group. For `j = 1, ..., 5` the factor is generated by `A_j, a_j, a_j'`. Its normal subgroup generated by `A_j` is the cyclic module over `F_2[X^(+-1), Y^(+-1)]` with the one relation `X^(-1) - 1 = Y^(-1)`, where `X, Y` are conjugation by `a_j, a_j'` (relation G3). This module is the ring `F_2[z, z^(-1), (z-1)^(-1)]`, with `z = X^(-1)`. The factor with `A_0` is in the same way built from the ring `F_2[z_j, z_j^(-1), (z_j - 1)^(-1) : j = 1, ..., 5]` (relation G4). These rings consist of rational functions. A word of length `n` gives an exponent vector in `Q` and in each ring a sum of at most `n` products of powers of `z_j` and `z_j - 1` with exponents of absolute value at most `n`. Multiply by `(z_j (z_j - 1))^n` for the variables that occur. One gets polynomials of degree at most `3n` in each of at most five variables, and checks whether they are 0.

**(3.2) The elements of `T`, and the action.** We write `T` additively. By part 3 of `kms-group-with-stop-relations-simulates-all-words`, `T` is generated by elements `x_(i,w)`. Here `i` is in `{1,2,3}^5`, and `w` is a q-word, with or without the letter `A_0` (written behind the letter `q`). For such a `w` let `w^i` be the q-word that one gets from `w` by erasing `A_0` and all markers `A_j` with `i_j != 1`. The relations are these.

* *Words without `A_0`.* `x_(i,w) = 0` if `w` contains `q_0`. All other `x_(i,w)` are different from 0 and from each other.
* *Words with `A_0`.* `x_(i,w) = 0` if and only if `w^i = 0` in `S`. If two of them are not 0, then `x_(i,w) = x_(i',w')` if and only if `i = i'`, the words `w, w'` contain the same markers, and `w^i = w'^i` in `S`.
* The different elements that are not 0 form a basis of `T` over `F_2`.

So a glass `j` counts as marked only if `A_j` is in `w` and `i_j = 1`. The generator `x_u` is `x_(i,u)` with `i = (1,1,1,1,1)`. By Step 1 of the proof of the same claim (KMS, Lemma 4.12), conjugation by a letter of `H` sends `x_(i,w)` to a sum of a bounded number of vectors `x_(i',w')`, where `w'` is `w`, or `w` with one additional letter `a_j` (`j = 1, ..., 5`) or `A_j` (`j = 0, ..., 5`), the coin always in front of its marker. The same holds for the inverses, as the formulas below show. Which vectors occur depends only on the letter, on `i`, and on the set of letters `A_0, ..., A_5` in `w`. So one can carry out the action on words, without knowing which words are equal in `S`. 

In detail, written additively for any prime: `a_j` and `a_j'` act trivially if `A_j` is in `w`, and `ã_j` and `ã_j'` act trivially if `A_0` is in `w` (relation G5 c). If `w` does not contain `A_j`, KMS give `x_(i,w)^(a_j)`, and `x_(i,w)^(a_j') = x_(i,w)^(a_j) - x_(i,w)`, and one computes the inverses:

| `i_j` | under `a_j^(-1)` | under `(a_j')^(-1)` |
|---|---|---|
| 1 | `x_(i+2e_j,w)` | `-x_(i+e_j,w)` |
| 2 | `x_(i,w) + x_(i+e_j,w)` | `x_(i-e_j,w) + x_(i,w) + x_(i+e_j,w) + x_(i,w a_j)` |
| 3 | `x_(i-2e_j,w) - x_(i-e_j,w) - 2 x_(i,w) - x_(i,w a_j)` | `-x_(i-e_j,w) - x_(i,w)` |

In the printed formula for `a_j^(-1)` and `i_j = 3` two factors are missing. If `w` does not contain `A_0`, the letters `ã_j, ã_j'` act by the same formulas as `a_j, a_j'`, also if `w = v A_j`; then the new word is `v a_j A_j`. This happens only for words without `A_0`, where different words count as different.

**(3.3) The word problem of `G_e` is polynomial.** Let `v = y_1 ... y_n` be a word in the generators. Read it from left to right and keep the product in the form `h t`, with `h` a word in the generators of `H`, and `t` a formal sum of vectors `x_(i,w)` with `w` a q-word, with or without `A_0`. A letter `y` of `H` changes `h t` to `(h y) t^y`, and a letter `x_u^(+-1)` adds the vector `x_u` to `t`. At each step the words `w` get at most one more letter. So all of them have size at most `n`, and for fixed `e` there are at most `O(n^5)` different ones; the number of glasses, 5, does not depend on `e`. This is KMS, Lemma 4.13. Now `v = 1` in `G_e` if and only if `h = 1` in `H` and `t = 0` in `T`. The first is (3.1). For the second put together the vectors that are equal in `T`, delete those that are 0, and check that all coefficients are 0 in `F_2`. For words without `A_0` this is a comparison of words. For words with `A_0` compare `i` and the sets of markers, and apply Lemma 2 to the q-words `w^i`, whose size is at most `n`. This needs linearly many steps of `M_e` for each word. The bit is needed only for `i = (1,1,1,1,1)` and words with all five markers.

All steps take polynomial time, with an exponent that does not depend on `e`. This proves part 2 of the theorem, with the two algorithms belonging to the two values of the bit.

**(3.4) The generator `w_e`.** Put

    w_e = x_u,      u = q_C A_0 A_1 A_2 A_3 A_4 A_5,

where `q_C` is the letter of the command `C`. It is central: it commutes with all letters of `H` by relation G5 c, and `T` is abelian. For `f` in `T` let `f * A_j = [f, A_j]`. By relation G5 a we have `w_e = x_(q_C A_0) * A_1 * A_2 * A_3 * A_4 * A_5`. So by part 2 of `kms-group-with-stop-relations-simulates-all-words`, `w_e = 1` in `G_e` if and only if `q_C A_1 A_2 A_3 A_4 A_5 = 0` in `S`. This is the word of `C(0)`. By (2.1) and Lemma 1(b) it is 0 if and only if `e` halts. This is part 3. ∎

## 4. The corollaries

**Corollary 1.** Let `U` be a countable group with solvable word problem: its elements are given by words in a finite or listed set of generators, and an algorithm decides which words are trivial. Suppose that `U` contains all groups `G_e` for which `e` does not halt. For a program `e` go through all maps from the finite set of generators of `G_e` to the words of `U`. For each map check whether all relators of `G_e` become trivial in `U`, and whether `w_e` becomes nontrivial.

* If `e` does not halt, such a map is found, since `G_e` embeds in `U` and `w_e != 1` in `G_e`.
* If `e` halts, there is no such map, since a map that respects the relators extends to a homomorphism of `G_e`, and `w_e = 1` in `G_e`.

So a program lists all programs that do not halt. This contradicts the unsolvability of the halting problem. A finitely presented simple group has solvable word problem (Kuznetsov), so it cannot contain all `G_e` either. If all `G_e` embedded in members of a decidable list (a sequence of groups with one algorithm for the word problem in all of them, given the index), search in all members of the list at the same time; this gives the same contradiction.

**Corollary 2.** By the recursion theorem there is a program `e`, computable from the algorithm for `U`, that computes the presentation of its own group `G_e`, carries out the search of the last paragraph for this group in `U`, and halts when it has found a map. If it halted, then `w_e = 1` in `G_e`, and there would be no such map. So `e` does not halt, and there is no such map. If `G_e` embedded in `U`, the embedding would be such a map. Hence `G_e` does not embed in `U`. Since we know that `e` does not halt, the second of the two algorithms is correct for `G_e`. For a simple group an algorithm for the word problem can be computed from a finite presentation (Kuznetsov: a word `v` is nontrivial if and only if adding the relation `v = 1` makes all generators trivial; simple groups are nontrivial by definition). ∎

**A host cannot be computed from the presentation alone.** Suppose a program computed from the presentation of each `G_e` a finite presentation of a simple group that contains `G_e`. By Kuznetsov's argument, which is uniform for simple groups, these simple groups would form a decidable list, against Corollary 1.

## History

The first version (02a1829d0) took from Lemma 4.14 of KMS that `x_(i,w)` depends only on `i` and on the element `w` of `S`. That is false if a glass `j` with `i_j != 1` is tested for zero, and the algorithms of (3.3) gave wrong answers for some words. A first review overlooked this. A second, independent referee found it and proposed the present form of (3.2) and (3.3). The same referee read the repaired version and found it correct. The theorem and the corollaries did not change.
