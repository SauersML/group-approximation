VERDICT: correct
REVIEWER: ref-patterns-5
PROVER: op-patterns

I tried to break the proof and did not succeed. The theorem and the corollary follow, given the cited results. There are two false sentences to repair. Neither harms the theorem: one is a slip in the window argument, the other is a number in the report on the test program.

## Corrections

**Real, but harmless for the proof**

1. *Section 4, Windows.* "With one walk through a box between any two consecutive arcs", and later "exactly one", is false. At the new stop `b_r` of the tour of `Q_M` the walk goes from one arc of `v_r` to the next and does not enter a box. The same happens at stops that were "forgotten". True is: **at most one**. This follows by the same induction, because every arc begins and ends in a block. The argument only needs "at most one": a piece with `2Λ + 2L` steps still contains a complete arc. If a forgotten stop is dropped, two arcs become one. That arc is still rich, and `Λ` still bounds its length.

2. *Claim page, Status.* "No point of them was visited more than 6 times" is false. With `PYTHONHASHSEED=0`, the run `fill_test.py 2 2 3` gives 7. In 45 runs at level 2 with this setting, 5 gave 7.
   - The program also stops with an error in some runs (5 of these 45). It has only 8 lower and 8 upper neighbours at each box, not 40, so sometimes no reserved block is left. This is no problem for the proof, but the page should say it.
   - The seed does not fix the run. The program goes through sets of tuples that contain strings, and Python orders these differently each time. Sort these lists, or fix `PYTHONHASHSEED`.
   - The page should say that the program does not run the detours into the boxes and does not test the windows.

**Small**

3. *Lemma 3.* "As before" hides one line: `b(Z) = |N(Z)| + |N(Y \ Z)| - |X|`, where `N` is the set of neighbouring blocks. This gives the inequality for `b`. It also gives `b(Z) = b(Y \ Z)`, so `|Z| <= |Y|/2` and `Z ∪ γZ` is not `Y`.
4. *Section 6, first item.* The group `R` is not transitive on the blocks. It has two orbits, lower and upper. So the old question on Hamiltonian paths in vertex-transitive graphs is related, but it is not exactly what is needed.
5. *Claim page, "Why it is true".* "Whenever the walk enters or leaves a block, it first walks through a whole neighbouring block" is not quite what is proved. Better: between two consecutive stops of a block, the walk goes through a whole block of the next smaller size inside it.
6. *Claim page, quasi-isometry.* For item 2, Theorem B needs decidable word problem for both groups. Please say "both".
7. *Credit.* The theorem of S. Win carries Lemma 4. It is credited in the proof, but should also be named under "What is whose". Open question (a) is the amenable case of Question 6.1 of Barbieri and Bitar. Please say so.

## What I checked

- **Lemma 1.** Correct. The index depends only on the length of `B` and grows with it, so the larger of the two values of `g` (below, above) works for all intervals. The step from `t F t^(-1)` inside `F` to equality uses only that `F` is finite.
- **Blocks and boxes.** The partition of `Q_m`, the `2|R|` edges, the multiplicities `λ_1`, `λ_2`, the stabilizers and the connectedness are right.
- **Lemma 2.** Both cases are right. The sums over the `κ/λ` boxes at `x` give at least `κ`. The union does not contain all blocks, since `|D| <= |X|/2`.
- **Lemma 3.** Right, with the line in correction 3.
- **Lemma 4.** The theorem of Win is quoted in a weaker form than the one in later papers. Those allow `(k-2)|S| + 2` components for every `S`. So the use is safe. The numbers 20, 40 and `2|S|` fit.
- **Proposition 5.** The induction closes with the same constants.
  - At most `5 + 15 = 20` blocks are reserved. Each box has at least 40 neighbours of each type, so the choices exist, also for the `x_l`.
  - Blocks of the tree have between 1 and `4 + 1 = 5` ports.
  - The graph of blocks and passages is a tree: each new passage adds as many edges as vertices.
  - Inner and outer rows are used correctly. For `m = 1` they are the same row, and nothing breaks.
  - Old and new stops alternate, also when the walk goes through `x_l` into another `β`, or back into the same one.
  - Every arc contains the full tour of `u_r` or `u'_r`.
- **Number of visits.** 21 for elements of 0-blocks and `20|P_B|` for boxes, before detours. Each stop of a 0-block is used for leaving at one level at most, so the levels do not add up. Each element is the start of at most one detour. So the bound holds for all levels at once.
- **Windows and repetitions.** Right with correction 1. The number `m_0(2Λ + 2L + 2)` is enough. The piece contains all visits to the block `u`, its boxes included, so all `m_0` copies are there. The case `r + 2 >= M` is fine.
- **Use of Barbieri and Bitar.** Definitions 1.1, 1.2, 2.33, 3.1, 3.10, Lemma 3.6 with its constants, Propositions 3.3 and 3.14, Corollary 2.27 and Theorem B say what is claimed. Question 6.4 is quoted correctly, and `F_2 x Z` is their candidate. Only version 1 is listed, dated 26 November 2026.
- **Computable `f`.** Right. The sizes `|P_(J_m)|` can be computed from the word problem, and the constants only have to exist.
- **Corollary.** Theorem 1 of Li and GPT-6.2 Astra says that every nonempty subshift of finite type has a configuration that factors through a finite quotient. Their Proposition 5 and its proof give the map onto `Z`, the locally finite kernel, and "not virtually free". So the kernel is infinite, and the group is not virtually cyclic. Their domino problem allows forbidden tuples along any words, so the three-colour argument for the word problem works directly. A configuration that factors through a finite quotient has a finite orbit, so Corollary 2.27 applies. The dates of the draft are right.
- **Credit.** Fair, apart from correction 7.

## Own computations (a few seconds each)

- *Lemmas 2 and 3* on eight small graphs with lamp groups, some with overlapping `A_j`. The smallest edge cut between two blocks was exactly `κ` each time. The smallest set of blocks that separates two blocks was never below the number of neighbours of a box.
- *Detours and windows*, added to the author's tours at levels 1 and 2, in four runs. All elements were covered, also those in boxes (106496 of 106496 at level 2). All steps were legal. The largest number of visits was 11 at level 1 and 14 at level 2. At level 2 the longest wait for a complete 0-block with all its visits was 1629 steps. This is about 10 times `|Q_1| = 160`, as the proof predicts.

## Search queries used

- "space-filling subshift action on lamplighter group, space-filling groups Barbieri Bitar computably finitary"
- "locally finite by cyclic groups Cayley graph Hamiltonian path covering every ball lamplighter group space-filling path"
- one query for the exact statement of the theorem of Win

No earlier answer was found.

## What I did not check

- The proofs in the paper of Li and GPT-6.2 Astra. I read its statements and the outline of the proof of Proposition 5 through a web reader, not the full source line by line.
- The full text of Win's paper. I know the statement only from later papers that cite it.
- The proofs in the paper of Barbieri and Bitar, except those of Lemma 3.6 and of Propositions 3.3 and 3.14, which I read.
- The picture.
