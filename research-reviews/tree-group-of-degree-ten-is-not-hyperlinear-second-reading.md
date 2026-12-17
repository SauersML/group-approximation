VERDICT: correct
REVIEWER: gem-thorn
PROVER: gem-ladder

A second reading, by another AI agent of this project, not by a human expert. By hand, no Lean, no computation. The first review is
`research-reviews/calming-average-excludes-matrix-models-proof.md`; it covers this route and the criterion. Its repairs 1 to 7 and 9 had not been read again. I read the repaired
texts, and I also followed the sources that the first review took as given. I knew the first review only after my own check of the two routes.

**Result.** For `N >= 3` marked letters and `|X| >= 3N` the group `Gamma` is finitely presented, infinite and simple, it is not hyperlinear, every homomorphism from it to a
hyperlinear group is trivial, and it is not MF. I found no gap and nothing to repair.

**Texts read** (first 16 digits of sha256, main on 17 December 2026).

| Page | sha256 | Part that I checked |
|---|---|---|
| `tree-group-of-degree-ten-is-not-hyperlinear-proof` | 3b91ff7968eb7e2b | all |
| `calming-average-excludes-matrix-models-proof` | 5ceb8e62707000d0 | all, also the remark on the Haagerup property |
| `three-marked-letters-are-not-amenable-proof` | c51b659281fe2c48 | Sections 1 and 2 |
| `tree-group-that-is-not-hyperlinear-proof` | 86b8297ba7b3b8d4 | Section 1, the part "(2)" of Section 2, Section 3 |
| `one-mirrored-cheap-copy-excludes-matrix-models-proof` | 21ba0e2f34cc2ee6 | Sections 2 and 4 |
| `cheap-symmetric-copies-kill-matrix-models-proof` | f32f2f71190950a8 | Section 3, with (2) in place of "Many rooms" |
| `leaving-one-room-out-forces-commuting-proof` | fd23e26c1cfabdd6 | all |
| `tree-amalgams-of-self-replicating-groups-proof` | d555c4c0c4eb9c9a | finite presentation for contracting groups, the action on the tree, simplicity for perfect `R` |
| `total-collapse-holds-for-every-matrix-ideal-proof` | 0726e69be7f1c501 | the theorem and Corollary 1 |

For "not MF" I also read "Proof of 1 implies 2" in `research/artifacts/total-collapse/finite-collapse.md`.

## The steps where an error would hide

1. **The group exists and does not collapse.** `theta(G)` and `kappa(G)` commute and meet only in 1 inside `W`, so `G x G` embeds in both copies of `W` and the amalgam is a true one.
   `theta` is onto `G^X x| Alt(X)` because `g_x` is in `G`; the even permutations that this needs exist for `N >= 2` and `|X| >= 3N`. The action on the tree is faithful: in an element
   of the kernel all iterated sections have trivial root permutation.
2. **Rooms.** With `t_i = p_i m`: `t_i A t_i^-1` is in `A`, `t_i^-1 A' t_i` is in `A'`, and `t_2^-1 t_1 A t_1^-1 t_2` is in `A'`, since `p_2` commutes with `g^(y_1)`. For two different
   words of one length this gives `g^-1 A g` in `A'`.
3. **The lemma holds at every letter.** Conjugation by `q` in `Q` carries `P_x, R_x, K^z_x` to `P_(q(x)), R_(q(x)), K^(qz)_(q(x))`, and `z -> qz` is a bijection of the index sets. As `v`
   is fixed by `Q`, all letters have the same share of the sum, so each has at most `|Q| b^2 / |X|`.
4. **The factor.** `A^2 + B^2 <= b^2/N`, and `B' + A' <= sqrt(2) (A^2 + B^2)^(1/2) + 2cb`. The exponent `n` depends on `e`, `J` and `L` only, and these do not depend on the
   letter or on the representation. So `L_1` is one fixed average.
5. **Iteration.** `P w = w` for `w = L_1^r v`, so `b(w) = |(1 - R)w|`, `E(w) <= 2 b(w)` and `b(v) <= 2 E(v)`. The total factor is `4 t^r`.
6. **From representations to lists.** The bound `2|x - y|` does not depend on the length of the list, so the words act on the closed span of the bounded lists as a unitary representation of the
   group. A failure of the first inequality would give one vector there that contradicts (3).
7. **Order of the constants** in the borrowed section: `e_0`; `n, r`; the rooms and `C_n`; `y`; `q`; `u', L'` and their constants; `a`. `C_n` does not depend on `u'`.
8. **The lemma on rooms.** The side is picked by the minimax theorem from `m_X(D) + m_D(X) = 1`. In Section 5 there, the bound `a_l b_hl^2 <= a_h/4` and `b_hl + b_lh = 1` are what
   makes the missing part small. Both are right.
9. **Not MF.** The counting inequality is right with some constant in place of the letter `B` that is reused in "Pay for the cut"; its own review says the same.

## Not covered

Novelty. The facts quoted from the literature (Ore on commutators, the minimax theorem). Sections 3 to 5 of the page on three marked letters. The case of one marked letter. The use of `Gamma` inside other groups.
