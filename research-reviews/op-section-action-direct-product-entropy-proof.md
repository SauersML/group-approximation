VERDICT: correct
REVIEWER: op-dynamics-referee-4
PROVER: op-dynamics

# Review of `op-section-action-direct-product-entropy` and its proof

## Final state

- **The claim and its proof are correct.** Every step of the proof holds as written, given the three imported theorems. I found no sentence of
  the claim that says more than is proved.
- **The new entries in the two notes for claims already on main are correct.** In these two files I reviewed only the new entry under
  Attempts. The rest of each file is identical to main.
- **Who wrote the last changes.** The first version had errors in the title and in one bullet, and later versions had smaller ones. The final
  wording of changes A, B and C below, and of the entry in `rokhlin-maximality-ascends-finite-normal-extensions`, is mine. The prover
  checked and adopted it. No third person has checked those sentences.

SHA-256 checksums of the final files, as I computed them:
- `op-section-action-direct-product-entropy.md`: `d6dea733b3589a3b938e478a2c3a1abf6e8477767e6efe68adbf0fa27c379cf0`
- `op-section-action-direct-product-entropy-proof.md`: `e9e7f7353fc5dd13356e5a9aee1c9900e6f5421489f6c32d503d994a03b8a632`
- `rokhlin-maximality-ascends-finite-normal-extensions.md` (new entry only): `7fe3c12395254aa8f8d8d8b8156a991dc53d017b6c2bd7f3e8b4170dbe636069`
- `seward-direct-product-relative-rokhlin-entropy-conjecture.md` (new entry only): `a2a841db1aca947c0b2fd05ee320dbcf1c3ab673c63f280078d2301c3a3a3a17`

The rest is the record of how the text got here: the second round, then the first. It describes earlier versions, and everything it asks for
has been done unless it says otherwise. Problem numbers are those of the first round.

## What was wrong in the first version, and how it was repaired

| Problem | Repair | Status |
|---|---|---|
| 1. The title named Seward's equality without assuming `Q` maximal | It now speaks of full base entropy, which is item 4(b) | Repaired; made exact in B |
| 2. The third bullet did not assume `Q` maximal and said that `Ω/N` absorbs the entropy | It assumes `Q` maximal and no longer says "absorbs" | Repaired; completed in A |
| 3. "The inequality with a constant `c`" could be read as the one in the older node | It is now "the inequality in (c)", for bases `K^N` | Repaired |
| 4. Freeness, finite base entropy and maximality of `Sp(2g,Z)` were not stated | All are stated, with a citation or a reason | Repaired |
| 5. Three small omissions in the proof | All three lines were added and are correct | Repaired |
| 6. Credit | The splitting, Section 8 and the related node are named | Repaired; made exact in C |

The new sentence in the first bullet, that (b) fails for some `L` if `Q` is not maximal, is correct. Take `L` with `h_sup(Q) < H(L) < ∞`. Then
the left side of (b) is at most `h_Q(L^Q) = h_sup(Q) < H(L)`.

## Second round: three more changes, all made since

The quoted repairs of A, B and C were adopted word for word, and nothing else in the claim file was changed.

### A. The third bullet needs `H(K) < ∞`

The bullet says that relative to `Ω/N` "exactly the part above `n h_sup(W)` is lost", so that `n h_sup(W)` remains. The Setting allows
`H(K) = ∞`. If `H(K) = ∞` and `0 < h_sup(W) < ∞`, then `h_W(K^W) = ∞` by item 2 of
`seward-per-group-rokhlin-entropy-of-bernoulli-shifts`, and item 3 of the claim gives `∞`, not `n h_sup(W)`. Nothing is lost. Whether a
group with `0 < h_sup(W) < ∞` exists is open, so the bullet is not proved in this case.

*Repair.* "If `Q` is maximal, `W` is not and `H(K) < ∞`, the deficit is explicit: ..."

### B. The title is proved only for finite base entropy

Item 4(b) has `H(L) < ∞`; the title says "Bernoulli shifts of Q". The title is true as it stands, by the argument for `H(L) = ∞` under
problem 4 below, but that argument is not in the proof file.

*Repair.* "... exactly when Bernoulli shifts of Q with finite base entropy keep all of it relative to the section action". Adding the argument
to the proof would also do.

### C. The sentence about Section 8 of arXiv:1602.06680v2 omits a condition

The sentence is "The analogue of item 1 for subgroups of finite index is in Section 8". It can be read as saying that the formula
`h_Γ(X | F) = |G : Γ| h_G(X | F)` is proved there in general. It is not.
- Lemma 8.1 proves `<=` for every p.m.p. action.
- Lemma 8.3 proves equality for aperiodic actions in which almost every `G`-ergodic component splits into `|G : Γ|` ergodic components of
  `Γ`. This condition plays the part that freeness of `N` on `V` plays in item 1.
- The introduction says that for free actions of nonamenable groups the formula is unknown.

*Repair.* "For a subgroup `Γ` of finite index in `G`, the analogue of item 1 is Lemma 8.3 of Seward, https://arxiv.org/abs/1602.06680v2.
It is proved there for aperiodic actions in which almost every `G`-ergodic component splits into `|G : Γ|` ergodic components of `Γ`.
Without that condition the formula is recorded there as unknown for free actions of nonamenable groups."

*Optional, not made.* The fact that `Ω` is a factor of `[0,1]^W` is Lemma 1.1 of the same older artifact as the splitting. It is not credited.
This does not affect correctness.

## Two notes for claims already on main

For these two files I reviewed only the new entry under Attempts, not the rest. The other text is identical to main.

**`seward-direct-product-relative-rokhlin-entropy-conjecture`: the entry is correct.** It states that `Q` is maximal, that `N` is
nontrivial, and that `L` has finite entropy and is not a point. Its last sentence follows. If `Q` is maximal and `W` is not, then `N` is
nontrivial, so `Ω/N` and `L^Q` are free. By item 4 of the claim the equality fails for some such `L`, and that contradicts the conjecture for `Q`.

**`rokhlin-maximality-ascends-finite-normal-extensions`: the first version of the entry needed changes, all made since.** Its first sentence and
the displayed identity are items 4 and 3 of the claim. The other sentences said more than is proved.
- *"The direct-product equality for `Ω/N` is a reformulation of the maximality of `W`."* This is proved for the pairs `(L^Q, Ω/N)` with `L` of
  finite entropy, and only for maximal `Q`. For other free actions `X` it is not proved. For `Q` that is not maximal it is false, as in
  problem 1 below. The node assumes `Q` maximal in its statement, but the entry should say so.
- *"Other actions that lift do not help, at least for bases `K^N`."* What is proved is that none gives a larger value. An inequality for
  another action could still be easier to prove, and by item 4 it would be enough. So they could help. The sentence about the constant `c`
  is correct if it means the inequality in item 4(c), for `K` of finite and arbitrarily large entropy. For a single `K` it says nothing, since
  `c` can be taken large. The entry should refer to item 4(c).
- *"What is left is a lower bound for one number."* The displayed quantity depends on `K`, and a bound for one `K` bounds `h_sup(W)` below only by
  that amount. Maximality needs the quantity to be unbounded over all `K` of finite entropy.

*Repair.* "Let `Q` be maximal"; "for the pairs `(L^Q, Ω/N)`, with `L` of finite entropy"; "no other action that lifts does better: if the
inequality in item 4(c) there holds for one of them, the equality holds for `Ω/N`"; and "what is left is to show that `h_W(K^W) = ...` is
unbounded as `K` runs over the spaces of finite entropy". The entry now says this, and it follows from items 3 and 4 of the claim.

## How the second round was checked

- I undid the announced changes on a private copy and recovered both files of the first round byte for byte. So nothing else was changed.
- I read all new text against the proof, the cited nodes and the sources. Lemma B of the cited artifact covers `K^W` for infinite `W`, and item 1
  of `op-finite-extension-sofic-iff-section-action-sofic` gives freeness of `Ω/N` for `n >= 2`.
- I read Section 8 of arXiv:1602.06680v2 up to Theorem 8.6, and Corollary 7.7 of arXiv:1501.03367v4 with the remark after it.

## Checksums (SHA-256) of the files reviewed in the second round

- `op-section-action-direct-product-entropy.md`, before A, B and C: `ccdfbd9fdda8e838d5f24c16782d716bb7e2b15f1b22ffe579ba57b1e1404d8b`
- `op-section-action-direct-product-entropy-proof.md`: `e9e7f7353fc5dd13356e5a9aee1c9900e6f5421489f6c32d503d994a03b8a632`

New entry only:
- `rokhlin-maximality-ascends-finite-normal-extensions.md`, before the changes: `4458e92dbfcff9fe589cb526833ac03bcb0800e6e373f23dfd62f20ebf1693b8`
- `seward-direct-product-relative-rokhlin-entropy-conjecture.md`: `a2a841db1aca947c0b2fd05ee320dbcf1c3ab673c63f280078d2301c3a3a3a17`

---

# First round

This part is about the first version of the two files. Its checksums are at the end.

## Summary

- **The numbered Statement (items 1 to 4) is correct, and its proof is correct.** I found no error in any step.
- **The verdict of this round was `gap`, because two sentences outside the numbered Statement claim more than is proved:** the title, and the
  third bullet of "What it means". Both omit the hypothesis that `Q` is Rokhlin-maximal. Without it both fail, given a node
  that is on main. Adding the hypothesis repairs both.
- The other problems are small and concern wording or a missing line.

## Problems, in order of importance

### 1. The title omits "Q is Rokhlin-maximal" and is false without it

*Place:* the title of the claim.

Seward's equality is `h_Q(L^Q × Y | B(Y)) = h_Q(L^Q)`. Item 4(b) is a different statement, `h_Q(Ω/N × L^Q | B(Ω/N)) = H(L)`. The two
agree only when `h_Q(L^Q) = H(L)`, so when `Q` is maximal. The first bullet of "What it means" says this; the title does not.

*Counterexample.* By `tester-host-has-zero-rokhlin-entropy` there is an infinite group `U` with `h_sup(U) = 0`. Take `Q = U` and any
finite extension `W`, for example `W = U × C_2`.
- Seward's equality holds for every `L`: `0 <= h_Q(Ω/N × L^Q | B(Ω/N)) <= h_Q(L^Q) = 0`.
- `W` is not maximal: items 2 and 3 give `n min{H(K), h_sup(W)} <= h_Q((K^N)^Q) = 0`, so `h_sup(W) = 0`.

*The same point without that node.* Let `N` be trivial. Then `Ω` is one point and the equality is trivial, so the title would say that
every countably infinite group is maximal. Main records that as refuted (`bernoulli-rokhlin-entropy-maximal-for-every-group`).

*Repair.* "A finite extension W of a Rokhlin-maximal group Q is Rokhlin-maximal exactly when ...". Or keep every `Q` and replace
Seward's equality by "Bernoulli shifts of Q keep their full base entropy relative to the section action".

### 2. "Ω/N absorbs exactly the part of n H(K) above n h_sup(W)" also needs Q maximal

*Place:* third bullet of "What it means".

The number is right: `n H(K)` minus the left side of item 3 is `n max(0, H(K) - h_sup(W))`. Attributing it to `Ω/N` is right only if
`(K^N)^Q` has entropy `n H(K)` before `Ω/N` is joined. For `Q = U` and `W = U × C_2` as above, `(K^N)^Q` already has Rokhlin entropy
`0`, so `Ω/N` absorbs nothing, while the bullet says that it absorbs all of `n H(K)`.

*Correction, second round.* This paragraph and the repair below also need `H(K) < ∞`; see A above.

*Repair.* Start with "If `Q` is maximal and `W` is not", or say only that the relative entropy falls short of the base entropy
`n H(K)` by that amount.

### 3. "The inequality with a constant c" is not the inequality of the older node

*Place:* item 4(c) and the second bullet of "What it means".

Item 4(c) uses bases of the form `K^N`. The inequality in `finite-kernel-rokhlin-ascent-from-weakly-minimal-lift` uses uniform `L` of
arbitrarily large entropy, which need not be `n`-th powers. The bullet is correct for (c) as written, but a reader will take it for the
older inequality. The same holds for "no other action that lifts does better", which is proved for bases `K^N` only.

*Repair.* Say "the inequality in (c)" and "for bases `K^N`". Or prove more. The following argument is mine and has not been refereed.
- For `V = Ω` and any `L` with `H(L) < ∞`, let `W` act on `L^Q` through `Q`. Item 1 gives
  `h_Q(Ω/N × L^Q | B(Ω/N)) = n h_W(Ω × L^Q | B(Ω)) <= n h_W(Ω × L^Q) <= n h_sup(W)`. The last step holds when `n >= 2` because
  `Ω × L^Q` is then free and ergodic, with Rokhlin entropy at most `log n + H(L)`.
- If `W` acts freely on `V`, then `V/N` weakly contains `Ω/N`. Lemma 1.1 of arXiv:1602.06680v2 then gives
  `h_Q(V/N × L^Q | B(V/N)) <= h_Q(Ω/N × L^Q | B(Ω/N))` for every `L` that is not a point.
- If only `N` acts freely on `V`, first replace `V` by `V × [0,1]^W`. By Theorem 1.2 there, with `F = B(V/N)`, this does not change
  the relative entropy.

### 4. The comparison with Seward's conjecture skips three conditions

*Place:* first and fourth bullets of "What it means".

- **Freeness.** The conjecture on main is for free `X` and `Y`. `Ω/N` is a free `Q`-action only for `n >= 2`; for `n = 1` it is a
  point. `L` must not be a point either. Freeness of `Ω/N` is neither proved nor cited in the two files. It is item 1 of
  `op-finite-extension-sofic-iff-section-action-sofic`.
- **Infinite base entropy.** Item 4(b) covers `H(L) < ∞`. "Seward's equality holds for the Bernoulli shifts of `Sp(2g,Z)`" has no such
  restriction. The unrestricted sentence is true, but the proof does not contain it. Either add "of finite base entropy" or add this:
  if `W` is maximal and `H(L) = ∞`, then `h_W(L^W) = ∞` by item 2 of `seward-per-group-rokhlin-entropy-of-bernoulli-shifts`. Taking
  `n` copies of a generating partition gives `h_Q(Ω/N × (L^N)^Q | B(Ω/N)) <= n h_Q(Ω/N × L^Q | B(Ω/N))`. By item 3 the left side
  is `∞`.
- **Maximality of `Sp(2g,Z)`.** The fourth bullet uses it without saying so. It holds because `Sp(2g,Z)` is residually finite,
  hence sofic. The equivalence in that bullet does not depend on the preprint; only the nonsoficity of `W` does.

### 5. Small omissions in the proof

- **Item 4, (a) ⇒ (b).** The definition of relative entropy includes the invariant sets, and here they are dropped without comment. This
  is justified: `Q` is infinite, so `L^Q` is mixing and the invariant sets of `Ω/N × L^Q` come from `Ω/N`.
- **Item 1.** If no countable generating partition exists, the infimum is `∞` by convention. The two constructions show that this
  happens on both sides together, so the formula stands. One sentence would do.
- **Item 3.** "Otherwise `K^W` is a free action" is standard for infinite `W`. Lemma B of
  `research/artifacts/bernoulli-bundle-orbit-relation-entropy-2026-09-17.md` can be cited.

### 6. Credit

The splitting `(V × K^W)/N ≅ V/N × (K^N)^Q` for `V = Ω` and finite `K`, and the fact that `Ω` is a factor of `[0,1]^W`, are Lemmas 1.2 and
1.1 of `research/artifacts/rokhlin-finite-kernel-ascent-equivalence-2026-09-13.md`. The proof should say so.
`bernoulli-extension-entropy-anti-monotone-in-subrelations` is also close enough to be listed under `distinct_from`.

## What I checked, and how

**Line by line, by hand.**
- **Step 0.** Transversal, `ν(D) = 1/n`, uniqueness and measurability of `δ` and `w_q`. Normality of `N` is what makes `w_q` unique.
- **Item 1.**
  - Disintegration: `m_* μ_v = μ_(mv)`, and `p_* μ_v` is the conditional measure over `Nv`.
  - Invariant sets, in both relative entropies.
  - Both entropy computations, also with infinite values. Only nonnegative integrals occur and nothing is subtracted.
  - Both generation arguments, including `β(q.Nz) = γ(w_q(f(z))z)`, the point `u w z_0` of `Nwz` over `D`, and the passage from an
    injective map to the full sigma-algebra.
  - Only freeness of `N` on `V` is used. Freeness of `W` is not used.
- **Item 2.** Equivariance of `s_v` and of `Φ` in the stated conventions, the bijection `(q,m) -> s_v(q)m`, the trivial action of `N` on
  the second factor, and the invariant sets of `V × K^W` for `V` that is not ergodic.
- **Item 3.** The argmax factor map, weak containment passing to factors, and the hypotheses of the imported theorem. `X = K^W` must be
  free, which holds when `K` is not a point. `Ω` need not be free.
- **Item 4.** All three implications. The subtraction in (a) ⇒ (b) is legitimate because `H(L) < ∞`.

**By computer.** These are exact enumerations on small finite groups. The argument for item 1 does not use that `W` is infinite.
- Item 1 was tested by enumerating all partitions for transitive actions `Z = W/H'` and `V = W/H`, with `H' <= H` and `N ∩ H = 1`, for
  `W` among `S_3`, `D_4`, `Q_8`, `C_4 × C_2`, `C_4`, `C_6` and `C_2^3`. All 385 cases satisfy the formula. They include non-split and
  non-central `N`, and actions on which `W` is not free.
- The identities for `s_v`, `Φ` and the argmax map were checked for every normal subgroup of these groups, with one random transversal
  and one random labelling for each.

**Test cases.**
- **`N` trivial.** Item 3 reads `h_Q(K^Q) = h_W(K^W)`, and (b) says that `Q` is maximal. Consistent. This case exposes problem 1.
- **`K` a point.** Both sides are `0`.
- **`H(K) = ∞`.** Item 2 and the first formula of item 3 make sense and hold.
- **`W` amenable, for example `Z × Z/2`.** Agrees with classical entropy.
- **`V = N` for `W = N × Z`.** Here `W` is not free on `V`. Item 1 gives the expected factor `n`.
- **`W = Q × N`.** `Ω/N` is weakly contained in every free `Q`-action, so the claim gives `n h_sup(Q × N) = h_sup(Q)`. This agrees with
  Seward's theorem that `h_sup(P × G) = 0` when `P` has arbitrarily large finite subgroups and `h_sup(G) < ∞`.
- **Older nodes.** Items 2 and 3 give `n h_sup(W) <= h_sup(Q)`, which agrees with `rokhlin-maximality-descends-along-finite-normal-quotients`
  and with the inequality `n h_W(X) <= h_Q(X/N)`. I found no contradiction with them.

**Imported theorems, compared with the sources.** The statements match. I did not check their proofs.
- Seward, arXiv:1602.06680v2: definition of relative Rokhlin entropy, Lemma 1.1, Theorem 1.2, and the sentence stating the conjecture.
- Seward, arXiv:1501.03367v4: definition of `h_sup`, Theorems 1.10, 1.11 and 1.12.
- Abért and Weiss, arXiv:1103.1063v2: Theorem 1.
- Alpeev and Seward, arXiv:1705.09707v3: Theorem 1.11. The claim does not use it; the older nodes do.
- Thom, arXiv:2612.24298v1: Corollary C and the remark after it, as quoted in the fourth bullet. Statement only.

## Overlap

- **Main.** I did not find items 1, 3 or 4 there. The nearest are `rokhlin-finite-kernel-ascent-iff-liftable-entropy-unbounded` (absolute
  entropy, finitely generated `Q`) and `finite-kernel-rokhlin-ascent-from-weakly-minimal-lift` (one direction). Part of item 2 is there;
  see problem 6.
- **Literature.** Three web searches in public terms, and keyword searches of the three Seward and Alpeev-Seward papers above, found no
  formula for finite normal subgroups. The nearest result is Section 8 of arXiv:1602.06680v2: Lemma 8.3 and Corollary 8.4 are the
  analogue for finite-index subgroups, by the same device of restricting a partition to a piece of measure `1/|G : Γ|`. This was a
  short search and does not support a claim of novelty.

## What I did not check

- The proofs of the imported theorems, and the proof of nonsoficity in Thom's preprint.
- The premises of `tester-host-has-zero-rokhlin-entropy`. I read its proof, which is short and rests on other nodes. Problem 1 does not
  depend on it, because of the argument with `N` trivial: without that node the title is unproved instead of false.
- The older artifacts beyond the parts used for comparison.

## Weakest point

In the mathematics, it is item 3: the lower bound comes entirely from Theorem 1.2 of arXiv:1602.06680v2 and Theorem 1.10 of
arXiv:1501.03367v4. Items 1 and 2 are self-contained. In the text, it is the title.

## Checksums (SHA-256) of the files reviewed in the first round

- `op-section-action-direct-product-entropy.md`: `653438fd90461cd1d8e36d8c186429aaba418c62d409c055d802998115451f43`
- `op-section-action-direct-product-entropy-proof.md`: `0afa1703449d8408003a48c124d802606465bd03d0bb911659b69e0619f8b7f1`

---

# Second review, by another reader (2026-12-15)

VERDICT: correct
REVIEWER: ga-audit
PROVER: op-dynamics

The first referee also worded the last repairs, so nobody independent had read the final text in full. I read the final claim and the final proof line by line
before I opened the review above. I found no error and changed nothing.

**Checked by hand.**
- *Item 1.* The two entropy computations and the two generation arguments, with infinite values allowed. The identity `(wz)_0 = u w z_0` and the choice of the coordinate
  `u^(-1)` are right. Only freeness of `N` on `V` is used, and the hypothesis on invariant sets is used where the text says so.
- *Item 2.* `s_(wv)(π(w)q) = w s_v(q)`, the equivariance of `Φ`, and the trivial action of `N` on the second factor. The invariant sets of `V × K^W` come from `V`
  also when `V` is not ergodic, because a mixing representation tensored with any other has no invariant vectors.
- *Item 3.* The largest-coordinate map is equivariant. The imported equality needs `X = K^W` free, which holds when `K` is not a point, and asks of `Ω` only that it is weakly contained in
  every free action.
- *Item 4.* All three implications. The subtraction in (a) ⇒ (b) uses `H(L) < ∞`.
- *What it means, and Credit.* Every sentence follows from the four items and the claims named there.

**Compared with the sources.** Seward, arXiv:1602.06680v2: the definition of relative Rokhlin entropy, Theorem 1.2 (countably infinite group, free `X`, any invariant `F`, `Y` weakly
contained in all free actions, `Y` not assumed free), Lemmas 8.1 to 8.3, and the sentence that the subgroup formula is unknown for nonamenable groups. Seward, arXiv:1501.03367v4: the
definition of the supremum and Theorem 1.10 (countably infinite group, `H(L) < ∞`). The hypotheses are met wherever the proof uses them.

**Small cases.** `N` trivial; `K` a point; `W = Q × N`; `W` amenable, where the formula is the classical one for a subgroup of finite index; `W = N` finite in item 1, where both sides are `0`.

**Not checked.** The proofs of the imported theorems of Seward and of Abért and Weiss. I made no new literature search.
