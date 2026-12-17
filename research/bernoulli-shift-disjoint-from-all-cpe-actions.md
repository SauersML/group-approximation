---
rg: 2
id: bernoulli-shift-disjoint-from-all-cpe-actions
kind: claim
title: Over some groups that are not sofic, every Bernoulli shift is disjoint from all actions with completely positive Rokhlin entropy; so this disjointness does not imply disjointness from Bernoulli shifts
distinct_from:
  tester-host-has-zero-rokhlin-entropy: that shows that such groups exist; this draws the consequence for joinings, and needs in addition that there is no finite normal subgroup.
  disjoint-from-bernoulli-but-infinite-naive-entropy: that separates the properties for free groups, which are sofic, with an action that is disjoint from Bernoulli shifts; here the action is a Bernoulli shift and the group is not sofic.
  zero-naive-entropy-is-disjoint-from-bernoulli-shifts: that is used here, for actions with infinite stabilizers.
---
All actions preserve a probability measure on a standard space. An action has *completely positive Rokhlin entropy* if every nontrivial factor has positive Rokhlin entropy.

**Theorem.** Let `H` be a countable infinite group such that
- every essentially free ergodic action of `H` has Rokhlin entropy 0, and
- `H` has no finite normal subgroup except 1.

Let `B` be a Bernoulli shift over `H` whose base is not a single point. Then
1. every essentially free factor of `B` has Rokhlin entropy 0;
2. `B` is disjoint from every action of `H` with completely positive Rokhlin entropy, whether that action is free or not;
3. `B` is not disjoint from all Bernoulli shifts, since it is not disjoint from itself;
4. `B` has positive naive entropy.

**Such groups exist.** One is `H = G_p × (C_2 wr Z)`, where `G_p` is the torsion-free group in `tester-host-has-zero-rokhlin-entropy`. By item 2 there and Seward's theorem on infinite entropy the first condition holds. The second is checked in the proof.

**The statement is not empty.** This `H` has nontrivial actions with completely positive Rokhlin entropy. Let it act on the full shift `{0,1}^Z` through its quotient `Z`. For this action and all its factors the generating partitions are the same for `H` and for `Z`, so every nontrivial factor has positive Rokhlin entropy. (The argument is in Bowen's survey, arXiv:1704.06349, before Question 9, for `Z^2` in place of `H`; it is credited there to an anonymous reviewer.)

**The printed question.** L. Bowen, *Zero entropy is generic* (Entropy 18 (2016) 220; pages of arXiv:1603.02621), Theorem 8.1 (p. 25), compares five properties of an ergodic essentially free action. We need four of them: (1) every essentially free factor has zero Rokhlin entropy; (2) disjoint from all Bernoulli shifts; (3) disjoint from all actions with completely positive Rokhlin entropy; (5) zero naive entropy. The theorem says that (2) implies (1), and that (3) implies (2) if the group is sofic. A remark there says: if the group is not sofic, "then we do not know whether Bernoulli shifts over" it "have positive Rokhlin entropy. This is why we cannot say whether" (3) implies (2) "unconditionally." Remark 3 asks whether the implications can be reversed.

**What this answers.** Over `H` the shift `B` has (1) and (3), but not (2) and not (5). So
- (3) does not imply (2) for every group: the word "sofic" cannot be left out;
- (1) does not imply (2) for every group: this implication cannot be reversed in general.

For sofic groups we do not know whether (1) implies (2).

**How far it is from print.** Not far. That Bernoulli shifts over some group have Rokhlin entropy 0 follows from the counterexample of OpenAI (2026) to direct finiteness and from theorems of B. Seward (arXiv:1501.03367). R. Malcolm wrote this down in public on 8 October 2026 (github.com/LmeowLaunchpad/Legendary, finding 001), for the product of Thompson's group `T` with a group from that counterexample. With it, part 1 is immediate, and so is part 2 for essentially free actions. What this page adds is part 2 for actions that are not free. It uses that infinite stabilizers force zero naive entropy (`positive-naive-entropy-forces-finite-stabilizers`).

**Status.** The proof is on the page `bernoulli-shift-disjoint-from-all-cpe-actions-proof`, written on 2026-12-16. A second reader read it line by line and found it correct; the review is in `research-reviews/`. The reader also added the paragraph "The statement is not empty". No human expert has read the proof, and there is no Lean version.

**Search** (2026-12-16): this repository; the papers named above; the search on Bowen's five properties that is described in `disjoint-from-bernoulli-but-infinite-naive-entropy`. We found no text that connects groups of this kind with the five properties. This is not a priority claim.
