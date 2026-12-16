---
rg: 2
id: haagerup-groups-without-broken-laws-are-sofic
kind: claim
root: true
title: "A finitely generated group with the Haagerup property, whose group rings over F_p are stably finite for every prime p, is sofic"
distinct_from:
  groups-with-the-haagerup-property-are-sofic: "That is the stronger statement without the condition on group rings."
  nonhyperlinear-group-without-one-way-machine: "That is about matrices, and it states that a further reason exists. This is about permutations, and it states that there is none in this class."
artifacts:
  - notes/new-branches/only-two-reasons.md
---

**OPEN.** Main question of programme G, "why can a group not be imitated by finite things?". It is Conjecture G in the note. There is no strong evidence for it, and a counterexample would be as interesting as a proof.

**In plain words.** Is there a fourth reason why a group cannot be imitated by permutations of finite sets, besides the three we know: copying too cheaply, being too rigid, and dimensions that do not add up?

**What an answer makes possible.** If the conjecture is true, every group with the Haagerup property has finite models as soon as one algebraic condition on its group rings holds. A counterexample is a fourth reason, and so a new way to find groups without finite models.

**Exact statement.** Let `G` be a finitely generated group such that

- (a) `G` has the Haagerup property;
- (b) for every prime `p`, all square matrices `A`, `B` over `F_p[G]` with `AB = 1` satisfy `BA = 1`.

Then `G` is sofic.

**The three known reasons.**
- *Copying too cheaply:* `one-mirrored-cheap-copy-excludes-matrix-models`, for example Brin's group 2V. Excluded by (a): by part 2 of `haagerup-groups-pay-sqrt-n-for-copies`, no subgroup of a group with the Haagerup property satisfies the three conditions of that theorem.
- *Being too rigid:* a subgroup whose almost-actions fall into expanding pieces, together with a group that commutes with it (`openai-expander-matching-criterion`). In all known cases an infinite subgroup with property (T) does this, and (a) excludes such subgroups.
- *Dimensions that do not add up:* for example `ab = 1` and `ba` different from 1 in a group ring over a finite field (`direct-finiteness-fails-in-every-positive-char`). Excluded in this form by (b). Examples are nonsofic hyperbolic groups (`nonsofic-hyperbolic-group`). The first two reasons do not reach torsion-free hyperbolic groups (`known-reasons-do-not-reach-hyperbolic-groups`).

All three have the same form: finitely many relations force another word to move few points in every finite model (`sofic-radical-linear-action-criterion`).

**Where to start.** Radu's lattice in a product of two trees (`radu-bmw-lattice-nonsofic`): it has the Haagerup property and is not residually finite, so finite quotients alone cannot imitate it.

**Sub-questions.** `groups-with-the-haagerup-property-are-sofic`, `linear-forcing-constant-and-exponential-area`, `forcing-constant-of-sl-n-z-is-linear`. The last two ask how much more cheaply finite models can fill loops than the group itself. That they can be cheaper is proved: `finite-models-fill-loops-below-the-dehn-function`.

**A separate question.** `nonsofic-mechanism-mf-classification` asks for models in the operator norm inside the second reason.

**Who can use it.** Whoever wants to prove that a given group has finite models and needs to know what can go wrong.
