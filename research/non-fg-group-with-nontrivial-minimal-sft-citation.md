---
rg: 2
id: non-fg-group-with-nontrivial-minimal-sft-citation
kind: route
title: "Import Le's answer to Question 7.18(i) of Doucha, Melleray and Tsankov (Lean proof recorded by the author, not run by us)"
target: non-fg-group-with-nontrivial-minimal-sft
requires: []
---
Citation import, at statement level. This route is as reliable as its source: a formal proof that we have not run.

**Source.** `DMT2507.main_target` in `Challenge.lean` and `Solution.lean`, github.com/linh-math-proofs/doucha-melleray-tsankov-2507-05474-q718i at commit `52a8a6d5650d569874a90a40a00d705b7cf11de2`. In `Solution.lean` the constant `answer` is `true`, so `main_target` reads `ExistsNonFGMinimalSFT`.

**From the Lean statement to the claim.** `ExistsNonFGMinimalSFT` asserts a group `G` with `Countable G` and `¬ Group.FG G`, a finite type `A` with the discrete topology, and a set `X` of maps `G → A` that has at least two points (`X.Nontrivial`), is given by finitely many forbidden patterns on one finite window (`IsSFT`), and is a nonempty closed invariant set without a smaller nonempty closed invariant subset (`IsMinimalSubshift`). This is the claim.
