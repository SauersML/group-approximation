---
rg: 2
id: open-coloring-axiom-with-large-continuum-citation
kind: route
title: "Import Gu's consistency theorem on the Open Coloring Axiom (Lean proof, not run by us)"
target: open-coloring-axiom-with-large-continuum
requires: []
---
Citation import, at statement level. This route is as reliable as its source: a formal proof that we have not run.

**Source.** `OCA.main_consistency` in `lean/Challenge.lean` (statement) and `lean/OCA/Main.lean` (proof), github.com/FireflySentinel/open-coloring-axiom at commit `87da6cb361ef2c3f368ba069b4065c17d0763c48`. By `lean/README.md` the proofs use only `propext`, `Classical.choice` and `Quot.sound`. We know of no run by a registry.

**From the Lean statement to the claim.** The statement files import only Mathlib.

- A formula is built from equality, membership, the connectives and the two quantifiers; `Derives` is classical natural deduction with equality; `Consistent T` says that no contradiction can be derived from `T`.
- `SetLanguage.ZF` has extensionality, empty set, pairing, union, power set, infinity, foundation, and all instances of separation and replacement with parameters. `SetLanguage.AC` says that every set of nonempty sets has a choice function.
- `Sent.OCA` speaks of the reals as Dedekind cuts of a dense linear order without endpoints on `ω`, for every such order. `X` is any set of cuts and `U` any set of unordered pairs from `X` that is open for the intervals. "Uncountable" means that there is no injection into `ω`. The countable cover is a function on `ω` with independent values whose union contains `X`.
- `Sent.contGtAleph2` says that there are sets `x` and `y` with `ω < x < y < P(ω)` in cardinality. With choice this is `2^ℵ_0 > ℵ_2`.
- `finalTheory` is `ZF` with `AC` and these two sentences. The theorem says that if `ZF` is consistent, so is `finalTheory`. This is the claim.
