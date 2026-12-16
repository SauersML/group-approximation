---
rg: 2
id: dl-three-kernels-over-sp2gz-contain-deligne
kind: claim
title: Split extensions of Sp(2g,Z) by finitely generated solvable groups of derived length 3 contain Deligne's extensions, so some are nonsofic for g >= 5, and if all were hyperlinear, so would be Deligne's extensions
distinct_from:
  fg-solvable-kernel-split-extension-can-be-nonsofic: "That has the quotient SL_3(Z[1/2]) x SL_3(Z[1/2]) and a hyperlinear group; here the quotient is an integral symplectic group and hyperlinearity is not known."
  fg-solvable-kernel-split-extension-nonhyperlinear: "That gives a group that is not hyperlinear, with a kernel of derived length at most 4; this is about derived length 3, where hyperlinearity is tied to an open question."
  thom-deligne-extensions-nonsofic-in-genus-at-least-5: "That is the theorem on the central extensions themselves; here they are embedded in split extensions with finitely generated kernel."
artifacts:
  - research/artifacts/approximation-permanence-table-2026-12-15.md
---
**Notation.** For `g >= 2` let `E_g` be the inverse image of `Sp(2g,Z)` in the universal cover of `Sp(2g,R)`, with its infinite cyclic central kernel `Z`. For `m >= 0` let `E_(g,m) = E_g/mZ`; so `E_(g,0) = E_g`, and `E_(g,m)` is a central extension of `Sp(2g,Z)` by a cyclic group.

**Statement.**

1. For all `g >= 2` and `m >= 0` there are a finitely generated center-by-metabelian group `N`, so of derived length at most 3, and an action of `Sp(2g,Z)` on `N` such that `E_(g,m)` embeds in the finitely generated group `N x| Sp(2g,Z)`.
2. Let `m = 0` or `m >= 3`. Then for all `N` and all actions as in item 1, `N` has derived length exactly 3. If moreover `g >= 5`, then `N x| Sp(2g,Z)` is not sofic.
3. If for some `g >= 2` and `m >= 0` the group `E_(g,m)` is not hyperlinear, then hyperlinearity is not preserved by split extensions with finitely generated solvable kernel of derived length 3 and residually finite quotient. Equivalently, if hyperlinearity is preserved by all these extensions, then every `E_(g,m)` is hyperlinear.

**Why it matters.** In the table of permanence properties (`research/artifacts/approximation-permanence-table-2026-12-15.md`) derived length 3 is the only open entry for hyperlinearity and finitely generated solvable kernels: up to length 2 it is preserved, and with length 4 it can fail (`fg-solvable-kernel-split-extension-nonhyperlinear`; that the length there is exactly 4 is shown in the review of its proof). By item 3, a proof that length 3 is harmless would show that all of Deligne's extensions are
hyperlinear, which is open (`deligne-stable-triple-cover-is-not-hyperlinear` asks for the opposite for `m = 3`). And one nonhyperlinear `E_(g,m)` would close the entry in the negative.

**An announcement.** Thom's preprint https://arxiv.org/abs/2612.24298v1 says, near its end, that Alon Dogon has proved that `E_8`, the extension of `Sp(16,Z)`, is not hyperlinear; the paper is cited as in preparation. No text was available on 2026-12-15. If this is confirmed, then by item 3 the entry is "no", with quotient `Sp(16,Z)`.

**Trust.** Items 1 and 3 and the derived length in item 2 use no preprint of 2026; they use theorems of Deligne, P. Hall and Mal'cev. Nonsoficity in item 2 depends on `thom-deligne-extensions-nonsofic-in-genus-at-least-5`, that is, on Thom's preprint of 15 December 2026, which is not refereed. This is not a priority claim.
