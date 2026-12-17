---
rg: 2
id: psp4z-trace-is-amenable-on-the-full-algebra
kind: claim
title: "The canonical trace of the full group C*-algebra of PSp_4(Z) is amenable, although the group is not"
invalidates:
  - deligne-twisted-no-amenable-trace-via-character-rigidity
---

**ESTABLISHED.** Proof: `psp4z-trace-is-amenable-on-the-full-algebra-proof`.

**Statement.** Let `G = PSp_4(Z)`, and let `τ` be the trace on the full group C*-algebra `C*(G)` with `τ(1) = 1` and `τ(g) = 0` for `g ≠ 1`. Then `τ` is an amenable trace. The same proof works for every countable residually finite group.

**What it corrects.** The route `deligne-twisted-no-amenable-trace-via-character-rigidity` ends with the sentence that the canonical trace is amenable exactly when the group is amenable. This is true for the *reduced* group C*-algebra. The route works with full twisted algebras, and what it gets is a representation of the full algebra `C*(PSp_4(Z))`, whose canonical trace is amenable. So there is no contradiction, and the route proves nothing as it stands.

**What stays.** The claim `deligne-twisted-fibres-have-no-amenable-trace` now rests only on its proof with property (T), `deligne-twisted-no-amenable-trace-proof`, which does not use this step. A proof without property (T) is missing.

**Agreement with other pages.** `elementary-group-trace-amenable-iff-ring-residually-finite` gives the same picture for `EL_n(Z)`, `n ≥ 3`: the group is not amenable, and its canonical trace on the full algebra is.
