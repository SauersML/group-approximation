---
rg: 2
id: fourfold-minimal-model-programs-terminate
kind: claim
title: "Over an algebraically closed field of characteristic zero every minimal model program for a projective log canonical pair of dimension four with rational boundary stops after finitely many steps (OpenAI)"
---
**ESTABLISHED (literature import)** by `fourfold-minimal-model-programs-terminate-via-openai`. The theorem is due to
OpenAI, [*Termination for projective log canonical fourfolds with rational boundary*](https://github.com/openai/math/tree/main/preprints/Termination-for-projective-log-canonical-fourfolds-with-rational-boundary-September-24-2026), 24 September 2026.

**In plain words.** To simplify an algebraic variety one repeats certain operations, each of which removes something on which the canonical divisor is negative. That these operations exist was known. But does the process end, or can one choose the operations such that it goes on for ever? In dimension four, for the usual class of singularities, it always ends if one works over the complex numbers or over another algebraically closed field of characteristic zero.

**Statement.** Let `k` be an algebraically closed field of characteristic zero and `(X, B)` a projective log canonical pair over `k` of dimension four with rational boundary `B`. A step of the program contracts an extremal ray on which `K + B` is negative; if the contraction is birational, one goes on with a model that is small over the image and on which `K + B` is ample over the image. The program stops if
`K + B` is nef or if the contraction lowers the dimension. Then:
1. every such ray has a contraction, and if it is birational, the next model exists;
2. every program that starts with `(X, B)` has only finitely many steps, however the rays are chosen;
3. so a program that is continued as long as possible ends with a log canonical pair with `K + B` nef or with a Mori fibre space.

`X` need not be Q-factorial, and `K + B` need not be pseudo-effective.

**History, as told in the paper.** For fourfolds that minimal models or Mori fibre spaces exist was proved by Shokurov, with a short proof by Birkar in the klt case; there the steps are chosen in a special way. The contractions and flips for log canonical pairs come from theorems of Fujino and of Birkar. That every choice ends was known for terminal fourfolds (Kawamata; the work cited is by Kawamata, Matsuda and Matsuki), for canonical pairs with rational boundary (Fujino), for klt pairs if `-(K + B)` is numerically equivalent to an effective divisor (Alexeev, Hacon and Kawamata), for log canonical pairs if `K + B` is pseudo-effective, even with real coefficients in `B` (Chen and Tsakanikas; Moraga), and for klt pairs with big boundary (Han, Liu and Zhuang, preprint of 2025). The new theorem holds for all log canonical pairs with rational boundary, without a hypothesis on the sign of `K + B` or the size of `B`, and it also covers steps that remove a divisor and make a small change at the same time.

**What it gives us.** No page here depends on it yet. A related theorem on compact Kaehler fourfolds, only on sequences of flips and under other hypotheses, is in `kahler-fourfold-flips-terminate`.

**Not said.** Boundaries with irrational coefficients are not treated; for pseudo-effective `K + B` the earlier results on sequences of flips allow them. Dimensions above four are not treated. That a nef `K + B` at the end is semiample is not part of this theorem; the paper derives it in Corollary 10.1 from a companion paper of OpenAI on log abundance.
