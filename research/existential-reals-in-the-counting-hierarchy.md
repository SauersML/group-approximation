---
rg: 2
id: existential-reals-in-the-counting-hierarchy
kind: claim
title: "The existential theory of the reals, and even true sentences with one existential and one universal block, lie in a fixed level of the counting hierarchy (OpenAI)"
---

**ESTABLISHED (literature import)** by `existential-reals-in-the-counting-hierarchy-citation`. The result is OpenAI's, not ours.

The counting hierarchy has the levels `C_0 = P` and `C_(j+1) =` all problems that a probabilistic polynomial-time machine with an oracle from `C_j` decides with majority, that is, accepting exactly the right inputs with probability greater than 1/2.

**Theorem.** There is one number `j` such that the following problem is in `C_j`: given an arithmetic formula `F`, decide whether

    there is x in R^r such that for all y in R^s   F(x,y) is true.

Here `r` and `s` are part of the input, and `F` is a Boolean combination of conditions `f = 0` and `f > 0`, where each polynomial `f` is given by an arithmetic circuit with integer constants in binary and the operations plus, minus and times.

**The existential theory of the reals** is the case without `y`. It lies in `C_26`, and so does every problem that has a polynomial-time many-one reduction to it.

**What it does not say.** It does not say that the existential theory of the reals is in NP, and not that the level 26 is the least possible.

Source: OpenAI, *Existential-universal real sentences in the counting hierarchy*, 4 October 2026, https://github.com/openai/math/tree/main/preprints/Existential-universal-real-sentences-in-the-counting-hierarchy-October-4-2026
