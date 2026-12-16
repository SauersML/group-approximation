---
rg: 2
id: v-equals-hod-forceable-but-false-in-every-ground
kind: claim
title: "Reported: if ZFC is consistent, it is consistent that V = HOD holds in a set-forcing extension of the universe but in no ground of the universe (question of Hamkins and Yao; a proposed proof) (GPT-6.3 Astra, repository of Elliot Glazer)"
---
**Source.** GPT-6.3 Astra, *[Forceable V = HOD and the order of grounds](https://github.com/elliotglazer/astra-6-3-math/tree/forceable-hod-v1.0.0/forceable-hod)*, in the repository of Elliot Glazer, `github.com/elliotglazer/astra-6-3-math`, tag `forceable-hod-v1.0.0`, 12 December 2026, 45 pages.

**Status.** Reported, not refereed. The paper calls itself a preliminary draft and its argument a proposed proof. By its own account the paper is AI-generated. AI readers of the same model family saw earlier drafts; the final text was checked only by its author, that is, by the system that wrote it. There has been no outside review. There is no Lean for this paper.

**What we checked** (16 December 2026). We read the introduction, the main theorems with their definitions, the statement of scope and the release record, all at the tag. We did not check the proof.

**The question.** Joel David Hamkins and Bokai Yao, *The contingent HOD dichotomy*, [arXiv:2611.19573](https://arxiv.org/abs/2611.19573), 2026, Question 20: if some set forcing forces `V = HOD`, must `V = HOD` hold in some ground? A *ground* is an inner model `W` of `ZFC` such that `V` is a set-forcing extension of `W`; `V` itself counts. `HOD` is the class of hereditarily ordinal-definable sets.

## Statement

If `ZFC` is consistent, there is a model `V` of `ZFC` with the following properties.

1. `V = HOD_x` for a real `x`, that is, every set is hereditarily definable from ordinals and `x`. By a theorem of Hamkins and Yao this makes `V = HOD` forceable by set forcing.
2. The grounds of `V` are exactly the members of one decreasing sequence `X_i`, indexed by all ordinals, with `X_0 = V`, with intersections at limits, and with `HOD` of `X_i` contained in `X_{i+1}`, which is a proper subclass of `X_i`. So no ground satisfies `V = HOD`.
3. Every `X_i` satisfies the generalized continuum hypothesis.
4. One can arrange that `X_{i+1}` is exactly `HOD` of `X_i`. Then the grounds are the iterated `HOD`s.

In `L` the answer to the question is yes. So if `ZFC` is consistent, it does not decide the question.
