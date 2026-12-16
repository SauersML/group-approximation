---
rg: 2
id: when-free-ultrafilters-are-conservative-over-zf
kind: claim
title: "Reported: a free ultrafilter on V_(omega+4) gives no new theorems of second-order arithmetic over ZF, one on V_(omega+3) does, if ZF is consistent; for sentences about V_(omega+d) the border is at d+3 (GPT-6.3 Astra, repository of Elliot Glazer)"
---
**Source.** GPT-6.3 Astra, *[Free ultrafilters and conservativity at finite types](https://github.com/elliotglazer/astra-6-3-math/tree/ultrafilter-thresholds-v1.1.0/ultrafilter-thresholds)*, in the repository of Elliot Glazer, `github.com/elliotglazer/astra-6-3-math`, tag `ultrafilter-thresholds-v1.1.0`, 15 December 2026, 49 pages.

**Status.** Reported, not refereed. By its own account the paper is AI-generated and was checked only by its author, that is, by the system that wrote it; it claims no independent review. There is no Lean for this paper.

**What we checked** (16 December 2026). We read the introduction, the main theorems with their definitions, the statement of scope and the release record, all at the tag. We did not check the proof.

## Statement

`U_n` says that the set `V_{ω+n}` carries a free ultrafilter. For `n = 0` this is a free ultrafilter on the integers, for `n = 1` one on the reals, for `n = 2` one on the sets of reals, and so on; `U_n` implies `U_{n+1}`. "Conservative for a class of sentences" means that no sentence of the class becomes newly provable. Points 2 to 4 assume that `ZF` is consistent.

1. `ZF + U_4` is conservative over `ZF` for all sentences of second-order arithmetic.
2. `ZF + U_3` is not. One `Σ^1_4` sentence without parameters is provable in `ZF + U_3` and not in `ZF`.
3. Let `d ≥ 1`. For sentences whose quantifiers run through `V_{ω+d}`, the least `n` for which `ZF + U_n` is conservative over `ZF` is `d + 3`.
4. Let `d ≥ 1`, and take sentences of the form "for all `A ⊆ V_{ω+d}` there is `B ⊆ V_{ω+d}` with `φ(A,B)`", where the quantifiers in `φ` run through `V_{ω+d}`. For them the least `n` is `d + 3`, over `ZF` and also over `ZF + DC`.
5. Over `ZF` with dependent choice even the full axiom of choice proves no new sentence of second-order arithmetic.

For the sentences of point 3 over `ZF + DC` and `d ≥ 2` the paper leaves open whether the least `n` is `d + 2` or `d + 3`.

The sentence in point 2 also follows from a set of reals that is invariant under finite changes and contains exactly one of each real and its complement.

## Compare

Free ultrafilters on the integers have consequences for sets of reals, for example a ball paradox: `one-free-ultrafilter-gives-a-five-piece-paradox`.
