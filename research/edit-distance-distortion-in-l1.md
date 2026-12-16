---
rg: 2
id: edit-distance-distortion-in-l1
kind: claim
title: "The least distortion of the edit distance on words of length at most d in l^1 is exp of a constant times sqrt(log d log log d), up to the constant (OpenAI)"
---

**ESTABLISHED (literature import)** by `edit-distance-distortion-in-l1-citation`. The result is OpenAI's, not ours.

The edit distance of two words is the least number of insertions, deletions and substitutions of single letters that turn one into the other. Let `E(d)` be the least distortion of an injective map from the words of length at most `d` over a finite alphabet with at least two letters into `l^1`.

**Theorem.** There are constants `c, C > 0` and `d_0`, the same for all such alphabets, with

    exp(c sqrt(log d log log d))  <=  E(d)  <=  exp(C sqrt(log d log log d))      for all d >= d_0.

The lower bound already holds for a set of binary words of one common length at most `d`.

**What it gives us.**

- The set of all finite words over two letters with the edit distance has no embedding into `l^1` with finite distortion: the lower bound tends to infinity with `d`. This was known: the older lower bound of order `log d` is enough.

**What it does not say.** The constants `c` and `C` are not given. Nothing is said about how fast such a map can be computed.

Source: OpenAI, *Edit Distance in l1: Matching Bounds up to Constants in the Exponent*, 27 September 2026, https://github.com/openai/math/tree/main/preprints/Edit-Distance-in-l1-Matching-Bounds-up-to-Constants-in-the-Exponent-September-27-2026
