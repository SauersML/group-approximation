---
rg: 2
id: baumslag-gersten-germ-representation-not-faithful-proof
kind: route
title: "Two elements that both act as multiplication by a constant, and Britton's lemma"
target: baumslag-gersten-germ-representation-not-faithful
requires: []
---
This is the proof of C.-F. Nyberg-Brodda ([arXiv:2606.27408v1](https://arxiv.org/abs/2606.27408v1)), in our words.

**The images.** All functions are taken for large `x`, and `log` is the logarithm to base 2. Let `c = b a b^-1`.

- `c` acts as `x ↦ 2^(2 log x) = x^2`. So `c a c^-1` acts as `x ↦ (2 x^(1/2))^2 = 4x`, like `a^2`, and the homomorphism is well defined.
- `d = c^-1 a c` acts as `x ↦ (2x^2)^(1/2) = 2^(1/2) x`.
- `s = b d b^-1` acts as `x ↦ 2^(2^(1/2) log x) = x^(√2)`.
- `t = s a s^-1` acts as `x ↦ (2 x^(1/√2))^(√2) = 2^(√2) x`.

So `a` and `t` both act as multiplication by a constant, and `[a, t]` is in the kernel.

**`[a, t]` is not trivial in `B`.** `B` is the HNN extension of `A = ⟨a, c | c a c^-1 = a^2⟩` with stable letter `b` and `b a b^-1 = c`. The group `A` is the semidirect product of `Z[1/2]` and `Z`, where `a` is `1` in `Z[1/2]` and `c` generates `Z` and acts as multiplication by 2. In it `d = c^-1 a c` is the element `1/2` of `Z[1/2]`.

We have `t = b d b^-1 a b d^-1 b^-1`. So

`a t a^-1 t^-1 = a · b d b^-1 · a · b d^-1 b^-1 · a^-1 · b d b^-1 · a^-1 · b d^-1 b^-1`.

By Britton's lemma a word that contains `b` and represents 1 has a subword `b u b^-1` with `u` in `⟨a⟩` or `b^-1 u b` with `u` in `⟨c⟩`. Here the subwords of the first form have `u = d` or `u = d^-1`, and `±1/2` is not in `⟨a⟩ = Z`. The subwords of the second form have `u = a` or `u = a^-1`, which are not in `⟨c⟩`. So the word does not represent 1. ∎
