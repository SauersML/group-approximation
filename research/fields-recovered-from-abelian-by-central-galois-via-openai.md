---
rg: 2
id: fields-recovered-from-abelian-by-central-galois-via-openai
kind: route
title: "OpenAI: the commutator pairing of a class-two Galois group remembers the field"
target: fields-recovered-from-abelian-by-central-galois
requires: []
---

**By citation.** OpenAI, [*The Bogomolov–Pop reconstruction theorem*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Bogomolov-Pop-reconstruction-theorem-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**The theorem in the source.** Theorem 1.1: "Let `k` and `l` be arbitrary algebraically closed fields of characteristics different from `ℓ`, and let `K/k` and `L/l` be function fields with `trdeg(K/k), trdeg(L/l) ≥ 2`. Then `Φ_{K,L} : Isom^i_F(K, L) → Isom^c(Π^a_L, Π^a_K)/Z_ℓ^×`, `[α] ↦ [α^*]`, is a bijection."

**Lean.** OpenAI's list of formal proofs names a Lean proof of the injectivity of this map ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/009.md), statement file `BogomolovPopInjectivity.lean`). We did not run it. The scope page says that the existence of a field isomorphism for each isomorphism of Galois data is outside it.

**Who.** The paper names no personal author. The repository says that its manuscripts were produced by an internal OpenAI model
([README](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md)). We know of no journal version.

**What we checked.** The statement of the theorem, with its definitions, in the paper itself. The proof was not read here.
