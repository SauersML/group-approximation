---
rg: 2
id: fp-algebra-mapping-into-its-simple-subalgebra
kind: claim
title: Every finitely generated group with solvable word problem lies in the units of a simple subalgebra A of a finitely presented F_2-algebra B that embeds in A, with a commuting splitting pair and a vector separating B ⊗ B^op after the embedding
distinct_from:
  algebra-boone-higman-conjecture: that asks for a finitely presented algebra that is itself simple; here the finitely presented algebra B is not claimed to be simple, only to embed in its simple subalgebra A.
  decidable-group-algebras-embed-in-fp-central-simple-algebras: that asks for a finitely presented central simple host of the group algebra; this gives a finitely presented B, a simple A inside it, and extra data, and does not claim that B or A is both finitely presented and simple.
---

**Statement.** Let `k = F_2` and let `G` be a finitely generated group with solvable word problem. There are:

1. a finitely presented unital `k`-algebra `B ≠ 0`, a simple subalgebra `A ⊆ B` with its own identity `e`, and an
   injective homomorphism `G -> A^×` (units relative to `e`);
2. an injective algebra homomorphism `φ : B -> B`, not unital, with `φ(B) ⊆ A` and `p := φ(1) ≠ 1`;
3. elements `s_0, s_1, t_0, t_1 ∈ pBp`, commuting with every element of `φ(B)`, with `t_i s_j = δ_ij p` and
   `s_0 t_0 + s_1 t_1 = p`;
4. an element `b* ∈ B` such that, for `R = B ⊗_k B^op` acting on `B` by `(a ⊗ b^op)·m = amb` and
   `ψ = φ ⊗ φ^op : R -> R`, one has `ψ(r)·b* ≠ 0` for every `0 ≠ r ∈ R`.

**Source.** OpenAI, *Finite algebraic envelopes and the Boone–Higman conjecture*, 23 September 2026, Theorem 2.2 and
Section 6
([paper](https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/Finite-algebraic-envelopes-and-the-Boone-Higman-conjecture-September-23-2026)),
read 2026-12-15. Full proof from the monoid pair: `fp-algebra-mapping-into-its-simple-subalgebra-proof`.

**State of checking (2026-12-15).** The source is an unrefereed preprint, and the mathematics is its authors', not ours. This
write-up was checked by AI referees only. We have not built the authors' Lean proof of their main theorem.
