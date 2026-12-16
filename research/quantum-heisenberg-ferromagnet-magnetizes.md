---
rg: 2
id: quantum-heisenberg-ferromagnet-magnetizes
kind: claim
title: "The quantum Heisenberg ferromagnet has magnetized equilibrium states at low temperature in dimension three and more (OpenAI)"
---
**ESTABLISHED (literature import)** by `quantum-heisenberg-ferromagnet-magnetizes-via-openai`. The theorem is due to
OpenAI, [*Spontaneous magnetization in the quantum Heisenberg ferromagnet*](https://github.com/openai/math/tree/main/preprints/Spontaneous-magnetization-in-the-quantum-Heisenberg-ferromagnet-September-24-2026), 24 September 2026.

**In plain words.** Put a small quantum magnet at each point of a grid in three or more dimensions and let neighbours prefer to point the same way. No direction is special in the rules. Below some temperature the whole infinite system can still settle in a state in which the magnets on average lean in one
direction. For magnets of the usual quantum kind this was expected for a long time and is now proved.

**Statement.** Let `d >= 3` and let `S` be one of `1/2, 1, 3/2, ...`. Let `A` be the C*-algebra of the system of spins `S` on `Z^d` (the norm closure of the union of the matrix algebras for finite sets of points), with the time evolution given by the energy

```text
H = - sum over neighbours x, y of (S_x^1 S_y^1 + S_x^2 S_y^2 + S_x^3 S_y^3).
```

There is a finite `b_0`, depending on `d` and `S`, such that for every `b >= b_0` this evolution has a translation-invariant KMS state `w` at inverse temperature `b` with `w(S_0^3) >= S/4`.

**History, as told in the paper.** In dimension one and two there is no such state, by Mermin and Wagner. For classical spins order at low temperature is a theorem of Froehlich, Simon and Spencer, and for quantum antiferromagnets there are results of Dyson, Lieb and Simon and of Kennedy, Lieb and
Shastry. Their method does not give what is needed for the ferromagnet. The new proof writes the model with random permutations, as Powers, Conlon and Solovej, Toth and Nachtergaele had done. Lieb posed the problem for the quantum ferromagnet in 1999. For its free energy at low temperature there is a theorem of Correggi, Giuliani and Seiringer.

**What it gives us.** `A` is the UHF algebra that is an infinite tensor product of matrix algebras of size `2S + 1`. Our remark: turning all spins at once commutes with the evolution, and it takes `w` to other KMS states, one of which has `w'(S_0^3) <= -S/4`. So this
evolution of a UHF algebra has more than one KMS state at every inverse temperature `b >= b_0`. No page here depends on this yet.

**Not said.** The number `b_0` is not given. The theorem is about one state that has chosen a direction. It says nothing about long-range order in finite boxes, which is another way to put the question. For `S = 1/2` Section 1.4 derives averaged long-range order, but for the infinite state. OpenAI's list has later papers of 5 October 2026 on the size of the magnetization; we have not read them.
