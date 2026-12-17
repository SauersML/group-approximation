VERDICT: correct
REVIEWER: independent-referee-info-memory-1
PROVER: info-memory

Second reading, both rewritten pages read in full as if new. The three gaps of the first report are closed. One sentence about Gács should be made more exact; the proof does not depend on the difference.

**To make exact: proof, "Virtually `Z`", second sentence**

- "at all times" should be "at all large times". Theorem 3.1 of Gács bounds the error by `f(t) + O(ε)` with `f(t) = t^(-c)`, `c > 1`, which says nothing at `t = 1`. The time averages only need large `t`.
- "a cellular automaton": Theorem 3.1 gives a one-dimensional probabilistic transition matrix. Say "a cellular automaton, possibly with random transitions". Mixing it with a little uniform noise gives positive rates, so the conclusion stands. (Theorem 2.1 of arXiv 2507.03485 restates the result for a deterministic automaton of radius 1.)
- The bound `ε^k` is conditional on the past. For independent noise this makes no difference.

My first report left out the first two points.

**Checked by hand, all right**

- *Locally finite groups.* Finite positive chains on finite unions of cosets, marginals determine the measure. Finite `G` included.
- *Passing to a subgroup.* Products over left cosets, for invariant, reversible and Gibbs measures. An `H`-invariant interaction extends to a `G`-invariant one by left translation; the choice of representatives does not matter for existence.
- *Not virtually `Z`.* `Γ` is the Cayley graph of `H × Z/2` for the generators `(s,1)`: needs `S` symmetric, connected since `(e,1)` is among them. `μ⁺, μ⁻` are invariant under all automorphisms, mean spins `m` and `-m` with `m > 0`. One layer given the other is one step of the automaton. The exchange by `(e,1)` gives invariance and reversibility. Two letters, positive rates. The same for the Ising model on `H` itself.
- *Virtually `Z`.* The kernel is continuous on a compact space, so limits of time averages are invariant; the two limits differ on the field.
- *Interactions.* Invariance gives bounded values. With `H = ⊔ C f_i`, `C` infinite cyclic of finite index, the blocks `z^n{f_i}` turn `H` into an invariant one-dimensional chain of finite range. Finitely many cosets together are again one such chain. Without invariance the statement would be false for `Z` (Ising couplings `log(|n|+2)`), so the word is needed and is now there.
- *Reversible measures.* The one-point laws are bounded below by a positive constant, so the law of the pair has full support, and the one-point laws determine all conditional laws on finite sets. If `S` is not symmetric one takes the graph for `S ∪ S⁻¹`; the laws are Markov for it. Hammersley-Clifford in its form for infinite lattices then gives the interaction, with a fixed letter as vacuum: finite range, finite values, invariant under `G × Z/2`, depending only on `p`.
- *Subgroups of `G × Z/2`.* A finitely generated one lies in `L × Z/2` with `L` its image in `G`, finite or virtually `Z`. So the uniqueness for interactions applies.
- *Equivalence.* The first condition gives the other two; if it fails, the last two paragraphs of the proof exclude both. The title says exactly this.
- *"What is not shown".* Right and honest. Groups with an element of infinite order are covered by Gács on cosets, non-amenable groups by `noise-a-group-can-resist`. What is left are the amenable torsion groups that are not locally finite.

**Cited theorems**

- Duminil-Copin, Goswami, Raoufi, Severo, Yadin (arXiv 1806.07733): `p_c < 1` for quasi-transitive graphs, Cayley graphs included, of superlinear growth. This is what is used.
- Häggström 2000: on graphs of bounded degree a phase transition occurs in all or none of bond percolation, site percolation, Ising, Widom-Rowlinson and beach model. Read in Lyons (arXiv math/9908177), page 2, and in a search summary of Häggström's abstract.
- Gács, Theorem 3.1 with Definitions 2.2, 2.19 and 3.1: finite state set, homogeneous starts; for the rest see above.
- Linear growth implies virtually `Z` (Justin; Wilkie and van den Dries) and Hammersley-Clifford for infinite lattices are standard; I did not open a source for them. A reference for the second, such as Georgii's *Gibbs Measures and Phase Transitions*, would help.

**Sources opened.** Abstract pages of 1806.07733 and math/0003117; the first half of the text of math/0003117 through a web reader; pages 1 to 20 of math/9908177; most of the text of 2507.03485.

**Earlier statements.** I found no earlier statement of the criterion for all countable groups. The page rightly calls it an assembly.

**Weakest point.** The virtually cyclic case rests entirely on Gács's long paper, which I checked only at the level of its main theorem.
