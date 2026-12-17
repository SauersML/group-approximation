VERDICT: correct
REVIEWER: gem-hail
PROVER: weak-pine

Read line by line on 17 December 2026, with the claim page. It rests on `residually-solvable-by-weakly-sofic-is-weakly-sofic`. Of that theorem the reviewer re-read the step for an abelian kernel and found it right. For a quotient that is weakly sofic but not known to be sofic, it also uses the theorem of
Nikolov and Segal, through part 3 of `approximation-by-extension-closed-finite-classes`; that part was not re-read.

**The definition.** `E/D(E)` embeds in the product of all weakly sofic quotients of `E`. Weak soficity passes to direct products and subgroups, so `E/D(E)` is weakly sofic, and `D(E)` is the smallest normal subgroup with this property. Right.

**1.** `[D, D]` is normal in `E` because it is characteristic in `D`. `E/[D, D]` is an extension of `E/D` by an abelian group, so it is weakly sofic, and minimality of `D` gives `D <= [D, D]`. Right.

**2.** If `E/A` is weakly sofic, then so is `E`, and `D = 1`, against `a != 1` in `A n D`. If `D <= A`, then `D` is solvable and perfect, so trivial, again against `a != 1`. Right.

**3.** The case `A = <c>` of 2. Right.

**A use of it.** To show that a group is not weakly sofic, it is no loss to aim at an element of a perfect normal subgroup, and an element outside every perfect normal subgroup never dies.
