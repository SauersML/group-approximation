---
rg: 2
id: trace-carries-gluing-failures
kind: claim
title: "Two amenable groups with a common normal subgroup lie in one amenable group exactly if their von Neumann algebras can be glued inside the hyperfinite II_1 factor; without a trace the failure cannot be seen"
distinct_from:
  kirchberg-algebras-do-not-amalgamate: "That is about C*-algebras without a trace, where the failure comes from a common ideal. This is the bridge from groups to their operator algebras, where the trace carries the failure."
  rational-knot-decides-haagerup: "That is the theorem for groups. Part (4) here carries it to von Neumann algebras."
---

**Slogan.** Groups and their operator algebras fail to glue for the same reason, if the algebra remembers the trace. Without the trace it forgets.

*Setting.* `P` and `Q` are countable groups with a common subgroup `S`. If `S` is normal in both, `D` is the group of automorphisms of `S` that conjugation by `P` and `Q` generates together. The *canonical trace* on `C*(S)` or `L(S)` is `τ(1) = 1`, `τ(s) = 0` for `s != 1`. "Glue" means: injective homomorphisms into one algebra that agree on the common part; for von Neumann algebras with a trace they have to preserve the trace.

## The dictionary

For a countable group `G`:

| group | algebra |
|---|---|
| `G` is amenable | `C*_r(G)` is nuclear; `L(G)` is injective |
| `G` is exact | `C*_r(G)` is exact |
| `G` has the Haagerup property | `L(G)` has the Haagerup property |
| `S` is a subgroup of `P` | `C*_r(S) ⊂ C*_r(P)` with a conditional expectation that preserves the trace |

All lines are known theorems, and the first three are "exactly if". So one expects that groups can be glued exactly if their algebras can. For the first line this is false without the trace, and true with it if `S` is normal.

## The bridge

**(1) Without a trace nothing is seen.** *If `P` and `Q` are exact, then `C*_r(P)` and `C*_r(Q)` can be glued along `C*_r(S)` in the nuclear algebra `O_2`,* for every common subgroup `S`. So for amenable `P` and `Q` this always works, even if no amenable group contains both, glued along `S`.

*A conditional expectation does not help.* Let `P` and `Q` be amenable and `S` normal in both. *Then `C*(P)` and `C*(Q)` can be glued along `C*(S)` in a nuclear algebra `E` that has a conditional expectation onto `C*(S)` which is the canonical one on `C*(P)` and on `C*(Q)`.* Followed by the canonical trace of `C*(S)` it gives a state on `E` that is the canonical trace on both algebras. What is missing is only that this state is a trace on all of `E`.

**(2) With a trace everything is seen.** Let `P` and `Q` be amenable and let `S` be normal in both. *The following are equivalent:*

- *(a) one amenable group contains `P` and `Q`, glued along `S`;*
- *(b) `D` is amenable;*
- *(c) `C*(P)` and `C*(Q)` can be glued along `C*(S)` in a nuclear C*-algebra that has a tracial state which is the canonical trace on `C*(S)`;*
- *(d) `L(P)` and `L(Q)` can be glued along `L(S)` in the hyperfinite II_1 factor;*
- *(e) `C*(P)` and `C*(Q)` can be glued along `C*(S)`, with their canonical traces, in the universal UHF algebra `U`, the tensor product of all matrix algebras.*

So the weakest condition, any nuclear algebra with a trace that is canonical on `C*(S)`, and the strongest one, the algebra `U`, say the same. In (a) one can always have in addition that `P` and `Q` meet only in `S`.

*Any common subgroup.* Let `P` and `Q` be amenable, `S` any common subgroup, `G = P *_S Q`. *If (c) or (d) holds, then for every subgroup `U` of `S` the group of automorphisms of `U` that comes from the normalizer of `U` in `G` is amenable.*

**(3) The hyperfinite II_1 factor `R`.** *There are unital endomorphisms `Φ`, `Ψ` of `R` with these properties: there are unitaries `w_n` in `R` with `|w_n Φ(x) w_n^* - Ψ(x)|_2 -> 0` for every `x`; but there are no unital normal homomorphisms `α`, `β` from `R` to a finite injective von Neumann algebra with `α∘Φ = β∘Ψ`.* They come from two inclusions of amenable groups `S < P` and `S < Q`. More generally, let a group that is not amenable act on `R` by outer automorphisms, and let two amenable subgroups `H_1`, `H_2` generate it. *Then `R x| H_1` and `R x| H_2` cannot be glued along `R` in a finite injective von Neumann algebra.*

**(4) Nilpotent groups.** Let `P` and `Q` be finitely generated and nilpotent, and let `S` lie in an abelian normal subgroup of `P` and in one of `Q`. `S` need not be normal. *Then (a), (c) and (d) are equivalent, and each of them is equivalent to each of these:*

- *there is no rational knot* (`rational-knot-decides-haagerup`);
- *`P *_S Q` has the Haagerup property;*
- *`L(P)` and `L(Q)` can be glued along `L(S)` in a finite von Neumann algebra with the Haagerup property.*

## Which algebra sees what

| both algebras are put into | failed gluing of amenable groups |
|---|---|
| a nuclear algebra, no trace | never seen (1) |
| a nuclear algebra with the canonical conditional expectation onto `C*(S)` | never seen, if `S` is normal (1) |
| an exact algebra, with or without trace | never seen: `C*_r(P *_S Q)` contains both |
| a nuclear algebra with a trace, canonical on `S` | seen exactly, if `S` is normal (2), or as in (4); never seen if `S` is finite |
| the hyperfinite II_1 factor `R` | the same; never seen if `S` is finite |
| an ultrapower of `R` | never seen: `P *_S Q` is sofic if `S` is amenable |

The last two lines say again: *nearly is not exactly*. Up to small errors in the norm of the trace, `L(P)` and `L(Q)` can always be glued inside `R`. The same is true for the operator norm: if `S` is normal in `P` and in `Q`, then `P *_S Q` is MF, by another theorem of Schafhauser, so it embeds in the unitary group of a norm ultraproduct of matrix algebras. But inside one nuclear algebra with a trace that is canonical on `C*(S)` the gluing exists exactly if `D` is amenable.

*Why not simply look at the unitaries?* The unitary group of a nuclear algebra contains free groups; 2 x 2 matrices are enough. So a nuclear algebra that contains `C*(P)` and `C*(Q)` contradicts nothing. What contradicts is a free group that moves the common part and preserves a trace on it.

## Where the trace may be blind

*If `S` is finite, (c), (d) and (e) always hold:* two embeddings of the finite-dimensional algebra `L(S)` in `R`, or in `U`, with the same trace differ by a unitary. Whether (a) always holds for finite `S` is an open question of A. Kar and N. Nikolov ([arXiv:1405.1620](https://arxiv.org/abs/1405.1620), Question 3; they prove it for locally finite groups and in some other cases, and say that they do not know it even for solvable groups). *So no finite injective von Neumann algebra and no nuclear algebra with a trace can help to find a counterexample, and a counterexample would be the first gluing failure of amenable groups that the trace does not see.* For finite `S` we know (a) in these cases:

- `P` and `Q` have normal subgroups of finite index that meet `S` in 1; for example if they are residually finite, or have torsion-free subgroups of finite index;
- `P` and `Q` have normal subgroups `P_1`, `Q_1` that meet `S` in 1, with locally finite quotients, and all powers of `P_1` and `Q_1` are amenable; for example if `P_1` and `Q_1` are solvable.

So the first open cases are groups in which `S` cannot be separated from 1 in this way, such as infinite simple amenable groups with finitely many generators.

## Backwards: does the C*-example come from groups?

**(5)** *Not from the regular representation, but from a permutation representation.* The inclusion `C*_r(S) ⊂ C*_r(P)` always has a conditional expectation, so by (1) no pair of exact groups gives an example there. Now let `G = Z/2 * Z/3`, generated by `s` and `t`, let `N_1 > N_2 > ...` be normal subgroups of finite index in `G` with intersection 1, and `Ω` the disjoint union of the finite sets `G/N_i`. Let `S` be the group of even permutations of `Ω` that move finitely many points, `P = S<s>` and `Q = S<t>`. These groups are locally finite, and no amenable group contains both, glued along `S`. *Let them act on `ℓ^2(Ω)`. Then `S`, `P`, `Q` generate the C*-algebras `K + ℂ1`, `K + C*(s)`, `K + C*(t)`, and no exact C*-algebra contains the last two, glued along the first.* This is an example of the same kind as those with the compact operators `K` in `kirchberg-algebras-do-not-amalgamate` and `gluing-is-all-or-nothing`.

## Is a faithful trace enough?

In (c) the trace has to be the canonical one on `C*(S)`. What if it is only known to be faithful there?

**(6)** Let `P` and `Q` be the two integral Heisenberg groups glued crosswise along `S = Z^2`, so `D = SL_2(Z)`.

- *No nuclear C*-algebra with a tracial state that is faithful on `C*(S)` contains `C*(P)` and `C*(Q)`, glued along `C*(S)`.* So no unital simple nuclear C*-algebra that is stably finite contains them.
- *But a finite injective von Neumann algebra with a faithful normal trace does: a product of matrix algebras.*

## Border

- *`S` not normal.* Then there is no `D`. The statement on any common subgroup is only necessary, and for nilpotent groups the knots of (4) take its place.
- *Which trace?* In (c) only the trace on `C*(S)` matters. With the trivial character of `S` in place of the canonical trace nothing is seen.

**Open door.** Do (a) and (d) agree for all common subgroups `S` of amenable groups? For finite `S` this is the question of Kar and Nikolov. And: is a trace that is faithful on `C*(S)` enough in (c) for every normal `S`, as in (6)?

## Credit

That the reduced C*-algebra of a group which is not amenable does not lie in a nuclear algebra with a faithful trace is in N. Brown, *Invariant means and finite representation theory of C*-algebras* ([arXiv:math/0304009](https://arxiv.org/abs/math/0304009), Corollary 4.2.4, seen in an excerpt). Here the trace is known only on the common part. Exactness of `P *_S Q` is due to K. Dykema and others; that it is sofic for amenable `S` to G. Elek and E. Szabó and to L. Paunescu. The equivalence of (a) and (b) has the same form as a criterion of E. A. Tumanova, Russian Math. 59 (2015), Theorem 1 and Proposition 4, for root classes (as quoted in [arXiv:2505.00262](https://arxiv.org/abs/2505.00262)); the amenable groups are not a root class, so it is not covered by hers as printed. The questions on finite `S` are in A. Kar and N. Nikolov, *A non-LEA sofic group*, Proc. Indian Acad. Sci. Math. Sci. 127 (2017), 289-293 (seen in excerpts); in two web searches we found no answer. The statement (2) was proved a second time, independently, by a reader of an earlier version of this page. A pair as in (2) with `D = SL_2(Z)` is in P. Fitzpatrick and J. Wiegold, *Embedding group amalgams*, Bull. Austral. Math. Soc. 24 (1981), Theorem 1. That all finite von Neumann algebras with a trace, and those that embed in an ultrapower of `R` over a copy of `R`, can be glued is known; see I. Farah, I. Goldbring and B. Hart, [arXiv:1301.6816](https://arxiv.org/abs/1301.6816). Whether all algebras that embed in an ultrapower of `R` can be glued inside this class is printed as an open question in I. Goldbring and B. Hart, *A survey on the model theory of tracial von Neumann algebras*, [arXiv:2210.15508](https://arxiv.org/abs/2210.15508). For the smaller class of injective ones the answer is no, by (3). The lemma in the proof is a variant of a well-known fact: if a free action of a group preserves a probability measure and its crossed product is injective, the group is amenable. C. Schafhauser, *Subalgebras of simple AF-algebras*, Ann. of Math. 2020, [arXiv:1807.07381](https://arxiv.org/abs/1807.07381), for the embeddings in `U`, and *Finite dimensional approximations of certain amalgamated free products of groups* (2023), for the MF property. That gluing over a hyperfinite algebra stays in an ultrapower of `R` is in N. Brown, K. Dykema and K. Jung, [arXiv:math/0609080](https://arxiv.org/abs/math/0609080), Corollary 4.5. The line (e), the general form of (3), the part of (6) on nuclear algebras and the remark that `P` and `Q` can be made to meet only in `S` are due to the reader of this page and were checked by the author. We found (2) and (3) nowhere, but the proofs are short and both may be known. We made about ten web searches and saw mostly excerpts.
