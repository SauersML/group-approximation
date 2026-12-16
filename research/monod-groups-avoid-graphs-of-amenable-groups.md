---
rg: 2
id: monod-groups-avoid-graphs-of-amenable-groups
kind: claim
title: For n at least 9, every action on a tree of a nontrivial quotient of Monod's group G_n has a vertex stabilizer with a nonabelian free subgroup, so no nontrivial quotient of G_n is residually an amalgam of amenable groups
distinct_from:
  monod-higman-cycles-of-length-five-are-sofic: that proves soficity for the groups K^(n,x) of Section 1.A of Monod's paper; this is about the groups G_n of Section 1.B, and shows that they have only trivial maps to groups obtained, as there, by amalgams over infinite cyclic groups from groups in the class T_n below.
  higman-sterile-class-is-extension-and-ultraproduct-closed: that is the class of groups with only trivial maps from Higman's group on four generators, which is not closed under amalgams over free groups and says nothing on graphs of groups with amenable edge groups; this treats Monod's groups G_n and does cover such graphs of groups.
---
**The groups.** Monod (*Variations on a theme by Higman*, Expo. Math. 35 (2017), 226--235, arXiv:1604.05454, Section 1.B, formulas (2) and (3)) defines `G_n` by generators
`x_i, y_i` (`i` in `Z/n`) and, for every `i`, the relations

`1 = [x_i, y_i] = [x_i, x_(i-2)] = [y_i, y_(i-1)]`, `[y_(i-2), x_i] = x_i`, `[y_(i-2), y_i] = y_i`, `[x_(i-2), y_i] = x_i`, `[y_(i-1), x_i] = y_i`,

where `[a,b] = a b a^(-1) b^(-1)`. (The relations `[h,u] = [h,v] = 1` of his list are among these.) So `<x_i, y_i>` is an image of `Z^2` on which `y_(i-2)` acts as multiplication by `2`, and
`x_(i-2)`, `y_(i-1)` act as the matrices `(1 1; 0 1)` and `(1 0; 1 1)`. For `n >= 9` the group is nontrivial, and every countable group embeds in a quotient of it (his Theorem 2). It has no nontrivial quotient with the Haagerup property.
Let `Hig_m = < a_j (j in Z/m) : [a_(j-1), a_j] = a_j >`.

**Theorem.** Let `n >= 9` and let `f : G_n -> Gamma` be a nontrivial homomorphism to a group.

1. For every `i` the subgroup `<f(x_i), f(y_i)>` is free abelian of rank two, and `f(x_i)^2`, `f(y_(i+1))^2` are a basis of a free group of rank two.
2. Let `Gamma` act on a tree without inversions. Then there are an `i` and a vertex that is fixed by both `f(x_i)` and `f(y_(i+1))`. So some vertex stabilizer contains a nonabelian free group.
3. Let `Gamma` act on a tree without inversions, such that no edge stabilizer contains a nonabelian free subgroup and, if `n` is even, every homomorphism from `Hig_(n/2)` to an edge stabilizer is trivial. Then `f(G_n)` fixes a vertex.

(In part 2 the words "without inversions" can be dropped: `G_n` is perfect, so `f(G_n)` never inverts an edge.)

**Corollary.** Let `T_n` be the class of all groups `Gamma` such that every homomorphism `G_n -> Gamma` is trivial.

* `T_n` contains all groups without nonabelian free subgroups (so all amenable groups), all groups with the Haagerup property, and all locally indicable groups.
* `T_n` is closed under subgroups, direct products, extensions, and local embeddings (so residually `T_n`-groups and direct limits of `T_n`-groups are in `T_n`). So it contains all residually finite groups.
* `T_n` contains the fundamental group of every graph of groups with vertex groups in `T_n` and edge groups as in part 3.
* `T_n` contains every amalgam `V *_E V'`, over any edge group `E`, that has a homomorphism to a group in `T_n` which is injective on `V` and on `V'`. In particular it contains every double `V *_E V` of a group `V` in `T_n`.

**What it means for soficity.**

* For all `n >= 9`, neither `G_n` nor a nontrivial quotient of it is residually an amalgam of amenable groups, or residually the fundamental group of a graph of amenable groups. So `amalgams-with-retract-kernels-are-sofic` applies to no splitting of `G_n`, and an argument that ends with this conclusion, as
  those for `long-cyclic-amalgams-are-sofic` and `cyclic-amalgams-with-solvable-edges-are-sofic` do, cannot work for `G_n`, however large `n` is. An argument that uses nonamenable sofic targets with edge groups that contain free groups is not excluded.
* Standard ways to prove that a group is sofic start from amenable and residually finite groups and use subgroups, products, limits, extensions with amenable quotient, amalgams over amenable groups (Elek--Szabó, arXiv:1010.3424, Theorem 1), graphs of groups with amenable edge groups and graph
  products (Ciobanu--Holt--Rees, arXiv:1212.2739, Theorems 1.2 and 1.1), and certain doubles over other groups. For odd `n` these steps never reach a nontrivial quotient of `G_n`. (A graph product over a finite graph with a vertex `v` is an amalgam that maps to the product of the graph product without `v` and
  the vertex group of `v`, injectively on both factors. So `T_n` is closed under graph products, by the last item of the corollary and induction on the number of vertices.) For even `n` this holds as long as `Hig_(n/2)` has only trivial maps to the amenable edge groups that are used. This is true for elementary amenable edge groups: a
  nontrivial finitely generated group has a simple quotient, a finitely generated simple elementary amenable group is finite (Chou, Illinois J. Math. 24 (1980), 396--407), and `Hig_m` has no nontrivial finite quotient (Higman). We do not know it for all amenable groups.
* This is not evidence that `G_n` is nonsofic. Whether `G_n` is sofic is open; what was tried is recorded in `monod-group-g-n-is-sofic`.

**Credit.** Part 1 is a local form of Monod's proof that `G_n` has no nontrivial Haagerup quotient. Relative property (T) is replaced by the remark that an infinite image of `Z^2` must be faithful. The short proof of part 2 is due to the referee.

**Literature check.** On 2026-12-15 we looked at this graph, the papers that OpenAlex and Semantic Scholar list as citing Monod's paper, and the web, and found no earlier statement on the soficity of `G_n`, or on its actions on trees apart from the splittings in Monod's paper itself.
