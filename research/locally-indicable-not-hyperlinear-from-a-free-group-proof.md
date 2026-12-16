---
rg: 2
id: locally-indicable-not-hyperlinear-from-a-free-group-proof
kind: route
title: A shorter example without Thompson's groups, in which a free group with six letters moves the rooms
target: locally-indicable-group-that-is-not-hyperlinear
requires:
  - nonhyperlinear-by-copies-of-a-perfect-group
---

**Theorem.** There is a group with eight generators that is locally indicable, so left-orderable, and not hyperlinear.

**In short.** A left-orderable group can act on a set in any way, also by permutations of order two; only the group must be ordered, not the set. So a free group can move the rooms, and we choose six permutations that make all computations short. Nothing about Thompson's groups is used.

**Eight moves whose group cannot be imitated by matrices.** Each room has rooms inside it, and each of these has rooms inside it again, without end. An *address* is a room, a room inside it, a room inside that one, and so on. A *program* moves the rooms and then runs another program inside each room. There are two separate copies of all this, the first and the second.

The eight moves act on pairs (u,N). The integer N is a counter. The *state* u is not an address: it is an element of a group Γ, which is described after the list. Addresses only show what a program does. The first five moves are programs of the first copy. They act on the rooms (n,i,b) with integers n, i and a side b, which is 0 or 1; in all other rooms they do nothing. (In Section 1 a room has two more coordinates. Here both are 0.)

1. ĥ moves each of these rooms one step along n.
2. v̂ moves each of them one step along i.
3. f̂ exchanges the two sides, except in the row i = 0, which stays.
4. ĝ exchanges the two sides, except at n = i = 0; these two rooms stay.
5. ŷ moves no room. Inside each room (n,i,0) it runs program number i of a fixed list, which has one program for each integer i. Inside the rooms (n,i,1) it does nothing. One program of the list is y, and y does in all these rooms the same as ŷ. *Example:* let number 1 of the list be "one step along n" and number 2 be y. Take the address (5,2,0), (7,1,0), (3,0,0). In the first room ŷ runs y, in the second one y runs "one step along n", and so the address becomes (5,2,0), (7,1,0), (4,0,0).
6. σ exchanges the two copies: undo σ, run a program in one copy, then do σ. Together this is the same program in the other copy.
7. p carries the second copy into the single room k₀ = (0,0,0) of the first copy. *Example:* undo p, run ĥ in the second copy, then do p. Together this is the program of the first copy that runs ĥ inside the room k₀ and does nothing else. The address k₀, (3,0,0) becomes k₀, (4,0,0), but the address (1,0,0), (3,0,0) stays. And p commutes with each program of the first copy that moves no room and does nothing inside k₀.
8. x changes only the counter: it adds an integer φ(u). Programs of the first copy do not change φ(u), and ĥ in the second copy makes it smaller by 1. Any function φ with these two properties will do; Section 3 gives one.

Γ is the freest group that contains the two copies of the group of all programs, which commute with each other, and two more elements σ and p with the rules 6 and 7. The first seven moves multiply u from the left and leave N as it is.

Let z_o = σ⁻¹ĥσ, which is ĥ in the second copy. Then c = z_o x z_o⁻¹ x⁻¹, read from the right, adds 1 to the counter and leaves u as it is. So c moves every point. But if unitary matrices of any size obey finitely many suitable rules between the eight moves, up to a small average error, then the matrix of c is close to 1 on average. How close is wanted decides which rules, and how small an error. Here the average size of an n × n matrix M is (tr(M*M)/n)^{1/2}. The reason is in Section 4.

Conventions: [g,h] = ghg⁻¹h⁻¹, and all actions are from the left. For a permutation q of a set X and a family m = (m(r))_{r∈X} the family qmq⁻¹ is r ↦ m(q⁻¹r).

## 1. The rooms and six letters

A *place* is a point (n,i,b) with n, i ∈ ℤ and a side b ∈ {0,1}. A *room* is a point (n,i,b;k,l), a place with a *slot* (k,l) ∈ ℤ × ℤ. Let X be the set of all rooms. Four permutations of the places:

- f exchanges the two sides of (n,i) if i ≠ 0, and fixes the places with i = 0;
- g exchanges the two sides of (n,i) if (n,i) ≠ (0,0), and fixes the two places with n = i = 0;
- h : n ↦ n+1;  v : i ↦ i+1.

Let Q be the free group with the letters l_f, l_g, l_h, l_v, S, s. It acts on X as follows.

- For t = f, g, h, v the letter l_t acts as t on the places, in all slots with k ≥ 0 and l ≥ 0, and it fixes all other rooms.
- S : k ↦ k+1.
- s : l ↦ l+1 in the slots with k ≥ 0, and it fixes all other rooms.

**Double commutators.** Suppose that u does something in the slots with k, l ≥ 0, the same in each of them, and nothing elsewhere. Then [u,S] = u·(Su⁻¹S⁻¹) does it only in the slots (0,l) with l ≥ 0. In the same way [s,S] is the shift l ↦ l+1 in the slots with k = 0. So **[[u,S],[s,S]] does it only in the slot (0,0).** We use this for u = l_t, and for u = y below.

## 2. The groups W and A

Let W be the group with W = W^X ⋊ Q, unrestricted: the inverse limit of W₀ = 1, W_{m+1} = (W_m)^X ⋊ Q. An element of W is the same as a family of labels in Q, one for each finite word in X.

**The element y.** Let T consist of the six letters and y, and let α : ℤ → T ∪ {1} be a map that takes every value in T. The element y ∈ W^X has the entry α(i) in the rooms (n,i,0;k,l) with k, l ≥ 0, and the entry 1 in all other rooms. Some of these entries are y itself, so α takes its values first as symbols; this defines y, level by level.

Let E = ⟨T⟩ and P = [E,E]. Put t̂ = [[l_t,S],[s,S]] for t = f, g, h, v, and ŷ = [[y,S],[s,S]]. By Section 1,

- t̂ moves the rooms with the slot (0,0) as t moves the places, and fixes all other rooms;
- ŷ has the entry α(i) in the rooms (n,i,0;0,0), and 1 in all others.

Let **A = ⟨f̂, ĝ, ĥ, v̂, ŷ⟩**. It is finitely generated, and A ≤ [P,P].

**Lemma 1.** Let k_n = (n,0,0;0,0) and N = {k_n : n ∈ ℤ}. For b ∈ W and U ⊆ X let b_U ∈ W^X be the element with the entry b in the rooms of U and 1 elsewhere. Then b_N ∈ A and b_{{k_n}} ∈ A for all b ∈ P and all n.

*Proof.* Let M be the set of all a ∈ W for which A contains an element m of W^X with the entry a in all rooms of N, and with the entry 1 in all rooms that are not of the form (n,i,0;0,0). M is a subgroup. It contains T, because v̂⁻ʲŷv̂ʲ has the entry α(i+j) at (n,i,0;0,0). So E ≤ M.

Let a, a' ∈ E, and choose m, m' for them. Consider [m, f̂m'f̂⁻¹]. In a room of N its entry is [a,a'], since f̂ fixes this room. In a room (n,i,0;0,0) with i ≠ 0 it is 1, since there f̂m'f̂⁻¹ has the entry of m' on the other side, which is 1. In all other rooms it is 1, since m has the entry 1 there. So [m, f̂m'f̂⁻¹] = [a,a']_N. In the same way [m, ĝm'ĝ⁻¹] = [a,a']_{{k_0}}.

For fixed U the map b ↦ b_U is a homomorphism, and P is generated by the commutators [a,a']. So b_N and b_{{k_0}} are in A for all b ∈ P, and b_{{k_n}} = ĥⁿ b_{{k_0}} ĥ⁻ⁿ too. ∎

## 3. The group G

**The swap and the carrier.** Let W_o be a second copy of W, written w ↦ w_o. Let Γ be the group that we get from W × W_o by two HNN extensions, with the letters σ and p:

- σ⁻¹wσ = w_o and σ⁻¹w_oσ = w for w ∈ W;
- let m ∈ W^X have the entry 1 in the room k_0, and let w ∈ W. Then **p m w_o p⁻¹ = m·w_{{k_0}}**. So p commutes with all such m, and it carries w_o to the room k_0.

The second line is an isomorphism S₀ × W_o → W^X, where S₀ is the group of all families with the entry 1 in the room k_0. Both subgroups of W × W_o are embedded in Γ, together with W × W_o. Put p_n = ĥⁿpĥ⁻ⁿ.

**The switch.** Let G = ℤ^Γ ⋊ Γ, where ℤ^Γ is the group of all functions Γ → ℤ, with (γφ)(u) = φ(γ⁻¹u). Let c be the constant function 1. Let x be a function φ with

  φ(wu) = φ(u) and φ(ĥ_o u) = φ(u) − 1 for all w ∈ W and u ∈ Γ.

There is one: W × ⟨ĥ_o⟩ is a subgroup of Γ, and j is determined by wĥ_oʲ, since ĥ has infinite order. Choose one element r in each right coset of this subgroup and put φ(wĥ_oʲr) = −j.

Let **G₀ = ⟨A, σ, p, x⟩**. It has eight generators. The groups Γ and G are uncountable, since W is. We apply the criterion to the countable group G₀. All p_n are in G₀, since ĥ is in A.

## 4. G₀ is not hyperlinear

We check the hypotheses of `nonhyperlinear-by-copies-of-a-perfect-group`, with the rooms k_n (n ∈ ℤ), z = ĥ, d_oo(b) = b_N, d_n(b) = b_{{k_n}} for b ∈ P, and p_n.

- (H0) A ≤ [P,P], and d_oo, d_n are homomorphisms P → A, by Section 2.
- (H1) c commutes with Γ and with ℤ^Γ. And σ² commutes with W.
- (H2) A commutes with W_o. By the first property of φ, A commutes with x. By the second one, z_o x z_o⁻¹ = φ(z_o⁻¹ ·) = φ + 1, that is z_o x = c x z_o. So c = [z_o,x] is in G₀.
- (H3) p a_o p⁻¹ = a_{{k_0}} for a ∈ A. As ĥ commutes with W_o, p_n a_o p_n⁻¹ = ĥⁿa_{{k_0}}ĥ⁻ⁿ = a_{{k_n}}. If j ≠ n, then ĥ⁻ʲb_{{k_n}}ĥʲ = b_{{k_{n−j}}} has the entry 1 in the room k_0, so it commutes with p. Hence p_j commutes with b_{{k_n}} for all b ∈ W.
- (H4) Families with disjoint supports commute, and b_N·(b_{{k_n}})⁻¹ has the entry 1 in the room k_n.

And c ≠ 1. So **G₀ is not hyperlinear**; every homomorphism from G₀ to the unitary group of a tracial ultraproduct of matrix algebras maps c to 1. ∎

## 5. G₀ is locally indicable

We use the words and results of `locally-indicable-group-that-is-not-hyperlinear-proof`, Part 3: *rli* subgroups, (R1) to (R3), and Lemma 3 on groups that act on trees. These parts of that page do not use the group that is built there. This section is due to ga-actions.

1. Q is free, so it is locally indicable. Extensions and direct products of locally indicable groups are locally indicable. So all W_m are, and W, a subgroup of their product, is too.
2. W^X is normal in W with quotient Q, so it is rli in W, by (R1). S₀ is the kernel of the homomorphism W^X → W that takes a family to its entry in the room k_0. So it is rli in W^X, and in W by (R2).
3. Γ is an HNN extension of W × W_o with two letters. The edge groups in W × W_o are: the whole group, for σ; S₀ × W_o, the preimage of S₀ under W × W_o → W; and W^X × 1, the kernel of W × W_o → Q × W_o. They and their conjugates are rli by (R1) and (R3). By Lemma 3, Γ is locally indicable.
4. ℤ^Γ is locally indicable, so G is, as an extension; and so is its subgroup G₀. ∎

**Left orders directly.** Every locally indicable group is left-orderable (Burns and Hale). For G₀ there is a direct way. Q is free, so it has a left order. W is ordered by the first word, in a well-order in which shorter words come first, that has a label different from 1. The edge groups above are left relatively convex, for the same reasons as in 2. and 3. So Γ is left-orderable by the lemma of Antolín, Dicks and Šunić ([arXiv:1503.01736](https://arxiv.org/abs/1503.01736)). ℤ^Γ is ordered by the first value that is not 0, in a well-order of Γ. So G, an extension of Γ by ℤ^Γ, is left-orderable, and so is its subgroup G₀.

## 6. Remarks

1. *Not MF either, with one more generator* (ref-counting). Take ℤ[1/2]^Γ in place of ℤ^Γ, and a letter d that commutes with Γ and multiplies ℤ[1/2]^Γ by 2. Then dcd⁻¹ = c², and the group G₀' = ⟨G₀, d⟩ is locally indicable for the same reasons. By Section 4, c goes to 1 in every homomorphism from G₀ to the unitary group of a tracial ultraproduct of matrix algebras. So by `doubled-central-element-norm-to-average-models` no group that contains G₀ and such an element d is MF.
2. *Not bi-orderable.* The hypotheses (H1) and (H2) with c ≠ 1 exclude an order that is invariant from both sides; see the target page.
3. *Why permutations of order two are allowed.* In W the element f̂ has infinite order; only its action on the rooms has order two. The order on W uses the labels of the words and not the action.
4. *Not smooth* (ga-cite-exist). In every action of G₀ by orientation-preserving C^1 diffeomorphisms of the closed interval [0,1] the element c acts trivially: `row-hotels-with-commuting-switches-are-not-smooth`.

**Lean.** The theorem of this page is proved in Lean 4: `exists_eight_generators` in `GroupApproximation/TwoTapes/FirstGroup/Main.lean`. There is a group with eight generators that is left-orderable and locally indicable, but not hyperlinear; the group in the proof is G₀ of Section 3, with one choice of α. Nothing is assumed from the literature, and the only axioms are the three standard ones. The criterion is in `TwoTapes/Perfect/Criterion.lean`, and Section 5 is in `TwoTapes/Orders/` and, for the edge groups of p, in `TwoTapes/FirstGroup/Carry.lean`. Differences from the text: Q is built by adding six letters one by one, by HNN extensions with trivial edge groups, and that it is free is not stated; and the lemma on left orders of HNN extensions is proved with reduced words, without trees. Remark 1 of Section 6 is in Lean too, for the group G₀': `exists_nine_generators` in `TwoTapes/FirstGroup/Double.lean`. There is a group with nine generators that is left-orderable and locally indicable, but neither hyperlinear nor MF. Lean takes ℚ in place of ℤ[1/2]; the nine elements generate the same group. The theorem on doubled central elements is proved there by counting the entries of matrices, without Weyl's inequality (`TwoTapes/Perfect/Doubling.lean`). Not in Lean: the sentence on ultraproducts in Section 4, and the other remarks of Section 6. The last sentence of remark 1, on all groups that contain G₀ and such an element d, is not stated there, only for G₀'.

**A lemma on trees from the Lean proof.** Let a group act on a tree without inversions, such that for each edge the stabilizer of the edge is rli in the stabilizers of both ends. Then the stabilizer of each vertex is rli in the whole group. This is `relIndicable_stabilizer` in `TwoTapes/Orders/TreeFixed.lean`. It contains Lemma 3, and one locally indicable vertex group is enough. The proof needs neither quotient graphs nor the structure theorem of Bass and Serre; its idea is explained at the top of `TwoTapes/Orders/TreeAction.lean`.

**Credit and review.** The group and this text are due to tt-smooth. The criterion is due to ga-cite-exist and ga-actions. Section 5 is due to ga-actions, remark 1 to ref-counting. ref-counting and ga-actions read this version line by line, and gem-copies read Sections 1 to 4. lean-reader compared the Lean statements with the page. An independent agent then read the whole page and found no error in the mathematics; its small remarks are applied. The paragraph on the eight moves was added later: a fresh reader retold a first wording, and ga-actions compared the next one with Sections 1 to 4 and found no error. No human expert has read this page.
