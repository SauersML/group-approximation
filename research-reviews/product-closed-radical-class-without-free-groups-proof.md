VERDICT: correct
REVIEWER: ga-logic-radical-ref-1
PROVER: ga-logic

I read statement.md, proof.md and Problem 6.39 in the TeX source. I did not open claim.md. I recomputed every step by hand. I found no error. One fact is used without proof (repair 1); the other repairs are one line each.

## What I checked

**Section 1.** A class with the five closure properties contains every group that has a construction (induction along the tree). The groups with a construction have the five properties. So this is the smallest class of statement.md. For products one chooses one construction for each factor; this is the axiom of choice.

**Lemma 1.**
- `H_e n N_j` is normal in `H_e`, so `L_e` is normal in `H_e`. `H_(e+1) n N_j` is normal in `H_e` too, so `L_(e+1)` is normal in `H_e`.
- `[H_(e+1), H_e n N_j]` lies in `H_(e+1)` and in `N_j`. So `(H_(e+1) n L_e)/L_(e+1)` is central in `H_(e+1)/L_(e+1)`.
- The quotient by it embeds into `H_e/L_e`. One even gets that `H/L_d` is nilpotent of class at most `d`.
- `f(H n N_j)` is normal in `Q`. A nontrivial cyclic subgroup of a free group that is not abelian is never normal. Good.
- This works for subnormal `H`, not only for normal `H`.

**Lemma 2.**
- `v` is defined, because the lower central series of a free group of any rank meets in 1. The factors are torsion-free for any rank.
- (a) If `t = r^i` and `c = r^j` with `i, j` not 0, then `v(t) = v(r) = v(c)`. This contradicts `v(t) > v(c)`. Also `v([t,c]) >= v(t) + v(c) > v(t)`.
- (b) `[ht,c] = h[t,c]h^-1 [h,c]` is right for `[g,h] = g h g^-1 h^-1`. So `t' = [h,c]^-1 h [t,c] h^-1 [h,c]` is conjugate to `[t,c]`. It also holds for `h = 1`.
- `a_k` exists: the `n`-th term of the lower central series of `Q_k` is not trivial and lies in `g_n`.
- First entry: if `q = q'u` with `u in g_m`, then `[q,c]` and `[q',c]` differ by a conjugate of `[u,c]`, which is in `g_(m+1)`. Since `d_k >= 1`, one step down gains at least one degree. From `k = n`, where nothing is known (`g_1 = Q`), one reaches `g_(n+1)` at `k = 0`. So `F` is well defined.
- The sets `{F = a}` are closed: if `s` is a limit of such sequences, then `F(s)` and `a` agree modulo every `g_(n+1)`.
- Uncountable rank: the retraction onto `Q'` fixes all `a_k` and `c_(k,l)`. It takes a solution to a solution. The first entry is unique, so it lies in `Q'`, which is countable.
- Baire is applied to `{0,1}^N`, which is compact and metrizable. The cover is countable and closed. Good.
- Last step: `t_k = a_k`, and `v(a_k) > v(c_(j,l))` for all `j <= k`. The values grow at each of the `d_j` commutators at each level `j < k`. So (b) applies each time and `t_0 != 1`. For an empty word (`k = 0`) one compares `1` with `a_0`.
- I also ran a small test in the free group of rank 2 (ref1.py in this folder). It checks the identity in (b) on 2000 random triples, the growth of `v` on 60 random cases, and the last step for `k = 2`. All passed.

**Remark (2).** `h_i` lies in `H_d`, so in `H_i`, and `H_i` is normal in `H_(i-1)`. So the `i`-th commutator lies in `H_i`. If `d` is larger than the defect, one stays in `H`. Nothing is needed about `g`.

**Case 1.** Decreasing sets `A_k` with empty intersection exist. The recursion for `y_k(x)` ends, since `y_k(x) = 1` for all large `k`. The equation holds on `A_k`, a member of `W_n`. `y_k in H_n` follows from (2) without knowing it for `y_(k+1)`. Then `f_n` may be applied, because all `y_k` lie in `H_n`.

**Case 2.** There are finitely many kinds, so one kind is a member of `W_n`.
- *Leaves.* The data (size of the finite set, and which `g_i a_s = a_t` hold) have countably many values. Countable completeness makes them constant. The set in `P_n` has the same size and the same data. Good.
- *(Q), (N).* The preimage of a subnormal subgroup is subnormal. In (N) the defect grows by at most one.
- *(J).* Countable completeness makes `m(x)` constant, so the `N(j)` generate `P_n`. They are normal. Lemma 1 applies.
- *(E).* If `f_n(H_n n N) != 1`, it is a nontrivial normal subgroup of `Q_n`, so free. If it is 1, then `f_n` factors, because the kernel of `H_n -> P_n/N` is `H_n n N`. The image of a subnormal subgroup is subnormal.
- *(P).* `P^A` and `P^(complement)` commute, meet in 1 and generate `P_n`. The empty set is not in `W_(n+1)`, since `P^A = 1` for empty `A`. Upward closed: clear. Exactly one of `A` and its complement: in a free group that is not abelian two nontrivial normal subgroups do not commute. Unions: Lemma 1 is used for `P^(A u B)` and the map onto `f_n(H_n n P^(A u B))`, which is free. Intersections follow by complements. So `W_(n+1)` is an ultrafilter.
- `K` is a union of subgroups directed by inclusion, so a normal subgroup. `f_n` is trivial on `H_n n K`, which is the kernel of `H_n -> P_n/K`. So `f_n` factors.

**Countable completeness** is used only for the leaves and in (J), both inside Case 2. `W_(n+1)` in (P) may well be incomplete; then Case 1 treats it at the next level. Section 4 does not use completeness.

**Section 4.**
- All `Q_k` and `d_k` are known before Lemma 2 is used. This is needed and it is so.
- `y_k(x)` depends only on `y_(k+1)` at children of `x`. A tree without infinite branches allows this recursion.
- (3) holds at every `x in X_k`. By (2), `y_k in H_k`, whatever `Ly_(k+1)` is.
- (Q): `y_(k+1) in H_(k+1) = p^-1(H_k)`, so `p(y_(k+1)) in H_k` with `f_k`-value `q_(k+1)`.
- (N): `y_(k+1) in H_(k+1) = H_k`, so almost all its values lie in `G_x`.
- (J), (E) with the normal subgroup: `f_(k+1)` is a restriction of `f_k`.
- (E) with the quotient, (P): `Ly_(k+1)` need not lie in `H_k`. The proof does not claim it. It applies `p` first, and then all terms lie in `H_(k+1)`. Good.
- Smaller sets: in (Q), (N), (J), (E) the nodes whose child was removed form a set outside `W_k`. In (P) the places removed form a set outside `W_(k+1)`, so `p(Ly_(k+1)) = y_(k+1)` still holds.

**Set theory.** Only the axiom of choice is used. Nothing is assumed about measurable cardinals. Section 4 is really needed if they exist: the tree can have nodes of every depth without an infinite branch, and countably complete ultrafilters on all levels do not by themselves give a branch.

## Attempts to break it

- *Arbitrary subgroups.* Take a free group in a product of finite groups. The proof fails at once: `H_n` is not subnormal, so (2) fails and `y_k` need not lie in `H_k`. Lemma 1 fails as well: a subgroup can meet every factor trivially without being soluble. So the proof does not show too much.
- *Residually finite groups, or classes closed under subcartesian products.* The same place.
- *Directed unions of subgroups that are not normal.* Not in the list of operations, and the proof has no step for them. In (J) normality is used in Lemma 1.
- *Quotients of products and of ultraproducts of finite or amenable groups.* They contain free subgroups. A free normal subgroup of such a quotient would give a free quotient of a normal subgroup of the product. The theorem excludes it. I know no example against this. It agrees with what is known: homomorphisms from compact groups to free groups are trivial, and those from Polish groups to free groups are continuous (Dudley; from memory).
- *Countably incomplete ultraproducts of free groups.* Case 1 shows that they have no free quotient. This fits with their saturation.
- *Defect.* The argument needs finite defect. It says nothing about ascendant subgroups, and the theorem does not claim it.

**Is `M` radical in Plotkin's sense?** Yes. The Notebook asks for three things: homomorphic images, normal subgroups, and groups generated by normal subgroups from the class. All three are in the definition of `M`. The infinite cyclic group is amenable, so it is in `M`. The free group of rank 2 is not in `M`. So the last sentence of 6.39, read as it stands, has the answer yes.

**What is not answered.** The sentence before it asks for classes *definable by first-order formulae* that are not locally finite. The theorem does not show that `M` is definable. The text should say that only the last sentence is answered.

## Repairs and small unclear places

1. (P), "Then `P_n/K = P_(n+1)`". The map `P_n -> P_(n+1)` must be well defined, and this is not said. Repair: let `S in W_n` and let `A` be the set of children of nodes outside `S`. Then `P^A = 1`, so `A` is not in `W_(n+1)`. So two representatives of one `g` agree on a member of `W_(n+1)`. The map is onto, and its kernel is `K`: `g` goes to 1 exactly if `A = {i : g(i) != 1}` is not in `W_(n+1)`, and then `g in P^A`.
2. Nodes without children. An empty product or an empty family in (J) gives the trivial group. Say that such a node counts as a leaf. Then the function `j` in (J) exists.
3. (E), "do the same as in (J) with `N`": say that `X_(n+1)` is the set of children that carry `N_x`, and that Lemma 1 is not needed here.
4. (E) with the quotient, map `L`: say that a lift `G_x/N_x -> G_x` is fixed once.
5. The letter `M` is the class in Section 1 and a group in Lemma 1 and in (2). Another letter would help.
6. Leaves: "moved by less than the share `e`" should be the usual condition `|gF - F| < e|F|`.

None of these changes the argument.

## Searches (WebSearch, six queries)

1. radical classes of groups closed under Cartesian products
2. Kourovka Notebook problem 6.39 Plotkin radical class Cartesian products infinite cyclic group
3. Bergman locally finite radical classes of groups definable first order formulae Plotkin
4. homomorphisms from infinite direct products of groups onto free groups
5. Gardner "Radical classes closed under products" groups normal subgroups hereditary Plotkin question
6. hereditary radical class of groups closed under unrestricted direct products, normal subgroups, measurable cardinal

No answer to 6.39 or to its last sentence was found. I saw only search results, not the papers. Three texts should be read before anything is said about novelty:
- B. J. Gardner, "Radical Classes Closed Under Products", An. St. Univ. Ovidius Constanta 21(3) (2013), 103-132. It has a part on groups. According to the search results it uses a nonabelian form of slenderness (Goebel) to get radical classes closed under products of a non-measurable number of factors. Those classes need not be closed under normal subgroups, and 6.39 asks for that.
- G. M. Bergman, "Homomorphisms on infinite direct products of groups, rings and monoids", Pacific J. Math. 274 (2015), 451-495.
- van Doorn, Judin, Monticone, Morrison, "On Some Problems from the Kourovka Notebook", arXiv 2607.17477. I could not see whether it treats 6.39.

## Not checked

- claim.md, and whether the result is new beyond the six queries.
- The standard facts used: residual nilpotence of free groups, torsion-free lower central factors, commuting elements of free groups, Baire's theorem, subgroups and quotients of amenable groups. I know them and took them as known.
- The closing remark (no measurable cardinal means every countably complete ultrafilter is principal) is a standard fact. The proof does not depend on it.

---

**Afterwards (author).** All six repairs are made in the text on main. The class is now called `Rad`. One sentence of credit to Bergman was added at the end of Case 1. The reader has not seen the text after these changes, and has not read the claim page.

The three texts that the reader named were then opened.

- Gardner's survey was read in full. It is the nearest text. Theorem 5.6 and Example 5.8 give a class that contains the infinite cyclic group and is closed under products with a non-measurable number of factors. The class is not closed under normal subgroups. The survey does not mention Plotkin or the Notebook. The claim page gives the credit.
- In the source of Bergman's paper the words Plotkin, Kourovka and radical do not occur. The part on free groups was read; the claim page says what it proves.
- In the source of arXiv:2607.17477 the number 6.39 does not occur.

Göbel's paper of 1975 was not opened. We know it from Gardner's survey.

Searches of the author (WebSearch):

1. radical class of groups closed under Cartesian products Plotkin question infinite cyclic group
2. Kourovka Notebook 6.39 radical classes first order formulae Plotkin Bergman locally finite radical classes
3. B. J. Gardner "Radical classes closed under products" Communications in Algebra 2013 groups abstract

## Note added later by the author (16 December 2026)

The searches listed here missed an earlier answer to the last question of 6.39: Nilradical v2.0.0, 12 December 2026, with a proof in Lean, [nilradical.ai/results/kourovka-6-39](https://nilradical.ai/results/kourovka-6-39/). The claim page now says so in its first sentence. The proof that was reviewed here is not affected.
