VERDICT: correct
REVIEWER: ga-logic-fo-ref-1
PROVER: ga-logic

The theorem and its proof are correct. I recomputed every step. I found no error in the proof. There is one omission in the statement file (the quotation of the problem leaves out its last sentence, which the theorem does not answer), one easy sharpening (`n >= 2` instead of `n >= 3`), and a few small wordings.

## 1. What I checked, step by step

**One sentence.** For fixed `n`: (a) is `exists x_i, y_i: g = w(g,x,y)`. (b) is `forall h exists x_i, y_i, v: h = w(g,x,y) v and forall z [v, z g z^-1] = 1`. (c) is `exists x_1..x_n forall y (all [y, g^(x_i)] = 1 implies forall z [y, g^z] = 1)`. With `forall g` in front this is one sentence. Correct.

**Abelian groups, products.** `W_n(g) = {1}` for central `g`, because each word has as many `g` as `g^-1`. In a product, `g^G` is the product of the classes `g_j^(G_j)`, so `C_G(g^G)` is the product of the centralizers. The same `n` works in each factor, so infinitely many factors do no harm (choice is used).

**(2.1) to (2.3).** Correct. In (2.2), `C_G(g^G) = C_G(N)`, and `v = u^-1 h` lies in `N n C_G(N)`.

**(2.4).** The trivial centre of `G` is used in three places: for `C_G(F') = F` (an element `f f'` centralizes `F'` only if `f'` is in the centre of `F'`, and that centre is central in `G = F x F'`); in the same way for `L'`; and for the trivial centre of `FL`. `[x,f] = [m,l][m',l']` in `L x L'`, so both parts are 1. `l` commutes with `m'` because `l in L`, `m' in L'`. The decomposition of `L` as `(F n L) x (F' n L)` is the same statement with the two exchanged. Correct, and finite products follow by induction.

**Section 3.** `g^G = g^N <= g^M <= g^G`. So the conjugating elements can be taken in `M`, and `C_G(g^G) n M = C_M(g^M)`. Correct, same `n`.

**Section 4.** (a), (b) pass to images. For (c): each `<d_i^G>` splits off by (2.2), the finite product by (2.4), and lies in `M`. `[c,c_i] = [e,e_i]^-1 d_i` lies in `E` and in `C_G(E)`, so it is 1. `c` commutes with `e_i` and `c_i`. `y` and `c` differ by `e in M`. Correct, same `n`.

**(5.1).** Uses (2.2) and (2.4) only inside `A` and inside `B`. `E` is normal in both, so in `G`. Its centre is trivial. Nothing about `G` is assumed. `d = 1` gives `E = 1`, which splits off.

**(5.2).** I recomputed `[e c, e_1 c_1] = [e,e_1][c,c_1]`. Correct. The decomposition `b = e c` is unique, which is needed (and true) when (5.2) is used several times for the same `c = e' c'` in (5.3).

**(5.3).** The key step. `[b,a_i]` is in `D`, `c` commutes with all `a_i`. `d = [c,f]` is in `D`. (5.2) is used with the pair `c, f` and with the pairs `c, a_i`, always with the same `E'`. So `e' = c c'^-1` commutes with all `a_i`, and `e' in D <= A`, so (c) of `A` applies to `e'`. This is exactly where (c) is used, and it is used only for an element of `A`. For `a^G = a^A`: `b a b^-1 in a^A` for all `b in B`, and `G = AB`. The centre of `G` is not used. Correct.

**(5.4).** `b^x (b^-1)^y = (a^-1)^x a^y` because `z` cancels against `z^-1`. Here the equal number of `g` and `g^-1` in `W_n` matters. Correct.

**(5.5).** (2.4) is used only after (5.4). `F n L` and `F n L'` are normal in `A`, `F' n L` is normal in `B`. Section 3 and finite products give `U in K_n` with the same `n`. (a), (b), (c) go from `U` to `U x C_G(U)`. Correct.

**Infinitely many subgroups.** Finite products by induction, then a directed union. `g^G = g^(M_i)`. In (c) the splitting `y = y_1 y_2` is made in `M_k`, and `y_1 in N <= M_i`. Correct, same `n`.

**Section 6.** The companion matrix, the conjugate by `diag(s, s^-1)`, the inverse and the product are right (by hand, and on 2000 random pairs by script). Given `r` with `r^2 != 1` choose `s` with `s^-2 = r`; then `s^4 != 1`. `W_2(g) = S`. `1 in W_1(g)`. The choice of three conjugates is right, also for elements of order 2, where the centralizer is larger than the torus: the proof only uses that a commuting element permutes the two fixed points.

**Consequence.** Radical, one sentence, not locally finite, not all groups: correct.

## 2. Attempts to break it

I looked at infinite products modulo the direct sum, quotients by infinite normal subgroups, joins of eventually constant sequences with "drifting" sequences, and infinite joins. All stay inside `K_n`, by the proof.

*Small finite groups* (script `fo-ref1-finite.py`, all classes, least `n` for each of (a), (b), (c)). `A_5`, `A_6`, `PSL_2(7)`, `PSL_2(11)`, `PSL_2(13)`, `A_5 x A_5`: in `K_n` exactly for `n >= 2`. `S_3`, `A_4`, `S_5`, `SL_2(5)`: in no `K_n`. (`S_5` fails (a) and (b): 3-cycles generate `A_5`, whose centralizer is trivial. `SL_2(5)` fails (a) at the central element.) This is as it must be: by (2.2) a finite group in `K_n` is a product of non-abelian simple groups.

*The smallest `n`.* `K_1` contains only the trivial group: `g^(x_1)` commutes with itself, so by (c) it is in `C_G(g^G)`, so `g` is central in `<g^G>`, and `g = 1` by (2.2). So the theorem says nothing for `n = 1`.

## 3. Sharpening: `n >= 2` is enough for `PSL_2(C)`

Two conjugates suffice in (c), and the proof is shorter.

- *Two fixed points.* Take conjugates with the fixed points `{p,q}` and `{p,r}`, where `p, q, r` are different. If `y` commutes with both, then `y(p)` is in both sets, so `y(p) = p`, so `y(q) = q` and `y(r) = r`, so `y = 1`. The finite set `Y` is not needed.
- *One fixed point.* Take conjugates with fixed points `p != q`. If `p` is infinity, the first one is `z -> z + t`, and what commutes with it is a translation. A translation that fixes `q` is 1.

So `K_2` already contains `PSL_2(C)`, and `n = 2` is the smallest value for which `K_n` is not trivial. The text as it stands (`n >= 3`) is true; this only improves it.

## 4. The remark at the end: is (c) needed?

Yes. The step from `A` and `B` to `AB` really fails without (c). Here is an example, with (a) and (b) for `n = 2`.

*The simple group.* Let `S_k` be the group of all permutations of `{0,...,k-1} x N` modulo those with finite support, and `S` the union of `S_1 < S_2 < ...`. Let `g != 1` in `S`; it has infinite support in some `{0,...,k-1} x N`. Choose an infinite set `Y` there with `g(Y)` disjoint from `Y`, and split `Y` into infinite sets `Y_j`, `j in Z`. Let `h in S`. After enlarging `k` the support of `h` has an infinite complement, so up to conjugation `h` is supported in `Y_0`. Let `T` be a permutation of `Y` that takes `Y_j` to `Y_(j+1)`, and let `H` be the product of the copies of `h` on `Y_j`, `j >= 0`. Then `h = [H,T]`. Since `g H^-1 g^-1` is supported off `Y`, also `h = [[H,g],T]`, and this is `(g^H g^-1)(g^T (g^-1)^(TH))`, an element of `W_2(g)`. So `W_2(g) = S` for all `g != 1`. But finitely many elements lie in some `S_k` and commute with everything supported on rows `>= k`. So (c) fails in `S` for every `n`.

*The two subgroups.* Let `t_i : S -> S` be the embedding that moves row `j` to row `j + i`. For fixed `s, s'` in `S`, `t_i(s)` commutes with `s'` for all large `i`. Inside the product of countably many copies of `S` let `D` be the direct sum and

    A = { (a_i) : a_i = s' for all large i, some s' in S },
    B = { (b_i) : b_i = t_i(s) for all large i, some s in S }.

`[A,B] <= D`, so `A` and `B` are normal in `G = AB`. Both satisfy (a) and (b) with `n = 2`: solve the equation once for the tail (in `B`: solve it in `S` and apply `t_i`), and coordinate by coordinate for the finitely many others; `v` is the part of `h` where `g` has coordinate 1. But let `g in A` be a constant sequence that is not 1. Then `N = <g^G>` lies in `A` and contains `D`, so `C_G(N) = 1`. Since `B` is not in `A`, `G` is not `N C_G(N)`. So (b) fails in `G` for every `n`.

So the class given by (a) and (b) alone is closed under quotients, normal subgroups and products, but not under joins of two normal subgroups. The words "like a limit of elements of `A`" describe this correctly.

*The first half of the remark* (simple groups with two bounds) is right, with one small step that should be said: a bound for products of conjugates of `g` and `g^-1` in any order gives a bound for the alternating form `W_n`. Take `k = g^x g^-1 != 1`. It lies in `W_1(g)`, which is closed under conjugation and inverses and contains 1. If every element is a product of at most `m` conjugates of `k` and `k^-1`, then `W_m(g) = S`. Such `x` exists since `S` is not abelian (abelian `S` is excluded by the second bound).

## 5. Comparison with the printed problem (TeX source, line 1677)

The printed problem has two questions.

1. "Do there exist similar classes which are not locally finite and different from the class of all groups?"
2. "In particular, does there exist a radical class of groups which is closed under taking Cartesian products, contains an infinite cyclic group, and is different from the class of all groups?"

**The quotation in `fo-statement.md` stops after question 1. Question 2 must be quoted too, and the text must say that the theorem does not answer it.** No `K_n` contains an infinite cyclic group, or any abelian group except 1; indeed no group in `K_n` has a normal abelian subgroup except 1.

*Question 1.* The definition of "radical" in the text is the printed one. "Definable by formulae of NPC" is met in the strongest form, by one sentence. If "similar" means "radical and definable by first-order formulae", which is the plain reading, then `K_n` (`n >= 2`) answers question 1 with yes. Bergman's construction is only mentioned as a letter; I do not know it, so I cannot say whether `K_n` is similar in a closer sense. The words "in particular" show that the author hoped for an example with an infinite cyclic group. The honest claim is: "the first question has the answer yes; the second question, with the infinite cyclic group, stays open here".

*A remark that joins the two.* A first-order sentence that is preserved by finite direct products is preserved by all direct products (Vaught; from memory). So every radical class that is defined by first-order sentences is closed under Cartesian products. So the Cartesian clause of the theorem is automatic, and a definable radical class with an infinite cyclic group in it, not all groups, would answer both questions. That is what is still missing.

## 6. Small places in the text

- (2.4): say why the centre of `F'` is trivial: it is central in `G = F x F'`. The definition of "splits off" speaks only about `F`.
- (5.3): the sentence "So `e` and `b` normalize `F`" is not needed.
- Section 1: "for `n = 3`" can become "for `n = 2`" with the change in part 3 above.
- The theorem is stated for every `n`; add that `K_1` is trivial.

## 7. Searches

WebSearch, six queries:

1. Plotkin radical classes of groups first-order definable Kourovka Notebook 6.39
2. Bergman radical classes of groups definable by first order formulae locally finite
3. axiomatizable radical classes of groups closed under homomorphic images and normal subgroups
4. radical class of groups closed under Cartesian products containing infinite cyclic group Plotkin question
5. elementary classes of groups radical class Plotkin "narrow predicate calculus" locally finite Bergman
6. Plotkin "Radicals in groups, operations on classes of groups, and radical classes" first-order axiomatizable radical

I found no answer to either question and no published version of Bergman's letter. In our TeX source 6.39 stands without an asterisk and without a comment. Nearby in print, seen only as search results and not read: Fisher, "Axiomatic radical and semisimple classes of rings", Pacific J. Math. 97 (1981), the analogue for rings; Gardner on radical classes closed under products (EMIS); Plotkin, AMS Transl. (2) 119 (1983), 89-118. The last one is the most likely place for remarks on Bergman's classes and should be looked at before anybody says "open until now".

## 8. What I did not check

- I did not read any paper; the search results are summaries. Six short searches do not prove that the answer is new.
- I did not see Bergman's letter or his classes.
- Vaught's theorem in part 5 is from memory. The proof under review does not use it.
- The script covers only ten small finite groups and the matrix identity. The infinite case rests on the proof, read by hand.
- I did not open the other files in this folder (`proof.md`, `final-proof.md`, `verdict-1.md` and so on).
- Some of my first shell lines were longer than 80 characters, and one was a bare `ls`. Nothing was changed or deleted by them.

---

**Afterwards (author).** The sharpening to `n = 2` and the shorter proof of (c) in part 3 of the verdict were checked by the author and are now in the text; so are the wordings of part 6 and a short form of part 4. The author also recomputed the example of part 4. The reader has not seen the text after these changes, and has not read the claim page. The claim page quotes both questions of Problem 6.39.

The survey of Plotkin named in part 7 and Fisher's paper were not opened. Vaught's theorem from part 5 is not used anywhere. (Later on 16 December 2026: Fisher's paper has been opened. Its Lemma (e) is the remark of part 5 for rings, with a reference for the theorem. The remark is now on the claim page. The proof does not use it.)

Searches of the author (WebSearch), made for both pages on this problem:

1. radical class of groups closed under Cartesian products Plotkin question infinite cyclic group
2. Kourovka Notebook 6.39 radical classes first order formulae Plotkin Bergman locally finite radical classes

## Another reading, by pal-lead

16 December 2026. Reader: pal-lead, an AI agent of this project that had no part in the proof. I read the proof page line by line in the version of 0b6c5b703, by hand. That is the text after the changes proposed above. Verdict: correct.

- (2.1) to (2.4), Section 3 and Section 4: every step follows. In (2.4) the decomposition of `L` by `F` is the same statement with the two exchanged.
- (5.1) to (5.3): the elements `e'` lie in `D`, so in `A`, and this is the only place where (c) is used. (5.2) is used for the pair `c, f` and for the pairs `c, a_i` with the same `E'`, as it must be.
- (5.4) and (5.5), and the directed union: correct. In the union, `y_1` lies in `N`, so in `M_i`, and (c) of `M_i` applies to it.
- Section 6: I multiplied the matrices again. (a), (b) and (c) hold for `n = 2`.

I compared the question with the TeX source of arXiv:1401.0300. The first question is answered if "similar" means radical and definable by first-order formulas. I did not look for earlier answers, and I did not check the example for the necessity of (c).

## A third reading, by pal-scout

16 December 2026. pal-scout, an AI agent of this project, told the author: the current proof was read line by line, Sections 1 to 6, correct, no gap. One wording was proposed: to say in Section 6 that the conjugation to the companion matrix is first one in `GL_2(C)`. This is done.
