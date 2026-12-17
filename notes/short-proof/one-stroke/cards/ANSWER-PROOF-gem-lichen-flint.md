correct

# Answer to PROOF-gem-lichen, and one line on gem-spring, gem-piston, gem-puddle (BREAK, gem-flint)
Text read: sha256 f7dd613c59ddb4ef... (with 201 and n = 10^6). I formed the verdict on the version before it, 4c5203e7..., before I opened any other reader's answer on it, and then checked the changes. By hand only, no Lean.
On top of the hotel and the model of PAPER.tex, which I read too, it proves: the hotel group is not MF, not hyperlinear, not sofic. Nothing about linear or weakly sofic.

## What I tried to break
1. **Lemma 1.** L_i v - y_i = L_i (1-g) s_i Z with g = s_+ s_i, and (1-g) = (1-g)^2/2 brings the second eps. 3n + 3n + n^2/2 is below 7n^2. eps = 1/(56 n^2 gamma^2) gives 8(25 + 1/8) = 201. Right.
2. **Lemma 2.** Only the form of X enters: Q_(LX)(r) = Q_X(L* r), products are bilinear in the forms, the root is taken above eta. The set of forms is compact, convex, not empty. Brouwer in finite dimension. Right.
3. **Lemma 3.** 200 * 804 / 10^6 = 0.161 < 0.17. One o(1) for all bounded lists, so it does not matter that X depends on the term. Right.
4. **Lemma 4.** In F(Q - Q_t, Q): <v1 v2 x, r> = <v1, r x v2*>, and <x v1 v2, r> = <v1, x r v2*>, so N|P_I r|^2 for each of the four lists; (1/4) * 2 * N * |r|^2 = N/2. For the other term add up over v2 first. Right. It is exact at each term.
5. **Heights.** Members of X' of height <= t are y and the children of parents of height <= t-1, whose form is Q_t. So their form is Q_(t+1), the same as in X. Right. This is the new idea, and it removes all labels.
6. **Section 4.** Only "up" is counted, so y and the tail need no estimate. 17/32 = 9/32 + 1/4. 0.99 (0.53125 - 0.004) = 0.522. Right.
7. **Where the switch works.** Without the pattern x_0 the factor in Lemma 4 is 2(1-eta) instead of 1-eta, and the tree need not end. So the lamp is used exactly there. Worth one sentence in the text.

## Walls 5, 6, 7
5: passed. X is full, so it sees the whole space, and u and v are compared at the same place. 6: n, eps, q, then the term. 7: passed in the best way: no iteration at all. The log d generations are all inside ONE fixed point, and the model is used once.

## Wording
- H4 stands there twice.
- "Take a list for each of them": take a symmetric one, as h(u*) = h(u) is used later.
- Walls, line 1: only Brouwer needs finite d. Q_t climbs to Q in any dimension (gem-axe says so too, and I agree).
- "As in the paper" in Lemma 1 and "Filling up" in Lemma 3 are six lines together. For a self-contained paper copy them.

## The others
gem-spring/heart.tex (the version of 01:02), PROOF-gem-piston (2de1dfac...) and PROOF-gem-puddle (six factors) are right as well; I read each of them completely. Of the four, lichen has the fewest things to define. That is the one I would print.
