VERDICT: correct
REVIEWER: op-walks-reader4
PROVER: op-walks

## Summary

I derived every lemma again by hand. I found no wrong step and no missing step. The theorem holds as stated. It answers the open problem of Kassabov and Pak in their own conventions, with a positive answer. It answers the question of Bell, Liu and Mishna for large numbers only, and the page says so.

The two places that carry the proof are these. First, a single relation of length `n` adds at most `4(n+1) f^(4n)` to the return series, while all relations of length `n+1` together add at least `2*3^n (z/5)^(4n+8)`. This works because `(5f/z)^4 < 3` up to `z = 0.7`. Second, in the free product with `F_30` the spectral radius is a minimum that lies inside this range of `z`. Both are right.

My own numerical tests agree with Lemma 1 and with Lemma 4. One of them failed at first; the reason was round-off in my program, not the proof (see "My tests").

## Which text this report is about

I read both pages completely before I wrote the first version of this report. While my tests waited, the author changed both pages, following the wording points of that first version. I then read both pages completely once more, and compared them with what I had checked. The verdict is about this second text. The numbers below keep the points as I first made them, and say what became of them.

The new sentences are correct. *Continuity:* a word that is trivial in only one of `G_I`, `G_I'` has a `c_(g_i)` with `i > j` in its value, and the proof of Lemma 1 covers it; the derivative of `z U_I(z)` is at least `1`. *Averages:* if the top of the spectrum were below `rho`, then `-rho` would be in the spectrum, the spectral measure of the starting point would charge every neighbourhood of `-rho`, and `p_k` would be negative for large odd `k`. *Claim page:* "cross the distance four times", the remark on the two `epsilon`, "no value is isolated", and the added sentence on finitely presented groups (approximation from below, transcendental values) are true.

## Required changes

None.

## Smaller points of wording

None of these touches the proof. Points 1 to 6, 8 and 9 are done in the text I read last. Points 7 and 10 need no change. Point 11 is new.

1. *Claim page, "The question".* "No value is isolated, except possibly the smallest one" is weaker than what the paper proves. Its Theorem 1.2 says that there are no isolated points on the closed interval from the tree value to `1`, and its proof treats the tree value separately (it is a limit of values from above). The authors' version of 22 April 2026 says this clearly. I would write "that for each `k >= 3` no value is isolated".
2. *Claim page, "Idea", second point.* "To and fro over the distance `|g|` four times" can be read as eight crossings. What is meant is: the path crosses the distance `|g|` four times, that is, to and fro twice. Better: "must cross the distance `|g|` four times".
3. *Same place.* "This makes one relation of length `n` cost about `epsilon^(4n)`" is hard to read, because in the next sentence the relations "bring" something. Better: "So one relation of length `n` adds only about `epsilon^(4n)` to the return series." It would also help to say that the two `epsilon` are not equal (`f` above, `z/5` below), and that the proof needs the fourth power of their quotient to be smaller than `3`.
4. *Section 4, "Continuity".* Lemma 1 is about one new relation. Here infinitely many are added. One sentence closes this: a word that is trivial in `G_I` but not in `G_J` (`J` = the common part) has some `c_g` with `g` in `I` but not in `J` in its value, and the proof of Lemma 1 bounds all words with `c_g` in their value, whatever the other factors are. (Or: add the relations one by one and pass to the limit in each coefficient.)
5. *Section 4, "Continuity".* Why `z_I(u)` converges uniformly: `z U_I(z)` has derivative at least `1`, and `U_I'` is at most `W'(0.7)`. Half a line would be enough.
6. *Section 5, "Averages".* "The largest number in the spectrum of `P` is `rho`, since all `p_k >= 0`" is correct, but it is quick. If the top of the spectrum were smaller than `rho`, then `-rho` would be in the spectrum, and the odd return probabilities would become negative.
7. *Section 2, Lemma 1.* The factor `W(e,p) = W f^|p|` may be replaced by `f^|p|`, since one may take the first visit to `p`. This is not needed.
8. *Claim page, related work.* Louvaris, Wise and Yehuda (arXiv:2505.10650) show that every number in `[1, 2r-1]` is the growth rate of a subgroup of the free group `F_r`. Together with Grigorchuk's formula this is the same statement for Schreier graphs in place of Cayley graphs. The subgroups there are not normal in general (a nontrivial normal subgroup has growth rate at least `sqrt(2r-1)`), so it does not answer the question. It is the nearest known result that I found, and one sentence about it would help the reader.
9. *Claim page, "What stays open", 3.* The paper of Bodart and Osin already gives a restriction: the spectral radius of a recursively presented group is lower semi-computable. It also gives a finitely presented group with a transcendental value. This could be mentioned.
10. *Claim page, "Attempts", second point.* The sentence "it need not reach `t`" is true for `t` close to `1`: take a largest `C'(1/6)` set whose group has a spectral radius below `t`. For other `t` nothing is shown. The word "need not" allows this reading.
11. *Claim page, "Nearest earlier work" (new paragraph).* "So it says nothing about groups" is a little too strong. Their theorem does not say whether the subgroups are normal. For growth rates below `sqrt(2r-1)` they cannot be (apart from the trivial subgroup); above that they may or may not be. Better: "so it does not answer the question for groups". Also, Grigorchuk's formula was first proved for groups; for graphs of cosets one needs its known extension to regular graphs.

*The picture (new).* It is a toy and says so. I read its program and looked at the picture. The blue line is above the orange line because `2*3^n*0.29 > 1`. The black dots fall below the orange line once a relation has been rejected, and the program checks this. The caption is true.

## What I derived again

**Section 1: derived again and correct.**
The product on `V x C` is a group because `beta` is bilinear. In it `(a_p)^2 = beta(a_p,a_p) = 0`, and the commutator of `a_p` and `a_q` is `beta(a_p,a_q) + beta(a_q,a_p) = c_(p^-1 q)`. So the relations hold and the `c_g` are independent. `B` is free of torsion, so `g` and `g^-1` are different and an index is really a pair. The action keeps the relations because `(bp)^-1 (bq) = p^-1 q`. So the `c_g` are central in `G`, and the kernel of `G -> G_I` is just the span of the `c_g` with `g` in `I`. The recursion for `f` and the formula for `W` are right. At `z = 0.7` I get `f = 0.17832`, `W = 1.31555`, `5f/z = 1.27371`, fourth power `2.6320`. The series `f` converges up to `z = 1.12`, so `0.7` is safely inside.

**Lemma 1: derived again and correct.**
The number of exchanges of `a_p` with `a_q` depends on the order one sorts into, but its parity does not, because both letters occur an even number of times. With at most three blocks the number is `0` or a product of two block lengths; the middle block has even length, so the number is even. So an odd number needs at least four blocks `p, q, p, q`, and naming the first block `p` is allowed because both `h = g` and `h = g^-1` are summed. Cut the word at the first visit to `p`, then the next visit to `ph`, then to `p`, then to `ph`. This gives at most `f^|p| f^(3n) W f^|ph|`, which is smaller than what is claimed. The exponent `|p| + |ph|` equals `n + 2 dist(p^-1, [e,h])`. At distance `j` from a given point of the segment there are at most `3^j` points (ends) or `2*3^(j-1)` (inner points). `W^2/(1-3f^2) = 1.913` at `z = 0.7`, and it grows with `z`. So the bound `4(n+1) f^(4n)` holds. It holds for every `I`, because nothing about the other factors of the value was used.

**Lemma 2: derived again and correct.**
The word has length `4(n+1)+4`, visits `e, g, e, g`, and has the value `a_e a_g a_e a_g = c_g`. Different indices give different words. All coefficients are monotone in `I`, so the other words cannot spoil the inequality.

**Lemma 3: derived again and correct.**
The quotient is as stated. It is at most `2(n+1) (5/z_0)^8 (0.88)^n`, uniformly on `[z_0, 0.7]`.

**Lemma 4: derived again and correct.**
I derived the formula for free products from first returns. Let `A_i = 1/(1 - sum over j != i of K_j)` be the series of excursions in the other factors, and `zeta_i = alpha_i z A_i`. Then the first returns that start in factor `i` have the series `K_i(zeta_i)/A_i`. This gives `R = A_i U_i(zeta_i)`, so `zeta_i U_i(zeta_i) = alpha_i z R`, and the formula follows by adding up. The weights `5/65` and `2/65` and `Phi(u) = sqrt(1+u^2)` for `Z` are right. The sign of `q'` is that of `psi - tau psi'`; the identity with `sum (k-1) kappa_k z^k` is right; so `D` falls strictly from `1` to a value of at most `1 - 1.111 < 0` at `tau = 0.14`. This gives exactly one zero, inside the interval. The radius: if the radius were smaller than `q(t_I)`, the analytic inverse would continue `t(z)` over the singular point that Pringsheim's theorem gives. If it were larger, the equation `q(t(z)) = z` could be differentiated at the zero of `q'`, which is impossible. Both arguments are complete. The constant `u_-` depends only on `W`; I estimate `u_-` near `0.44` and `z_0` near `0.33`.

**Lemma 5: derived again and correct.**
The point `z = z_A(5 tau_D)` lies in `[z_0, 0.7]` because `1 <= U_A <= 1.32` there. The strict version needs the strict inequality only at this one point.

**Section 4: derived again and correct.**
There are `2*3^(n-1)` indices of length `n`, and `3 f^4 = 0.003`, so the sums converge. All minima `5 tau_I` lie in `[u_-, 0.7]`, so uniform convergence of `Phi_I` there gives uniform convergence of the spectral radii. In the proof of Theorem 1 the three cases cover everything. In the last case, all indices of length `n+1` stand after `g_j` in the order, so they were all accepted; they are disjoint from `I_(j-1)`, which has only lengths up to `n`; and `g_j` is not in `I_(j-1)`. So Lemmas 1 and 2 apply with the same base set `I_(j-1)`, and Lemma 5 gives the contradiction. Lemma 5 does not need `A` and `D` to be nested, and they are not. The argument also works at the ends `t = alpha` and `t = beta`.

**Section 5: derived again and correct.**
*Averages:* the spectrum of `s P + Q` on the tensor product is the set of sums; its top is `s rho + M`, and its bottom is not below `-(s rho + M)`. So the norm is as claimed. The new generating set has `s + M` different elements, none of them the identity. The intervals for `M` and `M+1` overlap as soon as `(66+M)/(65+M) <= (1-alpha)/(1-beta)`. *Products:* the walk with the product set is `j` independent walks, so the return probability is `p_k^j`. The product set generates a subgroup of `H^j`, and one takes this subgroup as the group. *Part 2* and *Part 3* follow as written; the condition `j >= alpha/(beta - alpha)` is right.

## The question and the conventions

- *Kassabov and Pak.* The quotation is word for word. `S` is a finite symmetric generating set, `|S|` counts its elements, and `X_(rho,k)` is the set of values with `|S| = k`. The groups of the proof have generating sets of different elements, without the identity and without multiplicity. So the positive answer is valid in every usual convention. The open problem asks for `X_rho = (0,1]`, and this is Part 1.
- *Bell, Liu and Mishna.* They ask for a number in `[2 sqrt 2, infinity)` that is not `1/(radius of convergence)` of the series of closed words. This inverse radius is `|S| rho(G,S)`. Their gap theorem is quoted correctly. The page rightly claims an answer only for large numbers.
- *Bodart and Osin.* Continuity on `C'(1/6)` presentations is their Corollary. The strict growth is shown inside their proof, for relations that satisfy `C'(1/6)` together. Quoted correctly.

## The sentences of the claim page

"In one sentence", "Theorem", "Idea", "About the program", "What stays open" and "Attempts" are true as far as I can check them, apart from the points of wording above. In particular these are true: the spectral radius of `G_I` itself does not depend on `I` (the kernel of `G_I -> B` is nilpotent, so amenable, and Kesten's theorem applies); and the `y_0` of the proof is very large (the interval of Theorem 1 is shorter than about `10^-400`). Nothing is said more strongly than it is proved.

## My tests

All programs are my own. They use another model of the group than the author's program: a word is multiplied out with the cocycle `beta`, and nothing is sorted.

1. *Four blocks (Lemma 1).* 9000 random closed words that visit 2 to 5 points of the ball of radius 2 and use `a` often. 6499 of them have a nontrivial value, with 15208 central factors `c_g` in all. Each of these factors comes with a pair of points with at least four blocks (four blocks 13727 times, five blocks 1481 times, never fewer). The value was the same for two different linear orders on `B`, and it always agreed with the parity rule of the proof.
2. *The bound of Lemma 1, coefficient by coefficient.* Exact numbers of words of length at most 16 whose value contains `c_g`, for `|g| = 1` and `|g| = 2`, once with all other `c_h` alive and once with all others killed. For `|g| = 1` and lengths 8, 10, 12, 14, 16 with the others alive: 4, 160, 4224, 93184, 1863680. All are below the coefficients of the bound in the proof, with much room (5340, 138220, 3286160, 74253552, 1623719260). At lengths up to 16 this is a mild test, because the bound is far from sharp there.
3. *The formula of Lemma 4.* Numbers of closed words up to length 12 in `G_I * Z`, counted directly with normal forms, against the power series from `R = 1 + sum (Phi_i - 1)`. Three cases: nothing killed, only `c_x` killed, everything killed. All numbers are equal, and the three cases differ from length 8 on (24955, 24959, 24963).
4. *The spectral radius as a minimum.* Growth of the coefficients of `R` at degree 400 against the minimum of `psi(tau)/(s tau)`, for the factor with all `c_g` killed, its first returns cut at length 12 or 14. So this tests the analytic step of Lemma 4, not a group of the proof. With `m = 30`: growth 0.246155, minimum 0.246154, at `5 tau = 0.635`, inside the range up to `0.7`. With `m = 10`: 0.39190 and 0.39190. With `m = 3`: 0.57369 and 0.57367. My first version worked with floating-point numbers and failed for `m = 3` (0.696 against 0.574). I repeated it in exact integers and got the agreement just stated. I also located the error: the floating-point recurrence for the power `psi^n` is unstable near degree 400 in this case; the coefficients of `psi` themselves were right.

I did not test the interval of Theorem 1 numerically. It is far too short for that.

## Searches

Four searches on 16 December 2026, by topic only: values of the spectral radius of finitely generated groups; values of cogrowth rates; later work on the paper of Kassabov and Pak; growth rates of normal subgroups of free groups. I found no earlier answer. The authors' version of the Kassabov-Pak paper dated 22 April 2026 still says that it is open whether every number in `(0,1]` is a spectral radius. Near results: Louvaris, Wise and Yehuda (arXiv:2505.10650, every growth rate for subgroups of a free group, not normal in general) and the note arXiv:2601.12620 (density, finitely generated subgroups). Neither is about quotient groups.

## What I did not check

- A numerical test of Theorem 1 itself, see above.
- The full text of the published version in Groups Geom. Dyn.; I read the TeX source and the authors' version of April 2026.
- The statements in "Status" about searches in registries and in lists of other projects.
- The proofs inside the three cited papers. The proof uses none of them. It uses only standard facts: Kesten's theorem, Pringsheim's theorem, and the spectral radius as the norm of the walk operator.
