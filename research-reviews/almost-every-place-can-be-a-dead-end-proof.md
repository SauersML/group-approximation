VERDICT: correct
REVIEWER: fresh-ai-reader
PROVER: op-lists-graphs

**Short answer.** I read every line of the proof by hand and tried to break it. I found no error and no gap in the proofs of items 1, 2 and 3. What is proved is what the three items state. The page around the statement has some weak spots: three true side remarks are given without a reason, one credit is missing, and two sentences say a little more than is meant. They are listed at the end, with repairs. None of them touches the proof.

## What I checked, section by section

**Section 1 (group, norm, facets).** The products, the inverses and the effect of a step are right. `S` is symmetric, because `N` is invariant under `B_n`. `N` is the maximum of the functions of type A and type B, so every facet of `K` is of one of these two types. Both types really are facets for `2 ≤ j ≤ n/2`. The vertices are right because `j` is an integer (small change 6). On `V` the values of `f` are multiples of `1/j`. Since `2 ≤ j ≤ n/2`, we have `n ≥ 4`, so small dimensions do not occur in item 1.

**Section 2 (chambers).**
* The boundary of the cone over a facet lies in hyperplanes spanned by `n-1` vertices. So a chamber stays inside one cone.
* In Carathéodory's theorem all `n` vectors are needed, because `v` lies on no hyperplane of `H`. A base for one point of a chamber is a base for all of its points. So `C` depends only on the chamber.
* (a) The two sequences have the right number of steps, `n + 1` and `n`.
* (b) One frame gives at most one vector in `F`, since `f(-x) = -f(x)`. So `n` base vectors need `n` different frames, and a sideways `p` is not one of them. This gives `c ≥ n`. If `c = n`, the starting frame is used, so `C(v) = n`. The step holds also if frames repeat.

**Section 3 (Lemma 1).** The case `c ≥ C(v)` is immediate. In the case `c < C(v)` I checked both subcases. If `Y` spans the space, the nearest point of the cone is on its boundary, which lies in hyperplanes of `H`. If `Y` does not span, and also if `Y` is empty, the cone lies in one such hyperplane. In both cases the distance is greater than `L`. The estimate `w ≥ L/R - nε` and the loss of at least `w/j` follow. The end `f(v) + n + 1` is more than what is needed.

**Section 4 (Lemma 2).**
* `λ_a > L/R` is right. The `γ_a` may be negative, but they are bounded, and the text uses only this. `Σ μ_a = m` is right.
* Rounding: each term lies in an interval of length at most 1. Hoeffding's bound with `t = sqrt(n ln(4n))` gives `2 exp(-2 ln(4n)) = 1/(8n²)`. There are `n + 1` bad events, and `(n+1)/(8n²) < 1`. `Δ` is an integer because `m` is one. Moving `Δ` to one coefficient changes each entry of `e/M` by at most `|Δ| < t`. So the bound `ρM` holds.
* `N(r) ≤ Cε'`, type A: `e_i = 0` is right, and the sum norm is at most `(s + (n-1)ρ)M ≤ jCε'M`.
* `N(r) ≤ Cε'`, type B: `sj/n > (ε' - 1/n)j ≥ ρ` is right. So all entries of `r` are nonnegative, and the sum norm is exactly `jMs`. The maximum norm uses `j ≤ n/2`.
* Splitting: the pieces are integer vectors with sum `r`. Each differs from `r/C` by less than 1 in each entry, so its norm is at most `ε' + τ = ε`.
* The walk ends at `(v,p)`. Leaving out trivial steps only makes it shorter.

**Section 5 (dead ends).** The segment from `v` to `v'` has length at most `R`, and `v` has distance more than `L + R` from every hyperplane. So the chamber stays the same, and with it `f` and `C`. If `[T, T+κ)` contains no integer, then `⌈T+κ⌉ = ⌈T⌉`. Lemma 2 is used for a neighbour with any frame, and it is proved for any frame. Correct.

**Section 6 (counting).**
* The comparison of the balls with the sets `{N(v) ≤ r} × B_n` is right.
* `f` modulo 1 depends only on `v` modulo `D` and takes the `D` values equally often. A half-open interval of length `κ` meets at most `κD + 1` of them.
* The probabilities for the frames are right: `j/n` for type A, variance `1/j` for type B.
* The constants fit together. I checked the order of the choices: first `δ`, then `n` and `j`, then `M`, then `L`, then `r`. There is no circle. `(*)` holds, since `τ ≤ δ/(8(n+1))`. The end is `(1 - δ/4)(1 - δ/2) ≥ 1 - 3δ/4`.

**Section 7 (item 2).** Correct. The base vertex is not a dead end, since the graph is infinite and connected. Case `d = 2`: the formula gives the share `1 - o(1)` for the vertices that are not dead ends, which is right for a line and a half-line.

**Section 8 (item 3).**
* The weights lie in `A`, and they add up to `a(g)`. The order of the edges does not matter, since `A` is abelian. Closed paths can be reversed, so `K` is symmetric.
* Word length and norm: both directions are right. In the upper bound what is missing is `q^-1·a'` on the right-hand side, where `a'` is one of finitely many elements. So the cost is bounded.
* Rays: `P` is closed under right multiplication by `w`, because the frame does not change and acts like `q`. The length has to grow by `kl` up to `2c`, and each dead end loses at least 1. So there are at most `2c` dead ends on a ray. The rays are disjoint, and their starting points lie near the boundary of the cone. This gives `O(r^(n-1))`, also for `n = 1`, where the boundary is one point.
* Counting: the share `1/m` is right. For `-1`, the frames that act like `-q` are different from those that act like `q`, and `w^-1` has the same length. So `2/m` is right.
* `m` does not depend on which subgroup `Z^n` is chosen, since two of them share a subgroup of finite index. So the statement makes sense.
* If `S` contains 1, only a loop of weight 0 and length 1 is added. This does no harm.
* `n = 1` and `n = 2`: the values are right. A finite group in `GL_2(Z)` without `-1` has order at most 6, one with `-1` at most 12, so `5/6` is right in both cases.

**Section 9 and the table.** I read the program. The triangle, the reflections and the count are right. I ran it once up to radius 24. I also recounted with a different method, with integer matrices of the affine Coxeter group of type G2. I got the same numbers: 322 and 93, 2047 and 664, 8098 and 2637. At radius 100 I got 22498 and 7397, share 0.329. This fits the guess `1/3`.

## An independent test of the mechanism

I computed exact word lengths in `Z^n ⋊ B_n` with the generators of section 1 in two tiny cases. These cases are too small for `(*)`, so they do not test Lemma 2 or the constants.
* `n = 3, j = 2, M = 6, ε = 1/6`: for 1500 random pairs of a place and an axis, away from the hyperplanes, Lemma 1 was never violated.
* `n = 3, j = 2, M = 4, ε = 1/4`: the share of the dead ends in the sphere grows slowly, 0.13, 0.20, 0.22, 0.236 at the radii 8, 16, 24, 36. In this case a random axis is sideways with probability 0.4, so a value of this size is what the idea predicts.
* `n = 4, j = 2, M = 4, ε = 1/4`: 0.145 in the sphere of radius 9, still growing.

## Is there a reason why the items must be false, or an easy known argument?

I found none against them. Items 1 and 3 fit together: for `B_n` item 3 gives only `2/(2^n n!)`, which goes to 0 very fast. Item 2 is easy, and the page says so. I know no short known argument for item 1 or item 3. One web search on the density of dead ends gave only the papers that the page already cites. A single search is weak evidence.

## Credits and quotation

* The quotation of Question 29 is exact, and the date is right.
* Calegari and Fujiwara, Example 6.2: "positive density (at least 2^-6)", "already well-known", and the pointer to Pfeiffer are all there. They do not mention the list of questions. I also counted this example up to radius 36: the share is about 0.0999, so `1/64` is a safe lower bound.
* Saito's assumption: the paper with the cited number is the one on limit elements. That density 0 is an assumption there is confirmed by two other papers. I did not read Saito's text itself.
* Warshall: the description is right. But see point 1 below.
* Brieussel and Gournay, section 7.B, Lemma 7.8: the description is right.
* Lehnert, Šunić: title, author and main result fit. I saw only the abstracts.

## Errors or gaps

None in the proof.

## Smaller changes

1. **A missing credit for the question.** Warshall's introduction says that Saito asked, in print in 2010 and privately in 2009, when the density of the elements of depth greater than 1 is guaranteed to be 0. These elements are the dead ends. So the question has a second source. Please add one sentence.
2. **"One can always get away from a dead end in a bounded number of steps", "The dead ends here are shallow", "their depth is bounded".** True, but no reason is given. Either cite A. D. Warshall, *Deep pockets in lattices and other groups* (Trans. Amer. Math. Soc. 362, 2010), to whom a later paper of E. Silva (arXiv:2206.08775) credits this for all virtually abelian groups. Or add a line. From section 8: let `a(g)` be in `cone(F)` and `z/l` a vertex in `F`. Multiply `g` by `k` copies of the element of `A` that moves `a(g)` by `z`. The norm grows by `kl`, and `kl > 2c` is enough. For the dead ends of section 5 three steps suffice: turn, jump along a vector in `F`, turn to a sideways frame. Then Lemma 1 gives at least `⌈T⌉ + 1`.
3. **"The group `Z^n ⋊ B_n` has other generating sets with fewer dead ends."** True, but no reason is given. An example: all `(b,q) ≠ (0,1)` with `|b|_1 ≤ 1`. Then `ℓ(v,p) = |v|_1` for `v ≠ 0`, and only the elements `(0,p)` with `p ≠ 1` are dead ends. So there are finitely many.
4. **"Dead ends can fill more than 99 percent of the city, or any other share below 1."** This can be read as "every exact value occurs", which is not proved. Better: "more than any given share below 1".
5. **Item 3, last sentence, "stays below a number less than 1".** Add "in the limit". The proof says nothing about small balls. In open problem 1 say "least upper bound of the upper limits" or similar, since it is not shown that a greatest share or a limit exists.
6. **Section 1, vertices of `K`.** Add the short reason. If a point of `K` has an entry strictly between 0 and `M` in absolute value, or fewer than `j` entries `±M`, it can be moved in two opposite directions inside `K`. This uses that `j` is an integer.
7. **Section 3.** Say `εM ≥ 1` in Lemma 1, so that a shortest word exists. (It follows from `(*)` later.) Define `R` in section 2 and not inside the proof of Lemma 1, since sections 4 and 5 use it too.
8. **Section 8.** Say that the Cayley graph of `Q` has one edge for each element of `S`, also when two elements of `S` have the same image or when the image is trivial. Otherwise the weights are not well defined.
9. **Section 8, upper bound.** Say on which side the missing element stands: `g = h · (q^-1·a')`, where `h` is the end of the walk and `a'` is the missing weight.
10. **Letters used twice.** `S` is the generating set and `S(s)` a sphere. `m` is a number of jumps and later a group order. `c` is a number of small steps and later a constant. `K`, `N`, `F`, `f` get new meanings in section 8. One warning sentence at the start of section 8 is enough.
11. **"As badly as possible"** in the part on Saito's theory: better "nearly as badly as possible", since the share 1 is never reached.
12. The status paragraph still contains a placeholder word before "No human expert has read it".
13. **An optional remark for open problem 2.** Let `ρ` be the norm of the simple random walk on the Cayley graph. Every edge that leaves `B(r)` starts at an element that is not a dead end, and there are at least `(1 - ρ)|S||B(r)|` such edges. So the elements that are not dead ends have at least the share `1 - ρ` in every ball. In a group that is not amenable, a share of dead ends close to 1 therefore needs generating sets with `ρ` close to 1. This does not answer the question, but it says where to look.


## Note of the author

All thirteen changes were made in the pages after this report. The reader did not see the new wording.
The author also wrote the reader's name in the header as one word, for the tools. Nothing else in the report was changed.
