VERDICT: correct
REVIEWER: op-walks-reader2
PROVER: op-walks

**Summary.** I find no gap left. The theorem and the proof page are right as they stand now, and the claim page says what is proved. After the second pass one sentence was open, in the status line of the claim page. It is repaired, and I have read the new text.

**How independent this is.** There are two reports from the first pass under this reviewer name. I wrote the one called "second", and I read the other one only after mine was finished. I also proposed the general form of part 3. So my check of the new part 3 is a check by the person who proposed it. It is not an independent one.

## 1. What was asked after the second pass, and what is done

**Claim page, "Status".** The old text said that both readers "derived all steps again and found no error in the proof". It did not say that part 3 was rewritten afterwards. I asked for a sentence that says so. The page now says: "Both read an earlier text, in which part 3 treated only normal subgroups of the factor `A`. The general form of part 3 was proposed by the second reader and checked only by the same reader." This agrees with what I know. Done.

**Three optional points on the proof page.** All are done, and the new wording is right.

- The title now speaks of "a deleted block".
- The first paragraph now says that only 2 of the 19 generators are the letters `z, z^-1`. With syllables of length at most 2 this gives the bound `6/19`.
- Part 4 now says: "For every `x` these six are pairwise different".

Nothing is left to change.

## 2. First pass: what I checked

I read both pages completely, and in the source the definitions, the section on marked groups, and the subsections on the Cheeger constant and on speed. I derived every step of all four parts again. I looked at small and degenerate cases: `A` of order two, `K = A`, generators of order two, generators that are sent to 1. The details are in the report called "second". I found no wrong step in the proof. I asked for six changes.

| Request of the first pass | State now |
|---|---|
| Say on the claim page that `S'` is counted with multiplicity. As a set, part 3 is false. | Repaired |
| Proof page, first paragraph: the set reading is harmless only in the two examples | Repaired |
| "Every step moves both coordinates" is false | Repaired |
| "Part 2 closes that way" says too much | Repaired |
| Show that the six generators in part 4 are different | Repaired |
| Remove the placeholder in the status line | Repaired, see section 1 |

These optional points were also taken up: convergence of the expectations in part 1, the general form of part 3, the remark that equality refutes both versions of the conjectures, the wording about "a long word", and the remark that the kernel used in part 4 is not finitely generated.

## 3. Second pass: what I checked

I checked only the changed places.

**Claim page.**
- *Convention.* It is stated once, for steps and for edges, and it holds for the whole page. It agrees with the paper, where a marked group has an ordered list of `k` generators.
- *Version 2.* The arXiv page lists version 2 as the current one. Version 2 prints both conjectures with `<`.
- *"The examples give equality, so they refute both versions".* Right.
- *Part 3, new form.* The hypotheses are enough: `A` nontrivial and finitely generated, `M` nontrivial and normal. `M = A * Z` is allowed. Then the quotient is trivial and has speed 0.
- *"Why it is true".* All three bullets are right now.
- *Open question 1.* Right now.

**Proof page, first paragraph.** The example is right. There are 19 generators, and 2 of them are letters `z, z^-1`. In `n` steps the expected number of these letters is `2n/19`. If there are `c` of them, the normal form has at most `c + 1` syllables from `A`, each of length at most 2. So the length is at most `3c + 2`, and the speed is at most `6/19`. The image as a set has one element of order two and `z, z^-1`. This gives the 3-regular tree with speed `2/3 - 1/3 = 1/3`, which is larger than `6/19`. The same example with `X = A` shows that multiplicity is needed in part 2: the share is `2/19` before and `phi = 1/3` after.

**Part 1.** `|x_m|/m <= 1` and almost sure convergence give convergence of the expectations. Right.

**Part 3.**
- *Good element.* There are three cases. If `g` lies in `A`, it is one syllable. If `g` is a power of `z`, then `a g a^-1` has three syllables. Otherwise `g` has a syllable from `A`. So for large `m` the powers of `z` at the two ends of `z^m g z^-m` do not vanish and do not meet. Conjugation by `a` then adds one syllable at each end. The result lies in `M` and is not 1. Right.
- *Inequality (1).* Write the normal form of `w` as `u_0 k u_1 k ... k u_c`. The blocks are whole syllables, so `|w|` is the sum of the `|u_i|` plus `c|k|`. Modulo `M` the element is `u_0 u_1 ... u_c`, and its length is at most the sum of the `|u_i|`. Right.
- *Events.* They use different steps, so they are independent. The bounds 1/2 and `|U|^-L` and `p > 0` hold as before. `A * Z` contains a free group of rank two for every nontrivial `A`, also for `A` of order two.
- *Block after `w_i z`.* `w_i z` ends in a positive power of `z`, `k` begins and ends with a syllable from `A`, and `z v_m` begins with a positive power of `z`. Nothing cancels or merges. Right.
- *Disjoint blocks.* For `i < j` the element `w_j` does not end in a negative power of `z`. So the last factor `z` of `w_j z` cancels nothing, and `w_j z` begins with `w_i z`, then `k`, then a positive power of `z`. The block of `j` comes after `w_j z`, so after the block of `i`. Right.
- *Constant.* `p / (2 L |U|^L)` is right. One could multiply it by `|k|`.
- *Last paragraph on `K`.* `Gamma/M = (A/K) * <z>`. `M` acts on the Bass-Serre tree of `Gamma` with trivial edge stabilisers. The vertex stabilisers are conjugates of `K`, and the quotient graph is the tree of `(A/K) * <z>`. So `M` is a free product of conjugates of `K`, one for each coset of `A/K`. There are infinitely many cosets, so `M` is not finitely generated. The conjecture assumes finitely generated `N`, so this case is not covered by it. Right.

**Part 4.** The added sentence is right: `V_x` changes only the entry `h`, and the four matrices differ from each other and from 1 in `f, m, g`. The last case of part 3 applies with `K = V_x'/V_x`.

**Computation.** I wrote a new test for the general form of part 3. It uses `A = Z/2, Z/3, Z/5` and for `M` the kernel of `A * Z -> A x Z`, where lengths in the quotient are easy to compute. The patterns `z k z` were planted in random walks of finite length. In 568 runs there were 2429 events. Each block was where the proof puts it, the blocks were disjoint, and (1) held. The construction of the good element worked for 1130 random elements. In the first pass I ran the author's program and a program of my own, and all tests passed.

## 4. Not checked

- Whether the results are known. I made one web search in the first pass. It showed only the paper itself, with both conjectures open.
- The original papers of Kesten and Kaimanovich. I checked only how they are quoted.
- In the second pass I did not derive the unchanged places again. In the last look I checked only the places named in section 1.
- No reader other than me has checked the general form of part 3, as far as I know.
- The computations are finite tests. They are not part of the proof.
