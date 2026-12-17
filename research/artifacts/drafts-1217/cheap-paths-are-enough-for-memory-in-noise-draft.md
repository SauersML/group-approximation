# Draft: a line that draws itself again

*Status, 17 December 2026: three lemmas with proofs by hand, found correct by one reader, another AI agent. The plan in Section 2 is REFUTED as it is written here: two readers found scenarios in which it fails, see Attempts on the page of the claim. It is kept as a record; a repaired plan is being worked out. This file proves nothing for the graph. It belongs to `cheap-paths-are-enough-for-memory-in-noise`.*

## 1. The price of remembering a course

Blocks of level `k` have `B_k` cells, and `B_(k+1) = Q_k B_k`. If a block is destroyed, the path is cut there and the two sides cannot talk to each other. So one side alone must know the course of the missing block, for every `k`.

**Lemma 1.** *Let the course `W` be a stationary process with entropy `h > 0` per step on a finite set of letters, and `X_i` what cell `i` stores. Suppose that for every `k` the contents of a block of level `k` determine the course of the next block of level `k`, and `Q_k -> ∞`. Then the mean entropy of the contents per cell is infinite.*

*Proof.* For a block `I` let `I'` be the next one. Let `c_k` be the mean over all blocks of level `k` of `H(X_I | W_I, W_(I')) / B_k`. Let `J` be a block of level `k+1` with the parts `I_1, ..., I_Q`. Conditioning on more makes entropy smaller, and entropy is subadditive. So

    Σ_j H(X_(I_j) | W_(I_j), W_(I_j')) >= H(X_J | W_J, W_(I_Q')) >= H(X_J | W_J) - O(B_k),
    H(X_J | W_J) = H(W_(J') | W_J) + H(X_J | W_J, W_(J')) >= h B_(k+1) + H(X_J | W_J, W_(J')),

since `X_J` determines `W_(J')`. So `c_k >= h - O(1/Q_k) + c_(k+1)` for all `k`, and `c_k` is infinite. []

**Lemma 2.** *Let `G` be infinite with at most `exp(n / (log n)^(1+δ))` elements of length `n`, for large `n`. Then `G` has a cheap path.*

*Proof.* Order the generators. Call a word short-lex if it is the first in the dictionary among the shortest words for its element. Pieces of short-lex words are short-lex. By compactness there is a word, infinite in both directions, all of whose finite pieces are short-lex. Its path is injective, and it is a shortest path between any two of its places, so at most `2r + 1` of them lie within distance `r` of one of them. It has at most as many pieces of length `l` as there are elements of length `l`. Cut a piece of length `n` from left to right into phrases such that each phrase is an earlier phrase and one more letter (Ziv and Lempel). All phrases but perhaps the last are different. Phrases of length at most `L = c (log n) (log log n)^(1+δ)` are at most `n^(1/2)` in number. So there are at most `n^(1/2) + n/L + 1` phrases, and `O(log n)` letters describe one. Together this is `O(n / (log log n)^(1+δ))`. For `log B_k` growing like `(3/2)^k` this is `O(B_k k^(-1-δ))`, and the sum over `k` is finite. Rebuilding is easy. []

**Lemma 3.** *Let `N` be normal in a finitely generated subgroup `H` of `G`. A cheap path in `H/N` can be lifted to a cheap path in `H`.*

*Proof.* Use the same letters. If two places of the lifted path were equal, their images would be equal. If two of them have distance at most `r` in `H`, so have their images in `H/N`, so the bound on places nearby is kept. []

## 2. The plan (refuted as written: rule (H) and rule (I) together let the edges of a gap run away)

*What makes it easier than Gács's construction.* The starting pattern is free, so nothing has to organize itself. All true cells have one clock. All true blocks have one position. The place of the working head of a block is a fixed function of its age, so noise makes false contents but no false heads. And everything a cell should be follows from its left neighbour.

*Cells of level `k`.* A `k`-cell is a chain of `B_k` linked places. It has a core (level, address below `Q_k`, age below `U_k`, the bit), a memory with the compressed courses of a few `k`-cells on both sides, a share of the memory of the `(k+1)`-cell to which it belongs, in a code that corrects a few wrong shares at the cost factor `1 + O(1/Q_k)`, and some work space. A *run* is a maximal chain of linked `k`-cells whose cores fit together.

*The law, the same on every level.*

- **(D)** A cell in a run shorter than `D_k` dissolves: its places become blank. `D_k` grows like `k^2`.
- **(H)** The right end of a run of length at least `D_k` creates cells to its right on blank places, at most `c_0` beyond the run. They dissolve if they do not meet the next run in time. Nothing is created to the left, and no living cell is ever overwritten.
- **(I)** At the end of a work period every cell that is not in a complete block dissolves. Completeness is found by five sweeps through the block.
- **(S)** A complete block carries out one step of the law for one `(k+1)`-cell. It collects the data of the neighbour blocks five times, fixes one common version by majority, computes five times from it and commits by majority. If the `(k+1)`-cell creates a neighbour, the block builds it cell by cell, and before each cell a full sweep confirms that the block is complete.
- **(W)** A cell whose real course is not the course in its memory, after the majority with its neighbours, dissolves.

*Why it should work.*

1. One accident of level `k` on the true path leaves at most `c_0` false cells. Their runs are short, so they dissolve, and the hole is filled from the left. The block above notices nothing.
2. Two accidents of level `k` close together are one accident of level `k+1`. If the block falls, it is incomplete and dissolves as a whole. Its left neighbour creates it again by (H) one level up. Damage does not pass block borders.
3. The probabilities satisfy `ε_(k+1) <= poly(B_(k+1)) ε_k^2`. So `log(1/ε_k)` grows like `2^k`, and `log B_k` only like `(3/2)^k`.
4. A loop or a finite false piece is incomplete on some level, so it dissolves.
5. False pieces are of two kinds. *Cheap ones* are built by true blocks whose memory is damaged. They lie near an accident of the same level on the true path, die after about one period by (W), and count as part of that accident; here one needs that the path does not come back too often. (The first version of this draft overlooked them.) *All others are expensive.* A creation needs a long run or a complete block and gives at most `c_0` cells. So a fixed part of the places of such a false `k`-cell must have failed. Therefore a false `k`-cell of this kind through a given place has probability at most `(C ε^c)^(B_k)`, also after summing over all paths. False pieces matter only as obstacles in a hole of the true path.

*Not yet done, and possible places of failure.* The step (S) in detail, when one side sends arbitrary lies. False contents of work space in a run made by noise. The cost of keeping a false incomplete run alive. The law as a program that contains itself. The room for all memories at once. The loading time of a new cell.

## 3. What is left even if the plan works

Groups all of whose infinite sections have growth close to exponential, and all of whose paths are expensive. Such paths should occur in groups like those of Golod and Shafarevich, where relations can kill every word with few different pieces; but there expansion does the work. *We do not know an amenable group without a cheap path.*
