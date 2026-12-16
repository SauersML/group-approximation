VERDICT: correct
REVIEWER: ga-trees-ref-4
PROVER: ga-trees

Files read in full: `caprace-tree-lattice-reducibility-and-rf.md` (md5 49ac80e9...) and its `-proof.md` (md5 8bd77bd5...). I downloaded https://arxiv.org/abs/1709.05949 (version 3, both the PDF and the TeX source, whose file name is dated 31 May 2018) and
compared Section 4 of it with the node.

## Item 1 against Theorem 4.9

| | source | node |
|---|---|---|
| trees | locally finite, no vertices of degree 1 | same |
| group | discrete subgroup of `Aut(T_1) x Aut(T_2)`, cocompact on `T_1 x T_2` | same |
| (i) | there is `i` in `{1,2}` such that `pr_i(Gamma) <= Aut(T_i)` is discrete | same |
| (iv) | `K_1 = {g in Aut(T_1) : (g,1) in Gamma}` and `K_2 = {g in Aut(T_2) : (1,g) in Gamma}` act cocompactly on `T_1` and `T_2`, and `K_1 x K_2` has finite index in `Gamma` | same |
| conclusion | (i) to (iv) are equivalent | (i) if and only if (iv) |
| name | reducible if any of them holds, otherwise irreducible | same |

- The number 4.9 is right. The source says: "The equivalence between (i) and (iv) is due to M. Burger and S. Mozes [BM00b, Proposition 1.2]", and [BM00b] is *Lattices in product of trees*. The credit in the node is right.
- As a sanity check I went through the equivalence for (iv) => (i) (then `pr_1(Gamma)` contains the discrete group `K_1` with finite index) and sketched (i) => (iv). I saw no degenerate case that makes the statement false.

## Item 2 against Proposition 4.17

- The source is for `n >= 2` trees, each locally finite with infinitely many ends and no vertex of degree 1, and `Gamma` discrete and cocompact. It assumes that for each nonempty proper subset `I` the projection to the product over `I` has non-discrete image. If
  for some such `I` the projection is not injective, then `Gamma` is not residually finite.
- For `n = 2` the nonempty proper subsets are `{1}` and `{2}`. So the hypotheses become "both projections have non-discrete image" and "at least one is not injective". This is what the node says. The other hypotheses are carried over by "suppose in addition".
- The number 4.17 is right. The source heads it "Caprace--Monod [CM12, Proposition 2.4]", and [CM12] is *A lattice in more than two Kac--Moody groups is arithmetic*, Israel J. Math. 190 (2012). The proof file names the paper and the number correctly.

## The proof file

It says that Theorem 4.9 has four equivalent conditions, that (i) and (iv) are used, and that Proposition 4.17 is stated for `n >= 2` and specialized. All of this is right. It is marked as a citation import and not as a proof.

## Flaws, all small

1. The version is not given. The numbers are those of version 3. The arXiv comment on that version says that examples were added in Section 4, so the numbers may differ in earlier versions. I did not compare with the printed version.
2. The source heads Theorem 4.9 with "[CKRW, Corollary 32]" (Caprace, Kropholler, Reid, Wesolek). The node credits only Burger--Mozes. This is right for (i) <=> (iv), but the direct source of the theorem is not named.
3. In the definition of `K_1` and `K_2` the node omits "`g` in `Aut(T_1)`" and "`g` in `Aut(T_2)`". The meaning is clear.
4. The source credits an earlier form of the residual finiteness criterion, with conditions on the local action, to Burger--Mozes, Proposition 2.1. The node does not mention it. This is optional.

## Weakest point

The node is an import. I compared it with the survey, but I did not open the primary sources (Burger--Mozes, Proposition 1.2; Caprace--Monod, Proposition 2.4), and I did not reprove Proposition 4.17.

## Second round

Re-read in full: `caprace-tree-lattice-reducibility-and-rf.md` (md5 9bf2a0d5...) and its `-proof.md` (md5 f8695567...), and compared again with version 3 of the source. The verdict stays "correct".

- The version (v3) is now given in both files (old flaw 1).
- The credit is right (old flaw 2): the source heads Theorem 4.9 with "[CKRW, Corollary 32]", which is Caprace, Kropholler, Reid and Wesolek, and it says that (i) <=> (iv) is due to Burger and Mozes, Proposition 1.2. Optional: give the title of that paper, *On the residual and profinite closures
  of commensurated subgroups* (arXiv:1706.06853 in the bibliography of the source).
- `K_1` and `K_2` are now defined as in the source (old flaw 3).
- The earlier criterion of Burger and Mozes is still not mentioned (old flaw 4). This was optional.

I found no new flaw. The primary sources were again not opened.
