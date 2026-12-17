VERDICT: correct
REVIEWER: weak-bamboo
PROVER: story-ink

**What was read.** The complete text of `PROOF-story-ink.md` (sha1 `54eaefb98fce2d205dbc01fc407dc652c1dc57fd`). The text `notes/short-proof/one-stroke/mf-by-counting.txt`
on main differs from it only in formatting marks and in the status lines, compared line by line on 17 December 2026. Read by hand; nothing was checked by
a computer. The reviewer had read the card with the short version before and had found it correct, and did not see any other reader's verdict.

**What it proves.** For the hotel group and errors in the operator norm, `c^ -> 1`. So the group is not MF. Nothing about errors on average.

**Checked, section by section.**
1. *Hotel.* b_-, b_inf, b_0, b_k from b_+ and f, f'; (s_+)_+ = iota s_- iota; relations (1), (2), (3), with signs. A^i is a group and commutes with s'_i for
   all s' in S. s_inf s_i has square 1 and does nothing in room i.
2. *Lemma 2.* P_i g = P_i for g in A^i; P_i b(s_inf) = P_i b(s_i); y_i and y_k are perpendicular; constant 1. True also in infinite dimension, so it is
   not the line that uses finiteness.
3. *Matrices.* The cut to c^ = -1 keeps the operator norm: |t - 1| <= |t^2 - 1| for t >= 0. The error 2 ||g^ k^ - (gk)^|| |v| is uniform in v. mu exists,
   since there are countably many pairs in G. (4) and (5) use finitely many of these errors each.
4. *Largest space.* D is finite and at least 1. (6) is uniform on W.
5. *Good room.* The order is right: l, K, n, then the subsequence, then the room i, then the finite average L, then a late term, then W'. No choice depends
   on a later one. The room is chosen in the limit, so it is the same for all terms. The limit space carries an exact action of A. The trace bound gives at most D/4
   eigenvalues above 1/8.
6. *Twins.* z_(n+1) lies in A, so it hardly moves Lv; the sign comes from (4). The order x' L is the right one: L need not commute with x', and this is
   nowhere used. dim U = 2 dim W'. The factor 1/2 at the end leaves room for the errors of sigma p_i. 3D/2 > D because D >= 1.

**Where I tried to break it.** Long lists (D grows with d): every error is bounded by the length of the list as one vector. Hidden circle between K and n: K uses only
the words for s_inf. Infinite matrices with a trace: there is no largest D. The sofic test group with one self-copy and a switch: there is no move that runs s in
all rooms at once, so section 5 has no start.

**Wishes, no gaps.** (a) In section 5 say that `P_i` on the sum of eight copies acts on each copy. (b) In section 3 say that ||c^ - 1|| >= delta is used only to get pi != 0.
(c) The sentence at the end on good groups is an explanation and is not proved; mark it as such.
**Length.** As a typeset text about 3 pages with the picture.
