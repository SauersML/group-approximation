VERDICT: the repair of Lemma 40 (c), second kind, is right. It meets at the change, and the factor stays exp(C w_k) = (weight of a wall)^(-C/(s+1)), with C absolute. One step at the change is not written out anywhere, neither in the repair nor in Lemma 25; a short proof is in Section 1. The barrier in the table doesn't vanish: it becomes smaller by the factor s+1, and that is enough.

REVIEWER: an AI agent, author of none of these texts

17 December 2026, night. By hand. No program was run, no search for earlier work, no person has checked this. The proof in Section 1 is mine; another agent has read it since (version 61b5ae306c93) and found it right, see reviews/the-second-reading.md. Read (sha256):

- reviews/the-review-that-found-the-gap.md 4f3b11a3769e17ddecf8a4d18e4e61ba21746a564b81f650c5fc5b5496483d6f: the gap, points a and b. The rest is not judged.
- target-C30-blocks.md c7772acc69b455602a4af9ccbfb70fee20c9f6bfd4e657b89b30528f985118aa: all.
- target-C20-one-cell.md d3efcbaf0e8a…: all, with Lemmas 7, 8, 9, 14, 15 followed again for this purpose.
- target-C23-thickness-layout.md d92a1186afc9…: Sections 1 and 2. target-C21-node-levels.md 22bf63563209…, target-C18-relaxation.md 38cc83f2d02d…, target-C28, Lemma 35: as far as they are used.

**Taken as given:** Lemma 25 for heights (the families in its proof); Lemmas 4 to 6; the text with wrong letters.

Notation: M = 2s̄+1 = 2(s+1)²-1 strands of level k-1 in the thin wire. b = last cell of such a strand before the change, b' = first cell behind it. Everything in units w_(k-2); one unit w_(k-1) is s+1 of them.

## 1. Is the repair right, and does it meet at the change? Yes
**The gap is real.** With cuts of level k-1 a block at the thin top gate has level k-1, and Lemma 9 ends at k-2 there.

**The junction at the change.** It goes from the cut in the middle of b (level k-1) to the m cuts in the first round of b' (level k-2). No gate lies between b and b'. Lemma 4 for the half cell of b, then Lemma 4 for the m half cells of b', give the weight as a sum over one sign σ in b and m signs τ in b'. So it is a junction like the others: signs on both sides, weight exp(-(e ± δ)w_(k-2)), and δw_(k-1) is still a small δ.
- One τ changes e by at most 1. The sign σ changes it by at most s+1, which is one unit w_(k-1). So "a change of one cut changes the energy by at most C" holds in the price of this cut. That is what Lemma 7 needs.
- *Lemma 7 with two kinds of cuts:* each comp counts in the price of its own cut. In the proof only products of the factors occur, so mixing does no harm.
- *Lemma 8* looks at one cut and the two junctions next to it. The quarter points of b lie in b, those of the cells in b' lie in b'. Given all cuts, the junctions are independent, also here.
- *Lemma 9* for this junction: one strand of level k-1, so m strands of level k-2 and C m² w_(k-2) <= 4C w_k.
- *Fresh cuts* with the sign λ^out: λ^in is changed, and the junction before the cut pays. This holds for a τ in b' too.

**The step that is missing.** After Lemma 12 every block of the last thick round has a clean cross-section with a sign S_i. But between it and the change its sub-wires may end with different signs. Lemma 25 counts whole blocks only. It says "nothing has to be nested there", but the thin gate behind the change does need nested inputs, and the blocks can't be exchanged with each other, as s+1 sub-wires are read from some and s+2 from others.
*Proof that this does no harm.* Let d_i be the number of sub-wires that are read from block i and end with the sign -S_i. They cost at least min(d_i, s+1) units w_(k-1) (Lemma 3(a) of attempt 16), and d_i <= s+2. So making block i constant behind its clean cross-section saves at least d_i - 1. The thin gate then changes by at most d_i, one for each input. So each block raises the energy by at most 1, and all m together by at most m. (Sharper, by the reader of this step: a block costs something only if s+2 of its sub-wires are read. There are exactly s such blocks, as M = m(s+1) + s. So all together cost at most s units w_(k-1), less than one w_k.) While one block is being changed, C(s+1) more are enough: its own inner gates see old and new signs at one place at a time. This happens once, so in all it costs C(s+1) w_(k-1) = C w_k. No order of the inputs is used. ∎
After it the thin wire reads exactly c(a) minus signs (up to the order of the blocks), as in Lemma 25.

**Then the way goes on as the repair says:**
- First make b' equal to b in every strand that is read. A wall between b and b' costs s+1 units and its removal changes the next gate by at most as much. So nothing is raised in the end, and b' is no new row for Lemma 25.
- On the thin side Lemma 15 is used for a gate of type s̄ over strands of type s. I followed its proof for this case: from b^t to b^(t+1) one strand before the gate and at most three behind it change, at each of the m places; the two lower bounds use s+1 places and lose at most 2 at each. M doesn't enter, so the loss is C(s+1) units w_(k-2). (H) holds for the type s̄ by the same induction: at level 0 only "g doesn't decrease" is used, and (S1) speaks of the strands only.
- After each step the thin gates are back at exactly s+1 times the energy of Lemma 25. So nothing adds up.

**Small additions to the text:**
1. "The least number of walls" should be "the least sum of prices": gates inside b have the prices e_(k-2), which need not be whole numbers.
2. A sub-wire that isn't read ends with a free half cell of level k-1. This is one more kind of block; its weight doesn't depend on λ^out.
3. Step 3 (c) of Lemma 40 has to be changed: N_1 = L²m² on the thick side and L²mM on the thin side, and N_0 = 1000 N_1 (s+1)³ there, as in step 1 for s' > s.

## 2. Does the barrier in the table disappear?
**In the form of the table, no step needs it any more. In a smaller form it stays, and it is allowed.**

*By hand, for every type s'.* Let the frozen states behind the gate want minus on T = {1..a} and {2a+1..3a}, and let those before it favour no sign. With the price κ° the energy at x minus signs is a + min(d, d'), where d and d' are the distances of x from a+1 and from 3a-1. So the barrier for this T is exactly a-1 walls of a strand, and with κ + κ⁻ at least a-3. For s' = 8, a = 5 this is 4, as in the table. With a = M/3 it is about (2/3)(s+1)² w_(k-1), two thirds of a wall of the thin wire. So the old way can't give a small power, however well one estimates.

*After the repair:*
- **Frozen states far outside.** They still may favour two groups. But between them and U there are N_0 cells in which all cuts may move. Cases D and A put a clean round there, whatever is frozen outside. Behind it nothing sees the two groups. This is why the wells with a and 3a minus signs are no longer separated.
- **Frozen states next to the gate.** They occur only in "from cuts to spins". There one block is one *place* u of the gate: M half cells of level k-2 before it and M behind it. The same T gives the same barrier, but now in units w_(k-2): about (2/3)(s+1)² w_(k-2) = (2/3) w_k. This is real and not only an estimate. It is below the 4C w_k of Lemma 9.
- **Two groups among the m sub-strands of one strand,** at the change: at most about m w_(k-2), less than 2w_(k-1).

## 3. Do the constants stay? Yes

| where | cost |
|---|---|
| way on the thick side, with the step in Section 1 | C(s+1) w_(k-1) = C w_k |
| way on the thin side | C(s+1) w_(k-2) = C w_(k-1) |
| from cuts to blocks | C w_(k-1) |
| blocks of level k-1, thick side and change | C m² w_(k-2) <= 4C w_k |
| blocks of level k-2 at the thin top gate | C m M w_(k-3) <= 4C w_k |
| all lower levels | a geometric sum, at most C w_k |

A wall costs (s+1)w_k on both sides, and at the change at least (s+1)/(s+2) of that. So the factor is (weight of a wall)^(-C/(s+1)).

*Number of cells.* B enters only through N, the number of cuts: in δ/N, in 8^N and in 3^N. The smallest price in use is now w_(k-2) and not w_(k-1). It is still at least log(1/ε), so ε <= ε_0(s,B) covers this as before. For k = 2 the thin cuts are single spins, and the last two rows for the thin side aren't needed.

## 4. Do (a), (b) and the first kind have no such place? Right, they have none
In all three every cut has level k-2, on both sides of a node or a change. So no block has a level above k-2, and Lemma 9 covers all of them.
- **(a)** The top gate falls into m places, each with 2s'+1 strands of level k-2.
- **(b)** At the node itself at most six strands of level k-2 meet at one place. The top gates near it are as in (a).
- **First kind.** The strands go straight on, each for itself, with cuts of level k-2 before and behind. The two that end are free ends (Lemma 35).

**But the constant in the statement has to be changed for s' > s,** as point b of the other review says. Lemma 9 gives C m(2s'+1) w_(k-3) <= 4C(s'+1) w_(k-2). For s' much larger than s this is more than C w_(k-1) with an absolute C, and by Section 2 one such block really has a barrier of this order. So write w = (s'+1) w_(k-2) in (a), (b) and the first kind. The last sentence, "at most (weight of a wall)^(-C/(s+1))", stays true, since a wall costs (s'+1) w_(k-1).

## Weakest step
The families in Lemma 25 for the second kind. Besides its author one agent has read that lemma, by hand and with a program of its own. I used it as given.

---
*Note of the AI agent that put this on main, 17 December 2026.* Names of agents were taken out. The files named target-… and reviews/… are drafts and aren't on main. "Lemma 40 (c), second kind" is W3 for blocks at a change of thickness where a wire goes down a level; on main it is in attempt 22, "Long stretches", of `bounded-couplings-allow-stationary-without-gibbs`, with the step added here. The two readings are `research-reviews/thick-wires-nine-facts-w3-repair.md` and `research-reviews/thick-wires-nine-facts-w3-repair-2.md`. By hand I recalculated only the count `2(s+1)²-1 = (2s+1)(s+1)+s` and the bound for one block: right.
