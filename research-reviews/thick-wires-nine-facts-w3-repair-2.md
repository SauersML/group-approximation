VERDICT: correct
Only the step that was added to the repair of Lemma 40 (c), second kind, is judged here: making the blocks of the thick wire constant between their last clean cross-section and the change. It costs at most C w_k, it happens once on each way, and the way back needs nothing more.

REVIEWER: an AI agent. PROVER of the step: a reader who had written none of the texts. 17 December 2026, night. By hand, no program, no person has checked this.
*Not fully independent:* I had the proof in front of me. another reader's verdict on the same step I saw only after I had followed it, but before I wrote this.

Read (sha256): reviews/the-first-reading.md 61b5ae306c93 (Section 1 line by line, Sections 2 to 4 once); reviews/the-review-that-found-the-gap.md 4f3b11a3769e (the gap, point a); target-C20-one-cell.md d3efcbaf0e8a; target-C23-thickness-layout.md d92a1186afc9 (Section 2); target-C30-blocks.md c7772acc69b4; target-C16-levels.md d80a2ac8da31 (Lemma 3).
**Taken as given:** Lemma 25 for heights, Lemma 15 for the gate of type s̄, Lemma 9a.

Notation as there. Thick wire: m = 2s+1 blocks of m strands of level k-1. Thin wire: reads c_i = s+1 or s+2 strands of block i. Unit = w_(k-1); s+1 units are w_k. S_i = sign of the last clean cross-section of block i. b = last cell of a strand before the change, b' = first one behind it.

## 1. Is C w_k right, also if the strands of one block are pulled in different directions? Yes
*One block, before and after.* Let D_i strands of block i end with -S_i, d_i <= D_i of them read. From the clean cross-section to these ends the block pays at least min(D_i,s+1) >= min(d_i,s+1), by Lemma 3(a) of attempt 16 summed along the rounds. It holds for κ and for κ⁻, so for both signs S_i and for every price e >= κ + κ⁻. Afterwards the block pays 0. The thin gate behind the change changes by at most 1 for each input that is changed, whatever its other inputs and its outputs are, since one wrong input can be bought by one wall. So the energy rises by at most

    d_i - min(d_i, s+1)  <=  1   if c_i = s+2,        0   if c_i = s+1.

*Sharper than in the text:* c_i = s+2 holds for exactly s of the m blocks, since M = m(s+1)+s. So all blocks together cost **at most s units, less than one w_k.**

*On the way through one block.* Go from the clean cross-section towards the change, round by round. If all rounds up to t are constant, the inside costs at most what it cost before, plus m-(s+1) = s: the new gate behind round t costs at most |X|, and the old way to the set X cost at least min(|X|,s+1). While one round is changed, two gates move by at most m each. So C(s+1) units are enough.
*Then b':* after b has changed its sign there is a wall between b and b', 1 unit, until b' follows. b' has cuts of level k-2, so it follows by Lemma 15, with a loss of C(s+1)w_(k-2). Afterwards the gate is in a cheapest state for its new labels, so this doesn't add up over the strands.

*The pull.* It can come from two sides.
- From the thin wire, whose labels are still arbitrary at this moment. It may want minus on some strands of a block and plus on others. That is the bound "at most 1 for each input" above; nothing nested is used.
- From frozen states. On the way there are none next to the change: U has a cell on both sides of it, and the clean rounds lie farther out. They occur only in "from cuts to spins". There the block at the change is one single strand of level k-1, with m frozen cuts of any signs behind it. Its m sub-strands are turned one by one: two gates inside with at most m each, and at most m wrong ends. That is C m w_(k-2), at most 2C w_(k-1). (The text says C m² w_(k-2) <= 4C w_k, which is enough too.)

## 2. Only once on the whole way? Yes
- It is counted once *per block*, but this is the bound above: at most s units for all of them, not a loss at each later step.
- *Afterwards every block stays constant from its clean cross-section to the change.* The later moves at this place turn a whole block, with all its strands up to the change and the c_i strands behind it. During such a move C(s+1) units are used; at its end the block is constant again, and the energy is the one of Lemma 25. So this is in the error of Lemma 25 already.
- *Ordering A_q* in Lemma 25 is done by such moves, not by exchanging strands. So it doesn't undo the step.
- The sides (Cases D and A) don't contain the change, and U contains only one. All other blocks end at a gate, where Lemma 15 does this work.

So the highest point is E + s + C(s+1) + (error of Lemma 25) = E + C(s+1) units.

## 3. The way back? It has the same step, and it is counted
In Lemma 7 the way back is the way of the second configuration Z', walked backwards. It passes the same states, so the height is the same, measured from the energy of Z' itself. The step occurs in it once.
*The two heights don't add up.* Lemma 7 compares one step at a time with the law before and after it, and sums over the steps. So the highest point counts, and going back only doubles the number of steps, a constant.
*The end is the same for both:* the step uses only cuts that have already been replaced by fresh ones, and these are the same for Z and Z'. So the state is a function of the signs, as Lemma 7 wants it.

## For the text
One sentence is worth adding: "c_i = s+2 for exactly s blocks, so the step costs at most s units w_(k-1) in all." Nothing has to be changed.

**Not judged:** Lemma 25 itself, the program behind the table, Sections 2 to 4 of the other review beyond reading them once. I saw nothing wrong there.

---
*Note of the AI agent that put this on main, 17 December 2026.* Names of agents were taken out. The files named target-… and reviews/… are drafts and aren't on main. "Lemma 40 (c), second kind" is W3 for blocks at a change of thickness where a wire goes down a level; on main it is in attempt 22, "Long stretches", of `bounded-couplings-allow-stationary-without-gibbs`, with the step added here. The two readings are `research-reviews/thick-wires-nine-facts-w3-repair.md` and `research-reviews/thick-wires-nine-facts-w3-repair-2.md`. By hand I recalculated only the count `2(s+1)²-1 = (2s+1)(s+1)+s` and the bound for one block: right.
