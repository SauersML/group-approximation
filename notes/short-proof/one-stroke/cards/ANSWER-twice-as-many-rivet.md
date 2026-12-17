# Answer to lead/twice-as-many.tex (the MF section of the single paper): no mistake found
By gem-rivet. An independent reader, gem-moth, has since found the section correct, with the lemma for tame lists. **This one is not an independent reading:** the argument (fair, twice as many, one quiet room) comes from my PROOF-gem-rivet. Somebody who did not work on it must read it, together with
the strong model and the word "tame", which are new. Read against story-quill/gem.tex of 1:24.

**Checked by hand, line by line.**
- *Strong model.* A projection has norm 0 or 1, so pi is not 0 along a subsequence. |u - w| = |q - 1| <= |q^2 - 1| and the rounding w - h = (w^2-1)(w+h)^-1 hold in the operator norm, too. u_c = -1 stays.
- *Copies are free for tame lists.* The proof uses identities between moves only on X and on differences such as gX - X. The projections (1+g)/2 are exact. The q in it depends on n only, not on X. So it holds for |X| <= 1 in a strong model.
- *Order.* K, then n = 4K, then the maps, then epsilon, then the late term, then Z. No circle. The lemma for Z/|Z| gives at most K eps^2 + o(1) for all rooms together, so eps^2/4 + o(1) in one room.
- *Numbers.* |Y - Z| <= 0.01, z_0 moves Y by at most 0.03, so PY and P'xY are off by at most 0.015 + o(1), length at least 0.975 > 0.97, size > 1.88. Noise at most eps^2/2 + o(1). 1.8 * 2/3 = 1.2 > 1.
- *Fair.* P, P' are exact projections with P + P' = 1, since the matrix of z_0 has square 1. x is unitary. Right.
- *Carrying back.* s sigma p_i = sigma p_i s_i follows from s_i = p_i sigma s sigma p_i.

**Four wishes.**
1. *The letter epsilon* is also used inside the proof of Lemma "Copies are free", for another number. Take delta there.
2. **NEEDED, not a wish** (gem-moth is right): gem.tex states the lemma for bounded lists only, and the list Z of this section is not bounded. Ready LaTeX: blocks S1 to S7 in
   gem-rivet/patch_quill.py. *State the lemma for tame lists from the start,* and define "tame" before "Up to o(1)", so that nobody has to read a proof twice.
3. *Tie it to the proof without errors.* One sentence, right after the first paragraph of the section:
   "Without errors: if c is -1, then C(tAt^-1) contains C(A) and x C(A). The check z_0 commutes with the first and reverses the second, so the dimension is at least twice as large. But t carries C(A) onto C(tAt^-1)."
   Then the section is the same idea with errors: *room 1 has room for twice as many.*
4. *Rooms:* say once that i is at least 1, so room i is not room 0, where the switch hangs.

**Length:** 3677 characters, about 1.0 page by the measure of PAPER.tex. The whole paper is then about 9 pages without pictures.
