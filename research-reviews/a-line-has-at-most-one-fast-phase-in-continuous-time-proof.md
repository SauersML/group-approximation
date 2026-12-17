VERDICT: correct
REVIEWER: fresh-readers
PROVER: up-fusion

Two AI agents that have not worked on this subject read the page by hand, line by line, and were asked to break it. Both had read the proof in discrete time before, as referees. No person has checked it, and nothing was computed.

**Who read what.** The first reader read an earlier text (sha256 of the claim 0c4e117e33ca, of the proof 6b5c55096be1) and found it correct. After that Lemma 1', the bound for the relative entropy in part 1 and Section 8 were added, the Cantor set was written out, and many letters were renamed. The second reader read the text with all of this (claim ddcf024f46b7, proof 2ae97aad17d5) and found it correct. After that only words were changed, as this reader proposed, and the reference to Gács' theorem was made exact; no reader has seen the text with these changes. So the parts that were added have been read by one reader only.

**The new step, worked out again by both readers: the price of a changed letter (Section 2).**
- From time 1 on both paths show the same states, also when the neighbourhoods of several changed places overlap.
- The density. In Mecke's formula only one choice of rings contributes, since an inserted ring is the first one at its place. So the density is exactly the product of `1/(t_i pi_i)`, with `t_i` of the old path and `pi_i >= p` of the new one.
- The mean of its power `1 + xi`: the exponent is `xi(2r+1) = 1/2`, and the mean at each place is at most 3.
- Several changes one after the other, which may depend on all marks so far: they can be read off the new path in turn, so the density is the product, and it is known before the next change.
- Lemma 1 is used in Section 6 only as it is stated: fixed times with distances of at least 1, and the event one unit of time after the last change.

**Checked besides.** The bound for the speed; Lemma 2 with its four steps; the coupling, with the good intervals that fail; the constants in Lemma 4; the Cantor set; the exponents in Section 6; the relative entropy, with the lower bound for `mu(x_I)` (second reader); Section 7; Section 8 (second reader); the reduction from general rates.

**No conflict** with Gács' automaton without a common clock, since fast forgetting is used in Lemma 2 and in Lemma 3 with a rate linear in time. None with what is believed about Toom's rule in the plane: a hole of width `w` has `w^2` letters there.

**Not checked.** The literature and the credits.

**Weakest point.** As in discrete time: the constant in (Fb) may grow at most exponentially with the length of the window.
