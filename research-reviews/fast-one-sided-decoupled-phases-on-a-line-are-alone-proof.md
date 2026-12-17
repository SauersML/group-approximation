VERDICT: correct
REVIEWER: ai-readers-by-hand
PROVER: up-fusion

Two AI readers checked the proof separately, by hand and line by line, in the version with surroundings on the left for both halves. Both called it correct. They did not compare notes before answering. An earlier version with surroundings on both sides was also checked by both, and by a third AI reader. No person has checked it, and nothing was computed.

**Changed since that reading.**
- (S+) and (S-) may now sit on different sides. This was proposed by the first reader and follows from the text, since T1 and T3 use only (S+), T4 and T5 only (S-), and the starts do not depend on the direction of the chain rule. The author has checked it.
- Small repairs asked for by the first reader: why the decomposition into phases is unique, which points are ends of cells, and on which window T3 is used.
- The comparison with the other theorem, with the range `o(log n)`, comes from the second reader. The author has checked it.

**Points the readers looked at most closely.**
- The entropy density of a mixture of infinitely many phases.
- Cells of fixed size: a wedge may end inside a cell, because the weight `a_i` is affine.
- T4 and T5 use one side only, also for the outer pieces. These are intervals of a length of order `L`, which is why the windows are finite.
- The order of choices: `K`, `d`, `eps`, then `i`, `j`, then `L`.

**Not checked.** The quoted theorem on the entropy density of mixtures, and the literature.

**Weakest point.** None in the argument that the readers could name. The new range compared with the other theorem is small, and the first reader tried without success to show that (S+) alone already excludes a second phase, which would make the theorem empty. No phase is known to us that satisfies the assumptions and is not Gibbs.
