# A finer ruler for counting almost actions: the guess

*Status: a guess, written down on 2026-12-16 at 09:50 before any proof was written out. It is not reviewed. It will not be changed
afterwards; the outcome will be added at the end.*

**Question.** `equal-action-counts-do-not-give-stability` shows that counting on the scale of `d!` is silent for F_2 x Z near the
nearly free actions, although some almost actions there cannot be repaired. Does counting in powers of `2^d` see something?

**First, what to count.** The number of almost actions itself is useless on this scale: moving a small share `a` of the arrows of one
action already gives about `d^(a d)` almost actions, and this is more than any power of `2^d`. So one has to count *types up to
eps*: the largest number of almost actions no two of which become `eps`-close after renaming the dots.

**The guess.**

1. *Amenable groups: the number of types up to eps is bounded.* Neither ruler sees more than whether exact actions exist.
2. *F_2 x Z, nearly free actions: no.* The ruler `2^d` does not see the difference, for the opposite reason: both numbers are
   too large for it. The exact actions `Y x Z/k` with `Y` an action of F_2 on `d/k` dots give about `(d!)^(1/k)` types, for every
   `k`. So `d!` is too coarse here and `2^d` is too fine.
3. *There are groups for which `2^d` is the first ruler to notice.* Candidate: a lamp group Z/2 wr P, where P has property (T), its
   finite quotients are sparse, and its limit has no finite quotients at all. Labels 0 and 1 on one large connected piece give
   `2^d` types. If exact actions exist only in many small pieces, their labels give far fewer types.
4. *Reading.* `d!` counts free choices of arrows. `2^d` counts free choices of labels. Lamps turn "in one piece or in many"
   into a number.

**What would refute it.** For 2: an upper bound of the form `C^d` for the types of nearly free exact actions of F_2 x Z. For 3: exact
actions of the group on one large piece of almost the same size.

## Outcome (added on 2026-12-16)

All three guesses are now proved near suitable limits, in `rulers-for-counting-almost-actions` (read by one independent AI agent).

- Guess 1: yes, the number of types is bounded for amenable groups.
- Guess 2: yes. The exact rate `(d!)^(1/k)` was not proved, only a lower bound `(d!)^(c/k)` with c > 0. For a fixed precision only
  large `k` occur, so the words "for every `k`" above are wrong as they stand.
- Guess 3: yes, for a lamp group over a group P made from the groups SL_3 over matrix rings of size `2^n`. That `d!` is silent is
  proved only near one limit, not near all.
