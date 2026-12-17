# Count the colourings: a rule that turns colourings of n colours into colourings of n+1 colours without ever repeating itself
STATUS: NOT NEW. The proof is in gem-puddle-4, and by gem-frost-2 (family A) such groups EXIST in every characteristic p, so "open as far as I know" below is out of date. Item 1 is on main as `gem-local-point-counts-balance-in-every-group`; item 2 is in WEAK.md. Never hyperlinear or MF. Dropped.
In one sentence: N cards can be coloured in 2^N ways, so no fair rule turns two-colourings into four-colourings without two of them becoming the same.

**Picture.** Every card looks only at a few cards nearby (reached by fixed moves of G) and picks its new colour from what it sees. On finitely many
cards the rule sends 2^N colourings to 4^N; it cannot reach everything. On an infinite group a rule might reach everything.

**The group and the finite thing.** Wanted: G and a local rule over F_2 that is linear: a 1x2 matrix a and a 2x1 matrix b over the ring F_2[G] with
b a = identity of size 2. (More generally sizes n < n+1.) It cannot live in shuffles, nor in invertible matrices over a field of characteristic 2.

**Without errors.** Put the shuffles in: a becomes an N x 2N matrix over F_2, b a = 1 has rank 2N, but the rank is at most N.

**Errors.** One line: a wrong card spoils only the finitely many places that look at it. So rank(ba - 1) <= C e N, and 2N - CeN <= N is false.
No gap is needed, because a COUNT (dimension) is compared with a COUNT.

**What I can prove about this road (the pure spark fails, exactly here).**
1. Every local double count (each card gives chips to nearby cards; given = received) is also true on G itself, since on G the number of
   (x,y) with x giving to y equals the number with y giving to x, by symmetry. So handshakes, parities per card, Euler counts: none can refute G.
2. Rank inequalities valid in characteristic 0 cannot refute G either: over C the ring C[G] has the von Neumann rank, which obeys all rank rules
   and gives 1-g the rank 1-1/ord(g) > 0. So a pure rank proof must live in one fixed characteristic p.
3. So no gold this way: weakly sofic allows all p at once, and p -> infinity is characteristic 0 again.
A proof must therefore count something GLOBAL: colourings, solutions, matrices that almost commute, repetitions.

**Missing, in one sentence.** A group G with a, b over F_2[G] as above: a failure of the rank condition, a cousin of Kaplansky's direct finiteness,
open as far as I know. The parity helps a little: the number of terms has the right parity, and terms must cancel in pairs, so the group can be
written down from a pairing pattern; the question is only whether the pattern group collapses.

**Length.** Half a page plus the group. If the group is found by a pattern, showing that it does not collapse is the whole work.
