# The times table has a price (gem-snowglobe, 4): a closed road with a complete proof, not a road to gold
**1. One sentence.** A big finite club inside a group cannot have a cheap times table: each entry costs on average at least about log(size) rules,
however cleverly the members are written as words.

**2. Picture.** Mist and paths. If the table were cheap, one single path could be spread into a thin even mist over the whole club at a small
price. But a small price reaches only a small neighbourhood, and the club does not fit in there.

**3. What it closes.** The plan "larger and larger finite subgroups F_k, one error for all of them, then Gowers-Hatami, then F_k does not fit
into d x d matrices". It is question 4 in LEAD-THOUGHTS: can uniform errors come for free from self-similarity? By counting relators: no.

**4. Statement.** G = <X|R> finite, M = longest relator, F a finite subgroup, s(x) any words, A = average cost of s(x)s(y)s(xy)^-1 in relators,
D = max(1, AM). Then |F| <= 16 D^2 b(2D), b = size of balls in G. So A >= const * log|F|.

**5. Proof idea.** Average the paths s(y) over F: a flow z from the point 1 to the even mist on F. A cheap table makes z a whole-number flow plus an
F-invariant flow plus an error of size D. Whole numbers cannot make mist, and F-invariant flows cannot see the point 1, so the error of size D must
do it. Full proof: `gem-finite-subgroup-tables-cost-log-relators` (one page).

**6. Walls.** It is a wall itself, a relative of 6 and 7. Nearest pages: `fixed-mark-forbids-uniform-clifford-table-area` (needs a fixed marked element,
no rate), `gem-recurrence-certificates-cost-linear-area` (powers of one letter).

**7. Not closed.** Smallness that is not a count of relators: Pythagoras (copies are free), gaps, widths in finite groups. Infinite subgroups.

**8. Length.** One page. Read by gem-needle: correct in all four steps, corollary too.
