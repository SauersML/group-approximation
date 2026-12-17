# weak-willow-1: Every ruler is secretly rank
STATUS: KNOWN, already on main (see ONE-RULER.md). Only the tensor-power step in 5 is a different way; gem-hail checked it, with two corrections:
use min(d, 1/2), since the scalar c may lie outside F_q, and the upper bound for t is 4d, not 2d (harmless, only t >= d is used).
Still unproved here: the ratio form of the covering lemma in 4, which weak-hazel-2 needs too.
1. **For a child.** You may choose any finite world and any fair ruler, but if the group is simple (it cannot be partly squashed), the only
   ruler that can still help you is one: "how many directions does this matrix move?"
2. **Picture.** A drawer full of strange rulers. A simple group shakes the drawer, and all of them fall out except the rank ruler.
3. **Group and finite world.** A finitely generated simple group S that contains a group which is not linear sofic over finite fields.
   (Every countable group sits in a finitely generated simple group: Hall, Goryushkin, Schupp.) It cannot live in any finite group
   with any bi-invariant distance.
   **Statement.** For a finitely generated simple S: weakly sofic <=> linear sofic over finite fields (the field may change along the sequence).
   **So:** a group that is not weakly sofic exists <=> a group that is not linear sofic over finite fields exists.
4. **Why, without errors.**
   - `<=` GL_n(q) is a finite group and rank/n is a bi-invariant distance.
   - `=>` Nikolov, Schneider and Thom: a non-trivial weakly sofic group has a non-trivial quotient approximable by groups SL_n(q). S is simple,
     so that quotient is S. In SL_n(q) every invariant length is controlled by d(g) = min over scalars c of rank(g-c)/n
     (Liebeck and Shalev; ratio form in Stolz and Thom): h is a product of at most C(1 + d(h)/d(g)) conjugates of g and its inverse, up to centre.
     So relators have d small COMPARED with d(w), for one fixed w not 1 in S.
   - Simplicity gives all other elements for free: w is a product of m conjugates of v and its inverse, so d(v) >= d(w)/m - errors.
     One map serves every element, so different fields never have to be mixed.
5. **Errors.** Replace g by its conjugation action on M_n. Scalars vanish, relators have rank at most 2e, and w has rank fraction at least
   d = d(w), because dim of the centraliser <= n * max_c dim ker(w-c) = (1-d)n^2. If d tends to 0, take the m-th tensor power, m about 1/t,
   where t (between d and 2d) is the share of the space in non-trivial Jordan blocks over the algebraic closure. With probability about 1/e a
   tuple of m blocks has exactly one non-trivial block, and there at most half of the space is fixed. So w gets rank fraction at least about
   1/(2e), and relators at most 2em, which is of the order e/d and tends to 0.
6. **Walls.** Not read yet. This card is a reduction, not a counterexample.
7. **Missing.** (a) Check the exact hypotheses of the two cited theorems (ratio form; small n with q large, where relators become exactly
   central and S would be linear, hence residually finite). (b) The real thing: one group that is not linear sofic over finite fields.
8. **Length.** The reduction: one page with the two citations. The rest: unknown.
