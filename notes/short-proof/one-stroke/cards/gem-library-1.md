# gem-library-1: every time you blur your glasses a little, the library doubles
1. Idea: shelve everything that ALMOST commutes with L; the hotel shift says that allowing k times more error always at least doubles the shelf.

2. Picture: one shelf seen through glasses. Blur them by a factor k: twice as many different books. Blur m times: 2^m books. A finite library
   must own them all, so better imitation needs a bigger library, whatever the ruler is.

3. Group: l_1..l_m generate L, u l_i u^-1 = w_i(l) with words of length at most k, c commutes with L, z = [ucu^-1, l_1] is not 1.
   Finite thing: ANY finite group F with ANY bi-invariant distance.

4. Without errors: Z(L) lies in Z(w) = u Z(L) u^-1, equal finite size, so they are equal. But ucu^-1 is in Z(w) and not in Z(L).

5. With errors: write |g| = d(g,1). Let all relations hold up to e < 1/4 and |z| >= 1. Let Z_e = {x : |[x,l_i]| <= e for all i} and P(e) = largest
   subset of Z_e with mutual distances >= 1/4. Put C = ucu^-1.
   - X in Z_e optimal. X and CX both almost commute with the w_i, up to (k+3)e. Conjugating by u^-1 puts both into Z_{(k+5)e}.
   - CX is far from X: d(Cx,y) = d(C, yx^-1) with yx^-1 in Z_{2e}. If that were < 1/4, then |[C,l_1]| < 2/4 + 2e < 1, no.
   - So P((k+5)e) >= 2 P(e). With r elements c_j whose shifted quotients all fail to commute with l_1 by >= 1: factor r instead of 2.
   Result: |F| >= r^m with m about log(1/4e)/log(k+5), that is |F| >= (1/4e)^(log r / log(k+5)). As r is free, |F| beats every power of 1/e.

6. Walls: not read yet.

7. Missing, in one sentence: a group for which one blur multiplies the shelf by |F|^delta with a fixed delta > 0, because then 1/delta blurs
   are a contradiction for every ruler at once (P is at least 1 and at most |F|).

8. Length: item 5 as it stands is half a page and complete. If 7 had an answer, the gold paper would be 2 pages. I do not have one.

Status: NOT NEW. Compared: main has it as gem-switch-models-larger-than-any-power, with the same proof, and gem-puddle-3, gem-wren-2, weak-fern-1
and weak-poplar-1 found it too. It is a lower bound on the size of models, NOT non-approximability. The same page gives an amenable group with
the same growth, so item 7 needs more than a hotel and switches. I drop this card.
