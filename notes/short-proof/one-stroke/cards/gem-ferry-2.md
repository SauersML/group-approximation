# gem-ferry 2: a puzzle that has a finite solution exactly when a program stops
1. IDEA. If every group could be imitated by finite things, we could tell which computer programs run forever, and nobody can.
2. PICTURE. For each program M one box of puzzle rules. A finite board that obeys the rules = a complete film of M from start to stop.
3. GROUP. G_M = <X | r_M>, a word w_M in it, both computed from M, such that
   (a) M stops  =>  some finite group has w_M not 1 and all r_M = 1;
   (b) M runs forever  =>  there is k such that in EVERY finite group Q and for every choice of letters in Q, w_M is a product of at most k
       conjugates of the r_M and their inverses.
4. CONTRADICTION. (b) says: w_M has length at most k max|r_M| in every ruler at once, so w_M dies in every imitation of G_M. If all groups were
   weakly sofic, then "M runs forever" would be the same as "w_M = 1 in G_M". The second can be confirmed by a finite search. So the first
   could too, and the halting problem would be solvable. Contradiction, so some G_M is not weakly sofic, so not sofic, not linear sofic.
5. ERRORS. None. They are all inside the one word "k" in (b). For unitary matrices ask (b) in all U(n) also; this is not automatic.
6. WALLS. Amenable boards (plane tilings) can never do it: cut a large square out of the infinite solution, only the rim is wrong.
   Without the bound k, (a)+(b) is Slobodskoi's theorem (undecidable which words die in all finite quotients).
7. MISSING: exactly the bound k in (b). Everything between a known theorem and gold is this one letter.
8. LENGTH: the logic is half a page. (b) could be long, unless one good self-checking trick does it. Note no explicit group is found this way.
