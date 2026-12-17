# zipper-3: Finite worlds prove things too fast
1. IDEA. If every group had finite imitations, we could write a program that recognises when a machine runs forever. No program can.
2. PICTURE. Two referees. The first waits for the machine to stop. The second searches all finite worlds for one in which it has not stopped.
   Together they would always answer.
3. SETTING. Words r = (r_1..r_m) and g in a free group F. Say FAST_k(r,g) if in EVERY finite group, for EVERY choice of the letters, g is a
   product of at most k conjugates of r_i^{+-1}. (Glebsky-Rivera: G = F/<<r>> is weakly sofic iff FAST_k(r,g) for some k forces g in <<r>>.)
   FAST_k fails => a finite group shows it. So "not FAST_k" can be found by a program, for each fixed k.
4. NO ERRORS / 5. WITH ERRORS. They are the same here, the k carries the errors. Suppose from a machine T one can compute (r,g) with
     T stops  => FAST_k(r,g) for one k that does NOT depend on T,
     T runs forever => g is not in <<r>>.
   If every F/<<r>> were weakly sofic, "T runs forever" would give "not FAST_k", which a program finds; "T stops" is found by waiting.
   So halting would be decidable. Hence some F/<<r>> is not weakly sofic: GOLD, for every ruler at once.
6. WALLS. In the free group itself "at most k conjugates" is decidable, so the speed-up must really use finiteness. Speed-ups exist: by
   Nikolov-Segal every element of [M,M], M = <x,y> finite, is a product of f(2) conjugates of x^{+-1}, y^{+-1}; in F it needs arbitrarily many.
7. MISSING, exactly: the k that does not depend on T. The known danger: alternating groups and matrix groups of growing rank, where a
   small element needs about rank many conjugates to make a big one.
8. LENGTH. Reduction: one page. The uniform k: unknown; for matrices this is the "compression" of the quantum-games proof.
