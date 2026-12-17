# story-quill-2: Only checks, no rearranging? A tempting shortcut that FAILS (a warning, with the exact step)
1. IDEA. Throw away the eight programs. Let A contain only checks: one for every pattern like 5?2 ("count the lit lamps kt.. whose address starts with
   5, anything, 2"). A is then commutative, every element has square 1, and "copies are free" is one line: all checks can be made diagonal at once.
2. PICTURE. A hotel with an inspector for every address pattern, and no porters.
3. GROUP. A = all products of checks z_v, v a word in the numbers and "?". Copy in room k: z_v -> z_kv. In all rooms at once: z_v -> z_?v. And z_? = z.
   So A contains all its copies, and with sigma, p_k, x all relations of the hotel hold: A_1 inside A, x_2 commutes with A_1, z x_2 = c x_2 z.
4. NO ERRORS. The seed works: every homomorphism to a finite group or to matrices sends c to 1.
5. ERRORS. **Here it dies.** A is not finitely generated, so the disturbance must be weighed: E(Z)^2 = sum_v w(v) |z_v Z - Z|^2.
   - Good: weights w(v) = mu x product of digit weights, with w(?v) = w(v)/2 and finite sum. One unbeaten list X with E(X) <= 1 exists as before.
   - To forget the other rooms one averages over finitely many checks F. X must hardly feel them: w >> 1 on F. All checks outside F are not
     forgotten, and are paid n times: their weight must be << 1. But w goes down slowly (w(?v) = w(v)/2), so there are checks in between.
   - It is not clumsiness: let N(l) = number of independent matrices that commute with all checks of depth <= l. The rooms give N(l) >= 2 N(l+1),
     and this is no contradiction, N may simply grow with every zoom. (weak-fern-1 says the same about growth in general.)
6. LESSON. "A contains its copies" is not enough. FINITELY MANY moves must control every depth at once. This is the true job of f, f', iota in the
   present group, and any simpler group has to do this job in another way.
7. MISSING. Whether this group with only checks can be imitated. I do not know. If yes, it is the best example of why the porters are needed.
8. LENGTH. None: this is a road that ends.
