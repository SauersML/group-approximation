# A machine that never stops fools every finite group, with a bounded number of cheats; a machine that stops fools nobody.
Status: ALREADY ON MAIN as gem-halting-width-gap (also gem-ferry-2, gem-snowglobe-2), and better there. Nothing to add but item 6. Set aside.

1. SENTENCE. If all groups could be imitated by finite ones, we could tell which computers never stop. We cannot.
2. PICTURE. Two searches run side by side: one looks for a proof, the other for a finite witness. If imitation always worked, one of them would
   always end.
3. OBJECTS. F free, R a finite set in F, C_t(R) = products of at most t conjugates of elements of R and their inverses. Used as a fact (Glebsky and
   Rivera): F/N is weakly sofic iff for all finite R in N and all t the profinite closure of C_t(R) stays inside N.
4. CONTRADICTION. Suppose a program turns each machine M into (w, R, t) such that
     M never stops  =>  in EVERY finite quotient of F, w is a product of at most t conjugates of R^(+-1);
     M stops        =>  w is not in the normal closure <<R>>.
   If every group is weakly sofic, then "M never stops" gives w in closure of C_t(R), hence w in <<R>>, and a search finds that. So "never stops"
   would be searchable, and halting decidable. So some F/<<R>> is not weakly sofic.
5. ERRORS. All of them sit in the number t. No epsilon anywhere.
6. A WALL I FOUND MYSELF. The mirror version (M stops => w in C_t(R), M runs forever => w not in <<R>>) is hopeless: "w in C_t(R)" is an equation in a
   free group, and those are decidable (Makanin). So the direction in 4 is the only one.
7. MISSING, exactly: the program in 4. Without the bound t this is the kind of thing Slobodskoi did for finite groups (undecidable universal theory).
   In his world a finite group must let a counter overflow. The trouble: in big permutations the overflow can hide at a few points, which costs t
   not bounded but as large as one likes. The overflow has to be felt everywhere at once.
8. LENGTH. Reduction half a page; the machine, unknown, probably long. So this is a road to gold, not to a napkin.
