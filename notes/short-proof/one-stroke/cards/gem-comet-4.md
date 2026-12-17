# gem-comet-4: Three suitcases (two together beat the third, but two together are just one)
1. IDEA: three equal-looking suitcases; the first two TOGETHER are heavier than the third at least 2 times out of 3; but in our group "the
   first two together" is just another suitcase, so it can win only 1 time out of 2. And 2/3 is not 1/2.
2. PICTURE: a balance. Left: suitcases 1 and 2. Right: suitcase 3. Shuffle the labels 1,2,3: the third is the strict champion at most 1/3 of the time.
3. GROUP: pieces K_I for disjoint arcs I (Thompson's V: moves living on I). Finitely many moves of the group do this: some permute the arcs
   1,2,3; one move h carries the arc "1 and 2" onto the arc 1 and leaves the arc 3 alone. K_(12) contains K_1 x K_2.
4. WITHOUT ERRORS, any finite machine: at each place w of the machine let f_I(w) > 0 be the log-size of what K_I does there (block size, orbit
   size). f_12 >= f_1 + f_2. The triple (f1,f2,f3) has a law that does not change when 1,2,3 are permuted, so P(f3 >= f1 + f2) <= 1/3, so
   P(f12 > f3) >= 2/3. The move h makes the pair (f12, f3) look like (f1, f3), which looks like (f3, f1), so P(f12 > f3) <= 1/2. Contradiction.
5. ERRORS: sizes are only COMPARED, never added up along log d steps, and a fixed gap of 1/6 pays for everything; only about five moves are used.
   So walls 5, 7 and 8 do not touch it as long as "size at a place" makes sense for an imitation. (With averages in place of comparisons one gets
   Ef >= 2Ef, which needs Ef < infinity uniformly; the comparison does not.)
   THE HOLE, and it is real: for a general K no such robust size exists. Take K amenable and finitely generated with K x K inside K
   (Grigorchuk). Base group K_12 x K_3, add letters for the permutations of 1,2,3 and for h: HNN extensions of an amenable group over amenable
   subgroups, so SOFIC, with the whole picture of 3 inside. There the clusters of K can be cut or glued at no cost, "size" is a matter of taste.
6. WALLS: 1 line: "f finite" is where d < infinity is used. 2 line: residually finite groups: h cannot exist with K not trivial. 4: see the hole.
   3, 6, 7, 8 passed; 5 passed if the size is flat on a set of share 0.99; 9, 10 open.
7. MISSING, exactly: a finitely generated K for which a size can be read off robustly: maps K-imitations -> functions f on the places, such that
   changing the generators of K on a share e of the places changes f only on a share o(1), and f_12 >= f_1 + f_2 (or just: f_12 > the second largest
   of f_1..f_4, which is enough, since then 3/5 > 1/2) on a share 1 - o(1).
   False for K_I = Thompson's V on I, which is sofic by a preprint and has the whole picture of 3 (gem-moth, gem-bakery). So 3 needs another group.
8. LENGTH: the comparison is 10 lines. With a robust size: 2 to 3 pages in all.
