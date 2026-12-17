# gem-bakery-3: Three small crowds steer everything (a three-line healing lemma)
STATUS: same lemma and same use as gem-tugboat-1, which has a concrete group. It is a spectral gap, which rule 5 of the brief does not want. I do not go on with it.
**1. Idea.** If three finite crowds are almost at right angles to each other, then whoever almost agrees with each crowd is close to somebody who agrees with
all of them for good; with this healing, an infinite group behaves like a finite one, and the hotel count works with errors.

**2. Picture.** Three mirrors that are nearly perpendicular; a dough that is nearly symmetric in each mirror is near a perfectly symmetric dough.

**3. The lemma (complete).** Let A_1, A_2, A_3 be finite groups acting unitarily, Q_i = 1 - (average over A_i), D = Q_1 + Q_2 + Q_3. Suppose for i < j
  Q_i Q_j + Q_j Q_i >= -c (Q_i + Q_j),   c < 1/2.   (*)
Then D^2 = D + sum_{i<j} (Q_i Q_j + Q_j Q_i) >= (1 - 2c) D. So D has no spectrum strictly between 0 and 1-2c, and every v is within
( sum |Q_i v|^2 / (1-2c) )^(1/2) of a vector fixed by all three groups. End of proof.
(*) concerns only the finite group made by two crowds. If A_i, A_j are the groups of x_12(V), x_23(V) with [x_12(a), x_23(b)] = x_13(ab) over F_q, then c <= q^(-1/2).

**4. Group and exact contradiction.** H = group made by x_12(V), x_23(V), x_31(V) over a finitely generated F_q-algebra R, q >= 5. If R has u v = 1, v u not 1 (the hotel),
then a bigger matrix group over R has t with t H t^-1 < H, and z, h with z, h commuting with t H t^-1, h in H, [z,h] not 1. In matrices: the space of things commuting with H lies in
the space of things commuting with t H t^-1; same dimension; so they are equal; so z commutes with h.

**5. Errors.** Worst-vector ruler (MF): D at level d has a clean gap up to small error, the spectral subspaces E(H) and E(tHt^-1) have EQUAL rank, one is almost inside the other, so they are
almost equal. Done, about one page. Average ruler (sofic, hyperlinear): (*) fails on a small share of the space, ranks can move by a small share, and this is where idea 1 (2/3 against 1/2) comes in.

**6. Walls.** 5: not passed for average rulers. The group in 4 is a sketch, I have not checked it in detail; use the one of gem-tugboat-1. (Rule 5 of the brief: the lemma is proved here in three lines from finite groups and quotes nothing; whether this counts as "of that kind" is for the lead.)

**7. What is missing.** For the average ruler: a half-page proof that "size of the block of H at a point" is stable.

**8. Length.** MF: 1 to 1.5 pages. All three: 3 to 4 pages if 7 is short.
