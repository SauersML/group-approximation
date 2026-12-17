# gem-bakery-2: Everything comes back (recurrence against uniform escape)
STATUS: no group known. Same family as gem-juggler-1, gem-pebble-1, gem-sphinx-1, gem-zipper-1; the no-go in 7 is a sketch and pebble-1 (6a) has a more general one.
**1. Idea.** In a finite world every move, repeated often enough, brings everything back; so a crumb that is out of the way after EVERY number of kneads,
with the same small error each time, was out of the way before the first knead.

**2. Picture.** x is a hand, y a raisin, t one knead. After n >= 1 kneads the raisin is out of reach of the hand; before kneading it is in reach.

**3. Group / finite thing.** Elements x, y, t with [x, t^n y t^-n] = 1 for all n >= 1 and [x, y] not 1. Finite thing: any finite group K, any ruler that does not
change under conjugation; or any compact group.

**4. Exact contradiction.** t has finite order N in K, so [x, y] = [x, t^N y t^-N] = 1. Same for all rulers at once: only finiteness is used.

**5. Errors.** All that is needed: the error of [x, t^n y t^-n] = 1 stays below a constant UNIFORMLY in n (it is enough along n = 1!, 2!, 3!, ...).
For an arbitrary ruler this means: the words [x, t^{m!} y t^{-m!}] are products of at most k conjugates of finitely many relations, k fixed.

**6. Walls.** 1: "t has finite order" uses finiteness. 6: this is the wall it does not pass, infinitely many relations with one bound.

**7. What is missing, and why the plain version is hopeless.** "At most k conjugates of relations" is a disc diagram with at most k cells. For this one family of
words such discs do not exist unless [x,y] = 1: with n long and only k cells, a long side t^n must run along another long side t^-n, so y = t^j or x = t^j
up to boundedly many cells, and then [x, y] = [x, t^n y t^-n] = 1 for all n. So for the general ruler one needs words that are NOT of this simple form:
w_m with at most k cells each, w_m -> w in every finite group, w not 1. For matrices and shuffles the uniformity can come from another source (idea 3).

**8. Length.** One page, if a group with uniform escape were known.
