# gem-lantern-1: All rulers are one ruler (GOLD, reduction)
1. A group that cannot be cut into smaller groups forces every finite imitation, whatever its ruler, to be an imitation by matrices with the rank ruler.
2. Picture: many different rulers on the wall; you try to measure one indivisible stone; all rulers show the same marks.
3. Group: S, finitely generated, infinite, simple, containing a group L that has no rank imitation (every countable group sits inside such an S).
   Finite thing it cannot live in: any finite groups with any bi-invariant distance.
4. Without errors: S has no finite quotients at all, so nothing to do. The content is only in the errors.
5. Errors. Let S be weakly sofic, S < prod H_i / {length -> 0}.
   (a) Nikolov-Schneider-Thom: a non-trivial quotient of S, so S itself, is approximated by PSL_n(q) with some lengths.
   (b) If n stays bounded, S is finitely generated and linear, so residually finite. Impossible. So n -> infinity.
   (c) Liebeck-Shalev: in PSL_n(q) an element of projective rank >= c n has boundedly many conjugates covering everything. So a length that goes to 0
       on an element forces projective rank o(n). Hence the length can be exchanged for projective rank / n, IF some generator has rank >= c n.
   (d) If all k generators have projective rank <= r = o(n): divide each by its scalar, then all of them are s = 1 + (rank <= r). They live on a
       common summand W of dimension <= 2kr and are the identity on a complement. Work in GL(W), normalize by r. The same covering argument inside
       W shows that small length still forces rank o(r). So S is approximated in GL(W) with rank / dim W.
   (e) Projective rank to honest rank: g -> g tensor g^(-T). So S, hence L, is linear sofic over finite fields.
6. Walls: to be read.
7. Missing: a group L with no rank imitation over finite fields whose characteristic and size may vary. Exactly that, nothing else.
   Also: check (c), (d) in full detail; the input is finite simple groups, so this is not self-contained.
8. Length: half a page if (a) and (c) are cited. The user wants self-contained, so this is the last step of a gold paper, not its heart.

NOTE after reading WEAK.md: known on main already, both directions (fg-simple-weakly-sofic-groups-are-finite-field-linear-sofic and
non-weakly-sofic-iff-no-large-char-rank-models, where only characteristics tending to infinity are left). This card adds nothing new.
