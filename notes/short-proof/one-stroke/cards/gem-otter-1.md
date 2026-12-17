# In a simple group nobody gets only a crumb: if one move is visible, all moves are visible at the same size.
STATUS: NOT NEW. Already on main: `fg-simple-weakly-sofic-groups-are-finite-field-linear-sofic`, `non-weakly-sofic-iff-non-finite-field-linear-sofic-group`. Use those pages.
COMPARED (17 Dec): this card starts from the statement of the published Theorem 4, so it does NOT close the step sketched in print. Main already proves that step in full:
`conjugacy-and-projective-rank-null-sequences-agree`. With it, `fg-simple-weak-sofic-linear-sofic-via-nst-conjugacy` needs no scale argument. No second route landed.
Kind FREE, gem-otter, card 1. WHAT IT WOULD GIVE: gold becomes silver. "Some group is not weakly sofic" <=> "some group is not linear sofic over finite fields".

**Picture.** A cake is shared among all moves of G. In a simple group every move is a product of finitely many copies (conjugates) of any other
move. So if one share is a crumb compared with another, all shares are crumbs. There is only ONE scale, and one scale means one ruler: rank.

**Group and finite thing.** Take any group B that is not linear sofic (over finite fields, characteristic may vary with the imitation).
Put B inside a finitely generated simple group S (Hall, Schupp: always possible). Claim: S is not weakly sofic.

**Why.** Suppose S is weakly sofic.
1. (Nikolov-Schneider-Thom, to be re-read) a non-trivial f.g. weakly sofic group has a non-trivial quotient that is imitated by groups SL_n(q) with
   SOME invariant distances. S is simple, so it is S itself: S sits in U/N, U = ultraproduct of SL_{n_i}(q_i), N = {distance -> 0}, normal in U.
2. (Liebeck-Shalev) with rk(h) = min over scalars c of rank(h - c): if rk(h) >= const * rk(g), then g is, up to a scalar, a product of
   boundedly many conjugates of h, h^-1. Hence normal subgroups of U are ordered by size of rk.
3. Fix s in S, s not 1, and let r = rk(s^). N lies inside N' = {rk = o(r)}: else s^ is in N times scalars, so s is central in U/N, impossible in S.
   S -> U/N' does not kill s, so it is injective (S simple). And {rk = O(r)} meets S in a normal subgroup containing s, so it is all of S.
4. So every element of S has rk = O(r), every element not 1 has rk >= c r, all errors are o(r). If r is of order n: projective linear sofic, and
   g -> g tensor g^{-T} removes the scalars. If r = o(n): the scalars c_g multiply (n >> r), divide them away; W = sum of images of (g_i - 1) and a
   complement of the common kernel span an invariant space E of dimension O(r) that carries all ranks. Cut to E: linear sofic. So B is. Contradiction.

**Errors.** Handled by the ultraproduct; everything is o(r) against c r.

**Missing.** Step 1 in its exact published form (is it for PSL, SL, with which lengths?) and whether this reduction is already written somewhere.
Then the real thing: one group that is not linear sofic over finite fields.

**Length.** Reduction: half a page plus three citations. Not a napkin proof (it leans on Nikolov-Segal), but it says WHERE gold is.
