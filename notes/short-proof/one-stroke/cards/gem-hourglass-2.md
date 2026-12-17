# gem-hourglass-2: one ruler is enough (weakly sofic for all groups = linear sofic for all groups)
STATUS: DUPLICATE, set aside. Family B in gem-frost-2; already on main as `fg-simple-weakly-sofic-groups-are-finite-field-linear-sofic` and `non-weakly-sofic-iff-non-finite-field-linear-sofic-group`.
1. **Idea.** Put the bad group inside a group that cannot be broken into pieces; then an imitation by ANY finite groups is already an imitation by matrices with the rank ruler.
2. **Picture.** All rulers in one drawer; shake it with a simple group, only the rank ruler stays.
3. **Statement.** If some countable group G0 is not linear sofic, then some 2-generated simple group is not weakly sofic (and not sofic).
4. **Argument, from published theorems (quoted from memory, each to be checked at the source).**
   a. Every countable group embeds in a finitely generated simple group S (P. Hall, Goryushkin, Schupp).
   b. Nikolov, Schneider, Thom, "Some remarks on finitarily approximable groups": a nontrivial f.g. group approximable by finite groups with
      invariant lengths has a nontrivial quotient approximable by the groups PSL_n(q) with invariant lengths. S is simple, so S itself is.
   c. Liebeck-Shalev, and the finer count of Stolz-Thom: in PSL_n(q), y is a product of at most C*ceil(pr(y)/pr(x)) conjugates of x^(+-1), where
      pr(x) = min over scalars s of rank(x-s)/n. So an invariant length small on the relators and not small on w forces pr(r)/pr(w) -> 0.
   d. Let PSL_n(q) act on n x n matrices by conjugation (scalars vanish), then take tensor powers until w moves a fixed share. S is linear sofic.
   e. Subgroups of linear sofic groups are linear sofic, so G0 is. Contradiction.
5. **Errors.** Only step d has any: tensor powers must raise rank(w-1)/n from tiny to a constant while m*rank(r-1)/n stays tiny. For w = 1+N with NN=0
   two factors give 2p(1-p). In general this is a lemma to write.
6. **Use.** SILVER with linear sofic IS gold. The rank ruler is concrete: a relator is exactly 1 on a subspace of small codimension.
   It contains the shuffles. It does not contain the average-size ruler or the operator norm: these need their own word.
7. **Missing.** One countable group that is not linear sofic over finite fields (all q, all characteristics).
8. **Length.** The reduction: one page with citations. It is not self-contained (it rests on Nikolov-Segal and on finite simple groups).
